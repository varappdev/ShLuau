--!strict
-- A cursor over source text that can report positions in the text the user
-- wrote, even after aliases have been spliced in or when the text was derived
-- from part of another source (backquotes and here-document bodies).

local types = require("./types")

type Position = types.Position
type Span = types.Span

type AliasSegment = {
	name: string,
	start: number,
	stop: number, -- exclusive
	endsInBlank: boolean,
	originStart: number,
	originStop: number,
	shift: number, -- total growth of the text up to the end of this segment
}

export type Source = {
	text: string,
	pos: number,
	-- Offsets in the original text, for derived sources.
	map: { number }?,
	lines: { number }, -- original offset of the start of each line
	-- A derived source is complete, so more input cannot fix errors in it.
	derived: boolean,
	depth: number,
	-- Alias replacements that are not inside another one, in order.
	outer: { AliasSegment },
	-- Alias replacements inside the last outer one.
	inner: { AliasSegment },
	-- Positions after `$((` that are known not to start arithmetic.
	notArithmetic: { [number]: boolean },
}

export type Snapshot = { text: string, pos: number, outer: { AliasSegment }, inner: { AliasSegment } }

-- Bounded because each level uses several native stack frames.
local MAX_DEPTH = 150
local TOO_DEEP = "nesting is too deep"

local Source = {}

function Source.new(text: string): Source
	local lines = { 1 }
	local newline = string.find(text, "\n", 1, true)
	while newline do
		table.insert(lines, newline + 1)
		newline = string.find(text, "\n", newline + 1, true)
	end
	return {
		text = text,
		pos = 1,
		map = nil,
		lines = lines,
		derived = false,
		depth = 0,
		outer = {},
		inner = {},
		notArithmetic = {},
	}
end

-- `map[i]` is the original offset of byte `i`, with one more entry for the end.
function Source.derive(parent: Source, text: string, map: { number }): Source
	return {
		text = text,
		pos = 1,
		map = map,
		lines = parent.lines,
		derived = true,
		depth = parent.depth,
		outer = {},
		inner = {},
		notArithmetic = {},
	}
end

-- The original offset of the byte at `pos`.
function Source.origin(src: Source, pos: number): number
	for i = #src.outer, 1, -1 do
		local segment = src.outer[i]
		if pos >= segment.stop then
			pos -= segment.shift
			break
		elseif pos >= segment.start then
			return segment.originStart
		end
	end
	return if src.map then src.map[pos] else pos
end

-- The original offset just past the byte before `pos`.
local function originStop(src: Source, pos: number): number
	for i = #src.outer, 1, -1 do
		local segment = src.outer[i]
		if pos > segment.start and pos <= segment.stop then
			return segment.originStop
		elseif pos > segment.stop then
			break
		end
	end
	return Source.origin(src, pos - 1) + 1
end

local function position(src: Source, offset: number): Position
	local lines = src.lines
	local low, high = 1, #lines
	while low < high do
		local middle = (low + high + 1) // 2
		if lines[middle] <= offset then
			low = middle
		else
			high = middle - 1
		end
	end
	return { offset = offset, line = low, column = offset - lines[low] + 1 }
end

function Source.position(src: Source, pos: number): Position
	return position(src, Source.origin(src, pos))
end

function Source.span(src: Source, start: number, stop: number): Span
	local first = Source.position(src, start)
	return { start = first, stop = if stop > start then position(src, originStop(src, stop)) else first }
end

-- Raises a ParseError, which `init.luau` catches.
function Source.fail(src: Source, message: string, pos: number, incomplete: boolean?): never
	local err: types.ParseError = {
		message = message,
		position = Source.position(src, pos),
		incomplete = incomplete == true and not src.derived,
	}
	return error(err, 0)
end

function Source.enter(src: Source, pos: number)
	src.depth += 1
	if src.depth > MAX_DEPTH then
		Source.fail(src, TOO_DEEP, pos)
	end
end

-- Whether a caught error says that the nesting limit was reached. Then it is not
-- known whether the source is valid, so no other way to read it may be tried.
function Source.isTooDeep(err: any): boolean
	return type(err) == "table" and err.message == TOO_DEEP
end

function Source.leave(src: Source)
	src.depth -= 1
end

-- The next byte, after removing line continuations.
function Source.peek(src: Source): number?
	local text = src.text
	local byte = string.byte(text, src.pos)
	while byte == 92 and string.byte(text, src.pos + 1) == 10 do
		src.pos += 2
		byte = string.byte(text, src.pos)
	end
	return byte
end

-- The position `count` characters after `start`, not counting continuations.
function Source.skip(src: Source, start: number, count: number): number
	local text = src.text
	local pos = start
	for _ = 1, count do
		while string.byte(text, pos) == 92 and string.byte(text, pos + 1) == 10 do
			pos += 2
		end
		pos += 1
	end
	return pos
end

-- Aliases -------------------------------------------------------------------

-- Whether a token at `pos` came from replacing the alias `name`.
function Source.isInsideAlias(src: Source, name: string, pos: number): boolean
	local function contains(segment: AliasSegment?): boolean
		return segment ~= nil and segment.name == name and pos >= segment.start and pos < segment.stop
	end
	for _, segment in src.inner do
		if contains(segment) then
			return true
		end
	end
	return contains(src.outer[#src.outer])
end

-- Whether a token at `pos` is the first one after an alias whose value ended in
-- a blank. `previousStop` is the end of the token before it.
function Source.followsBlankAlias(src: Source, previousStop: number, pos: number): boolean
	local function precedes(segment: AliasSegment?): boolean
		return segment ~= nil and segment.endsInBlank and previousStop <= segment.stop and pos >= segment.stop
	end
	for _, segment in src.inner do
		if precedes(segment) then
			return true
		end
	end
	return precedes(src.outer[#src.outer])
end

-- Replaces the text from `start` to `stop` by the alias value, and moves the
-- cursor back to the start of it.
function Source.splice(src: Source, name: string, value: string, start: number, stop: number)
	local growth = #value - (stop - start)
	local segment: AliasSegment = {
		name = name,
		start = start,
		stop = start + #value,
		endsInBlank = string.find(value, "[ \t]$") ~= nil,
		originStart = 0,
		originStop = 0,
		shift = 0,
	}

	local last = src.outer[#src.outer]
	if last and start < last.stop then
		for _, other in src.inner do
			if start >= other.start and start < other.stop then
				other.stop += growth
			end
		end
		last.stop += growth
		last.shift += growth
		table.insert(src.inner, segment)
	else
		segment.originStart = Source.origin(src, start)
		segment.originStop = originStop(src, stop)
		segment.shift = (if last then last.shift else 0) + growth
		table.insert(src.outer, segment)
		table.clear(src.inner)
	end

	src.text = string.sub(src.text, 1, start - 1) .. value .. string.sub(src.text, stop)
	src.pos = start
	table.clear(src.notArithmetic)
end

function Source.save(src: Source): Snapshot
	local function copy(segments: { AliasSegment }): { AliasSegment }
		local result: { AliasSegment } = {}
		for _, segment in segments do
			table.insert(result, table.clone(segment))
		end
		return result
	end
	return { text = src.text, pos = src.pos, outer = copy(src.outer), inner = copy(src.inner) }
end

function Source.restore(src: Source, snapshot: Snapshot)
	src.text = snapshot.text
	src.pos = snapshot.pos
	src.outer = snapshot.outer
	src.inner = snapshot.inner
end

return Source
