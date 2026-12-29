--!strict
-- Run with `luau tests/run.luau` from the root of the repository.

local dump = require("./dump")
local shluau = require("../src")

local passed, failed = 0, 0

local function check(name: string, actual: string, expected: string)
	if actual == expected then
		passed += 1
	else
		failed += 1
		print(`FAIL {name}\n  expected: {expected}\n  actual:   {actual}`)
	end
end

local function describe(err: shluau.ParseError?): string
	if not err then
		return "no error"
	end
	local suffix = if err.incomplete then " (incomplete)" else ""
	return `{err.position.line}:{err.position.column}: {err.message}{suffix}`
end

local function parses(source: string, expected: string, options: shluau.Options?)
	local program, err = shluau.parse(source, options)
	check(source, if program then dump(program.body) else describe(err), expected)
end

-- The same check, named for sources whose expected result is an error.
local fails = parses

-- Lists and pipelines
parses("", "")
parses("\n # comment\n", "")
parses("echo hello world", "echo hello world")
parses("a && b || ! c | d & e; f", "a && b || ! c | d &; e; f")
parses("a |\n\nb &&\n# comment\nc", "a | b && c")
parses("a\nb;c&\nd", "a; b; c &; d")
fails("a & & b", "1:5: unexpected '&'")
fails("a;;", "1:2: unexpected ';;'")
fails("; a", "1:1: unexpected ';'")
fails("! ! a", "1:3: unexpected '!'")
fails("a |", "1:4: expected a command but found end of input (incomplete)")
fails("a &&\n", "2:1: expected a command but found end of input (incomplete)")

-- Tokens
parses("ec\\\nho a\\\nb&\\\n&c", "echo ab && c")
parses("i\\\nf a; then b; fi", "(if (a => b))")
parses("echo a#b # c", "echo a#b")
parses("echo a\\", "echo a\\")
parses("2>f 10>&- a2>f", "a2 (2> f) (10>& -) (> f)")
parses("a <b >|c >>d <&3 <>e 2 >f", "a 2 (< b) (>| c) (>> d) (<& 3) (<> e) (> f)")
parses("echo {fd}>f", "echo {fd} (> f)")
parses("echo {fd}>f", "echo ({fd}> f)", { ioLocations = true })
parses("{if}>f a", "a ({if}> f)", { ioLocations = true })
fails("a > ;", "1:5: expected a word after '>' but found ';'")

-- Simple commands
parses("a=1 b=$x c d=2", "(= a 1) (= b [(param x)]) c d=2")
parses("x= y", "(= x []) y")
parses("a=1", "(= a 1)")
parses("1a=2 =x", "1a=2 =x")
parses('a"b"=c', '["a"+(dq "b")+"=c"]')
parses("echo if then }", "echo if then }")
parses(">f if", "if (> f)")
parses("a=1 if", "(= a 1) if")
parses("'if' x", '[(sq "if")] x')

-- Compound commands
parses("if a; then b; elif c; then d; else e; fi >o 2>&1", "(if (a => b) (c => d) (else e)) (> o) (2>& 1)")
parses("if (a) then { b; } fi", "(if ((subshell a) => (group b)))")
parses("while a; do b; done", "(while a => b)")
parses("until a\ndo b\ndone &", "(until a => b) &")
parses('for x in a "b c" $d; do e; done', '(for x in (a [(dq "b c")] [(param d)]) e)')
parses("for x do y; done", "(for x y)")
parses("for x; do y; done", "(for x y)")
parses("for x\nin a\ndo y; done", "(for x in (a) y)")
parses("for in in in; do y; done", "(for in in (in) y)")
parses("for x in; do y; done", "(for x in () y)")
parses("case $1 in (a|b) x;; c) ;; d) y ;& *) z\nesac", "(case [(param 1)] ((a b) x) ((c) ) ((d) y ;&) ((*) z))")
parses("case x\nin (esac) a;; esac", "(case x ((esac) a))")
parses("case x in esac", "(case x )")
parses("f() { a; } >x", "(function f (group a) (> x))")
parses("f ( )\n(a)", "(function f (subshell a))")
parses("((a); b)", "(subshell (subshell a); b)")
fails("()", "1:2: unexpected ')'")
fails("{ }", "1:3: unexpected '}'")
fails("a ()", "1:5: expected a compound command as the function body but found end of input (incomplete)")
fails("f() a", "1:5: expected a compound command as the function body but found 'a'")
fails("f-x() { a; }", "1:1: 'f-x' is not a valid function name")
fails("for 1 in a", "1:5: expected a variable name after 'for' but found '1'")
fails("for x\n; do a; done", "2:1: expected 'do' for the 'for' on line 1 but found ';'")
fails("if a; then\nb", "2:2: expected 'fi' for the 'if' on line 1 but found end of input (incomplete)")
fails("while a; do b; fi", "1:16: expected 'done' for the 'while' on line 1 but found 'fi'")
fails("if a; then else b; fi", "1:12: unexpected 'else'")
fails("(a", "1:3: expected ')' for the '(' on line 1 but found end of input (incomplete)")
fails("{ a; }; }", "1:9: unexpected '}'")
fails("case x in esac) a;; esac", "1:15: unexpected ')'")

-- Quoting
parses("a\\ b \\é", '["a"+(esc " ")+"b"] [(esc "é")]')
parses("'a\\\nb'", '[(sq "a\\\\\\nb")]')
parses('"a\\\nb \\$x \\q \\\\ \'"', '[(dq "ab $x \\\\q \\\\ \'")]')
parses("$'a\\n\\x41\\101\\'\\cA'", `[(dsq {string.format("%q", "a\nAA'\1"):gsub("\\\n", "\\n")})]`)
parses("\"$'x'\"", "[(dq \"$'x'\")]")
fails("'a", "1:1: unterminated single quote (incomplete)")
fails('a "b\nc', "1:3: unterminated double quote (incomplete)")

-- Parameter expansion
parses("$a_b$?$$ $10 ${10} $ $%", '[(param a_b)+(param ?)+(param $)] [(param 1)+"0"] [(param 10)] $ $%')
parses("${#} ${#x} ${##} ${#-} ${#?}", "[(param #)] [(param x length)] [(param # length)] [(param - length)] [(param ? length)]")
parses("${#-x} ${#:-x} ${##x}", '[(param # - "x")] [(param # :- "x")] [(param # # "x")]')
parses("${x-a b} ${x:=~/a}", '[(param x - "a b")] [(param x := (tilde "")+"/a")]')
parses("${x##*.} ${x%\"}\"} ${x+\\}}", '[(param x ## "*.")] [(param x % (dq "}"))] [(param x + (esc "}"))]')
parses("\"${x-'a'}\" \"${x#'}'}\"", "[(dq (param x - \"'a'\"))] [(dq (param x # (sq \"}\")))]")
parses('"${x-"a b"}" "${x-a\\}b}"', '[(dq (param x - (dq "a b")))] [(dq (param x - "a}b"))]')
fails("${x/a/b}", "1:1: bad parameter expansion")
fails("${}", "1:1: bad parameter expansion")
fails("${x", "1:1: unterminated '${' (incomplete)")

-- Command substitution and arithmetic
parses("$(a; b) $()", "[(cmd a; b)] [(cmd )]")
parses('$(case x in x) echo ")";; esac # )\n)', '[(cmd (case x ((x) echo [(dq ")")])))]')
parses("`a \\`b\\``", "[(bq a [(bq b)])]")
parses('"`echo \\"a\\"`"', '[(dq (bq echo [(dq "a")]))]')
parses("$((1 + $x * (2)))", '[(arith "1 + "+(param x)+" * (2)")]')
parses("$((a); b)", "[(cmd (subshell a); b)]")
parses("$(((a) ) )", "[(cmd (subshell (subshell a)))]")
fails("$((1", "1:1: unterminated '$((' (incomplete)")
fails("$(a", "1:1: unterminated '$(' (incomplete)")
fails("`(`", "1:3: expected a command but found end of input")

-- Tildes
parses("~ ~/x ~u a~ '~' ~\"u\"", '[(tilde "")] [(tilde "")+"/x"] [(tilde "u")] a~ [(sq "~")] ["~"+(dq "u")]')
parses("x=~/a:~b/c:~ a=~", '(= x [(tilde "")+"/a:"+(tilde "b")+"/c:"+(tilde "")]) (= a [(tilde "")])')
parses("echo a=~", "echo a=~")
parses("export A=~ B; command readonly C=~", 'export decl:["A="+(tilde "")] B; command readonly decl:["C="+(tilde "")]')

-- Here-documents
parses("cat <<E; b\nhi $x \\$y \"q\"\\\n!\nE\nc", 'cat (<< "E" ["hi "+(param x)+" $y \\"q\\"!\\n"]); b; c')
parses("cat <<'E' 3<<-F\n$x\nE\n\t\ta\n\tF", 'cat (<< quoted "E" ["$x\\n"]) (3<<- "F" ["a\\n"])')
parses("cat <<E\nE", 'cat (<< "E" [])')
parses("cat <<$x\"y\"\na\n$xy\n", 'cat (<< quoted "$xy" ["a\\n"])')
parses("$(cat <<E\n)\nE\n) b", '[(cmd cat (<< "E" [")\\n"]))] b')
fails("cat <<E\na", "2:1: here-document is missing its closing 'E' (incomplete)")
fails("$(cat <<E)\nE", "1:10: here-document 'E' has no body before the closing ')'")
fails("cat <<E\na $(b\nE", "2:3: unterminated '$('")

-- Aliases
parses("ll foo; echo ll", "ls -l foo; echo ll", { aliases = { ll = "ls -l" } })
parses("ls", "ls -F", { aliases = { ls = "ls -F" } })
parses("a", "a x", { aliases = { a = "b", b = "a x" } })
parses("nohup ll ll", "nohup ls ll", { aliases = { nohup = "nohup ", ll = "ls" } })
parses("a b", "x y", { aliases = { a = "x ", b = "c ", c = "y" } })
parses("'ll' \\ll", '[(sq "ll")] [(esc "l")+"l"]', { aliases = { ll = "x" } })
parses("begin a; end", "(group a)", { aliases = { begin = "{", ["end"] = "}" } })
parses('say foo"', 'echo [(dq "a foo")]', { aliases = { say = 'echo "a' } })
parses("A=1 >f ll", "(= A 1) q (> f)", { aliases = { ll = "q" } })
parses("$(ll) `ll`", "[(cmd z)] [(bq z)]", { aliases = { ll = "z" } })
parses("e\nif e\na; then b; fi", "(if (a => b))", { aliases = { e = "" } })

parses(
	"$(( '$(a; $((x) ) )' $((1+2)) ) )",
	"[(cmd (subshell [(sq \"$(a; $((x) ) )\")] [(arith \"1+2\")]))]",
	{ aliases = { a = string.rep("b", 12) } }
)

-- Editions. Each source has its result in the editions of the given years.
local EDITIONS: { shluau.Edition } = { "1992", "2001", "2002", "2004", "2008", "2013", "2016", "2017", "2024" }

local function since(year: string, source: string, before: string, after: string)
	for _, edition in EDITIONS do
		parses(source, if edition < year then before else after, { edition = edition })
	end
end

local function always(source: string, expected: string)
	since("1992", source, "", expected)
end

always("for x in a; do (b) | { c; }; done <<E\nE\n", '(for x in (a) (subshell b) | (group c)) (<< "E" [])')
always("for x\ndo a; done", "(for x a)")
always("case x in (a) b;; esac", "(case x ((a) b))")
always("case x in esac", "(case x )")
always("case x in (a|esac) b;; esac", "(case x ((a esac) b))")
since("2001", "for x in; do a; done", "1:9: expected a word after 'in' but found ';'", "(for x in () a)")
since("2001", "case x in a) b; esac", "1:17: expected ';;' but found 'esac'", "(case x ((a) b))")
since("2001", "case x in a) esac", "1:14: expected ';;' but found 'esac'", "(case x ((a) ))")
since("2016", "for x; do a; done", "1:6: expected 'do' for the 'for' on line 1 but found ';'", "(for x a)")
since("2024", "case x in (esac) a;; esac", "1:12: expected a pattern but found 'esac'", "(case x ((esac) a))")
since("2024", "case x in a) b ;& c) d;; esac", "1:17: unexpected '&'", "(case x ((a) b ;&) ((c) d))")
since("2024", "$'a\\n'", '["$"+(sq "a\\\\n")]', '[(dsq "a\\n")]')
since("2024", "$(b $'a')", '[(cmd b ["$"+(sq "a")])]', '[(cmd b [(dsq "a")])]')
since("2024", "a <<E\n${x+$(b $'a')}\nE", `a (<< "E" [(param x + (cmd b ["$"+(sq "a")]))+"\\n"])`, `a (<< "E" [(param x + (cmd b [(dsq "a")]))+"\\n"])`)
since("2024", "a <<$'E'\n$E\n", 'a (<< quoted "$E" [])', "2:1: here-document is missing its closing 'E' (incomplete)")
since("2024", "\"${x-\\{\\}}\"", '[(dq (param x - "{}"))]', '[(dq (param x - "\\\\{}"))]')
always("if a; then b; elif c; then d; fi", "(if (a => b) (c => d))")
since("2024", "export A=~", "export A=~", 'export decl:["A="+(tilde "")]')
parses("a {x}>f", "a ({x}> f)", { edition = "1992", ioLocations = true })

for _, edition in { "1988", "1990", "1996", "2025" } do
	local ok, message = pcall(shluau.parse :: any, "a", { edition = edition })
	check(edition, `{ok} {message}`, `false '{edition}' is not an edition of POSIX that specifies the shell`)
end

-- Nesting
parses(string.rep("$((", 100) .. "1" .. string.rep("))", 100), "[" .. string.rep("(arith ", 100) .. '"1"' .. string.rep(")", 100) .. "]")
fails(string.rep("(", 9999), "1:151: nesting is too deep")
fails(string.rep("$((", 9999), "1:451: nesting is too deep")
fails("$(( '" .. string.rep("$(", 150) .. string.rep(")", 150) .. "' ))", "1:304: nesting is too deep")
fails("$((" .. string.rep("(", 150) .. "'${'", "1:152: nesting is too deep")

local function parse(source: string, options: shluau.Options?): shluau.Program
	local program, err = shluau.parse(source, options)
	return program or error(describe(err))
end

-- Spans
local function spanText(source: string, span: shluau.Span): string
	return string.sub(source, span.start.offset, span.stop.offset - 1)
end

do
	local source = "a=~/b\\\n:~ foo \"$x\" `echo \\`hi\\`` <<E\ny ${z}\nE\n"
	local program = parse(source)
	local command = program.body[1].pipelines[1].commands[1] :: shluau.SimpleCommand
	check("command span", spanText(source, command.span), "a=~/b\\\n:~ foo \"$x\" `echo \\`hi\\`` <<E")
	check("assignment span", spanText(source, command.assignments[1].value.span), "~/b\\\n:~")
	check("tilde span", spanText(source, command.assignments[1].value.parts[3].span), "~")
	check("word span", spanText(source, command.words[2].span), '"$x"')
	local outer = command.words[3].parts[1] :: shluau.CommandSubstitution
	local echo = outer.body.body[1].pipelines[1].commands[1] :: shluau.SimpleCommand
	check("backquoted span", spanText(source, echo.words[1].span), "echo")
	local inner = echo.words[2].parts[1] :: shluau.CommandSubstitution
	check("nested backquoted span", spanText(source, inner.body.span), "hi")
	local document = command.redirects[1] :: shluau.HereDocument
	check("here-document part span", spanText(source, document.body.parts[2].span), "${z}")
	check("line", tostring(document.body.parts[2].span.start.line), "3")
	check("column", tostring(document.body.parts[2].span.start.column), "3")
end

do
	local source = "ll; ll foo"
	local program = parse(source, { aliases = { ll = "ls -l; w" } })
	local spans = {}
	for _, command in program.body do
		table.insert(spans, spanText(source, command.span))
	end
	check("alias spans", table.concat(spans, "|"), "ll|ll|ll|ll foo")
end

-- Reader
do
	local aliases = {}
	local reader = shluau.reader("a; b\nll\n)\n", { aliases = aliases })
	check("first command", dump(reader.next() or {}), "a; b")
	aliases.ll = "ls"
	check("second command", dump(reader.next() or {}), "ls")
	local list, err = reader.next()
	check("reader error", describe(err), "3:1: unexpected ')'")
	check("reader error has no command", tostring(list), "nil")

	local finished = shluau.reader("a")
	finished.next()
	local last, noError = finished.next()
	check("reader end", `{last} {noError}`, "nil nil")
end

-- staticText
do
	local program = parse("a\\ 'b'\"c\"$'\\t' \"$x\" ~")
	local words = (program.body[1].pipelines[1].commands[1] :: shluau.SimpleCommand).words
	check("static text", tostring(shluau.staticText(words[1])), "a bc\t")
	check("parameter is not static", tostring(shluau.staticText(words[2])), "nil")
	check("tilde is not static", tostring(shluau.staticText(words[3])), "nil")
end

print(`{passed} passed, {failed} failed`)
if failed > 0 then
	error("some tests failed", 0)
end
