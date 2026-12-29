import Shluau.Bytes
/-!
Compares the model with the Luau parser, on the lines that `tests/model.luau`
writes: the edition, whether `ioLocations` is on, what the Luau parser said, and the source in hexadecimal. The
argument is the nesting limit, 150 if it is left out.
-/

open Shluau

def hexValue (c : UInt8) : UInt8 := if c < 58 then c - 48 else c - 87

def fromHex : List UInt8 → Text
  | a :: b :: r => (hexValue a * 16 + hexValue b) :: fromHex r
  | _ => []

def describe : Res Unit → String
  | .ok _ => "ok"
  | .syntaxError => "syntax-error"
  | .tooDeep => "too-deep"
  | .fault => "fault"

def editionOf : String → Option Edition
  | "1992" => some .y1992
  | "2001" => some .y2001
  | "2002" => some .y2002
  | "2004" => some .y2004
  | "2008" => some .y2008
  | "2013" => some .y2013
  | "2016" => some .y2016
  | "2017" => some .y2017
  | "2024" => some .y2024
  | _ => none

partial def loop (maxDepth : Nat) (input : IO.FS.Stream) (counts : List (String × Nat)) (bad : Nat) :
    IO (List (String × Nat) × Nat) := do
  let line ← input.getLine
  if line.isEmpty then return (counts, bad)
  match (line.dropEndWhile (· == '\n')).toString.splitOn " " with
  | [year, io, expected, hex] =>
    let some edition := editionOf year | throw <| IO.userError s!"bad edition: {line}"
    let text := fromHex hex.toUTF8.toList
    let actual := describe (parse { edition, ioLocations := io == "1" } maxDepth text)
    if actual != expected then
      IO.println s!"DIFFERENT: Luau says {expected}, the model says {actual}: {line}"
    let n := (counts.lookup expected).getD 0 + 1
    loop maxDepth input ((expected, n) :: counts.filter (·.1 != expected))
      (if actual == expected then bad else bad + 1)
  | _ => throw <| IO.userError s!"bad line: {line}"

def main (args : List String) : IO UInt32 := do
  let maxDepth := (args.head?.bind String.toNat?).getD 150
  let (counts, bad) ← loop maxDepth (← IO.getStdin) [] 0
  IO.println s!"{counts}, {bad} different"
  return if bad == 0 ∧ ¬ counts.isEmpty then 0 else 1
