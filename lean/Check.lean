import Shluau.Bytes
/-!
Compares the model with the Luau parser, on the lines that `tests/model.luau`
writes: an option, what the Luau parser said, and the source in hexadecimal. The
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

partial def loop (maxDepth : Nat) (input : IO.FS.Stream) (counts : List (String × Nat)) (bad : Nat) :
    IO (List (String × Nat) × Nat) := do
  let line ← input.getLine
  if line.isEmpty then return (counts, bad)
  match (line.dropEndWhile (· == '\n')).toString.splitOn " " with
  | [io, expected, hex] =>
    let text := fromHex hex.toUTF8.toList
    let actual := describe (parse (io == "1") maxDepth text)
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
