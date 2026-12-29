import Shluau.Bytes
/-!
# What the lexer makes of some words

`Grammar.lean` relies on the lexer for the kind of each token. These examples are
checked by `lake build`.
-/

namespace Shluau
open Bytes

/-- The first token of a text. -/
def firstToken (text : String) (ioLocations := false) : Option Tok :=
  match (lexer { ioLocations }).next 9 ⟨text.toUTF8.toList, []⟩ with
  | .ok (t, _) => some t
  | _ => none

def isAssignment (text : String) : Bool := (firstToken text).any (·.isAssign)
def isReservedWord (text : String) : Bool := (firstToken text).any (·.isReserved)
def isIo (text : String) (ioLocations := false) : Bool :=
  firstToken text ioLocations == some .io

-- The reserved words are the 16 of POSIX 2.4.
#guard reservedWords.length == 16
#guard ["!", "{", "}", "case", "do", "done", "elif", "else", "esac", "fi", "for", "if", "in",
  "then", "until", "while"].all isReservedWord
-- They are still words, and only recognized without quoting.
#guard reservedWords.all fun w => (firstToken w).any (·.isWord)
#guard isReservedWord "i\\\nf"
#guard ["'if'", "\"if\"", "i\\f", "\\if", "i''f", "if$x", "iff", "if=1"].all (!isReservedWord ·)

-- An assignment has an unquoted name before the first `=`.
#guard ["a=1", "if=1", "a=", "_a1=b=c", "a='b c'", "a=$x", "a\\\n=1"].all isAssignment
#guard ["=1", "1a=2", "\"a\"=1", "a\\=1", "a'='1", "$a=1", "a-b=1", "a"].all (!isAssignment ·)

-- An IO_NUMBER is all digits, with `<` or `>` right after it.
#guard ["2>f", "10<f", "2>&1", "2<<E", "2\\\n>f"].all isIo
#guard ["2 >f", "2", "a2>f", "'2'>f", "\\2>f", "2a>f", "{fd}>f", "2|a"].all (!isIo ·)
-- An IO_LOCATION is optional.
#guard isIo "{fd}>f" (ioLocations := true)
#guard ["{}>f", "{fd} >f", "'{fd}'>f"].all fun s => !isIo s (ioLocations := true)

-- The nine redirection operators.
#guard ["<", ">", "<&", ">&", ">>", "<>", ">|", "<<", "<<-"].map firstToken ==
  [.less, .great, .lessAnd, .greatAnd, .dgreat, .lessGreat, .clobber, .dless, .dlessDash].map
    (some <| .op ·)
#guard Tok.redirectOps.length == 9

-- Here-documents are read in order, end at their delimiter without its quotes, and
-- must all be there.
#guard parse {} 9 "a <<E <<'F'\nF\nE\n$(\nF\n".toUTF8.toList == .ok ()
#guard parse {} 9 "a <<E <<F\nF\n".toUTF8.toList == .syntaxError
#guard parse {} 9 "a <<E".toUTF8.toList == .syntaxError
#guard parse {} 9 "a <<E\n".toUTF8.toList == .syntaxError
#guard parse {} 9 "$(a <<E)\nE\n".toUTF8.toList == .syntaxError

/-! ## Editions

Which editions accept a script. -/

def Edition.all : List Edition :=
  [.y1992, .y2001, .y2002, .y2004, .y2008, .y2013, .y2016, .y2017, .y2024]

def acceptedBy (text : String) : List Edition :=
  Edition.all.filter fun edition => parse { edition } 9 text.toUTF8.toList == .ok ()

#guard acceptedBy "for x in a; do b; done; case x in (a|esac) b;; esac" == Edition.all
#guard acceptedBy "for x\ndo b; done" == Edition.all
#guard acceptedBy "for x in; do b; done" == Edition.all.drop 1
#guard acceptedBy "case x in a) b; esac" == Edition.all.drop 1
#guard acceptedBy "for x; do b; done" == [.y2016, .y2017, .y2024]
#guard acceptedBy "case x in (esac) b;; esac" == [.y2024]
#guard acceptedBy "case x in a) b ;& esac" == [.y2024]
#guard acceptedBy "a $'\\''" == [.y2024]
#guard acceptedBy "a <<$'E'\nE\n" == [.y2024]
#guard acceptedBy "a <<$'E'\n$E\n" == Edition.all.dropLast

end Shluau
