/-
Shared types for the 2025 national Chinese papers.
-/

namespace LeanGaokao

inductive Choice where
  | A | B | C | D
  deriving DecidableEq, Repr, BEq

inductive Break where
  | A | B | C | D | E | F | G | H
  deriving DecidableEq, Repr, BEq

def Break.toChar : Break → Char
  | .A => 'A' | .B => 'B' | .C => 'C' | .D => 'D'
  | .E => 'E' | .F => 'F' | .G => 'G' | .H => 'H'

def isBreakChar (c : Char) : Bool :=
  c == 'A' || c == 'B' || c == 'C' || c == 'D' ||
  c == 'E' || c == 'F' || c == 'G' || c == 'H'

/-- How far a claim is actually checked by this development. -/
inductive CheckLevel where
  /-- A Lean theorem checks the answer against a stated rule or source text. -/
  | proved
  /-- The collected key is recorded; the literary judgment itself is not proved. -/
  | keyRecorded
  /-- The item is open-ended, exemplary, or an essay, so no unique answer exists. -/
  | notUnique
  deriving DecidableEq, Repr, BEq

inductive ItemKind where
  | singleChoice
  | punctuation
  | dictation
  | languageFill
  | shortAnswer
  | essay
  deriving DecidableEq, Repr, BEq

structure Item where
  number : Nat
  points : Nat
  kind : ItemKind
  level : CheckLevel
  deriving Repr, BEq

def totalPoints (items : List Item) : Nat :=
  items.foldl (fun acc item => acc + item.points) 0

def pointsAt (items : List Item) (level : CheckLevel) : Nat :=
  totalPoints (items.filter (fun item => item.level == level))

end LeanGaokao
