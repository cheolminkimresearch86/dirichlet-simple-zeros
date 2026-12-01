module

public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

@[expose] public section

namespace W8Bernstein

/-- Horner evaluation of a polynomial given its ascending, integral coefficient list. -/
noncomputable def eval : List ℤ → ℝ → ℝ
  | [], _ => 0
  | a :: as, x => (a : ℝ) + x * eval as x

end W8Bernstein
