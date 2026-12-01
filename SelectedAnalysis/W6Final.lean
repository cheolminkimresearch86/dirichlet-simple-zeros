module

public import SelectedAnalysis.W5Final

public section

noncomputable section

open Filter SelectedEnergy.Analytic

namespace W6End

/-- The original Work 5 claim with the positive fixed finite family structure.
The four analytic inputs are discharged by the generalized Work 5 proof terms. -/
theorem original_fixed_finite : OriginalV3 :=
  W4End.original_of_four W5End.formula W5Shift.shift_input
    W5End.selberg W5End.denominator

/-- All limits are in real height, for an already fixed family and strip. -/
theorem simple_fixed_finite {q J : ℕ} [NeZero q] (d : Family q J)
    (hGRH : ComponentGRH d) (l r : ℝ) (hs : FixedStrip d l r) :
    (3 * bStar - 1) / 2 ≤
      Filter.liminf (fun H => (simpleCount d H : ℝ) / (wholeCount d l r H : ℝ)) atTop :=
  W4End.simple_of_four W5End.formula W5Shift.shift_input
    W5End.selberg W5End.denominator d hGRH l r hs

end W6End
