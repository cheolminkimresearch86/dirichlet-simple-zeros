module

public import SelectedAnalysis.W5FormulaGamma
public import SelectedAnalysis.W5FormulaZero

public section

noncomputable section
open SelectedEnergy.Analytic

namespace W5Formula
variable {q J : ℕ} [NeZero q]

/-- The remaining two analytic inputs concern only actual L-zeros and completed
contour integrals. The archimedean integral and the two arithmetic legs are evaluated. -/
theorem explicitFormula_of_localCount_rectangle (d : Family q J) (j : Fin J)
    {A : ℝ} (hA : 1 ≤ A) (hcount : IntegerLocalCount d j A) (hrect : RectangleIdentity d j) :
    W3ClassicalBridge.ExplicitFormula d j :=
  formula_of_localCount_rectangle_shift d j hA hcount hrect
    (archimedeanShift d.conductor_gt_one (d.nonprincipal j))

end W5Formula
