module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

public section

noncomputable section
open Real

namespace W5Shift

/-- The weighted tail in the theta-Mellin integral, with all dependence on the
complex Mellin parameter confined to one explicit factor. -/
theorem mellin_peak {A c x : ℝ} (hA : 0<A) (hc : 0<c) (hx : 0<x) :
    x^A * Real.exp (-c*x) ≤ Real.exp (A*Real.log (2*A/c)) * Real.exp (-c*x/2) := by
  let B := 2*A/c
  have hB : 0<B := by dsimp [B]; positivity
  have sl := Real.log_le_sub_one_of_pos (div_pos hx hB)
  rw [Real.log_div hx.ne' hB.ne'] at sl
  have u := mul_le_mul_of_nonneg_left sl hA.le
  have eq : A*(x/B) = c*x/2 := by dsimp [B]; field_simp [hA.ne',hc.ne']
  simp only [mul_sub,eq,mul_one] at u
  rw [Real.rpow_def_of_pos hx,←Real.exp_add,←Real.exp_add,Real.exp_le_exp]
  change _ ≤ A*Real.log B + _
  linarith

/-- Quantitative absorption of the logarithmic loss in the definition of
PNT+'s EntireOfOrderAtMost 1. -/
theorem log_le_rpow_div {R ε : ℝ} (hR : 0<R) (he : 0<ε) :
    Real.log R ≤ R^ε/ε := by
  apply (le_div_iff₀ he).2
  rw [Real.rpow_def_of_pos hR]
  linarith only [Real.add_one_le_exp (Real.log R*ε)]

theorem order_envelope {R ε : ℝ} (hR : 0<R) (he : 0<ε) :
    R*Real.log R ≤ (1/ε)*R^(1+ε) := by
  rw [Real.rpow_add hR, Real.rpow_one]
  have h := mul_le_mul_of_nonneg_left (log_le_rpow_div hR he) hR.le
  linarith only [show R*(R^ε/ε) = 1/ε*(R*R^ε) by ring,h]

end W5Shift
