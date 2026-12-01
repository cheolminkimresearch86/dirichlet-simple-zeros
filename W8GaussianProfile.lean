module

public import W8Cost
public import W8GaussianData
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

public section

noncomputable section
open Real MeasureTheory W8Bernstein
open scoped ContDiff

namespace W8GaussianProfile

theorem eval_smooth (as : List ℤ) : ContDiff ℝ ∞ (eval as) := by
  induction as with
  | nil => exact contDiff_const
  | cons a as ih => exact contDiff_const.add (contDiff_id.mul ih)

private theorem moment (b : ℝ) (hb : 0 < b) (n : ℕ) :
    Integrable (fun x : ℝ => x^n * Real.exp (-b*x^2)) := by
  simpa only [Real.rpow_natCast] using integrable_rpow_mul_exp_neg_mul_sq hb (s:=(n:ℝ))
    (by have hn : 0 ≤ (n:ℝ) := Nat.cast_nonneg n; linarith)

theorem integrable_eval (as : List ℤ) (R b : ℝ) (hb : 0 < b) (n : ℕ) :
    Integrable (fun x : ℝ => x^n * eval as (R*x^2) * Real.exp (-b*x^2)) := by
  induction as generalizing n with
  | nil => simp [eval]
  | cons a as ih =>
    convert ((moment b hb n).const_mul (a:ℝ)).add ((ih (n+2)).const_mul R) using 1
    ext x
    simp only [eval,Pi.add_apply,pow_add]
    ring

end W8GaussianProfile

namespace W8M48

theorem F_smooth : ContDiff ℝ ∞ F := (W8GaussianProfile.eval_smooth fCoeffs).div_const _

theorem spectrum_smooth : ContDiff ℝ ∞ (W8Cost.profile F 12 (Q 0)) := by
  unfold W8Cost.profile
  exact (contDiff_const.mul ((F_smooth.comp (contDiff_const.mul (contDiff_id.pow 2))).mul
    (by fun_prop))).div_const _

theorem spectrum_integrable : Integrable (W8Cost.profile F 12 (Q 0)) := by
  have hi := W8GaussianProfile.integrable_eval fCoeffs 12 6 (by norm_num) 0
  convert ((hi.const_mul (Real.sqrt (12/(2*π)))).div_const (den : ℝ)).div_const (Q 0) using 1
  ext x
  simp only [W8Cost.profile,F,pow_zero,one_mul]
  rw [show -(12 * x^2)/2 = -6*x^2 by ring]
  ring

theorem spectrum_even : Function.Even (W8Cost.profile F 12 (Q 0)) := by
  intro x
  simp [W8Cost.profile]

end W8M48
