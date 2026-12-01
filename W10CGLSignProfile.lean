module

public import W10CGLWave
public import W10CGLRealSigns

public section

noncomputable section
open Real MeasureTheory FourierTransform Filter
open scoped Real
namespace W10CGL
set_option maxRecDepth 16384
set_option maxHeartbeats 2500000
theorem inner (u : ℝ) (hu : |u| ≤ 1) : 0 ≤ spectrum u := by
  have h : u^2 ≤ 1 := by
    have hz := mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ |u|+1 by positivity)
    nlinarith only [sq_abs u,hz]
  change W8Cost.profile A (2*cutoff) (Q 0) u ≥ 0
  unfold W8Cost.profile
  rw [A_on_spectrum]
  exact div_nonneg (mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg
    (mul_nonneg (mul_nonneg cutoff_pos.le (sub_nonneg.mpr h))
      (P_pos _ (mul_nonneg cutoff_pos.le (sq_nonneg _))).le) (Real.exp_pos _).le)) (Q_pos 0 le_rfl).le

theorem outer (u : ℝ) (hu : 1 ≤ |u|) : spectrum u ≤ 0 := by
  have h : 1 ≤ u^2 := by
    have hz := mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ |u|+1 by positivity)
    nlinarith only [sq_abs u,hz]
  change W8Cost.profile A (2*cutoff) (Q 0) u ≤ 0
  unfold W8Cost.profile
  rw [A_on_spectrum]
  exact div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg _)
      (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos cutoff_pos.le (sub_nonpos.mpr h))
        (P_pos _ (mul_nonneg cutoff_pos.le (sq_nonneg _))).le) (Real.exp_pos _).le))
    (Q_pos 0 le_rfl).le


end W10CGL
