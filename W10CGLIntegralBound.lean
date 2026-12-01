module

public import W10CGLSlackIdentity
public import W10CGLMomentIntegral
public import Mathlib.Analysis.Real.Pi.Bounds

public section

noncomputable section
open W8Bernstein Real MeasureTheory Set
namespace W10CGL
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

theorem in_slack_interval : 31659825 ≤ cutoff*10000000 ∧ cutoff*10000000 < 31659826 := by
  have r : 0 < radius^2*10000000 := by norm_num [radius,radiusNum,radiusDen]
  have l := mul_lt_mul_of_pos_right Real.pi_gt_d20 r
  have u := mul_lt_mul_of_pos_right Real.pi_lt_d20 r
  have low : (31659825:ℝ) ≤ 3.14159265358979323846 * (radius^2*10000000) := by
    norm_num [radius,radiusNum,radiusDen]
  have high : 3.14159265358979323847 * (radius^2*10000000) < (31659826:ℝ) := by
    norm_num [radius,radiusNum,radiusDen]
  unfold cutoff
  rw [mul_assoc]
  exact ⟨le_trans low l.le,lt_trans u high⟩

/-- Integrated polynomial majorant, with all monomial integrals checked by differentiation. -/
theorem integral_majorant {T : ℝ} (hT : 0 ≤ T) (hp : ∀ x ∈ Icc 0 T, 0 ≤ P x) :
    (∫ x in (0:ℝ)..T, (T-x)*P x*exp (-x)) ≤
      (T*eval antiOne T - eval antiTwo T)/(momentDen:ℝ) := by
  have hden : (0:ℝ) < momentDen := by exact_mod_cast (show 0 < momentDen by decide)
  have hL : (0:ℝ) < lcmDen := by exact_mod_cast (show 0 < lcmDen by decide)
  have hE : (0:ℝ) < eDen := by exact_mod_cast (show 0 < eDen by decide)
  have hP : (0:ℝ) < PDen := by exact_mod_cast (show 0 < PDen by decide)
  have contP : Continuous P := (W8Cost.eval_continuous PCoeffs).div_const _
  apply (le_div_iff₀ hden).2
  rw [mul_comm,←intervalIntegral.integral_const_mul, ← primitive_integral]
  apply intervalIntegral.integral_mono_on hT
  · exact (continuous_const.mul (((continuous_const.sub continuous_id).mul contP).mul (by fun_prop))).intervalIntegrable _ _
  · exact ((continuous_const.sub continuous_id).mul (continuous_const.mul (W8Cost.eval_continuous _))).intervalIntegrable _ _
  intro x hx
  have he := taylor_majorizes hx.1
  have hp' : 0 ≤ eval PCoeffs x := by
    simpa only [P,div_mul_cancel₀ _ hP.ne'] using mul_nonneg (hp x hx) hP.le
  have hr := mul_le_mul_of_nonneg_left he (mul_nonneg (sub_nonneg.mpr hx.2) hp')
  have heval := congrArg (fun cs => eval cs x) product_table
  rw [eval_pcMul] at heval
  rw [←heval]
  unfold P momentDen
  push_cast
  field_simp [hP.ne']
  linarith only [hr]

end W10CGL
