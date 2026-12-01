module

public import Mathlib.MeasureTheory.Integral.CircleAverage
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

public section

noncomputable section
open Set MeasureTheory Real Complex
namespace W5CountDisk

theorem positive_sine_mass :
    (∫ x in (0:ℝ)..(2*Real.pi), max 0 (Real.sin x)) = 2 := by
  have hc : Continuous (fun x : ℝ => max 0 (Real.sin x)) := continuous_const.max Real.continuous_sin
  rw [←intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable 0 Real.pi) (hc.intervalIntegrable Real.pi (2*Real.pi))]
  have h₁ : (∫ x in (0:ℝ)..Real.pi, max 0 (Real.sin x)) = ∫ x in (0:ℝ)..Real.pi, Real.sin x := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le Real.pi_pos.le] at hx
    exact max_eq_right (Real.sin_nonneg_of_mem_Icc hx)
  have h₂ : (∫ x in Real.pi..(2*Real.pi), max 0 (Real.sin x)) =
      ∫ _x in Real.pi..(2*Real.pi), (0:ℝ) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le (by linarith [Real.pi_pos] : Real.pi≤2*Real.pi)] at hx
    have h := Real.sin_nonneg_of_nonneg_of_le_pi (x:=x-Real.pi) (by linarith [hx.1]) (by linarith [hx.2])
    rw [Real.sin_sub_pi] at h
    exact max_eq_left (by linarith)
  rw [h₁,h₂]
  norm_num

/-- The exact one-sided angular coefficient. A fixed positive real centre can only
decrease the negative-real-part contribution to the circle mean. -/
theorem angular_cost {c : ℂ} {R : ℝ} (hc : 0≤c.re) (hr : 0≤R) :
    Real.circleAverage (fun z : ℂ => max 0 (-z.re)) c R ≤ R/Real.pi := by
  rw [Real.circleAverage_eq_integral_add (η:=Real.pi/2)]
  have re_at (θ : ℝ) : (circleMap c R (θ+Real.pi/2)).re = c.re-R*Real.sin θ := by
    simp only [circleMap,Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul, sub_zero, Complex.exp_ofReal_mul_I_re,Real.cos_add_pi_div_two]
    <;> ring
  simp_rw [re_at]
  simp only [smul_eq_mul]
  have hi : (∫ x in (0:ℝ)..(2*Real.pi),max 0 (-(c.re-R*Real.sin x))) ≤
      ∫ x in (0:ℝ)..(2*Real.pi),R*max 0 (Real.sin x) := by
    apply intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
      ((continuous_const.max ((continuous_const.sub (continuous_const.mul Real.continuous_sin)).neg)).intervalIntegrable _ _)
      ((continuous_const.mul (continuous_const.max Real.continuous_sin)).intervalIntegrable _ _)
    intro x _
    change max 0 (-(c.re-R*Real.sin x)) ≤ R*max 0 (Real.sin x)
    rw [mul_max_of_nonneg _ _ hr,mul_zero]
    apply max_le_max le_rfl
    linarith
  calc _ ≤ (2*Real.pi)⁻¹ * ∫ x in (0:ℝ)..(2*Real.pi),R*max 0 (Real.sin x) :=
          mul_le_mul_of_nonneg_left hi (by positivity)
       _ = _ := by rw [intervalIntegral.integral_const_mul,positive_sine_mass]; field_simp

end W5CountDisk
