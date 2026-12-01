module

public import SelectedAnalysis.W4CosProfile
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.Sqrt

public section
noncomputable section
open Real Set MeasureTheory Filter
open scoped Topology
namespace W4Decay

/-- The sine boundary value at zero vanishes. The one-sided derivative term at zero
is retained after the second integration by parts. -/
theorem twice_cos (f f' f'' : ℝ → ℝ) (w b : ℝ)
    (hf : ∀ x ∈ uIcc 0 b, HasDerivAt f (f' x) x)
    (hd : ∀ x ∈ uIcc 0 b, HasDerivAt f' (f'' x) x)
    (h1 : IntervalIntegrable f' volume 0 b) (h2 : IntervalIntegrable f'' volume 0 b) :
    w^2*(∫ x in (0:ℝ)..b, f x*cos (w*x)) =
      w*f b*sin (w*b) + f' b*cos (w*b) - f' 0 - (∫ x in (0:ℝ)..b, f'' x*cos (w*x)) := by
  have c1 (x : ℝ) : HasDerivAt (fun y => sin (w*y)) (w*cos (w*x)) x := by
    simpa [mul_comm] using ((hasDerivAt_id x).const_mul w).sin
  have c2 (x : ℝ) : HasDerivAt (fun y => cos (w*y)) (-w*sin (w*x)) x := by
    simpa [mul_comm] using ((hasDerivAt_id x).const_mul w).cos
  have i1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul hf (fun x _ => c1 x) h1
    ((show Continuous (fun x : ℝ => w*cos (w*x)) by fun_prop).intervalIntegrable 0 b)
  have i2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul hd (fun x _ => c2 x) h2
    ((show Continuous (fun x : ℝ => -w*sin (w*x)) by fun_prop).intervalIntegrable 0 b)
  simp only [mul_zero,sin_zero,cos_zero,mul_one,sub_zero] at i1 i2
  have hfun (x : ℝ) : f x*(w*cos (w*x)) = w*(f x*cos (w*x)) := by ring
  have hfun' (x : ℝ) : f' x*(-w*sin (w*x)) = -w*(f' x*sin (w*x)) := by ring
  simp_rw [hfun,intervalIntegral.integral_const_mul] at i1
  simp_rw [hfun',intervalIntegral.integral_const_mul] at i2
  linear_combination w*i1 + i2

/-- Exact primitive dominating the singular second derivative on a truncated interval. -/
theorem inv_sqrt_integral {a b : ℝ} (hb : 0 ≤ b) (hba : b<a) :
    (∫ x in (0:ℝ)..b, 1/(√(a-x))^3) =
       2/√(a-b) - 2/√a := by
  have hd (x : ℝ) (hx : x ∈ uIcc 0 b) :
      HasDerivAt (fun x : ℝ => 2/√(a-x)) (1/(√(a-x))^3) x := by
    rw [uIcc_of_le hb] at hx
    have hpos : 0 < a-x := by linarith [hx.2]
    have hr := sqrt_pos.mpr hpos
    have dh := ((hasDerivAt_id x).const_sub a).sqrt hpos.ne'
    convert (hasDerivAt_const x (2:ℝ)).div dh hr.ne' using 1
    · rfl
    · simp [id_eq]; field_simp [hr.ne']
  have hc : ContinuousOn (fun x : ℝ => 1/(√(a-x))^3) (uIcc 0 b) := by
    apply continuousOn_const.div ((continuous_sqrt.comp (continuous_const.sub continuous_id)).pow 3).continuousOn
    intro x hx
    rw [uIcc_of_le hb] at hx
    change (√(a-x))^3 ≠ 0
    exact pow_ne_zero _ (sqrt_pos.mpr (by linarith [hx.2])).ne'
  simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable

end W4Decay
