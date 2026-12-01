module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import W8Bernstein

@[expose] public section

noncomputable section
open Real MeasureTheory Set
open scoped Interval
namespace W8Cost

/-- Fourier side of the normalized even Gaussian kernel, with t = R * u². -/
def profile (F : ℝ → ℝ) (R Q0 u : ℝ) : ℝ :=
  Real.sqrt (R/(2*Real.pi)) * (F (R*u^2) * Real.exp (-(R*u^2)/2)) / Q0

theorem continuous_profile (F : ℝ → ℝ) (hf : Continuous F) (R Q0 : ℝ) :
    Continuous (profile F R Q0) := by unfold profile; fun_prop

theorem unit_cost (F : ℝ → ℝ) (hf : Continuous F) {R Q0 : ℝ}
    (hR : 0 < R) (hQ : 0 < Q0) :
    profile F R Q0 0 + (∫ u in (-1 : ℝ)..1, |u| * profile F R Q0 u) =
      (R * F 0 + ∫ t in (0:ℝ)..R, F t * Real.exp (-t/2)) /
      (Real.sqrt (2*Real.pi*R)*Q0) := by
  let c := Real.sqrt (R/(2*Real.pi))
  let g := fun t : ℝ => F t * Real.exp (-t/2)
  let v := fun u : ℝ => |u| * profile F R Q0 u
  have hg : Continuous g := by dsimp [g]; fun_prop
  have hv : Continuous v := continuous_abs.mul (continuous_profile _ hf _ _)
  have he : ∀ x, v (-x) = v x := by intro x; simp [v,profile]
  have hh : (∫ u in (-1:ℝ)..0, v u) = ∫ u in (0:ℝ)..1, v u := by
    calc
      _ = ∫ u in (0:ℝ)..1, v (-u) := by rw [intervalIntegral.integral_comp_neg]; simp
      _ = _ := intervalIntegral.integral_congr fun u _ => he u
  have hs := intervalIntegral.integral_comp_mul_deriv (a := (0:ℝ)) (b := 1)
    (f := fun u : ℝ => R*u^2) (f' := fun u : ℝ => 2*R*u) (g := g)
    (fun x _ => by convert ((hasDerivAt_pow 2 x).const_mul R) using 1 <;> ring)
    (by fun_prop) hg
  norm_num [Function.comp_def] at hs
  have hv0 : (∫ u in (0:ℝ)..1, v u) =
      (c/(2*R*Q0)) * ∫ t in (0:ℝ)..R, g t := by
    rw [← hs, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro x hx
    have hx0 : 0 ≤ x := ((uIcc_of_le (show (0:ℝ) ≤ 1 from zero_le_one)) ▸ hx).1
    dsimp [v,profile,g,c]
    rw [abs_of_nonneg hx0]
    field_simp
    <;> ring
  change profile F R Q0 0 + (∫ u in (-1 : ℝ)..1, v u) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hv.intervalIntegrable (-1) 0) (hv.intervalIntegrable 0 1), hh,hv0]
  have hp : 0 < 2*Real.pi := by positivity
  have hc : 0 < c := Real.sqrt_pos.2 (div_pos hR hp)
  have hS : 0 < Real.sqrt (2*Real.pi*R) := by positivity
  have hcs : c * Real.sqrt (2*Real.pi*R) = R := by
    dsimp [c]
    rw [← Real.sqrt_mul (div_nonneg hR.le hp.le)]
    convert Real.sqrt_sq hR.le using 2
    field_simp
    <;> ring
  have hz : profile F R Q0 0 = c * F 0 / Q0 := by simp [profile,c]
  rw [hz]
  change c * F 0 / Q0 + (c/(2*R*Q0) * _ + _) =
    (R*F 0 + ∫ t in (0:ℝ)..R, g t)/(Real.sqrt (2*Real.pi*R)*Q0)
  rw [show c = R / Real.sqrt (2*Real.pi*R) from (eq_div_iff hS.ne').2 hcs]
  generalize Real.sqrt (2*Real.pi*R) = s at hS ⊢
  generalize (∫ t in (0:ℝ)..R, g t) = i
  field_simp
  <;> ring

end W8Cost
