module

public import SelectedAnalysis.W4Cosine
public import Mathlib.Analysis.Convolution

public section

noncomputable section
open Set MeasureTheory W2CosineCost W4Cos
namespace W4Cost

theorem weighted_integrable {a : ℝ} (ha : 0<a) :
    Integrable (fun p : ℝ×ℝ => |p.1| * (density a p.2 * density a (p.1-p.2)))
      (volume.prod volume) := by
  have hi : Integrable (fun p : ℝ×ℝ => density a p.2 * density a (p.1-p.2)) (volume.prod volume) :=
    (density_int a).convolution_integrand (ContinuousLinearMap.mul ℝ ℝ) (density_int a)
  apply (hi.abs.const_mul a).mono'
  · exact ((continuous_abs.measurable.comp measurable_fst).mul (((density_meas a).comp measurable_snd).mul
      ((density_meas a).comp (measurable_fst.sub measurable_snd)))).aestronglyMeasurable
  filter_upwards with p
  simp only [Real.norm_eq_abs,abs_mul,abs_abs]
  by_cases h : p.2 ∈ Icc (-a/2) (a/2)
  · by_cases h' : p.1-p.2 ∈ Icc (-a/2) (a/2)
    · gcongr
      exact abs_le.mpr ⟨by linarith [h.1,h'.1], by linarith [h.2,h'.2]⟩
    · simp [density,h']
  · simp [density,h]

theorem density_test {a : ℝ} (ha : 0<a) (F : ℝ→ℝ) :
    (∫ x, density a x * F x) = ∫x in (-a/2)..(a/2), scaled a x * F x := by
  rw [intervalIntegral.integral_of_le (by linarith), ←integral_Icc_eq_integral_Ioc,
    ←integral_indicator measurableSet_Icc]
  congr 1
  funext x
  by_cases h : x ∈ Icc (-a/2) (a/2) <;> simp [density,h]

theorem Q_weighted {a : ℝ} (ha : 0<a) :
    (∫ u:ℝ, |u| * Q a u) = B a := by
  unfold Q
  simp_rw [←integral_const_mul]
  rw [integral_integral_swap (weighted_integrable ha)]
  have inner (x : ℝ) : (∫u:ℝ, |u| * (density a x * density a (u-x))) =
      density a x * V a x := by
    rw [←integral_sub_left_eq_self (fun u:ℝ => |u| * (density a x * density a (u-x))) volume x]
    simp only [show ∀ y : ℝ, x-y-x = -y by intro y; ring, show ∀ z, density a (-z) = density a z from density_even a]
    calc (∫y:ℝ, |x-y| * (density a x * density a y)) =
          density a x * (∫y:ℝ, density a y * |x-y|) := by
            rw [←integral_const_mul]
            congr 1; funext y; ring
         _ = _ := by rw [density_test ha]; unfold V; simp_rw [mul_comm (scaled a _)]
  simp_rw [inner]
  exact density_test ha _
end W4Cost
