module

public import SelectedAnalysis.W2CosineCost
public import SelectedAnalysis.W2FourierActual

@[expose] public section
noncomputable section
open Real MeasureTheory Set Filter
open scoped Topology FourierTransform
namespace W4Cos
def density (a : ℝ) : ℝ → ℝ := (Icc (-a/2) (a/2)).indicator (W2CosineCost.scaled a)
def Q (a u : ℝ) : ℝ := ∫ x : ℝ, density a x * density a (u-x)
def g (a u : ℝ) : ℝ := Real.sqrt (Q a u)
def K0 (a v : ℝ) : ℝ := (𝓕⁻ (fun u : ℝ => (g a u : ℂ)) v).re
open W2CosineCost
theorem scaled_cont (a : ℝ) : Continuous (scaled a) := by unfold scaled f; fun_prop
theorem density_meas (a : ℝ) : Measurable (density a) := (scaled_cont a).measurable.indicator measurableSet_Icc
theorem density_int (a : ℝ) : Integrable (density a) :=
  (integrable_indicator_iff measurableSet_Icc).mpr ((scaled_cont a).continuousOn.integrableOn_compact isCompact_Icc)
theorem density_even (a : ℝ) : Function.Even (density a) := by
  intro x
  by_cases h : x ∈ Icc (-a/2) (a/2)
  · have hn : -x ∈ Icc (-a/2) (a/2) := ⟨by linarith [h.2],by linarith [h.1]⟩
    rw [density,indicator_of_mem hn,indicator_of_mem h]; simp [scaled,f,neg_div]
  · have hn : -x ∉ Icc (-a/2) (a/2) := by
      intro hh; exact h ⟨by linarith [hh.2],by linarith [hh.1]⟩
    simp [density,h,hn]
theorem density_mass {a : ℝ} (ha : 0<a) : ∫ x, density a x = 1 := by
  rw [density,integral_indicator measurableSet_Icc,integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith : -a/2 ≤ a/2)]
  simp only [scaled,intervalIntegral.integral_div,intervalIntegral.integral_comp_div _ ha.ne',
    smul_eq_mul]
  rw [show -a/2/a = -(1/2:ℝ) by field_simp <;> ring,show a/2/a=1/2 by field_simp <;> ring,mass_one]
  field_simp
theorem Q_even (a : ℝ) : Function.Even (Q a) := by
  intro u
  unfold Q
  rw [←MeasureTheory.integral_neg_eq_self (fun x => density a x * density a (-u-x))]
  congr 1
  funext x
  rw [density_even a x,show -u - -x = -(u-x) by ring,density_even a]
theorem Q_zero {a : ℝ} (ha : 0<a) : Q a 0 = A a := by
  unfold Q A
  simp only [zero_sub,show ∀ x, density a (-x) = density a x from density_even a]
  by_cases h : 0 ≤ a
  · rw [intervalIntegral.integral_of_le (by linarith : -a/2≤a/2),←integral_Icc_eq_integral_Ioc,
      ←integral_indicator measurableSet_Icc]
    congr 1; funext x; by_cases hx : x ∈ Icc (-a/2) (a/2) <;> simp [density,hx,pow_two]
  · -- Negative dilations are outside the variational family.
    exfalso
    exact h ha.le
end W4Cos
