module

public import W7Final
public import SelectedAnalysis.W4Fourier

@[expose] public section

noncomputable section
open Filter Set MeasureTheory FourierTransform SelectedEnergy.Analytic
open scoped Topology

namespace W8Transfer

/-- Unit-band Gaussian target on the original all-real-height strip counts. -/
def GaussianTarget : Prop :=
  ∀ (q J : ℕ) [NeZero q] (d : Family q J), ComponentGRH d →
    ∀ (l r : ℝ), FixedStrip d l r →
      (339597 / 500000 : ℝ) ≤
        liminf (fun H : ℝ => (simpleCount d H : ℝ) / wholeCount d l r H) atTop

def dilate (w : ℝ → ℝ) (a u : ℝ) : ℝ := w (u/a)/a

theorem inv_dilate (w : ℝ → ℝ) {a : ℝ} (ha : 0<a) (x : ℝ) :
    W4Four.invR (dilate w a) x = W4Four.invR w (a*x) := by
  unfold W4Four.invR
  apply congrArg Complex.re
  rw [Real.fourierInv_eq_fourier_neg, Real.fourierInv_eq_fourier_neg,
    Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul]
  let f := fun v : ℝ => Complex.exp (↑(-2*Real.pi*v* (-(a*x))) * Complex.I) *
    (w v : ℂ)
  calc
    _ = ∫ v : ℝ, (a:ℝ)⁻¹ • f (v/a) := by
      apply integral_congr_ae
      filter_upwards with v
      simp only [f, dilate, W4Four.liftR, smul_eq_mul, Complex.real_smul, Complex.ofReal_div,
        Complex.ofReal_inv]
      rw [show -2*Real.pi*(v/a)* (-(a*x)) = -2*Real.pi*v*(-x) by field_simp]
      ring
    _ = _ := by
      rw [integral_smul, Measure.integral_comp_div, abs_of_pos ha, smul_smul,
        inv_mul_cancel₀ ha.ne', one_smul]
      rfl

theorem dilated_cost (w : ℝ → ℝ) {a : ℝ} (ha : 0<a) :
    dilate w a 0 + 2 * (∫ u in (0:ℝ)..a, u * dilate w a u) =
      w 0/a + a * (2 * ∫ u in (0:ℝ)..1, u*w u) := by
  have eqn : (∫ u in (0:ℝ)..a, u*dilate w a u) =
      (∫ u in (0:ℝ)..a, (fun y => y*w y) (u/a)) := by
    apply intervalIntegral.integral_congr
    intro u _
    simp only [dilate]
    ring
  rw [eqn,intervalIntegral.integral_comp_div (fun y : ℝ => y*w y) ha.ne']
  simp [dilate,ha.ne',smul_eq_mul]
  <;> ring

theorem even_cost (w : ℝ → ℝ) (hw : Continuous w) (he : Function.Even w) :
    (∫ u in (-1:ℝ)..1, |u| * w u) = 2*(∫ u in (0:ℝ)..1, u*w u) := by
  let f := fun u => |u| * w u
  have hc : Continuous f := continuous_abs.mul hw
  have plus : (∫ u in (0:ℝ)..1, f u) = ∫ u in (0:ℝ)..1, u*w u := by
    apply intervalIntegral.integral_congr
    intro u hu
    dsimp only [f]
    rw [abs_of_nonneg ((show u ∈ Icc (0:ℝ) 1 by simpa [uIcc_of_le (by norm_num : (0:ℝ)≤1)] using hu).1)]
  have minus : (∫ u in (-1:ℝ)..0, f u) = ∫ u in (0:ℝ)..1, f u := by
    have z := intervalIntegral.integral_comp_neg (a:=(0:ℝ)) (b:=(1:ℝ)) f
    simp only [neg_zero] at z
    rw [← z]
    apply intervalIntegral.integral_congr
    intro u _
    simp [f,he u]
  change (∫ u in (-1:ℝ)..1, f u) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable (-1) 0)
       (hc.intervalIntegrable 0 1),minus,plus]
  ring

/-- The fixed dilation is chosen before invoking the same-array height budgets. -/
theorem density_of_dilated {q J : ℕ} [NeZero q] (d : Family q J) (hg : ComponentGRH d)
    (j₀ : Fin J) (w : ℝ → ℝ) (hw : Integrable w)
    (h0 : W4Four.invR w 0 = 1) (hn : ∀ x, 0 ≤ W4Four.invR w x)
    (budgets : ∀ a : ℝ, 0 < a → a < 1 →
      W7Limits.Budgets d j₀ (W4Four.invR (dilate w a))
        (dilate w a 0 + 2*(∫ u in (0:ℝ)..a, u*dilate w a u)))
    {l r : ℝ} (hs : FixedStrip d l r) :
    2-(w 0 + 2*(∫ u in (0:ℝ)..1, u*w u)) ≤
      liminf (fun H : ℝ => (simpleCount d H : ℝ) / wholeCount d l r H) atTop := by
  let M := 2*(∫ u in (0:ℝ)..1, u*w u)
  have hc : ContinuousAt (fun a : ℝ => 2-(w 0/a+a*M)) 1 := by fun_prop (disch := norm_num)
  have ht : Tendsto (fun a : ℝ => 2-(w 0/a+a*M)) (nhdsWithin 1 (Iio 1))
      (𝓝 (2-(w 0+M))) := by simpa using (hc.continuousWithinAt (s:=Iio 1)).tendsto
  apply le_of_forall_lt
  intro y hy
  have hleft : ∀ᶠ a : ℝ in nhdsWithin 1 (Iio 1), a<1 := self_mem_nhdsWithin
  have hright : ∀ᶠ a : ℝ in nhdsWithin 1 (Iio 1), 0<a :=
    eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds (by norm_num : (0:ℝ)<1))
  obtain ⟨a,ha1,ha,hcst⟩ := (hleft.and (hright.and (ht.eventually_const_lt hy))).exists
  have h := budgets a ha ha1
  rw [dilated_cost _ ha] at h
  apply hcst.trans_le
  refine W7End.general_transfer d hg j₀ _ ?_ ?_ ?_ _ h hs
  · exact W4Four.continuous_inv _ ((hw.comp_div ha.ne').div_const _)
  · simpa [inv_dilate w ha] using h0
  · intro x
    rw [inv_dilate w ha]
    exact hn _

end W8Transfer
