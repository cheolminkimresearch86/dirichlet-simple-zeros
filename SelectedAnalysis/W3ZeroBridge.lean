module

public import SelectedAnalysis.W3ZeroWindow
public import SelectedAnalysis.W3ZeroShell

public section

noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace W3ZeroBridge

/-- The two independent arithmetic inputs are a unit-height count and a global
translated explicit formula with its uniform archimedean remainder. -/
theorem actual_from_global {q J : ℕ} [NeZero q] (d : SelectedEnergy.Analytic.Family q J)
    (j : Fin J) (K : SchwartzMap ℝ ℝ) {a : ℝ} (ha0 : 0<a) (ha : a<1)
    (hs : tsupport (W2FourierActual.transform K) ⊆ Ioo (-a) a)
    {C H : ℝ} (hc : 0≤C) (hh : 0≤H) (count : W3ZeroShell.UnitCount (W3ZeroShell.mass d j) C)
    (ef : ∀ᶠ T : ℝ in atTop, ∀ t ∈ Icc T (2*T),
      |W3ZeroShell.signedD d j K T (W2Coeff.cT T*t) -
        W2ExplicitBridge.fullD (d.χ j) (W2Calls.fourierWeight K) a T (W2Coeff.cT T*t)| ≤ H / Real.log T) :
    Tendsto (fun T => ∫ v, (W2ComponentCount.actualD d j K T v -
      W2Window.D (d.χ j) (W2Calls.fourierWeight K) a T v)^2 ∂W2Window.mu T) atTop (𝓝 0) := by
  obtain ⟨E,tail⟩ := W3ZeroShell.truncation d j K hc count
  let A := fun T : ℝ => (E*(2*Real.pi)^2 + H) / Real.log T
  let B := fun T : ℝ => (E+H)*Real.log T
  have hA : Tendsto A atTop (𝓝 0) := tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  have hlog2 : Tendsto (fun T : ℝ => Real.log T ^ 2 / T) atTop (𝓝 0) := by
    simpa using (isLittleO_log_rpow_rpow_atTop (2:ℝ) (by norm_num : (0:ℝ)<1)).tendsto_div_nhds_zero
  have hB : Tendsto (fun T => B T ^ 2 / T) atTop (𝓝 0) := by
    simpa [B,mul_pow,mul_div_assoc] using hlog2.const_mul ((E+H)^2)
  apply W3ZeroWindow.actual_from_shoulders d j K ha0 ha hs A B hA hB
  · filter_upwards [tail,ef,Real.tendsto_log_atTop.eventually_ge_atTop 1] with T ht hf hl
    intro t ht'
    have hcc := Ioc_subset_Icc_self ht'
    have h := (abs_sub_le (W2ComponentCount.actualD d j K T (W2Coeff.cT T*t))
      (W3ZeroShell.signedD d j K T (W2Coeff.cT T*t))
      (W2ExplicitBridge.fullD (d.χ j) (W2Calls.fourierWeight K) a T (W2Coeff.cT T*t))).trans
        (add_le_add (by simpa only [abs_sub_comm (W2ComponentCount.actualD d j K T (W2Coeff.cT T*t))]
          using (ht t hcc).2.1) (hf t hcc))
    apply h.trans
    have hdiv : H/Real.log T ≤ H := (div_le_iff₀ (by linarith)).2
      (by nlinarith [mul_nonneg hh (sub_nonneg.mpr hl)])
    dsimp [B]
    nlinarith [mul_nonneg hh (sub_nonneg.mpr hl)]
  · filter_upwards [tail,ef,Real.tendsto_log_atTop.eventually_ge_atTop 1] with T ht hf hl
    intro t ht'
    have hcc : t∈Icc T (2*T) := ⟨by linarith [ht'.1],by linarith [ht'.2]⟩
    have h := (abs_sub_le (W2ComponentCount.actualD d j K T (W2Coeff.cT T*t))
      (W3ZeroShell.signedD d j K T (W2Coeff.cT T*t))
      (W2ExplicitBridge.fullD (d.χ j) (W2Calls.fourierWeight K) a T (W2Coeff.cT T*t))).trans
        (add_le_add (by simpa only [abs_sub_comm (W2ComponentCount.actualD d j K T (W2Coeff.cT T*t))]
          using (ht t hcc).2.2 ht') (hf t hcc))
    exact h.trans_eq (by dsimp [A,W2Coeff.cT]; field_simp [show Real.log T ≠ 0 by linarith, Real.pi_ne_zero])

end W3ZeroBridge
