module

public import SelectedAnalysis.W2ExplicitBridge

public section

noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace W3ZeroWindow

theorem rescale {T : ℝ} (hT : 1 < T) (f : ℝ → ℝ) :
    (∫ v, f v ∂W2Window.mu T) =
      T⁻¹ * ∫ t in Ioc T (2*T), f (W2Coeff.cT T*t) := by
  have hc : 0 < W2Coeff.cT T :=
    div_pos (Real.log_pos hT) (mul_pos (by norm_num) Real.pi_pos)
  apply Complex.ofReal_inj.mp
  rw [← W2Window.heightAvg_real_eq_integral hT]
  have h := W2Moments.avg_rescale (W2Coeff.cT T) T T hc.ne'
    (fun t => (f (W2Coeff.cT T*t) : ℂ))
  simp only [mul_div_cancel₀ _ hc.ne'] at h
  unfold W2Moments.heightAvg
  rw [h]
  simp [W2Moments.avg, intervalIntegral.integral_of_le (by linarith : T≤T+T),
    ←two_mul, intervalIntegral.integral_of_le (by linarith : T ≤ 2*T), integral_complex_ofReal]

theorem physical_budget {T A B : ℝ} (hT : 1 < T) (f : ℝ → ℝ)
    (hf : IntegrableOn (fun t => f t ^ 2) (Ioc T (2*T)))
    (wall : ∀ t ∈ Ioc T (2*T), |f t| ≤ B)
    (middle : ∀ t ∈ Icc (T+1) (2*T-1), |f t| ≤ A) :
    T⁻¹ * (∫ t in Ioc T (2*T), (f t)^2) ≤ A^2 + 2*B^2/T := by
  let S := Ioc T (2*T)
  let L := Icc T (T+1)
  let R := Icc (2*T-1) (2*T)
  let a := fun _ : ℝ => A^2
  let b := fun _ : ℝ => B^2
  have fin : IsFiniteMeasure (volume.restrict S) := by
    change IsFiniteMeasure (volume.restrict (Ioc T (2*T)))
    infer_instance
  letI := fin
  have il : Integrable (L.indicator b) (volume.restrict S) :=
    (integrable_const _).indicator measurableSet_Icc
  have ir : Integrable (R.indicator b) (volume.restrict S) :=
    (integrable_const _).indicator measurableSet_Icc
  have ia : Integrable a (volume.restrict S) := integrable_const _
  have mono := setIntegral_mono_on (s:=S) (μ:=volume) hf
    ((ia.add il).add ir) measurableSet_Ioc (fun t ht => (by
      change f t ^ 2 ≤ A^2 + L.indicator b t + R.indicator b t
      have hw := wall t ht
      have sqwall := pow_le_pow_left₀ (abs_nonneg _) hw 2
      rw [sq_abs] at sqwall
      have sn : 0 ≤ R.indicator b t := indicator_nonneg (fun _ _ => sq_nonneg _) _
      by_cases hl : t ∈ L
      · rw [indicator_of_mem hl]
        dsimp [b]; linarith [sq_nonneg A]
      rw [indicator_of_notMem hl, add_zero]
      by_cases hr : t ∈ R
      · rw [indicator_of_mem hr]
        dsimp [b]; linarith [sq_nonneg A]
      rw [indicator_of_notMem hr, add_zero]
      have hmid : t ∈ Icc (T+1) (2*T-1) := by
        change T<t ∧ t≤2*T at ht
        change ¬ (T≤t ∧ t≤T+1) at hl
        change ¬ (2*T-1≤t ∧ t≤2*T) at hr
        constructor <;> grind
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (middle t hmid) 2))
  rw [integral_add' (ia.add il) ir, integral_add' ia il] at mono
  have total : volume.real S = T := by simp [S,Real.volume_real_Ioc, max_eq_left (by linarith : 0≤T),two_mul]
  have lmeas : (volume.restrict S).real L ≤ 1 := by
    rw [measureReal_restrict_apply measurableSet_Icc]
    exact (measureReal_mono inter_subset_left (by simp [L])).trans (by simp [L,Real.volume_real_Icc])
  have rmeas : (volume.restrict S).real R ≤ 1 := by
    rw [measureReal_restrict_apply measurableSet_Icc]
    exact (measureReal_mono inter_subset_left (by simp [R])).trans (by simp [R,Real.volume_real_Icc])
  change (∫ t in S, f t^2) ≤ (∫ _ in S, A^2) +
    (∫ t in S, L.indicator b t) + ∫ t in S, R.indicator b t at mono
  rw [setIntegral_const,total,integral_indicator_const _ measurableSet_Icc,
      integral_indicator_const _ measurableSet_Icc] at mono
  simp only [smul_eq_mul] at mono
  calc
    _ ≤ T⁻¹ * (T*A^2 + 2*B^2) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact mono.trans (by nlinarith [mul_le_mul_of_nonneg_right lmeas (sq_nonneg B),
                                      mul_le_mul_of_nonneg_right rmeas (sq_nonneg B)])
    _ = _ := by field_simp

/-- Physical shoulders of width one each; rates refer to unscaled ordinates t. -/
theorem l2_of_shoulders (f : ℝ → ℝ → ℝ) (cf : ∀ T, Continuous (f T))
    (A B : ℝ → ℝ) (hA : Tendsto A atTop (𝓝 0))
    (hB : Tendsto (fun T => B T ^ 2 / T) atTop (𝓝 0))
    (hw : ∀ᶠ T in atTop, ∀ t ∈ Ioc T (2*T), |f T (W2Coeff.cT T*t)| ≤ B T)
    (hm : ∀ᶠ T in atTop, ∀ t ∈ Icc (T+1) (2*T-1), |f T (W2Coeff.cT T*t)| ≤ A T) :
    Tendsto (fun T => ∫ v, f T v ^ 2 ∂W2Window.mu T) atTop (𝓝 0) := by
  apply squeeze_zero' (.of_forall fun _ => integral_nonneg fun _ => sq_nonneg _) _
      (by simpa using (hA.pow 2).add (hB.const_mul 2))
  filter_upwards [eventually_gt_atTop (1:ℝ),hw,hm] with T ht wall mid
  rw [rescale ht]
  simpa only [mul_div_assoc,Function.comp_apply,Pi.mul_apply,id_eq] using physical_budget ht (fun t => f T (W2Coeff.cT T*t)) ((((cf T).comp (continuous_const.mul continuous_id)).pow 2).integrableOn_Ioc) wall mid

/-- Pointwise shoulder/centre envelopes suffice at the actual polynomial call site. -/
theorem actual_from_shoulders {q J : ℕ} [NeZero q] (d : SelectedEnergy.Analytic.Family q J)
    (j : Fin J) (K : SchwartzMap ℝ ℝ) {a : ℝ} (ha0 : 0<a) (ha : a<1)
    (hs : tsupport (W2FourierActual.transform K) ⊆ Ioo (-a) a)
    (A B : ℝ → ℝ) (hA : Tendsto A atTop (𝓝 0))
    (hB : Tendsto (fun T => B T ^ 2 / T) atTop (𝓝 0))
    (hw : ∀ᶠ T in atTop, ∀ t ∈ Ioc T (2*T),
      |W2ComponentCount.actualD d j K T (W2Coeff.cT T*t) -
        W2ExplicitBridge.fullD (d.χ j) (W2Calls.fourierWeight K) a T (W2Coeff.cT T*t)| ≤ B T)
    (hm : ∀ᶠ T in atTop, ∀ t ∈ Icc (T+1) (2*T-1),
      |W2ComponentCount.actualD d j K T (W2Coeff.cT T*t) -
        W2ExplicitBridge.fullD (d.χ j) (W2Calls.fourierWeight K) a T (W2Coeff.cT T*t)| ≤ A T) :
    Tendsto (fun T => ∫ v, (W2ComponentCount.actualD d j K T v -
      W2Window.D (d.χ j) (W2Calls.fourierWeight K) a T v)^2 ∂W2Window.mu T) atTop (𝓝 0) := by
  apply (W2ExplicitBridge.actual_iff_full d j K ha0 ha hs).2
  let f := fun T v => W2ComponentCount.actualD d j K T v -
    W2ExplicitBridge.fullD (d.χ j) (W2Calls.fourierWeight K) a T v
  have cf T : Continuous (f T) := by
    have cfull : Continuous (W2ExplicitBridge.fullD (d.χ j) (W2Calls.fourierWeight K) a T) :=
      continuous_const.sub (continuous_const.mul (Complex.continuous_re.comp
        ((W2Calls.dp_continuous _).comp (continuous_id.div_const _))))
    exact (W2ComponentCount.actual_cont d j K.continuous T).sub cfull
  exact l2_of_shoulders f cf A B hA hB hw hm

end W3ZeroWindow
