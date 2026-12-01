module

public import SelectedAnalysis.W2SquareLaw
public import SelectedAnalysis.W2ComponentCount
public import SelectedAnalysis.W2WeightTransfer
public import SelectedAnalysis.W2UnweightedLaw

@[expose] public section

noncomputable section
open Filter Topology Set MeasureTheory
open scoped ENNReal NNReal symmDiff
namespace W2SquareWinner
open W2Window W2FourierActual W2Calls W2Polynomial W2ComponentCount
open SelectedEnergy.Analytic SelectedEnergy.WeightedGaussian SelectedEnergy.Weights

private theorem energy_nn (K : ℝ → ℝ) {a : ℝ} (ha : 0 < a) : 0 ≤ energy K a := by
  unfold energy
  exact add_nonneg (sq_nonneg _) (mul_nonneg zero_le_two (intervalIntegral.integral_nonneg ha.le
    (fun x hx => mul_nonneg hx.1 (sq_nonneg _))))

theorem proxy_of_weak {q n : ℕ} [NeZero q] (d : Family q (n+1)) (j : Fin (n+1))
    (K : ℝ → ℝ) {a : ℝ} (ha0 : 0 < a)
    (hw : Tendsto (squareLaw d.χ (d.χ j) K a) atTop
      (𝓝 ((energy K a).toNNReal • (gauss (n:=n) 0 1).toFiniteMeasure))) :
    Tendsto (fun T => ∫ v in W2Selection.proxyWinner d T j, D (d.χ j) K a T v^2 ∂mu T)
      atTop (𝓝 (energy K a / ((n+1:ℕ):ℝ))) := by
  have H := weighted_cone_of_full_weak j mu (density (d.χ j) K a) (heightU d.χ)
    (fun T => (continuous_U d.χ T).measurable) 0 1 (energy K a).toNNReal one_ne_zero hw
  rw [Real.coe_toNNReal _ (energy_nn K ha0)] at H
  apply H.congr
  intro T
  have hi := (continuous_integrable ((continuous_D (d.χ j) K a T).pow 2) (W2Coeff.cT T*T)).restrict
    (s:=W2Selection.proxyWinner d T j)
  change IntegrableOn (fun v => D (d.χ j) K a T v^2) (W2Selection.proxyWinner d T j) (mu T) at hi
  have e := ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun v => sq_nonneg (D (d.χ j) K a T v))
  change (∫⁻ v in W2Selection.proxyWinner d T j, ENNReal.ofReal (D (d.χ j) K a T v^2) ∂mu T).toReal = _
  rw [←e, ENNReal.toReal_ofReal (integral_nonneg fun v => sq_nonneg (D (d.χ j) K a T v))]

private theorem square_set_transfer {q J : ℕ} [NeZero q] (d : Family q J) (j : Fin J)
    (K : SchwartzMap ℝ ℝ) {a : ℝ} (ha0 : 0 < a) (ha : a < 1)
    (hs : tsupport (transform K) ⊆ Ioo (-a) a)
    (happrox : Tendsto (fun T => ∫ v,(actualD d j K T v - D (d.χ j) (fourierWeight K) a T v)^2 ∂mu T)
      atTop (𝓝 0)) (A : ℝ → Set ℝ) :
    Tendsto (fun T => (∫ v in A T,actualD d j K T v^2 ∂mu T) -
         ∫ v in A T,D (d.χ j) (fourierWeight K) a T v^2 ∂mu T) atTop (𝓝 0) := by
  let f := actualD d j K
  let g := D (d.χ j) (fourierWeight K) a
  let e := energy (fourierWeight K) a
  have hf (T) : Continuous (f T) := actual_cont d j K.continuous T
  have hg (T) : Continuous (g T) := continuous_D (d.χ j) (fourierWeight K) a T
  have mlp (T : ℝ) (v : ℝ→ℝ) (hh : Continuous v) : MemLp v 2 (mu T) :=
    (memLp_two_iff_integrable_sq hh.aestronglyMeasurable).mpr (continuous_integrable (hh.pow 2) _)
  have mass := square_mass (d.χ j) (fourierWeight K) (smooth_transform K) (compact_weight hs) ha0 ha
  have bound : ∀ᶠ T in atTop, Real.sqrt (∫ v,(f T v+g T v)^2 ∂mu T) ≤ Real.sqrt (2+8*(e+1)) := by
    filter_upwards [happrox.eventually_le_const (show (0:ℝ)<1 by norm_num),mass.eventually_le_const (lt_add_one _)] with T he hm
    apply Real.sqrt_le_sqrt
    have iA : Integrable (fun v => (f T v-g T v)^2) (mu T) := continuous_integrable (((hf T).sub (hg T)).pow 2) _
    have iB : Integrable (fun v => g T v^2) (mu T) := continuous_integrable ((hg T).pow 2) _
    have h := integral_mono (μ:=mu T) (continuous_integrable (((hf T).add (hg T)).pow 2) _)
      ((iA.const_mul 2).add (iB.const_mul 8)) (fun v => by
        change (f T v + g T v)^2 ≤ 2*(f T v-g T v)^2 + 8*g T v^2
        nlinarith [sq_nonneg (f T v - 3*g T v)])
    change (∫ v, (f T v + g T v)^2 ∂mu T) ≤ ∫v, 2*(f T v-g T v)^2 + 8*g T v^2 ∂mu T at h
    rw [integral_add (iA.const_mul 2) (iB.const_mul 8),integral_const_mul,integral_const_mul] at h
    change (∫ v,(f T v-g T v)^2 ∂mu T) ≤ 1 at he
    change (∫ v,g T v^2 ∂mu T) ≤ e+1 at hm
    linarith
  have h := SelectedEnergy.W2WeightTransfer.square_selector_vanish mu A f g
    (fun T => mlp T _ (hf T)) (fun T => mlp T _ (hg T)) happrox bound
  apply h.congr
  intro T
  rw [integral_sub ((mlp T _ (hf T)).integrable_sq.restrict) ((mlp T _ (hg T)).integrable_sq.restrict)]

private theorem restricted_mass {f : ℝ→ℝ} (h : Continuous f) (T : ℝ) {S : Set ℝ} (hs : MeasurableSet S) :
    ((mu T).withDensity (fun v => ENNReal.ofReal (f v^2))).real S = ∫ v in S,f v^2 ∂mu T := by
  rw [measureReal_def,withDensity_apply _ hs]
  have hi : IntegrableOn (fun v => f v^2) S (mu T) := (continuous_integrable (h.pow 2) _).restrict
  rw [←ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun _ => sq_nonneg _),
    ENNReal.toReal_ofReal (integral_nonneg fun _ => sq_nonneg _)]

/-- Square mass on the independent logarithmic winner is recovered from the full
square-polynomial law, the genuine L² error, the actual fourth moment, and the
ordinary window measure of the two different winner definitions. -/
theorem actual_of_weak_and_disagreement {q n : ℕ} [NeZero q] (d : Family q (n+1)) (j : Fin (n+1))
    (K : SchwartzMap ℝ ℝ) {a : ℝ} (ha0 : 0 < a) (ha : a < 1)
    (hs : tsupport (transform K) ⊆ Ioo (-a) a)
    (hw : Tendsto (squareLaw d.χ (d.χ j) (fourierWeight K) a) atTop
      (𝓝 ((energy (fourierWeight K) a).toNNReal • (gauss (n:=n) 0 1).toFiniteMeasure)))
    (happrox : Tendsto (fun T => ∫ v,(actualD d j K T v - D (d.χ j) (fourierWeight K) a T v)^2 ∂mu T)
      atTop (𝓝 0))
    {M : ℝ} (hfour : ∀ᶠ T in atTop, (∫ v,actualD d j K T v^4 ∂mu T) ≤ M)
    (hsmall : Tendsto (fun T => (mu T).real (W2Selection.trueWinner d T j ∆ W2Selection.proxyWinner d T j))
      atTop (𝓝 0)) :
    Tendsto (fun T => ∫ v in W2Selection.trueWinner d T j,actualD d j K T v^2 ∂mu T)
      atTop (𝓝 (energy (fourierWeight K) a / ((n+1:ℕ):ℝ))) := by
  let A := fun T => W2Selection.trueWinner d T j
  let B := fun T => W2Selection.proxyWinner d T j
  let E := fun T => A T ∆ B T
  let f := actualD d j K
  let F := fun T v => ENNReal.ofReal (f T v^2)
  let ω := fun T => (mu T).withDensity (F T)
  have hf (T) : Continuous (f T) := actual_cont d j K.continuous T
  haveI fin (T : ℝ) : IsFiniteMeasure (ω T) := isFiniteMeasure_withDensity_ofReal
    (continuous_integrable ((hf T).pow 2) (W2Coeff.cT T*T)).2
  have hA (T) : MeasurableSet (A T) := W2Selection.measurable_trueWinner ..
  have hB (T) : MeasurableSet (B T) := W2Selection.measurable_proxyWinner ..
  have hE (T) : MeasurableSet (E T) := (hA T).symmDiff (hB T)
  have hz : Tendsto (fun T => mu T (E T)) atTop (𝓝 0) := by
    have h := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hsmall
    simpa only [Function.comp_def,measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _),ENNReal.ofReal_zero] using h
  have bound : ∀ᶠ T in atTop, (∫⁻ v, F T v^(2:ℝ) ∂mu T)^(1/2:ℝ) ≤ (ENNReal.ofReal M)^(1/2:ℝ) := by
    filter_upwards [hfour] with T ht
    apply ENNReal.rpow_le_rpow _ (by norm_num)
    have e (v) : F T v^(2:ℝ) = ENNReal.ofReal (f T v^4) := by
      simp only [F,←ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by norm_num : (0:ℝ)≤2),Real.rpow_two,←pow_mul]
      norm_num [←ENNReal.ofReal_pow (sq_nonneg _),←pow_mul]
    have hi : Integrable (fun v => f T v^4) (mu T) := continuous_integrable ((hf T).pow 4) _
    simp_rw [e]
    rw [←ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun v => by dsimp; positivity)]
    exact ENNReal.ofReal_le_ofReal ht
  have hlim := exceptional_tendsto_zero mu E F ((ENNReal.rpow_lt_top_of_nonneg (by norm_num : (0:ℝ)≤1/2)
    ENNReal.ofReal_ne_top).ne) (fun T => (ENNReal.continuous_ofReal.comp ((hf T).pow 2)).aemeasurable) hz bound
  have eLim : Tendsto (fun T => (ω T).real (E T)) atTop (𝓝 0) := by
    simpa only [ω,measureReal_def,withDensity_apply _ (hE _), Function.comp_def,ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal (a:=0) (by simp)).comp hlim
  have main1 := (square_set_transfer d j K ha0 ha hs happrox B).add (proxy_of_weak d j _ ha0 hw)
  dsimp only [B] at main1
  simp only [zero_add,sub_add_cancel] at main1
  apply main1.congr_dist
  apply squeeze_zero (fun _ => dist_nonneg) _ eLim
  intro T
  rw [Real.dist_eq,abs_sub_comm]
  change |(∫ v in A T, f T v^2 ∂mu T)-(∫ v in B T, f T v^2 ∂mu T)| ≤ _
  rw [←restricted_mass (hf T) T (hA T),←restricted_mass (hf T) T (hB T)]
  exact abs_measureReal_sub_le_measureReal_symmDiff (μ:=ω T) (hA T).nullMeasurableSet (hB T).nullMeasurableSet

def fourierEnergy (K : SchwartzMap ℝ ℝ) (a : ℝ) : ℝ :=
  (transform K 0).re^2 + 2*∫ u in (0:ℝ)..a, u*‖transform K u‖^2

private theorem real_energy (K : SchwartzMap ℝ ℝ) (he : Function.Even (K : ℝ→ℝ)) (a : ℝ) :
    fourierEnergy K a = energy (fourierWeight K) a := by
  simp only [fourierEnergy,energy,←real_of_even K he,Complex.norm_real,
    Real.norm_eq_abs,sq_abs,Complex.ofReal_re]

/-- Unconditional polynomial-weight A4 winner limit, on the actual short vector and
at the actual Fourier energy for every allowed even real Schwartz kernel. -/
theorem proxy_selected {q n : ℕ} [NeZero q] (d : Family q (n+1)) (j : Fin (n+1))
    (K : SchwartzMap ℝ ℝ) (he : Function.Even (K : ℝ→ℝ)) {a : ℝ} (ha0 : 0 < a) (ha : a < 1)
    (hs : tsupport (transform K) ⊆ Ioo (-a) a) :
    Tendsto (fun T => ∫ v in W2Selection.proxyWinner d T j,
      D (d.χ j) (fourierWeight K) a T v^2 ∂mu T)
      atTop (𝓝 (fourierEnergy K a / ((n+1:ℕ):ℝ))) := by
  rw [real_energy K he]
  exact proxy_of_weak d j _ ha0
    (W2GaussianWeak.square_weak d.χ d.distinct (d.χ j) _ ha0 ha (smooth_transform K) (compact_weight hs))

/-- Actual zero-sum A4, conditionally on exactly the analytic L² approximation,
the fourth moment of the actual sum, and the A1 log approximation on the height window. -/
theorem actual_selected {q n : ℕ} [NeZero q] (d : Family q (n+1)) (j : Fin (n+1))
    (K : SchwartzMap ℝ ℝ) (he : Function.Even (K : ℝ→ℝ)) {a : ℝ} (ha0 : 0 < a) (ha : a < 1)
    (hs : tsupport (transform K) ⊆ Ioo (-a) a)
    (happrox : Tendsto (fun T => ∫ v,(actualD d j K T v - D (d.χ j) (fourierWeight K) a T v)^2 ∂mu T)
      atTop (𝓝 0))
    {M : ℝ} (hfour : ∀ᶠ T in atTop, (∫ v,actualD d j K T v^4 ∂mu T) ≤ M)
    {C : ℝ} (hA1 : ∀ᶠ T : ℝ in atTop, ∀ k, IntegrableOn (W2Selection.logError (d.χ k) T) (W2Selection.omega T) ∧
      (∫ v in W2Selection.omega T, W2Selection.logError (d.χ k) T v) ≤ W2Selection.V T*C*W2Coeff.W T^(-(3/8:ℝ))) :
    Tendsto (fun T => ∫ v in W2Selection.trueWinner d T j, actualD d j K T v^2 ∂mu T)
      atTop (𝓝 (fourierEnergy K a / ((n+1:ℕ):ℝ))) := by
  rw [real_energy K he]
  exact actual_of_weak_and_disagreement d j K ha0 ha hs
    (W2GaussianWeak.square_weak d.χ d.distinct (d.χ j) _ ha0 ha (smooth_transform K) (compact_weight hs))
    happrox hfour (W2Selection.actual_selector_vanish d j hA1)

end W2SquareWinner
