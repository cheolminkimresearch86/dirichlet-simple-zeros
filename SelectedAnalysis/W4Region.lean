module

public import SelectedAnalysis.W4BlockWinner
public import SelectedAnalysis.W3SelectedLimits

public section

noncomputable section
open Set Filter MeasureTheory W2Window W2Selection W4Blocks W2ComponentCount
open SelectedEnergy.Analytic W3ClassicalBridge W2FourierActual W2Calls
open scoped Topology ENNReal symmDiff
namespace W4Region
variable {q J : ℕ} [NeZero q]

/-- Pay for replacing the pointwise winner by its retained region against a
nonnegative continuous density, using its ordinary second moment. -/
theorem transfer (d : Family q J) (j₀ j : Fin J) {R A B : ℝ} (hr : 0<R)
    (ha : ShiftBound d A) (hb : SelbergBound d B) (f : ℝ → ℝ → ℝ)
    (hf : ∀ T, Continuous (f T)) (hn : ∀ T v, 0 ≤ f T v) {M m : ℝ}
    (h2 : ∀ᶠ T : ℝ in atTop, (∫ v, (f T v)^2 ∂mu T) ≤ M)
    (hlim : Tendsto (fun T => ∫ v in trueWinner d T j, f T v ∂mu T) atTop (𝓝 m)) :
    Tendsto (fun T => ∫ v in region d j₀ T R j, f T v ∂mu T) atTop (𝓝 m) := by
  let U := fun T => region d j₀ T R j
  let Z := fun T => trueWinner d T j
  let E := fun T => U T ∆ Z T
  let F := fun T v => ENNReal.ofReal (f T v)
  let ω := fun T => (mu T).withDensity (F T)
  have hU (T) : MeasurableSet (U T) := measurable_region ..
  have hZ (T) : MeasurableSet (Z T) := measurable_trueWinner ..
  have hE (T) : MeasurableSet (E T) := (hU T).symmDiff (hZ T)
  haveI (T : ℝ) : IsFiniteMeasure (ω T) := isFiniteMeasure_withDensity_ofReal
    (continuous_integrable (hf T) _).2
  have hz : Tendsto (fun T => mu T (E T)) atTop (𝓝 0) := by
    have h := ENNReal.continuous_ofReal.continuousAt.tendsto.comp (selector_mismatch d j₀ j hr ha hb)
    simpa only [Function.comp_def,measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _),ENNReal.ofReal_zero] using h
  have hbnd : ∀ᶠ T in atTop, (∫⁻v, F T v^(2:ℝ) ∂mu T)^(1/2:ℝ) ≤ (ENNReal.ofReal M)^(1/2:ℝ) := by
    filter_upwards [h2] with T ht
    apply ENNReal.rpow_le_rpow _ (by norm_num)
    have e (v) : F T v^(2:ℝ) = ENNReal.ofReal ((f T v)^2) := by
      exact (ENNReal.ofReal_rpow_of_nonneg (hn T v) (by norm_num : (0:ℝ) ≤ 2)).trans (by rw [Real.rpow_two])
    simp_rw [e]
    have hfi : Integrable (fun v => f T v^2) (mu T) := continuous_integrable ((hf T).pow 2) _
    rw [←ofReal_integral_eq_lintegral_ofReal hfi
      (Eventually.of_forall (fun v => sq_nonneg (f T v)))]
    exact ENNReal.ofReal_le_ofReal ht
  have hsmall := SelectedEnergy.Weights.exceptional_tendsto_zero mu E F
    ((ENNReal.rpow_lt_top_of_nonneg (by norm_num : (0:ℝ)≤1/2) ENNReal.ofReal_ne_top).ne)
    (fun T => (ENNReal.continuous_ofReal.comp (hf T)).aemeasurable) hz hbnd
  have hω : Tendsto (fun T => (ω T).real (E T)) atTop (𝓝 0) := by
    simpa only [ω,measureReal_def,withDensity_apply _ (hE _),Function.comp_def,ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal (a:=0) (by simp)).comp hsmall
  have eqS (T : ℝ) (S : Set ℝ) (hs : MeasurableSet S) :
      (ω T).real S = ∫ v in S, f T v ∂mu T := by
    rw [measureReal_def,withDensity_apply _ hs]
    change (∫⁻ v in S, ENNReal.ofReal (f T v) ∂mu T).toReal = _
    have hfi : IntegrableOn (f T) S (mu T) := (continuous_integrable (hf T) _).restrict
    rw [←ofReal_integral_eq_lintegral_ofReal hfi (.of_forall (hn T)),
      ENNReal.toReal_ofReal (integral_nonneg (hn T))]
  apply hlim.congr_dist
  apply squeeze_zero (fun _ => dist_nonneg) _ hω
  intro T
  rw [Real.dist_eq,abs_sub_comm]
  change |(∫ v in U T, f T v ∂mu T)-(∫ v in Z T, f T v ∂mu T)| ≤ _
  rw [←eqS T _ (hU T), ←eqS T _ (hZ T)]
  exact abs_measureReal_sub_le_measureReal_symmDiff (μ:=ω T) (hU T).nullMeasurableSet (hZ T).nullMeasurableSet

/-- Both Work 3 smooth limits on the *same* retained grid and the same region.
The local comparison with sums of occurrences is a subsequent step. -/
theorem smooth_limits {n : ℕ} (d : Family q (n+1)) (grh : ComponentGRH d)
    (j₀ j : Fin (n+1)) (ef : ExplicitFormula d j)
    {A B R : ℝ} (ha : ShiftBound d A) (hb : SelbergBound d B) (hR : 0<R)
    (K H : SchwartzMap ℝ ℝ) (he : Function.Even (K : ℝ→ℝ)) (heH : Function.Even (H : ℝ→ℝ))
    (hn : ∀v,0≤H v) (hm : (∫ x:ℝ,H x)=1)
    {a b : ℝ} (h0 : 0<a) (h1 : a<1) (b0 : 0<b) (b1 : b<1)
    (hs : tsupport (transform K) ⊆ Ioo (-a) a) (hsH : tsupport (transform H) ⊆ Ioo (-b) b) :
    Tendsto (fun T => ∫v in region d j₀ T R j, actualD d j K T v^2 ∂mu T)
        atTop (𝓝 (W2SquareWinner.fourierEnergy K a / ((n+1:ℕ):ℝ))) ∧
    Tendsto (fun T => ∫v in region d j₀ T R j, actualD d j H T v ∂mu T)
        atTop (𝓝 (1/((n+1:ℕ):ℝ))) := by
  obtain ⟨s,c⟩ := W3SelectedLimits.true_winner_limits d grh j ef ha hb K H he heH hn hm h0 h1 b0 b1 hs hsH
  obtain ⟨M,hM⟩ := W3SelectedLimits.actual_fourth d grh j ef K
  obtain ⟨N,hN⟩ := actual_second_bound d j H b0 b1 hsH (actual_l2 d grh j ef H heH b0 b1 hsH)
  constructor
  · apply transfer d j₀ j hR ha hb (fun T v => actualD d j K T v^2)
      (fun T => (actual_cont d j K.continuous T).pow 2) (fun _ _ => sq_nonneg _) (M:=M) _ s
    simpa only [←pow_mul] using hM
  · exact transfer d j₀ j hR ha hb (actualD d j H) (actual_cont d j H.continuous)
      (actual_nonneg d j hn) hN c

end W4Region
