module

public import SelectedAnalysis.W2CountMoments
public import SelectedAnalysis.WeightedGaussian

@[expose] public section

noncomputable section
open Set Filter MeasureTheory ProbabilityTheory W2FourierActual W2Calls W2Polynomial W2Window
open scoped Topology BigOperators ENNReal NNReal
namespace W2ComponentCount
open SelectedEnergy.Analytic SelectedEnergy.WeightedGaussian SelectedEnergy.Weights
variable {q J : ℕ} [NeZero q]

def countWeight (d : Family q J) (j : Fin J) (H : SchwartzMap ℝ ℝ) (T v : ℝ) :=
  ENNReal.ofReal (actualD d j H T v)

instance countWeight_finite (d : Family q J) (j : Fin J) (H : SchwartzMap ℝ ℝ) (T : ℝ) :
    IsFiniteMeasure ((mu T).withDensity (countWeight d j H T)) :=
  isFiniteMeasure_withDensity_ofReal (continuous_integrable (actual_cont d j H.continuous T) _).2

def finiteCount (d : Family q J) (j : Fin J) (H : SchwartzMap ℝ ℝ) (T : ℝ) : FiniteMeasure (Fin J→ℝ) :=
  weightedLaw (mu T) (countWeight d j H T) (heightU d.χ T)

theorem finiteCount_measure (d : Family q J) (j : Fin J) (H : SchwartzMap ℝ ℝ) (T : ℝ) :
    (finiteCount d j H T : Measure _) = countLaw d j H T := rfl

theorem count_projection (d : Family q J) (j : Fin J) (H : SchwartzMap ℝ ℝ)
    (hn : ∀v,0≤H v) (he : Function.Even (H : ℝ→ℝ)) (hm : (∫x:ℝ,H x)=1)
    {a : ℝ} (h0 : 0<a) (h1 : a<1) (hs : tsupport (transform H) ⊆ Ioo (-a) a)
    (happrox : Tendsto (fun T => ∫ v,(actualD d j H T v-D (d.χ j) (fourierWeight H) a T v)^2 ∂mu T)
      atTop (𝓝 0)) (u : Fin J→ℝ) (r : ℕ) :
    Tendsto (fun T => ∫x : Fin J→ℝ,W2Polarization.projection u x ^r ∂(finiteCount d j H T : Measure _)) atTop
      (𝓝 (∫x : ℝ,x^r ∂gaussianReal 0 (W2GaussianProjection.variance u))) := by
  let P : MvPolynomial (Fin J) ℝ := (∑ i,MvPolynomial.C (u i)*MvPolynomial.X i)^r
  have e (x : Fin J→ℝ) : MvPolynomial.eval x P = W2Polarization.projection u x ^r := by
    simp [P,W2Polarization.projection]
  have h := positive_count_moments d j H hn he hm h0 h1 hs happrox P
  simpa only [e,finiteCount_measure,W2GaussianProjection.projection_moment] using h

/-- The actual second moment needed for an exceptional set is a consequence
of the L² approximation, not an independent moment hypothesis. -/
theorem actual_second_bound (d : Family q J) (j : Fin J) (H : SchwartzMap ℝ ℝ)
    {a : ℝ} (h0 : 0<a) (h1 : a<1) (hs : tsupport (transform H) ⊆ Ioo (-a) a)
    (happrox : Tendsto (fun T => ∫ v,(actualD d j H T v-D (d.χ j) (fourierWeight H) a T v)^2 ∂mu T)
      atTop (𝓝 0)) :
    ∃ M : ℝ, ∀ᶠ T : ℝ in atTop, (∫ v,(actualD d j H T v)^2 ∂mu T) ≤ M := by
  let B := D (d.χ j) (fourierWeight H) a
  let A := actualD d j H
  let e := energy (fourierWeight H) a
  have hpoly := square_mass (d.χ j) (fourierWeight H) (smooth_transform H) (compact_weight hs) h0 h1
  refine ⟨2*(1+(e+1)),?_⟩
  filter_upwards [happrox.eventually_lt_const (by norm_num : (0:ℝ)<1),
    hpoly.eventually_lt_const (show e<e+1 by linarith)] with T hE hP
  have ca := actual_cont d j H.continuous T
  have cb := continuous_D (d.χ j) (fourierWeight H) a T
  have ce : Continuous (fun v => (A T v-B T v)^2) := (ca.sub cb).pow 2
  have de : Integrable (fun v => (A T v-B T v)^2) (mu T) := continuous_integrable ce _
  have db : Integrable (fun v => B T v^2) (mu T) := continuous_integrable (cb.pow 2) _
  have hb := integral_mono (μ:=mu T) (continuous_integrable (ca.pow 2) _)
    ((de.add db).const_mul 2) (fun v => (by
      change A T v^2 ≤ 2*((A T v-B T v)^2 + B T v^2)
      nlinarith [sq_nonneg (A T v-2*B T v)]))
  change (∫ v,A T v^2 ∂mu T) ≤ ∫v,2*((A T v-B T v)^2+B T v^2) ∂mu T at hb
  rw [integral_const_mul,integral_add de db] at hb
  change (∫v,(A T v-B T v)^2 ∂mu T)<1 at hE
  change (∫v,B T v^2 ∂mu T)<e+1 at hP
  linarith

theorem count_bound_enorm (d : Family q J) (j : Fin J) (H : SchwartzMap ℝ ℝ)
    (hn : ∀v,0≤H v) {a : ℝ} (h0 : 0<a) (h1 : a<1) (hs : tsupport (transform H) ⊆ Ioo (-a) a)
    (happrox : Tendsto (fun T => ∫ v,(actualD d j H T v-D (d.χ j) (fourierWeight H) a T v)^2 ∂mu T)
      atTop (𝓝 0)) :
    ∃ M : ℝ≥0∞, M≠∞ ∧ ∀ᶠ T : ℝ in atTop,
      (∫⁻v,countWeight d j H T v^(2:ℝ) ∂mu T)^(1/2 : ℝ) ≤ M := by
  obtain ⟨M,hM⟩ := actual_second_bound d j H h0 h1 hs happrox
  refine ⟨(ENNReal.ofReal M)^(1/2:ℝ),?_,?_⟩
  · exact (ENNReal.rpow_lt_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top).ne
  filter_upwards [hM] with T ht
  apply ENNReal.rpow_le_rpow _ (by norm_num)
  have e (v : ℝ) : countWeight d j H T v^(2:ℝ) = ENNReal.ofReal ((actualD d j H T v)^2) := by
    exact (ENNReal.ofReal_rpow_of_nonneg (actual_nonneg d j hn T v) (by norm_num : (0:ℝ)≤2)).trans (by rw [Real.rpow_two])
  simp_rw [e]
  rw [←ofReal_integral_eq_lintegral_ofReal (μ:=mu T) (f:=fun v => (actualD d j H T v)^2)
    (continuous_integrable ((actual_cont d j H.continuous T).pow 2) (W2Coeff.cT T*T))
    (Eventually.of_forall (fun v => sq_nonneg (actualD d j H T v)))]
  exact ENNReal.ofReal_le_ofReal ht

/-- Here weak convergence and the small discrepancy set are explicit inputs;
the exceptional-set moment bound is discharged from the analytic L² error. -/
theorem selected_from_weak {n : ℕ} (d : Family q (n+1)) (j : Fin (n+1)) (H : SchwartzMap ℝ ℝ)
    (hn : ∀v,0≤H v) {a : ℝ} (h0 : 0<a) (h1 : a<1) (hs : tsupport (transform H) ⊆ Ioo (-a) a)
    (happrox : Tendsto (fun T => ∫ v,(actualD d j H T v-D (d.χ j) (fourierWeight H) a T v)^2 ∂mu T)
      atTop (𝓝 0))
    (hweak : Tendsto (finiteCount d j H) atTop (𝓝 ((gauss (n:=n) 0 1).toFiniteMeasure)))
    (A E : ℝ→Set ℝ) (hA : ∀T,MeasurableSet (A T)) (hE : ∀T,MeasurableSet (E T))
    (hEq : ∀T v,v∉E T → (heightU d.χ T v∈winnerCone j ↔ v∈A T))
    (hsmall : Tendsto (fun T => mu T (E T)) atTop (𝓝 0)) :
    Tendsto (fun T => ∫v in A T,actualD d j H T v ∂mu T) atTop (𝓝 (1/((n+1:ℕ):ℝ))) := by
  obtain ⟨M,hM,hb⟩ := count_bound_enorm d j H hn h0 h1 hs happrox
  have h := actual_winner_of_full_weak_and_moment j mu (countWeight d j H) (heightU d.χ)
    (fun T => (heightU_cont d T).measurable) 0 1 1 (by norm_num) (by
      change Tendsto (finiteCount d j H) atTop (𝓝 ((1:NNReal) • _))
      rw [one_smul]; exact hweak)
    A E hA hE hEq (fun T => (ENNReal.continuous_ofReal.comp (actual_cont d j H.continuous T)).aemeasurable)
    hsmall hM hb
  simp only [NNReal.coe_one] at h
  apply h.congr
  intro T
  have int := (continuous_integrable (actual_cont d j H.continuous T) (W2Coeff.cT T*T)).restrict (s:=A T)
  have e := ofReal_integral_eq_lintegral_ofReal (μ:=(mu T).restrict (A T)) int (Eventually.of_forall (actual_nonneg d j hn T))
  change (∫⁻x in A T,ENNReal.ofReal (actualD d j H T x) ∂mu T).toReal = _
  rw [←e, ENNReal.toReal_ofReal (integral_nonneg (actual_nonneg d j hn T))]

end W2ComponentCount
