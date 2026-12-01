module

public import SelectedAnalysis.W2A2A3
public import SelectedAnalysis.WeightedGaussian

@[expose] public section

noncomputable section
open MeasureTheory Filter Set W2Polynomial SelectedEnergy.WeightedGaussian
open scoped BigOperators Topology NNReal ENNReal
namespace W2Window

def density {q : ℕ} (ψ : DirichletCharacter ℂ q) (K : ℝ → ℝ) (a T v : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (D ψ K a T v ^ 2)

instance square_finite {q : ℕ} (ψ : DirichletCharacter ℂ q) (K : ℝ → ℝ) (a T : ℝ) :
    IsFiniteMeasure ((mu T).withDensity (density ψ K a T)) :=
  isFiniteMeasure_withDensity_ofReal (continuous_integrable ((continuous_D ψ K a T).pow 2) _).2

def squareLaw {q J : ℕ} (χ : Fin J → DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ q)
    (K : ℝ → ℝ) (a T : ℝ) : FiniteMeasure (Fin J→ℝ) :=
  weightedLaw (mu T) (density ψ K a T) (heightU χ T)

theorem continuous_U {q J : ℕ} (χ : Fin J → DirichletCharacter ℂ q) (T : ℝ) :
    Continuous (heightU χ T) := by
  apply continuous_pi
  intro i
  exact Complex.continuous_re.comp
    ((W2Moments.dp_cont _).comp (continuous_id.div_const (W2Coeff.cT T)))

theorem squareLaw_integral {q J : ℕ} (χ : Fin J → DirichletCharacter ℂ q)
    (ψ : DirichletCharacter ℂ q) (K : ℝ→ℝ) (a T : ℝ)
    {f : (Fin J→ℝ) → ℝ} (hf : Continuous f) :
    (∫ x, f x ∂(squareLaw χ ψ K a T:Measure (Fin J→ℝ))) =
    ∫ v, f (heightU χ T v) * D ψ K a T v^2 ∂mu T := by
  change (∫ x, f x ∂(((mu T).withDensity (density ψ K a T)).map (heightU χ T))) = _
  rw [integral_map (continuous_U χ T).aemeasurable hf.aestronglyMeasurable]
  have h := integral_withDensity_eq_integral_toReal_smul (μ:=mu T) (f:=density ψ K a T)
    (ENNReal.measurable_ofReal.comp ((continuous_D ψ K a T).pow 2).measurable)
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) (fun x => f (heightU χ T x))
  simpa only [density,ENNReal.toReal_ofReal (sq_nonneg _),smul_eq_mul,mul_comm] using h

theorem squareLaw_integrable {q J : ℕ} (χ : Fin J → DirichletCharacter ℂ q)
    (ψ : DirichletCharacter ℂ q) (K : ℝ→ℝ) (a T : ℝ)
    {f : (Fin J→ℝ) → ℝ} (hf : Continuous f) :
    Integrable f (squareLaw χ ψ K a T:Measure (Fin J→ℝ)) := by
  apply (integrable_map_measure hf.aestronglyMeasurable (continuous_U χ T).aemeasurable).mpr
  apply (integrable_withDensity_iff_integrable_smul'
    (ENNReal.measurable_ofReal.comp ((continuous_D ψ K a T).pow 2).measurable)
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)).mpr
  simp only [Function.comp_apply,Pi.pow_apply,ENNReal.toReal_ofReal (sq_nonneg _),smul_eq_mul]
  exact continuous_integrable (((continuous_D ψ K a T).pow 2).mul (hf.comp (continuous_U χ T))) _

/-- If the Fourier energy is zero, the full finite measures converge weakly
to zero, including all tests by bounded continuous functions. -/
theorem zero_energy_weak {q J : ℕ} [NeZero q] (χ : Fin J → DirichletCharacter ℂ q)
    (ψ : DirichletCharacter ℂ q) (K : ℝ→ℝ) (hk : ContDiff ℝ 1 K)
    (hc : HasCompactSupport K) {a : ℝ} (ha0 : 0<a) (ha : a<1) (hz : energy K a = 0) :
    Tendsto (squareLaw χ ψ K a) atTop (𝓝 0) := by
  apply FiniteMeasure.tendsto_zero_of_tendsto_zero_mass
  apply NNReal.tendsto_coe.mp
  have h:=square_mass ψ K hk hc ha0 ha
  rw [hz] at h
  apply h.congr
  intro T
  have hi := squareLaw_integral χ ψ K a T (f:=fun _ => (1:ℝ)) continuous_const
  simpa only [one_mul,integral_const,smul_eq_mul,mul_one,Measure.real,←FiniteMeasure.ennreal_mass,ENNReal.coe_toReal] using hi.symm

def squareRadius {J : ℕ} (x : Fin J→ℝ) : ℝ := ∑ i,x i^2

theorem outside_implies {J : ℕ} {R : ℝ} (hR : 0≤R) :
    (Metric.closedBall (0:Fin J→ℝ) R)ᶜ ⊆ {x| R^2 ≤ squareRadius x} := by
  intro x hx
  contrapose! hx
  simp only [mem_compl_iff,not_not,Metric.mem_closedBall,dist_zero_right]
  apply (pi_norm_le_iff_of_nonneg hR).mpr
  intro i
  have h : x i^2 ≤ squareRadius x := Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)
  have hx := lt_of_not_ge (show ¬R^2 ≤ squareRadius x from hx)
  rw [Real.norm_eq_abs]
  nlinarith [sq_abs (x i),abs_nonneg (x i)]

/-- Explicit compact escape inequality for the actual weighted pushforward. -/
theorem tail_markov {q J : ℕ} (χ : Fin J→DirichletCharacter ℂ q)
    (ψ : DirichletCharacter ℂ q) (K : ℝ→ℝ) (a T : ℝ) {R : ℝ} (hR : 0<R) :
    (squareLaw χ ψ K a T:Measure (Fin J→ℝ)).real (Metric.closedBall (0:Fin J→ℝ) R)ᶜ ≤
      (∫ x, squareRadius x ∂(squareLaw χ ψ K a T:Measure (Fin J→ℝ)))/R^2 := by
  have hi : Continuous (squareRadius (J:=J)) := continuous_finsetSum _ fun i _ => (continuous_apply i).pow 2
  have h := mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun (x:Fin J→ℝ) => Finset.sum_nonneg (fun i _ => sq_nonneg (x i)))
    (squareLaw_integrable χ ψ K a T hi) (R^2)
  apply (measureReal_mono (outside_implies hR.le)).trans
  apply (le_div_iff₀ (sq_pos_of_pos hR)).2
  simpa only [squareRadius,mul_comm] using h

/-- A single tail of the site-indexed family is uniformly tight, in the
explicit compact-set criterion, with the height threshold independent of ε. -/
theorem squareLaw_tight {q J : ℕ} [NeZero q] (χ : Fin J→DirichletCharacter ℂ q)
    (hχ : Function.Injective χ) (ψ : DirichletCharacter ℂ q) (K : ℝ→ℝ)
    {a : ℝ} (ha0 : 0<a) (ha : a<1) (hk : ContDiff ℝ 1 K) (hc : HasCompactSupport K) :
    ∃ T₀ : ℝ, ∀ ε : ℝ, 0<ε → ∃ s : Set (Fin J→ℝ), IsCompact s ∧
      ∀ T ≥ T₀, (squareLaw χ ψ K a T:Measure (Fin J→ℝ)).real sᶜ ≤ ε := by
  let P : MvPolynomial (Fin J) ℝ := ∑ i, MvPolynomial.X i ^ 2
  have hp (x : Fin J→ℝ) : MvPolynomial.eval x P = squareRadius x := by simp [squareRadius,P]
  have h:= (W2A2A3.window_polynomials χ hχ ψ K ha0 ha hk hc P).1
  simp only [hp] at h
  let M := energy K a * (∫ x : Fin J→ℝ, squareRadius x ∂W2GaussianProjection.std J) + 1
  obtain ⟨T₀,hT₀⟩ := eventually_atTop.1 (h.eventually_lt_const (show _ < M by dsimp [M]; linarith))
  refine ⟨T₀,fun ε hε => ?_⟩
  let R := 1+|M/ε|
  have hr : 1≤R := by dsimp [R]; linarith [abs_nonneg (M/ε)]
  have hpR : 0<R := by linarith
  refine ⟨Metric.closedBall 0 R,isCompact_closedBall _ _,fun T hT => (tail_markov χ ψ K a T hpR).trans ?_⟩
  have hM := hT₀ T hT
  rw [squareLaw_integral χ ψ K a T (f:=squareRadius) (continuous_finsetSum _ fun i _ => (continuous_apply i).pow 2)]
  apply (div_le_iff₀' (sq_pos_of_pos hpR)).2
  have hR : M/ε ≤ R^2 := by nlinarith [le_abs_self (M/ε),mul_nonneg (sub_nonneg.mpr hr) hpR.le,abs_nonneg (M/ε),show |M/ε|=R-1 by dsimp [R]; ring]
  exact hM.le.trans ((div_le_iff₀ hε).mp hR)


theorem polynomial_cont {J : ℕ} (P : MvPolynomial (Fin J) ℝ) :
    Continuous (fun x : Fin J→ℝ => MvPolynomial.eval x P) := by
  rw [show (fun x : Fin J→ℝ => MvPolynomial.eval x P) = fun x =>
      ∑ d ∈ P.support, P.coeff d * ∏ i, x i ^ d i by funext x; exact MvPolynomial.eval_eq' x P]
  exact continuous_finsetSum _ fun d _ => continuous_const.mul
    (continuous_finsetProd (f:=fun i (x:Fin J→ℝ) => x i ^ d i) Finset.univ fun i _ => (continuous_apply i).pow (d i))

theorem squareLaw_polynomials {q J : ℕ} [NeZero q] (χ : Fin J→DirichletCharacter ℂ q)
    (hχ : Function.Injective χ) (ψ : DirichletCharacter ℂ q) (K : ℝ→ℝ)
    {a : ℝ} (ha0 : 0<a) (ha : a<1) (hk : ContDiff ℝ 1 K) (hc : HasCompactSupport K)
    (P : MvPolynomial (Fin J) ℝ) :
    Tendsto (fun T => ∫ x, MvPolynomial.eval x P ∂(squareLaw χ ψ K a T:Measure (Fin J→ℝ))) atTop
      (𝓝 (energy K a * ∫ x, MvPolynomial.eval x P ∂W2GaussianProjection.std J)) := by
  simpa only [squareLaw_integral χ ψ K a _ (polynomial_cont P)] using
    (W2A2A3.window_polynomials χ hχ ψ K ha0 ha hk hc P).1

theorem squareLaw_projection {q J : ℕ} [NeZero q] (χ : Fin J→DirichletCharacter ℂ q)
    (hχ : Function.Injective χ) (ψ : DirichletCharacter ℂ q) (K : ℝ→ℝ)
    {a : ℝ} (ha0 : 0<a) (ha : a<1) (hk : ContDiff ℝ 1 K) (hc : HasCompactSupport K)
    (u : Fin J→ℝ) (r : ℕ) :
    Tendsto (fun T => ∫ x, W2Polarization.projection u x ^ r ∂(squareLaw χ ψ K a T:Measure (Fin J→ℝ))) atTop
      (𝓝 (energy K a * ∫ x, x^r ∂ProbabilityTheory.gaussianReal 0 (W2GaussianProjection.variance u))) := by
  let P : MvPolynomial (Fin J) ℝ := (∑ i, MvPolynomial.C (u i)*MvPolynomial.X i)^r
  have he (x : Fin J→ℝ) : MvPolynomial.eval x P = W2Polarization.projection u x ^ r := by
    simp only [P,map_pow,map_sum,map_mul,MvPolynomial.eval_C,MvPolynomial.eval_X,W2Polarization.projection]
  have h := squareLaw_polynomials χ hχ ψ K ha0 ha hk hc P
  simp only [he] at h
  rw [W2GaussianProjection.projection_moment u r] at h
  exact h

end W2Window
