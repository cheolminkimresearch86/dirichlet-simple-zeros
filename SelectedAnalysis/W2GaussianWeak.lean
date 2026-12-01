module

public import SelectedAnalysis.W2TorusWeak
public import SelectedAnalysis.W2SquareLaw
public import SelectedAnalysis.W2GaussianChar

@[expose] public section

noncomputable section
open Set Filter MeasureTheory ProbabilityTheory W2TorusWeak W2Window W2Polarization
open scoped Topology BigOperators NNReal
namespace W2GaussianWeak

def standard (J : ℕ) : FiniteMeasure (X J) := ⟨W2GaussianProjection.std J, inferInstance⟩

theorem gaussian_integral {J : ℕ} (c : ℝ≥0) (f : X J→ℝ) :
    (∫ x,f x ∂((c • standard J : FiniteMeasure (X J)):Measure (X J))) = (c:ℝ)*(∫ x,f x ∂W2GaussianProjection.std J) := by
  rw [FiniteMeasure.toMeasure_smul,integral_smul_nnreal_measure]; rfl

def radPoly (J : ℕ) : MvPolynomial (Fin J) ℝ := ∑ i,MvPolynomial.X i^2

theorem eval_rad {J : ℕ} (x : X J) : MvPolynomial.eval x (radPoly J) = squareRadius x := by
  simp [radPoly,squareRadius]

def projPoly {J : ℕ} (u : X J) (n : ℕ) : MvPolynomial (Fin J) ℝ :=
  (∑ i, MvPolynomial.C (u i)*MvPolynomial.X i)^n

theorem eval_proj {J : ℕ} (u x : X J) (r : ℕ) :
    MvPolynomial.eval x (projPoly u r) = projection u x^r := by
  simp only [projPoly,map_pow,map_sum,map_mul,MvPolynomial.eval_C,MvPolynomial.eval_X,projection]

private theorem markov {J : ℕ} (m : FiniteMeasure (X J))
    (hi : Integrable squareRadius (m:Measure (X J))) {R : ℝ} (hR : 0<R) :
    (m:Measure (X J)).real (Metric.closedBall 0 R)ᶜ ≤
      (∫ x,squareRadius x ∂(m:Measure (X J)))/R^2 := by
  have h := mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun (x:X J) => Finset.sum_nonneg (fun i _ => sq_nonneg (x i)))
    hi (R^2)
  apply (measureReal_mono (outside_implies hR.le)).trans
  apply (le_div_iff₀ (sq_pos_of_pos hR)).2
  simpa only [squareRadius,mul_comm] using h

/-- Two-sided compact tails from the single quadratic test ∑xᵢ². -/
theorem compact_tails {J : ℕ} (ms : ℝ→FiniteMeasure (X J)) (m : FiniteMeasure (X J))
    (hi : ∀ T, Integrable squareRadius (ms T:Measure (X J)))
    (hi' : Integrable squareRadius (m:Measure (X J)))
    (hh : Tendsto (fun T => ∫ x, squareRadius x ∂(ms T:Measure (X J))) atTop
      (𝓝 (∫ x,squareRadius x ∂(m:Measure (X J))))) (ε : ℝ) (hε : 0<ε) :
    ∃ R>0, (∀ᶠ T : ℝ in atTop, (ms T:Measure (X J)).real (Metric.closedBall 0 R)ᶜ ≤ ε) ∧
      (m:Measure (X J)).real (Metric.closedBall 0 R)ᶜ ≤ ε := by
  let M := (∫ x,squareRadius x ∂(m:Measure (X J)))+1
  let R := 1+|M/ε|
  have hr : 1≤R := by dsimp [R]; linarith [abs_nonneg (M/ε)]
  have hpR : 0<R := by linarith
  have hR : M/ε ≤ R^2 := by
    nlinarith [le_abs_self (M/ε),mul_nonneg (sub_nonneg.mpr hr) hpR.le,abs_nonneg (M/ε),
      show |M/ε|=R-1 by dsimp [R]; ring]
  have ht : (∫ x,squareRadius x ∂(m:Measure (X J))) < M := by dsimp [M]; linarith
  have E (ν : FiniteMeasure (X J)) (hg : Integrable squareRadius (ν:Measure (X J)))
      (hb : (∫ x,squareRadius x ∂(ν:Measure (X J))) ≤ M) :
      (ν:Measure (X J)).real (Metric.closedBall 0 R)ᶜ ≤ ε :=
    (markov ν hg hpR).trans ((div_le_iff₀' (sq_pos_of_pos hpR)).2 (hb.trans ((div_le_iff₀ hε).mp hR)))
  exact ⟨R,hpR,(hh.eventually_le_const ht).mono (fun T hT => E (ms T) (hi T) hT), E m hi' ht.le⟩

/-- Every polynomial integral in a finite positive family converges to the
corresponding integral under a fixed multiple of standard Gaussian measure.
This implies full weak convergence, with no assumption about weak sublimits. -/
theorem weak_polynomials {J : ℕ} (ms : ℝ → FiniteMeasure (X J)) (c : ℝ≥0)
    (hi : ∀ T (P : MvPolynomial (Fin J) ℝ), Integrable (fun x => MvPolynomial.eval x P) (ms T:Measure (X J)))
    (hm : ∀ P : MvPolynomial (Fin J) ℝ, Tendsto (fun T => ∫ x, MvPolynomial.eval x P ∂(ms T:Measure (X J)))
      atTop (𝓝 ((c:ℝ)*(∫ x, MvPolynomial.eval x P ∂W2GaussianProjection.std J)))) :
    Tendsto ms atTop (𝓝 (c • standard J)) := by
  let m := c • standard J
  have hi' (P : MvPolynomial (Fin J) ℝ) : Integrable (fun x => MvPolynomial.eval x P) (m:Measure (X J)) := by
    change Integrable _ (c • W2GaussianProjection.std J)
    exact (W2GaussianProjection.polynomial_integrable P).smul_measure_nnreal
  have hm' (P : MvPolynomial (Fin J) ℝ) : Tendsto (fun T => ∫ x, MvPolynomial.eval x P ∂(ms T:Measure (X J)))
      atTop (𝓝 (∫ x, MvPolynomial.eval x P ∂(m:Measure (X J)))) := by dsimp only [m]; rw [gaussian_integral]; exact hm P
  apply weak_of_char ms m
  · intro u
    apply W2Characteristic.gaussian_directions ms c u
    · intro T n; simpa only [eval_proj] using hi T (projPoly u n)
    · intro n
      simpa only [eval_proj,W2GaussianProjection.projection_moment] using hm (projPoly u n)
  · apply compact_tails ms m
    · intro T; simpa only [eval_rad] using hi T (radPoly J)
    · simpa only [eval_rad] using hi' (radPoly J)
    · simpa only [eval_rad] using hm' (radPoly J)

theorem square_weak {q J : ℕ} [NeZero q] (χ : Fin J→DirichletCharacter ℂ q)
    (hχ : Function.Injective χ) (ψ : DirichletCharacter ℂ q) (K : ℝ→ℝ)
    {a : ℝ} (ha0 : 0<a) (ha : a<1) (hk : ContDiff ℝ 1 K) (hc : HasCompactSupport K) :
    Tendsto (squareLaw χ ψ K a) atTop (𝓝 ((Real.toNNReal (energy K a)) • standard J)) := by
  have he : 0 ≤ energy K a := ge_of_tendsto' (square_mass ψ K hk hc ha0 ha) (fun _ => integral_nonneg fun _ => sq_nonneg _)
  apply weak_polynomials
  · intro T P
    exact squareLaw_integrable χ ψ K a T (polynomial_cont P)
  · intro P
    simpa only [Real.coe_toNNReal _ he] using squareLaw_polynomials χ hχ ψ K ha0 ha hk hc P

end W2GaussianWeak
