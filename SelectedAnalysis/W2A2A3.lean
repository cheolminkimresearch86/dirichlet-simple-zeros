module

public import SelectedAnalysis.W2PolynomialBridge
public import SelectedAnalysis.W2ShortGaussian
public import SelectedAnalysis.W2WindowMeasure

public section

noncomputable section
open Filter MeasureTheory W2Calls W2Moments W2Polynomial W2Window W2FourierActual
open scoped BigOperators Topology
namespace W2A2A3

/-- Physical-height averages of the actual V3 short vector and the long
prime polynomial for all fixed multivariate real polynomials. -/
theorem time_polynomials {q J : ℕ} [NeZero q]
    (χ : Fin J → DirichletCharacter ℂ q) (hχ : Function.Injective χ) (ψ : DirichletCharacter ℂ q)
    (K : ℝ→ℝ) {a : ℝ} (ha0 : 0<a) (ha : a<1) (hk : ContDiff ℝ 1 K) (hc : HasCompactSupport K)
    (P : MvPolynomial (Fin J) ℝ) :
    Tendsto (fun T => avg T T (fun t => (MvPolynomial.eval (timeU χ T t) P:ℂ)*
        Dpoly (K 0) (longCoeff ψ K a T) t^2)) atTop
      (𝓝 (varianceConstant K a*((∫ x : Fin J→ℝ,MvPolynomial.eval x P ∂W2GaussianProjection.std J:ℝ):ℂ))) ∧
    Tendsto (fun T => avg T T (fun t => (MvPolynomial.eval (timeU χ T t) P:ℂ)*
        Dpoly (K 0) (longCoeff ψ K a T) t)) atTop
      (𝓝 ((K 0:ℂ)*((∫ x : Fin J→ℝ,MvPolynomial.eval x P ∂W2GaussianProjection.std J:ℝ):ℂ))) :=
  mixed_polynomials_of_short χ ψ K ha0 ha hk hc _ (fun j => W2GaussianProjection.ordered_integrable j)
    (fun j => SelectedEnergy.Covariance.short_time_joint_gaussian χ hχ j) P

private theorem window_rescale {q J : ℕ} (χ : Fin J → DirichletCharacter ℂ q)
    (ψ : DirichletCharacter ℂ q) (K : ℝ→ℝ) (a : ℝ) (r : ℕ) (P : MvPolynomial (Fin J) ℝ) :
    ∀ᶠ T : ℝ in atTop,
    ((∫ v, MvPolynomial.eval (heightU χ T v) P*(D ψ K a T v)^r ∂mu T : ℝ):ℂ) =
    avg T T (fun t => (MvPolynomial.eval (timeU χ T t) P:ℂ)*Dpoly (K 0) (longCoeff ψ K a T) t^r) := by
  filter_upwards [eventually_gt_atTop (1:ℝ),normalized_time χ ψ K a r P] with T hT ht
  rw [←heightAvg_real_eq_integral hT]
  simpa only [Complex.ofReal_mul,Complex.ofReal_pow,coe_D] using ht

/-- Both averages are actual real Bochner integrals against the normalized
height-window probability. No moment or approximation input is supplied. -/
theorem window_polynomials {q J : ℕ} [NeZero q]
    (χ : Fin J → DirichletCharacter ℂ q) (hχ : Function.Injective χ) (ψ : DirichletCharacter ℂ q)
    (K : ℝ→ℝ) {a : ℝ} (ha0 : 0<a) (ha : a<1) (hk : ContDiff ℝ 1 K) (hc : HasCompactSupport K)
    (P : MvPolynomial (Fin J) ℝ) :
    Tendsto (fun T => ∫ v, MvPolynomial.eval (heightU χ T v) P * D ψ K a T v^2 ∂mu T) atTop
      (𝓝 (energy K a*(∫ x : Fin J→ℝ,MvPolynomial.eval x P ∂W2GaussianProjection.std J))) ∧
    Tendsto (fun T => ∫ v, MvPolynomial.eval (heightU χ T v) P * D ψ K a T v ∂mu T) atTop
      (𝓝 (K 0*(∫ x : Fin J→ℝ,MvPolynomial.eval x P ∂W2GaussianProjection.std J))) := by
  have h := time_polynomials χ hχ ψ K ha0 ha hk hc P
  have e : (energy K a:ℂ) = varianceConstant K a := by
    simp only [energy,varianceConstant,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_pow,
      Complex.ofReal_ofNat]
  constructor
  · have hg := h.1.congr' ((window_rescale χ ψ K a 2 P).mono fun _ h => h.symm)
    rw [←e,←Complex.ofReal_mul] at hg
    simpa only [Function.comp_def,Complex.ofReal_re] using Complex.continuous_re.continuousAt.tendsto.comp hg
  · have he := window_rescale χ ψ K a 1 P
    simp only [pow_one] at he
    have hg := h.2.congr' (he.mono fun _ h => h.symm)
    rw [←Complex.ofReal_mul] at hg
    simpa only [Function.comp_def,Complex.ofReal_re] using Complex.continuous_re.continuousAt.tendsto.comp hg

/-- A2 and A3 for the original even real Schwartz test, with its *actual*
Fourier transform, bandlimit, centered iid standard Gaussian and true window law.
The long field here is D_poly, exactly as in A2 and A3. -/
theorem A2_A3 {q J : ℕ} [NeZero q]
    (χ : Fin J → DirichletCharacter ℂ q) (hχ : Function.Injective χ) (j : Fin J)
    (K : SchwartzMap ℝ ℝ) (he : Function.Even (K : ℝ→ℝ)) {a : ℝ} (ha0 : 0<a) (ha : a<1)
    (hs : tsupport (transform K) ⊆ Set.Ioo (-a) a) (P : MvPolynomial (Fin J) ℝ) :
    let U := heightU χ
    let d := D (χ j) (fourierWeight K) a
    let d₀ := (transform K 0).re
    let vK := ∫ u in (0:ℝ)..a,u*‖transform K u‖^2
    let EP := ∫ x : Fin J→ℝ,MvPolynomial.eval x P ∂W2GaussianProjection.std J
    Tendsto (fun T => ∫ v,MvPolynomial.eval (U T v) P*(d T v)^2 ∂mu T) atTop (𝓝 ((d₀^2+2*vK)*EP)) ∧
    Tendsto (fun T => ∫ v,MvPolynomial.eval (U T v) P*d T v ∂mu T) atTop (𝓝 (d₀*EP)) := by
  have h := window_polynomials χ hχ (χ j) (fourierWeight K) ha0 ha (smooth_transform K) (compact_weight hs) P
  simpa only [←real_of_even K he,Complex.norm_real,Real.norm_eq_abs,sq_abs,Complex.ofReal_re,energy]
    using h

end W2A2A3
