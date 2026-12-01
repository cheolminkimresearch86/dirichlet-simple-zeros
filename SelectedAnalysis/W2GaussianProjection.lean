module

public import SelectedAnalysis.W2Polarization
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.BigOperators.Finsupp.Basic

@[expose] public section
set_option backward.isDefEq.respectTransparency false


noncomputable section
open MeasureTheory ProbabilityTheory W2Polarization
open scoped BigOperators NNReal
namespace W2GaussianProjection

def std (J : ℕ) : Measure (Fin J → ℝ) := Measure.pi fun _ => gaussianReal 0 1
instance (J : ℕ) : IsProbabilityMeasure (std J) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.pi fun _ : Fin J => gaussianReal 0 1))

def variance {J : ℕ} (u : Fin J → ℝ) : ℝ≥0 := ⟨∑ j, u j^2, Finset.sum_nonneg fun _ _ => sq_nonneg _⟩

theorem projection_cont {J : ℕ} (u : Fin J → ℝ) : Continuous (projection u) :=
  continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_apply i)

private theorem gaussian_product_integral {J : ℕ} (f : Fin J → ℝ → ℂ) :
    (∫ x, ∏ j, f j (x j) ∂std J) = ∏ j, ∫ x, f j x ∂gaussianReal 0 1 := by
  letI : MeasureSpace ℝ := ⟨gaussianReal 0 1⟩
  letI : IsProbabilityMeasure (volume : Measure ℝ) := inferInstanceAs (IsProbabilityMeasure (gaussianReal 0 1))
  exact integral_fintype_prod_eq_prod (E:=fun _ : Fin J => ℝ) f

/-- Every real projection of the finite product of standard normals is a centered
Gaussian. Its variance includes the zero vector and empty index family cases. -/
theorem projection_map {J : ℕ} (u : Fin J → ℝ) :
    (std J).map (projection u) = gaussianReal 0 (variance u) := by
  apply Measure.ext_of_charFun
  funext t
  have ch : Continuous (fun y : ℝ => Complex.exp ((t:ℂ)*(y:ℂ)*Complex.I)) :=
    Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)
  rw [charFun_apply_real,integral_map (projection_cont u).aemeasurable ch.aestronglyMeasurable,
    charFun_gaussianReal]
  have he (x : Fin J → ℝ) : Complex.exp ((t:ℂ)*(projection u x:ℝ)*Complex.I) =
      ∏ i, Complex.exp (((t*u i:ℝ):ℂ)*(x i:ℂ)*Complex.I) := by
    rw [←Complex.exp_sum]
    congr 1
    simp only [projection,Complex.ofReal_sum,Complex.ofReal_mul,Finset.mul_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    ring
  simp_rw [he]
  rw [gaussian_product_integral (fun (i : Fin J) (x : ℝ) => Complex.exp (((t*u i:ℝ):ℂ)*(x:ℂ)*Complex.I))]
  have hfactor (i : Fin J) : (∫ x : ℝ, Complex.exp (((t*u i:ℝ):ℂ)*(x:ℂ)*Complex.I) ∂gaussianReal 0 1) =
      Complex.exp (-((u i:ℂ)^2)*(t:ℂ)^2/2) := by
    rw [←charFun_apply_real,charFun_gaussianReal]
    congr 1
    push_cast
    ring
  simp_rw [hfactor]
  rw [←Complex.exp_sum]
  congr 1
  simp only [variance,NNReal.coe_mk,Complex.ofReal_sum,Complex.ofReal_pow,Complex.ofReal_zero,
    mul_zero,zero_mul,zero_sub,Finset.sum_div,←Finset.sum_mul,Finset.sum_neg_distrib]
  ring_nf
  rw [←Finset.sum_mul,←Finset.sum_mul]
  change _ = (t:ℂ)^2 * ((∑ i, u i^2 : ℝ):ℂ) * (-1/2)
  push_cast
  ring

theorem scalar_integrable (m : ℝ) (v : ℝ≥0) (r : ℕ) :
    Integrable (fun x : ℝ => x^r) (gaussianReal m v) := by
  have hnExp (t : ℝ) : Integrable (fun x : ℝ => Real.exp (t*x)) (gaussianReal m v) := by
    apply (mgf_pos_iff (X:=id)).mp
    rw [mgf_gaussianReal (μ:=m) (v:=v) ProbabilityTheory.HasLaw.id]
    exact Real.exp_pos _
  have hfull : integrableExpSet id (gaussianReal m v) = Set.univ := Set.eq_univ_of_forall hnExp
  exact integrable_pow_of_mem_interior_integrableExpSet (show 0 ∈ interior (integrableExpSet id (gaussianReal m v)) by simp [hfull]) r

theorem projection_integrable {J : ℕ} (u : Fin J → ℝ) (r : ℕ) :
    Integrable (fun x => (projection u x)^r) (std J) := by
  have hi := scalar_integrable 0 (variance u) r
  rw [←projection_map u] at hi
  exact hi.comp_aemeasurable (projection_cont u).aemeasurable

theorem projection_moment {J : ℕ} (u : Fin J → ℝ) (r : ℕ) :
    (∫ x, (projection u x)^r ∂std J) = ∫ y : ℝ, y^r ∂gaussianReal 0 (variance u) := by
  rw [←projection_map u,integral_map (projection_cont u).aemeasurable (by fun_prop)]

private theorem monomial_integrable {J : ℕ} (e : Fin J → ℕ) :
    Integrable (fun x : Fin J → ℝ => ∏ i, x i ^ e i) (std J) := by
  letI : MeasureSpace ℝ := ⟨gaussianReal 0 1⟩
  letI : IsProbabilityMeasure (volume : Measure ℝ) := inferInstanceAs (IsProbabilityMeasure (gaussianReal 0 1))
  exact Integrable.fintype_prod (fun i => scalar_integrable 0 1 (e i))

theorem polynomial_integrable {J : ℕ} (P : MvPolynomial (Fin J) ℝ) :
    Integrable (fun x => MvPolynomial.eval x P) (std J) := by
  have H (x : Fin J → ℝ) : MvPolynomial.eval x P =
      ∑ d ∈ P.support, P.coeff d * ∏ i, x i ^ d i := by
    conv_lhs => rw [P.as_sum]
    simp only [map_sum,MvPolynomial.eval_monomial]
    apply Finset.sum_congr rfl
    intro d _
    rw [d.prod_fintype _ (fun _ => pow_zero _)]
  simp_rw [H]
  exact integrable_finsetSum _ fun d _ => (monomial_integrable d).const_mul _

theorem ordered_integrable {J r : ℕ} (j : Fin r → Fin J) :
    Integrable (fun x : Fin J → ℝ => ∏ i, x (j i)) (std J) := by
  simpa only [map_prod,MvPolynomial.eval_X] using
    (polynomial_integrable (∏ i, MvPolynomial.X (j i) : MvPolynomial (Fin J) ℝ))

end W2GaussianProjection
