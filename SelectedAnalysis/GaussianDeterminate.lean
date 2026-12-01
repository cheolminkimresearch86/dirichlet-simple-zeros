module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.Probability.Distributions.Gaussian.Real
public import SelectedAnalysis.MomentIdentification

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal

namespace SelectedEnergy.MomentIdentification

private theorem lintegral_cosh_eq {μ ν : Measure ℝ}
    (hm : ∀ n : ℕ, Integrable (fun x : ℝ => x^n) μ)
    (hn : ∀ n : ℕ, Integrable (fun x : ℝ => x^n) ν)
    (he : ∀ n : ℕ, (∫ x : ℝ, x ^ n ∂μ) = ∫ x : ℝ, x ^ n ∂ν) (t : ℝ) :
    (∫⁻ x, ENNReal.ofReal (Real.cosh (t*x)) ∂μ) =
    ∫⁻ x, ENNReal.ofReal (Real.cosh (t*x)) ∂ν := by
  let a (n : ℕ) := t^(2*n) / ((2*n).factorial : ℝ)
  let g (n : ℕ) (x : ℝ) := a n * x^(2*n)
  have hg (n : ℕ) (x : ℝ) : 0 ≤ g n x := by
    dsimp [g,a]; simp only [pow_mul]; positivity
  have hs (x : ℝ) : HasSum (fun n : ℕ => g n x) (Real.cosh (t*x)) := by
    simpa only [g, a, mul_pow, div_mul_eq_mul_div, mul_div_assoc, mul_comm, mul_left_comm,
      mul_assoc, div_eq_mul_inv] using Real.hasSum_cosh (t*x)
  have hex (x : ℝ) : ENNReal.ofReal (Real.cosh (t*x)) = ∑' n, ENNReal.ofReal (g n x) := by
    rw [← (hs x).tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun n => hg n x) (hs x).summable]
  simp_rw [hex]
  have hmeas (n : ℕ) : Measurable (fun x => ENNReal.ofReal (g n x)) := by dsimp [g]; fun_prop
  rw [lintegral_tsum (fun n => (hmeas n).aemeasurable), lintegral_tsum (fun n => (hmeas n).aemeasurable)]
  congr 1
  funext n
  rw [← ofReal_integral_eq_lintegral_ofReal ((hm _).const_mul (a n)) (ae_of_all _ (hg n)),
      ← ofReal_integral_eq_lintegral_ofReal ((hn _).const_mul (a n)) (ae_of_all _ (hg n))]
  simp only [integral_const_mul, he]

/-- Gaussian moment determinacy in dimension one. No exponential integrability
of the unknown law is assumed: Tonelli applied to the nonnegative series for
cosh transfers it from the Gaussian. -/
theorem gaussian_determined_by_moments {μ : Measure ℝ} [IsFiniteMeasure μ]
    (m : ℝ) (v : NNReal) (hm : ∀ n : ℕ, Integrable (fun x : ℝ => x^n) μ)
    (he : ∀ n : ℕ, (∫ x : ℝ, x ^ n ∂μ) = ∫ x : ℝ, x ^ n ∂(gaussianReal m v)) :
    μ = gaussianReal m v := by
  let ν := gaussianReal m v
  have hnExp (t : ℝ) : Integrable (fun x : ℝ => Real.exp (t*x)) ν := by
    have hpos : 0 < mgf id ν t := by
      rw [mgf_gaussianReal (μ := m) (v := v) ProbabilityTheory.HasLaw.id]
      exact Real.exp_pos _
    exact mgf_pos_iff.mp hpos
  have hfull : integrableExpSet id ν = univ := Set.eq_univ_of_forall hnExp
  have hn0 : 0 ∈ interior (integrableExpSet id ν) := by simp [hfull]
  have hn (n : ℕ) : Integrable (fun x : ℝ => x^n) ν := integrable_pow_of_mem_interior_integrableExpSet hn0 n
  have hc (t : ℝ) : Integrable (fun x : ℝ => Real.cosh (t*x)) ν := by
    simpa only [Real.cosh_eq, neg_mul, Pi.add_apply] using ((hnExp t).add (hnExp (-t))).div_const 2
  have hmExp (t : ℝ) : Integrable (fun x : ℝ => Real.exp (t*x)) μ := by
    have hmeas : AEStronglyMeasurable (fun x : ℝ => Real.cosh (t*x)) μ := (Real.continuous_cosh.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
    have hnmeas : AEStronglyMeasurable (fun x : ℝ => Real.cosh (t*x)) ν := (Real.continuous_cosh.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
    have ip : Integrable (fun x : ℝ => Real.cosh (t*x)) μ := by
      apply (lintegral_ofReal_ne_top_iff_integrable hmeas (ae_of_all _ fun x => (Real.cosh_pos _).le)).mp
      rw [lintegral_cosh_eq hm hn he]
      exact (lintegral_ofReal_ne_top_iff_integrable hnmeas (ae_of_all _ fun x => (Real.cosh_pos _).le)).mpr (hc t)
    apply (ip.const_mul 2).mono' (Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
    apply ae_of_all
    intro x
    change ‖Real.exp (t*x)‖ ≤ 2 * Real.cosh (t*x)
    simp only [Real.norm_eq_abs, Real.abs_exp, Real.cosh_eq]
    linarith [Real.exp_pos (-(t*x))]
  apply measure_eq_of_moments _ hn0 he
  have hfull' : integrableExpSet id μ = univ := Set.eq_univ_of_forall hmExp
  simp [hfull']

end SelectedEnergy.MomentIdentification

#print axioms SelectedEnergy.MomentIdentification.gaussian_determined_by_moments
