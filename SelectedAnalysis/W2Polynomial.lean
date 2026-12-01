module

public import SelectedAnalysis.W2MomentsActual
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

@[expose] public section

noncomputable section
open scoped Topology BigOperators
open Finset Filter MeasureTheory
namespace W2Polynomial
open W2Moments W2Mean

/-- A multiindex is enumerated with exactly its indicated repetitions. -/
def labels {J : ℕ} (d : Fin J →₀ ℕ) (i : Fin (Fintype.card (Σ k,Fin (d k)))) : Fin J :=
  ((Fintype.equivFin (Σ k,Fin (d k))).symm i).1

theorem monomial_eq_word {J : ℕ} (d : Fin J →₀ ℕ) (x : Fin J → ℝ) :
    (∏ k, x k ^ d k) = ∏ i,x (labels d i) := by
  classical
  have h := (Fintype.equivFin (Σ k,Fin (d k))).symm.prod_comp (fun k => x k.1)
  simpa [labels,Fintype.prod_sigma] using h.symm

/-- The Gaussian expectation is obtained by applying the *same* polynomial
to the limiting vector, including real coefficients of either sign. -/
theorem polynomial_of_words {J : ℕ} (U : ℝ → ℝ → Fin J → ℝ)
    (D : ℝ → ℝ → ℂ) (μ : Measure (Fin J→ℝ)) (C : ℂ)
    (hU : ∀ T j, Continuous (fun t => U T t j)) (hD : ∀ T, Continuous (D T))
    (hI : ∀ {r : ℕ} (j : Fin r→Fin J), Integrable (fun x : Fin J→ℝ => ∏ i,x (j i)) μ)
    (h : ∀ {r : ℕ} (j : Fin r → Fin J), Tendsto
      (fun T => avg T T (fun t => ((∏ i,U T t (j i) : ℝ) : ℂ)*D T t)) atTop
      (𝓝 (C*((∫ x : Fin J→ℝ, ∏ i,x (j i) ∂μ : ℝ):ℂ))))
    (P : MvPolynomial (Fin J) ℝ) :
    Tendsto (fun T => avg T T (fun t => (MvPolynomial.eval (U T t) P : ℂ)* D T t)) atTop
      (𝓝 (C*((∫ x : Fin J→ℝ, MvPolynomial.eval x P ∂μ : ℝ):ℂ))) := by
  classical
  have hex (x : Fin J→ℝ) : MvPolynomial.eval x P =
      ∑ d ∈ P.support, P.coeff d * ∏ i,x (labels d i) := by
    simp_rw [MvPolynomial.eval_eq',monomial_eq_word]
  let f := fun (d : Fin J →₀ ℕ) (T t : ℝ) => ((∏ i,U T t (labels d i):ℝ):ℂ)*D T t
  have hc (d) (T) : Continuous (f d T) :=
    (Complex.continuous_ofReal.comp (continuous_finsetProd _ (fun i _ => hU T (labels d i)))).mul (hD T)
  have hs (T : ℝ) : avg T T (fun t => (MvPolynomial.eval (U T t) P : ℂ)* D T t) =
      ∑ d ∈ P.support, (↑(P.coeff d : ℝ) : ℂ) * avg T T (f d T) := by
    have point (t : ℝ) : (MvPolynomial.eval (U T t) P:ℂ)* D T t =
        ∑ d ∈ P.support, (↑(P.coeff d : ℝ) : ℂ) * f d T t := by
      rw [hex,Complex.ofReal_sum,Finset.sum_mul]
      apply sum_congr rfl
      intro d _
      simp [f,mul_assoc]
    simp_rw [point]
    unfold avg
    rw [intervalIntegral.integral_finsetSum (s:=P.support) (f:=fun d t => (P.coeff d : ℂ)*f d T t) (fun d _ => ((continuous_const (y:=(P.coeff d : ℂ))).mul (hc d T)).intervalIntegrable _ _),
      Finset.mul_sum]
    apply sum_congr rfl
    intro d _
    rw [intervalIntegral.integral_const_mul]
    ring
  have htarg : (∫ x : Fin J→ℝ,MvPolynomial.eval x P ∂μ) =
      ∑ d ∈ P.support,P.coeff d * (∫ x : Fin J→ℝ,∏ i,x (labels d i) ∂μ) := by
    simp_rw [hex]
    rw [integral_finsetSum _ (fun d _ => (hI (labels d)).const_mul _)]
    simp only [integral_const_mul]
  simp_rw [hs,htarg,Complex.ofReal_sum,Finset.mul_sum]
  apply tendsto_finsetSum
  intro d _
  simpa only [Complex.ofReal_mul,mul_left_comm] using (h (labels d)).const_mul (↑(P.coeff d : ℝ) : ℂ)

end W2Polynomial
