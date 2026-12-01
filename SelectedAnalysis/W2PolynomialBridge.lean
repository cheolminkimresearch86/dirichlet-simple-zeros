module

public import SelectedAnalysis.W2Polynomial
public import SelectedAnalysis.W2MomentBoth
public import SelectedAnalysis.W2FourierActual
public import SelectedAnalysis.W2ShortDerivative

@[expose] public section

noncomputable section
open scoped Topology BigOperators
open Finset Filter MeasureTheory
namespace W2Polynomial
open W2Moments W2Mean

def timeU {q J : ℕ} (χ : Fin J→DirichletCharacter ℂ q) (T t : ℝ) (j : Fin J) : ℝ :=
  (dp (shortC (χ j) T) t).re

def heightU {q J : ℕ} (χ : Fin J→DirichletCharacter ℂ q) (T v : ℝ) (j : Fin J) : ℝ :=
  W2Coeff.shortU (χ j) T (W2Scales.X T) ⌊(W2Scales.X T)^2⌋₊ v

def varianceConstant (K : ℝ→ℝ) (a : ℝ) : ℂ :=
  (K 0:ℂ)^2 + 2*((∫ u in (0:ℝ)..a,u*K u^2 : ℝ):ℂ)

private theorem contD {q : ℕ} (ψ : DirichletCharacter ℂ q) (K : ℝ→ℝ) (a T : ℝ) :
    Continuous (Dpoly (K 0) (longCoeff ψ K a T)) := by
  exact (continuous_const.sub (dp_cont _)).sub (dp_cont _).star

private theorem wrd {q J r : ℕ} (χ : Fin J→DirichletCharacter ℂ q) (j : Fin r→Fin J) (T t : ℝ) :
    ((∏ i,timeU χ T t (j i):ℝ):ℂ) = Umon (fun i => χ (j i)) T t := by
  simp [timeU,Umon]

/-- The two weights use different arithmetic estimates. Both limits reduce
to the same *unweighted* joint moment bound, plus integrability under the target law. -/
theorem mixed_polynomials_of_short {q J : ℕ} [NeZero q]
    (χ : Fin J→DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ q)
    (K : ℝ→ℝ) {a : ℝ} (ha0 : 0<a) (ha : a<1) (hk : ContDiff ℝ 1 K) (hc : HasCompactSupport K)
    (μ : Measure (Fin J→ℝ))
    (hI : ∀ {r : ℕ} (j : Fin r→Fin J), Integrable (fun x : Fin J→ℝ => ∏ i,x (j i)) μ)
    (h : ∀ {r : ℕ} (j : Fin r → Fin J), Tendsto (fun T => avg T T (Umon (fun i => χ (j i)) T))
      atTop (𝓝 ((∫ x : Fin J→ℝ, ∏ i,x (j i) ∂μ : ℝ):ℂ)))
    (P : MvPolynomial (Fin J) ℝ) :
    Tendsto (fun T => avg T T (fun t => (MvPolynomial.eval (timeU χ T t) P:ℂ)*
        Dpoly (K 0) (longCoeff ψ K a T) t^2)) atTop
      (𝓝 (varianceConstant K a*((∫ x : Fin J→ℝ,MvPolynomial.eval x P ∂μ:ℝ):ℂ))) ∧
    Tendsto (fun T => avg T T (fun t => (MvPolynomial.eval (timeU χ T t) P:ℂ)*
        Dpoly (K 0) (longCoeff ψ K a T) t)) atTop
      (𝓝 ((K 0:ℂ)*((∫ x : Fin J→ℝ,MvPolynomial.eval x P ∂μ:ℝ):ℂ))) := by
  have hU (T j) : Continuous (fun t => timeU χ T t j) := Complex.continuous_re.comp (dp_cont _)
  have hv : Tendsto (fun T : ℝ => (longVariance ψ K a T:ℂ)) atTop
      (𝓝 ((∫ u in (0:ℝ)..a,u*K u^2:ℝ):ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp (W2Variance.long_variance ψ K hk hc ha0)
  have hC := (tendsto_const_nhds (x:=(K 0:ℂ)^2)).add (hv.const_mul (2:ℂ))
  constructor
  · apply polynomial_of_words _ _ μ _ hU (fun T => (contD ψ K a T).pow 2) hI _ P
    intro r j
    have hh := (A2_monomial_remainder (fun i => χ (j i)) ψ ha0.le ha hk.continuous.continuousOn).add
      ((h j).mul hC)
    simpa only [Pi.pow_apply,wrd,sub_add_cancel,zero_add,varianceConstant,mul_comm
      (↑(∫ x : Fin J→ℝ,∏ i,x (j i) ∂μ:ℝ):ℂ)] using hh
  · apply polynomial_of_words _ _ μ _ hU (contD ψ K a) hI _ P
    intro r j
    have hh := (A3_monomial_remainder (fun i => χ (j i)) ψ ha hk.continuous.continuousOn).add
      ((h j).const_mul (K 0:ℂ))
    simpa only [wrd,sub_add_cancel,zero_add] using hh

/-- Exact v=c_T t rescaling for the true short and long polynomials. -/
theorem normalized_time {q J : ℕ} (χ : Fin J → DirichletCharacter ℂ q)
    (ψ : DirichletCharacter ℂ q) (K : ℝ→ℝ) (a : ℝ) (r : ℕ) (P : MvPolynomial (Fin J) ℝ) :
    ∀ᶠ T : ℝ in atTop,
    heightAvg T (fun v => (MvPolynomial.eval (heightU χ T v) P:ℂ)*heightD ψ K a T v^r) =
    avg T T (fun t => (MvPolynomial.eval (timeU χ T t) P:ℂ)*Dpoly (K 0) (longCoeff ψ K a T) t^r) := by
  filter_upwards [eventually_gt_atTop (1:ℝ)] with T hT
  exact avg_rescale _ _ _ (div_pos (Real.log_pos hT) (mul_pos (by norm_num) Real.pi_pos)).ne'
    (fun t => (MvPolynomial.eval (timeU χ T t) P:ℂ)*Dpoly (K 0) (longCoeff ψ K a T) t^r)

end W2Polynomial
