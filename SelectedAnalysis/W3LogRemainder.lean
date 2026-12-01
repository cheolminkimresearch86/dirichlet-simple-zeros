module

public import SelectedAnalysis.W3LogHorizontal
public import SelectedAnalysis.W3LogSelberg

@[expose] public section

noncomputable section
open MeasureTheory Filter Set W2Coeff W2Selection W2Mean W2Window SelectedEnergy.Analytic
open scoped Topology BigOperators
namespace W3Log

private def amplitude {q : ℕ} (χ : DirichletCharacter ℂ q) (T t : ℝ) (i : Fin (W2A6.N T)) :=
  let n := i.val+1
  taper (X T) n * ArithmeticFunction.vonMangoldt n *
    (χ n * osc (-freq i) t).re

private def logn {N : ℕ} (i : Fin N) : ℝ := Real.log (i.val+1 : ℕ)

/-- Full smoothed logarithmic-derivative polynomial in physical height t. -/
def derivativePolynomial {q : ℕ} (χ : DirichletCharacter ℂ q) (T t σ : ℝ) : ℝ :=
  ∑ i : Fin (W2A6.N T), (let n := i.val+1
    taper (X T) n * ArithmeticFunction.vonMangoldt n * (χ n * osc (-freq i) t).re) *
    Real.exp (-Real.log (i.val+1 : ℕ) * σ)

private def primitive {q : ℕ} (χ : DirichletCharacter ℂ q) (T t σ : ℝ) : ℝ :=
  ∑ i, amplitude χ T t i / logn i * Real.exp (-logn i * σ)

private theorem amp_zero {q : ℕ} (χ : DirichletCharacter ℂ q) (T t : ℝ) (i : Fin (W2A6.N T))
    (h : logn i = 0) : amplitude χ T t i = 0 := by
  by_cases hn : i.val+1=1
  · simp [amplitude,hn]
  · have hp : 1 < i.val+1 := by omega
    exact ((Real.log_pos (show (1:ℝ) < (i.val+1:ℕ) by exact_mod_cast hp)).ne' h).elim

private theorem primitive_deriv {q : ℕ} (χ : DirichletCharacter ℂ q) (T t σ : ℝ) :
    HasDerivAt (primitive χ T t) (-derivativePolynomial χ T t σ) σ := by
  unfold primitive derivativePolynomial
  rw [←Finset.sum_neg_distrib]
  apply HasDerivAt.fun_sum
  intro i _
  change HasDerivAt (fun y : ℝ => amplitude χ T t i / logn i * Real.exp (-logn i * y))
    (-(amplitude χ T t i * Real.exp (-logn i * σ))) σ
  have hd := ((((hasDerivAt_id σ).const_mul (-logn i)).exp).const_mul (amplitude χ T t i / logn i))
  by_cases h : logn i=0
  · simpa [h,amp_zero χ T t i h] using hd
  · simp only [id_eq,mul_one] at hd
    convert hd using 1
    field_simp [h] <;> ring

private theorem primitive_limit {q : ℕ} (χ : DirichletCharacter ℂ q) (T t : ℝ) :
    Tendsto (primitive χ T t) atTop (𝓝 0) := by
  have item (i : Fin (W2A6.N T)) :
      Tendsto (fun σ : ℝ => amplitude χ T t i / logn i * Real.exp (-logn i * σ)) atTop (𝓝 0) := by
    by_cases h : logn i=0
    · simp [h]
    have hp : 0<logn i := lt_of_le_of_ne (Real.log_nonneg (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le _))) (Ne.symm h)
    simpa using (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hp))).const_mul
      (amplitude χ T t i / logn i)
  unfold primitive
  simpa only [Finset.sum_const_zero] using tendsto_finsetSum (s:=Finset.univ) (fun i _ => item i)

private theorem primitive_at_shift {q : ℕ} (χ : DirichletCharacter ℂ q) (T v : ℝ) :
    primitive χ T (v/cT T) (1/2+1/Real.log (X T)) = selbergPoly χ T v := by
  unfold primitive selbergPoly dp
  rw [Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  dsimp [selbergCoeff,amplitude,logn]
  conv_rhs => rw [mul_assoc,Complex.re_ofReal_mul]
  rw [Real.rpow_def_of_pos (show (0:ℝ) < ((i.val+1:ℕ):ℝ) by positivity)]
  rw [show -(Real.log (i.val+1:ℕ)) * (1/2+1/Real.log (X T)) =
     Real.log (i.val+1:ℕ) * -(1/2+1/Real.log (X T)) by ring]
  ring

theorem derivativePolynomial_integral {q : ℕ} (χ : DirichletCharacter ℂ q) (T v : ℝ) :
    Tendsto (fun b : ℝ => ∫ σ in (1/2+1/Real.log (X T))..b, derivativePolynomial χ T (v/cT T) σ)
      atTop (𝓝 (selbergPoly χ T v)) := by
  let a : ℝ := 1/2+1/Real.log (X T)
  let t := v/cT T
  have hc : Continuous (derivativePolynomial χ T t) := continuous_finsetSum _ (fun i _ =>
    continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id)))
  have h := (tendsto_const_nhds (x:=primitive χ T t a)).sub (primitive_limit χ T t)
  rw [sub_zero,primitive_at_shift] at h
  apply h.congr
  intro b
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=primitive χ T t)
    (f':=fun σ => -derivativePolynomial χ T t σ)
    (a:=a) (b:=b) (fun x _ => primitive_deriv χ T t x) (hc.neg.intervalIntegrable _ _)
  rw [intervalIntegral.integral_neg] at e
  change selbergPoly χ T v - primitive χ T t b = ∫ σ in a..b, derivativePolynomial χ T t σ
  rw [show primitive χ T t a = selbergPoly χ T v from primitive_at_shift χ T v] at e
  linarith only [e]

/-- The finite truncations of the actual smoothed logarithmic-derivative discrepancy
converge to the signed shifted-line error, with fixed V3 taper and character. -/
theorem shifted_remainder_limit {q J : ℕ} [NeZero q] (d : Family q J) (grh : ComponentGRH d)
    (j : Fin J) {T : ℝ} (hx : 1<X T) (v : ℝ) :
    let a := 1/2+1/Real.log (X T)
    let t := v/cT T
    Tendsto (fun b : ℝ =>
      (∫ σ in a..b, -(deriv (d.χ j).LFunction (horizontal σ t) / (d.χ j).LFunction (horizontal σ t)).re) -
      ∫ σ in a..b, derivativePolynomial (d.χ j) T t σ)
      atTop (𝓝 (lineLog (d.χ j) a T v - selbergPoly (d.χ j) T v)) := by
  exact (horizontal_recovery d grh j (a:=1/2+1/Real.log (X T))
    (lt_add_of_pos_right _ (one_div_pos.mpr (Real.log_pos hx))) (v/cT T)).sub
      (derivativePolynomial_integral (d.χ j) T v)

end W3Log
