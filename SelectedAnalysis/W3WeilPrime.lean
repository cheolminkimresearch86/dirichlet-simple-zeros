module

public import SelectedAnalysis.W2ExplicitBridge

@[expose] public section

noncomputable section
open Real Complex Filter MeasureTheory
open scoped ComplexConjugate BigOperators Topology
namespace W3WeilPrime
open W2Coeff W2Mean W2Calls W2FourierActual W2ExplicitBridge

/-- The compact-frequency test in the convention ∫ k(u) exp(i z u) du. -/
def test (K : ℝ → ℝ) (T v u : ℝ) : ℂ :=
  (Real.log T : ℂ)⁻¹ * transform K (u / Real.log T) *
    Complex.exp (-Complex.I * (u : ℂ) * ((v / cT T : ℝ) : ℂ))

/-- Both signs of the arithmetic side, before truncating or taking real parts. -/
def term {q : ℕ} (χ : DirichletCharacter ℂ q) (k : ℝ → ℂ) (n : ℕ) : ℂ :=
  ((ArithmeticFunction.vonMangoldt n / Real.sqrt n : ℝ) : ℂ) *
    (χ n * k (Real.log n) + conj (χ n) * k (-Real.log n))

private theorem transform_neg {K : ℝ → ℝ} (he : Function.Even K) (u : ℝ) :
    transform K (-u) = transform K u := by
  unfold transform
  rw [← Real.fourierInv_eq_fourier_neg, Real.fourierInv_eq_fourier_comp_neg]
  change FourierTransform.fourier (fun x : ℝ => (K (-x) : ℂ)) u = _
  have fn : (fun x : ℝ => (K (-x) : ℂ)) = (fun x : ℝ => (K x : ℂ)) := funext (fun x => congrArg Complex.ofReal (he x))
  rw [fn]

theorem test_neg {K : ℝ → ℝ} (he : Function.Even K) (T v u : ℝ) :
    test K T v (-u) = conj (test K T v u) := by
  simp only [test, neg_div, transform_neg he, ← real_of_even K he, map_mul, map_inv₀,
    Complex.conj_ofReal, ← Complex.exp_conj, map_neg, Complex.conj_I, Complex.ofReal_neg, neg_neg]
  ring_nf

private def wave {q : ℕ} (χ : DirichletCharacter ℂ q) (K : ℝ → ℝ) (T v : ℝ) (n : ℕ) : ℂ :=
  (((ArithmeticFunction.vonMangoldt n * fourierWeight K (Real.log n / Real.log T)) /
    (Real.sqrt n * Real.log T) : ℝ) : ℂ) * χ n * osc (-Real.log n) (v / cT T)

private theorem term_pair {q : ℕ} (χ : DirichletCharacter ℂ q) {K : ℝ → ℝ}
    (he : Function.Even K) (T v : ℝ) (n : ℕ) :
    term χ (test K T v) n = wave χ K T v n + conj (wave χ K T v n) := by
  rw [term, test_neg he]
  unfold wave test osc
  rw [← real_of_even K he]
  push_cast
  simp only [map_mul, map_div₀, Complex.conj_ofReal, ← Complex.exp_conj, map_neg,
    Complex.conj_I, neg_neg, map_inv₀]
  push_cast
  ring_nf

private theorem vanishes_above {q : ℕ} (χ : DirichletCharacter ℂ q) {K : ℝ → ℝ}
    (he : Function.Even K) {a T : ℝ} (hT : 1 < T)
    (hs : tsupport (transform K) ⊆ Set.Ioo (-a) a) (v : ℝ) {n : ℕ}
    (hn : W2Moments.length a T < n) : term χ (test K T v) n = 0 := by
  have hpos : 0 < T := zero_lt_one.trans hT
  have hnr : T^a < (n:ℝ) := (Nat.floor_lt (Real.rpow_nonneg hpos.le _)).mp hn
  have hp := Real.rpow_pos_of_pos hpos a
  have hlog := (Real.rpow_lt_iff_lt_log hpos (hp.trans hnr)).mp hnr
  have hu : a < Real.log n / Real.log T := (lt_div_iff₀ (Real.log_pos hT)).mpr hlog
  have hz : transform K (Real.log n / Real.log T) = 0 := by
    by_contra h
    exact (not_lt_of_ge hu.le) (hs (subset_tsupport _ h)).2
  rw [term,test_neg he]
  simp [test,hz]

/-- Exact arithmetic side of the all-signed-zeros formula, including the
conjugate character and the n=0 convention of Mathlib's tsum. -/
theorem signed_prime_sum {q : ℕ} (χ : DirichletCharacter ℂ q) {K : ℝ → ℝ}
    (he : Function.Even K) {a T : ℝ} (hT : 1 < T)
    (hs : tsupport (transform K) ⊆ Set.Ioo (-a) a) (v : ℝ) :
    (∑' n : ℕ, term χ (test K T v) n) =
      ((2 * (dp (allCoeff χ (fourierWeight K) a T) (v / cT T)).re : ℝ) : ℂ) := by
  let N := W2Moments.length a T
  rw [tsum_eq_sum (s := Finset.range (N+1)) (fun n hn =>
    vanishes_above χ he hT hs v (by simpa [N] using hn))]
  rw [Finset.sum_range_succ', show term χ (test K T v) 0 = 0 by simp [term], add_zero]
  simp_rw [term_pair χ he]
  rw [Finset.sum_add_distrib, ← map_sum]
  have hw : (∑ n ∈ Finset.range N, wave χ K T v (n+1)) =
      dp (allCoeff χ (fourierWeight K) a T) (v / cT T) := by
    unfold dp
    rw [← Fin.sum_univ_eq_sum_range (fun n => wave χ K T v (n+1)) N]
    simp [wave, allCoeff, freq, N]
  rw [hw, Complex.add_conj]

theorem fullD_from_literature_prime {q : ℕ} (χ : DirichletCharacter ℂ q) {K : ℝ → ℝ}
    (he : Function.Even K) {a T : ℝ} (hT : 1 < T)
    (hs : tsupport (transform K) ⊆ Set.Ioo (-a) a) (v : ℝ) :
    fullD χ (fourierWeight K) a T v =
      fourierWeight K 0 - (∑' n, term χ (test K T v) n).re := by
  rw [signed_prime_sum χ he hT hs,Complex.ofReal_re]
  rfl

end W3WeilPrime
