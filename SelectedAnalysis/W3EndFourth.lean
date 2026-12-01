module

public import SelectedAnalysis.W3EndFourthArithmetic

public section

noncomputable section
open Finset ArithmeticFunction Filter MeasureTheory W2Fourth W2ProductMean W2Calls W2Coeff
open W2Mean W2Moments W2ExplicitBridge SelectedEnergy.Mertens
open scoped ArithmeticFunction BigOperators
namespace W3EndFourth
open W3EndMajorant

private theorem residual_single {q : ℕ} (χ : DirichletCharacter ℂ q) {T : ℝ}
    (hT : 1<T) (i : Fin (length (1/4) T)) :
    ‖allCoeff χ (fourierWeight H) (1/4) T i -
      pad (length (1/4) T) (primeSet (length (1/4) T))
        (longAt χ (fourierWeight H) T 0) i‖ ≤
      ((∫x:ℝ, |H x|)/Real.log T) * compositeWeight (i.val+1) := by
  let n := i.val+1
  let N := length (1/4) T
  have hi : n≤N := i.isLt
  have np : 0<(n:ℝ) := by exact_mod_cast Nat.succ_pos i.val
  have hlog := Real.log_pos hT
  have he : n ∈ primeSet N ↔ n.Prime := by simp [primeSet, mem_range_succ_iff,hi]
  change ‖((Λ n * fourierWeight H (Real.log n / Real.log T) /
    (Real.sqrt n * Real.log T) : ℝ):ℂ)*χ n -
    (if n ∈ primeSet N then longAt χ (fourierWeight H) T 0 n else 0)‖ ≤ _
  by_cases hp : n.Prime
  · rw [if_pos (he.mpr hp),longAt,if_pos ⟨hp,np⟩,vonMangoldt_apply_prime hp]
    simp [compositeWeight,show (i.val+1).Prime from hp]
  · rw [if_neg (fun h => hp (he.mp h)),sub_zero,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    rw [abs_div,abs_mul,abs_of_nonneg (vonMangoldt_nonneg (n:=n)),
      abs_of_pos (mul_pos (Real.sqrt_pos.mpr np) hlog)]
    have h0 := div_nonneg (mul_nonneg (vonMangoldt_nonneg (n:=n)) (abs_nonneg (fourierWeight H (Real.log n / Real.log T))))
      (mul_nonneg (Real.sqrt_nonneg n) hlog.le)
    apply (mul_le_of_le_one_right h0 (χ.norm_le_one (n:ZMod q))).trans
    change _ ≤ _ * compositeWeight n
    rw [compositeWeight,if_neg hp]
    calc
      _ ≤ (Λ n * (∫x:ℝ, |H x|)) / (Real.sqrt n * Real.log T) :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (fourier_bound H _) vonMangoldt_nonneg)
          (mul_nonneg (Real.sqrt_nonneg _) hlog.le)
      _ = _ := by simp only [div_eq_mul_inv,mul_inv_rev]; ring

/-- All prime powers of exponent at least two cost O_H(1) uniformly on the
entire real height axis after normalization by log T. The sparse polynomial
on the right is precisely W2Fourth's enlarged-window polynomial. -/
theorem uniform_residual {q : ℕ} (χ : DirichletCharacter ℂ q) :
    ∃ E : ℝ, 0≤E ∧ ∀ᶠ T : ℝ in atTop, ∀ t : ℝ,
    ‖dp (allCoeff χ (fourierWeight H) (1/4) T) t -
      sparse (primeSet ⌊T^(1/4:ℝ)⌋₊) (longAt χ (fourierWeight H) T 0) t‖ ≤ E := by
  let M := ∫ x : ℝ, |H x|
  have hM : 0≤M := integral_nonneg fun _ => abs_nonneg _
  refine ⟨8*M,by positivity,?_⟩
  obtain ⟨C,_,hC⟩ := prime_mertens
  filter_upwards [eventually_gt_atTop (1:ℝ), Real.tendsto_log_atTop.eventually_ge_atTop C] with T hT hc
  intro t
  let N := length (1/4) T
  let b := allCoeff χ (fourierWeight H) (1/4) T
  let a := pad N (primeSet N) (longAt χ (fourierWeight H) T 0)
  have hp (n : ℕ) (hn : n∈primeSet N) : 1≤n ∧ n≤N :=
    ⟨(mem_filter.mp hn).2.one_le,mem_range_succ_iff.mp (mem_filter.mp hn).1⟩
  have diff : dp b t - sparse (primeSet N) (longAt χ (fourierWeight H) T 0) t =
    ∑ i, (b i-a i)*osc (-freq i) t := by
    rw [←dp_pad N _ _ t hp,dp,dp,←sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    exact (sub_mul ..).symm
  change ‖dp b t - sparse (primeSet N) _ t‖ ≤ _
  rw [diff]
  have hL := Real.log_pos hT
  have hdiv : 0 ≤ M/Real.log T := div_nonneg hM hL.le
  have coeffBound : ∑ i : Fin N, compositeWeight (i.val+1) ≤ 4*primeSum N := by
    rw [Fin.sum_univ_eq_sum_range (fun n => compositeWeight (n+1)) N]
    simpa [sum_range_succ',compositeWeight] using composite_sum N
  have hN : 1 ≤ N := Nat.floor_pos.mpr (Real.one_le_rpow hT.le (by norm_num))
  have Nle : (N : ℝ) ≤ T := length_le (by norm_num) hT.le
  have pbound : primeSum N ≤ 2*Real.log T := by
    have := (le_abs_self _).trans (hC N hN)
    linarith [Real.log_le_log (show 0<(N:ℝ) by exact_mod_cast hN) Nle]
  calc
    _ ≤ ∑ i, ‖(b i-a i)*osc (-freq i) t‖ := norm_sum_le _ _
    _ = ∑ i, ‖b i-a i‖ := by simp [norm_osc]
    _ ≤ ∑ i : Fin N, M / Real.log T * compositeWeight (i.val+1) :=
      sum_le_sum fun i _ => residual_single χ hT i
    _ = (M/Real.log T)*(∑ i : Fin N,compositeWeight (i.val+1)) := (mul_sum ..).symm
    _ ≤ (M/Real.log T)*(4*primeSum N) := mul_le_mul_of_nonneg_left coeffBound hdiv
    _ ≤ (M/Real.log T)*(4*(2*Real.log T)) :=
      mul_le_mul_of_nonneg_left (by linarith) hdiv
    _ = 8*M := by field_simp; ring

#print axioms uniform_residual
end W3EndFourth
