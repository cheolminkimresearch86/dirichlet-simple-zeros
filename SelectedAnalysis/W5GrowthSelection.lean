module

public import SelectedAnalysis.W5GrowthTarget

public section

noncomputable section
open SelectedEnergy.Analytic
open scoped BigOperators

namespace W5GrowthSelection

/-- Select an integral order separately at each real part, then absorb the finitely
many constants into one strip constant. The loss of four is independent of the strip. -/
theorem polynomialGrowth4_of_integer_bounds {q J : ℕ} [NeZero q] (d : Family q J)
    (h : ∀ (m : ℕ) (A : ℝ), 0 ≤ A → ∃ C : ℝ, 0 < C ∧
      ∀ s : ℂ, -s.re ≤ A → 2 < s.re + (m : ℝ) →
        ‖familySum d s‖ ≤ C * (1 + ‖s‖) ^ m) :
    W5JensenObligations.polynomialGrowth4 q J d := by
  classical
  intro c R hR
  let A := |c| + R
  have hA : 0 ≤ A := add_nonneg (abs_nonneg _) hR.le
  choose C hC hb using fun m : ℕ => h m A hA
  let weights := fun m : ℕ => C m * (1 + A)^m
  have hw (m : ℕ) : 0 ≤ weights m := mul_nonneg (hC m).le (pow_nonneg (by linarith) _)
  let S := ∑ m ∈ Finset.range (⌈A⌉₊+4), weights m
  have hS : 0 ≤ S := Finset.sum_nonneg (fun i _ => hw i)
  refine ⟨1 + S, by linarith, ?_⟩
  intro s hs _
  have hr : |s.re| ≤ A := calc
    |s.re| = |s.re - c + c| := by rw [sub_add_cancel]
    _ ≤ |s.re - c| + |c| := abs_add_le _ _
    _ ≤ A := by dsimp [A]; linarith
  have hr' : -s.re ≤ A := (neg_le_abs _).trans hr
  let x := max 0 (-s.re)
  have hx : 0 ≤ x := le_max_left _ _
  have hxm : -s.re ≤ x := le_max_right _ _
  let m := ⌈x⌉₊ + 3
  have hmr : (m:ℝ) = (⌈x⌉₊:ℝ) + 3 := by simp [m]
  have hmex : (m:ℝ) ≤ 4+x := by linarith [Nat.ceil_lt_add_one hx]
  have harg : 2 < s.re + (m:ℝ) := by linarith [Nat.le_ceil x]
  have hxmA : x ≤ A := max_le hA hr'
  have hmIn : m ∈ Finset.range (⌈A⌉₊+4) := by
    apply Finset.mem_range.mpr
    have hceil := Nat.ceil_le_ceil hxmA
    dsimp [m]; omega
  have hws : weights m ≤ S := Finset.single_le_sum (fun i _ => hw i) hmIn
  have hnorm : 1 + ‖s‖ ≤ (1+A) * (1+|s.im|) := by
    nlinarith [Complex.norm_le_abs_re_add_abs_im s, mul_nonneg hA (abs_nonneg s.im)]
  have hpow : (1+|s.im|)^m ≤ (1+|s.im|)^(4+x) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg s.im]) hmex
  calc
    ‖familySum d s‖ ≤ C m * (1+‖s‖)^m := hb m s hr' harg
    _ ≤ C m * ((1+A)*(1+|s.im|))^m :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hnorm _) (hC m).le
    _ = weights m * (1+|s.im|)^m := by rw [mul_pow, ← mul_assoc]
    _ ≤ (1 + S) * (1+|s.im|)^(4+x) :=
      mul_le_mul (by linarith) hpow (by positivity) (by linarith)

end W5GrowthSelection
