module

public import Mathlib.NumberTheory.LSeries.PrimesInAP
public import Mathlib.NumberTheory.Primorial
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Cast.Order.Field
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

noncomputable section
namespace SelectedEnergy.Mertens
open Finset ArithmeticFunction
open scoped ArithmeticFunction

def primeLog (n : ℕ) : ℝ := if n.Prime then Real.log n else 0
def coeff (n : ℕ) : ℝ := primeLog n / n

def primeSum (n : ℕ) : ℝ := ∑ p ∈ range (n+1), coeff p
def theta (n : ℕ) : ℝ := ∑ p ∈ range (n+1), primeLog p

def extra (n : ℕ) : ℝ := (if n.Prime then 0 else Λ n) / n

lemma primeLog_nonneg (n : ℕ) : 0 ≤ primeLog n := by
  unfold primeLog
  split_ifs with hp
  · exact Real.log_nonneg (by exact_mod_cast hp.one_le)
  · exact le_rfl

lemma extra_nonneg (n : ℕ) : 0 ≤ extra n := by
  unfold extra
  exact div_nonneg (by split_ifs; exact le_rfl; exact vonMangoldt_nonneg) n.cast_nonneg

theorem theta_bound (n : ℕ) : theta n ≤ n * Real.log 4 := by
  have h : (primorial n : ℝ) ≤ (4 : ℝ)^n := by exact_mod_cast primorial_le_four_pow n
  have hlog := Real.log_le_log (show 0 < (primorial n : ℝ) by exact_mod_cast primorial_pos n) h
  rw [Real.log_pow] at hlog
  unfold theta primeLog
  rw [← Finset.sum_filter]
  convert hlog using 1
  unfold primorial
  rw [Nat.cast_prod, Real.log_prod]
  intro p hp
  exact_mod_cast (Finset.mem_filter.mp hp).2.ne_zero

theorem summable_extra : Summable extra := by
  have h := ArithmeticFunction.vonMangoldt.summable_residueClass_non_primes_div (0 : ZMod 1)
  have hs (n : ℕ) : (n : ZMod 1) = 0 := Subsingleton.elim _ _
  unfold extra
  simpa only [ArithmeticFunction.vonMangoldt.residueClass, Set.indicator_apply, Set.mem_setOf_eq, hs, if_true] using h

private theorem split_mass (n : ℕ) : Λ n = primeLog n + n * extra n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [primeLog,extra]
  by_cases hp : n.Prime
  · simp [primeLog,extra,hp,vonMangoldt_apply_prime hp]
  · simp [primeLog,extra,hp,hn, mul_div_cancel₀, mul_div_cancel_left₀, mul_div_assoc']

theorem psi_bound (n : ℕ) :
    (∑ d ∈ range (n+1), Λ d) ≤ n*(Real.log 4 + ∑' k, extra k) := by
  simp_rw [split_mass, sum_add_distrib]
  have h1 : ∑ k ∈ range (n+1), (k:ℝ)*extra k ≤ ∑ k ∈ range (n+1), (n:ℝ)*extra k := by
    apply sum_le_sum
    intro k hk
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hk)) (extra_nonneg k)
  rw [← mul_sum] at h1
  have h2 := summable_extra.sum_le_tsum (range (n+1)) (fun i _ => extra_nonneg i)
  have h3 := mul_le_mul_of_nonneg_left h2 n.cast_nonneg
  change theta n + _ ≤ _
  linarith [theta_bound n]

/-- The actual logarithm of n!, grouped by divisors, with exact floor multiplicities. -/
theorem factorial_floor_sum (n : ℕ) :
    (∑ i ∈ range n, Real.log (i+1 : ℕ)) =
      ∑ d ∈ range (n+1), (↑(n/d) : ℝ) * Λ d := by
  have expand (i : ℕ) (hi : i ∈ range n) :
      Real.log (i+1 : ℕ) = ∑ d ∈ range (n+1), if d ∣ i+1 then Λ d else 0 := by
    rw [← Finset.sum_filter, ← ArithmeticFunction.vonMangoldt_sum]
    congr 1
    ext d
    simp only [Nat.mem_divisors, Nat.succ_ne_zero, ne_eq, not_false_eq_true, and_true,
      mem_filter,mem_range]
    constructor
    · intro h
      exact ⟨lt_of_le_of_lt (Nat.le_of_dvd (Nat.succ_pos _) h)
        (Nat.succ_lt_succ (mem_range.mp hi)),h⟩
    · exact And.right
  rw [sum_congr rfl expand, sum_comm]
  apply sum_congr rfl
  intro d hd
  rw [← sum_filter, sum_const, Nat.card_multiples, nsmul_eq_mul]

private theorem sumlog_lower (n : ℕ) :
    n * Real.log n - n ≤ ∑ i ∈ range n, Real.log (i+1 : ℕ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    cases n with
    | zero => norm_num
    | succ k =>
      let y : ℝ := (k+1:ℕ)
      have hy : 0 < y := by dsimp [y]; positivity
      have h := Real.log_le_sub_one_of_pos (div_pos (show 0<y+1 by linarith) hy)
      rw [Real.log_div (by linarith) hy.ne'] at h
      have hg : y * (Real.log (y+1) - Real.log y) ≤ 1 := by
        calc _ ≤ y*((y+1)/y-1) := mul_le_mul_of_nonneg_left h hy.le
             _ = 1 := by field_simp <;> ring
      rw [sum_range_succ]
      change y * Real.log y - y ≤ _ at ih
      change ↑((k+1)+1) * Real.log ((k+1)+1:ℕ) - ↑((k+1)+1) ≤ _ + Real.log ((k+1)+1:ℕ)
      push_cast
      dsimp [y] at ih hg
      push_cast at ih hg
      linarith

private theorem sumlog_upper (n : ℕ) :
    ∑ i ∈ range n, Real.log (i+1 : ℕ) ≤ n * Real.log n := by
  calc _ ≤ ∑ _i ∈ range n, Real.log n := by
              apply sum_le_sum
              intro i hi
              exact Real.log_le_log (by positivity) (by exact_mod_cast Nat.succ_le_of_lt (mem_range.mp hi))
       _ = _ := by simp

theorem prime_mertens : ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → |primeSum n - Real.log n| ≤ C := by
  let D := ∑' k, extra k
  have hd : 0 ≤ D := tsum_nonneg extra_nonneg
  have hc : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  refine ⟨1 + D + Real.log 4,by positivity,?_⟩
  intro n hn
  have nh : 0 < (n:ℝ) := by exact_mod_cast hn
  have floor_upper (d : ℕ) :
      (↑(n/d):ℝ) * Λ d ≤ (n:ℝ) * (coeff d + extra d) := by
    have h := mul_le_mul_of_nonneg_right (Nat.cast_div_le (m:=n) (n:=d) (α:=ℝ)) (vonMangoldt_nonneg (n:=d))
    convert h using 1
    unfold coeff extra primeLog
    split_ifs with hp <;> simp [*, vonMangoldt_apply_prime, div_eq_mul_inv] <;> ring
  have floor_lower (d : ℕ) :
      (n:ℝ) * coeff d - primeLog d ≤ (↑(n/d):ℝ) * Λ d := by
    by_cases hp : d.Prime
    · have hd' : 0 < (d:ℝ) := by exact_mod_cast hp.pos
      have h' : (n:ℝ)/d ≤ (↑(n/d):ℝ)+1 := by
        apply (div_le_iff₀ hd').mpr
        exact_mod_cast (show n ≤ (n/d+1)*d by simpa [Nat.mul_comm] using (Nat.lt_mul_div_succ n hp.pos).le)
      have h := mul_le_mul_of_nonneg_right h' (Real.log_nonneg (by exact_mod_cast hp.one_le : 1 ≤ (d:ℝ)))
      simp [coeff,primeLog,hp,vonMangoldt_apply_prime hp,div_eq_mul_inv] at *
      linarith only [h]
    · simp only [coeff,primeLog,hp,if_false,zero_div,mul_zero,sub_zero]
      exact mul_nonneg (Nat.cast_nonneg _) vonMangoldt_nonneg
  have h₁ := (sum_le_sum (fun d (_ : d∈range (n+1)) => floor_upper d))
  have h₂ := (sum_le_sum (fun d (_ : d∈range (n+1)) => floor_lower d))
  rw [← mul_sum, sum_add_distrib, ← factorial_floor_sum] at h₁
  rw [sum_sub_distrib, ← mul_sum, ← factorial_floor_sum] at h₂
  have hex := summable_extra.sum_le_tsum (range (n+1)) (fun k _ => extra_nonneg k)
  change _ ≤ D at hex
  change _ ≤ n*(primeSum n + _) at h₁
  change n*primeSum n - theta n ≤ _ at h₂
  apply abs_le.mpr
  constructor
  · have that := mul_le_mul_of_nonneg_left hex nh.le
    have low := sumlog_lower n
    have final : (n:ℝ) * (Real.log n - 1 - D) ≤ (n:ℝ)*primeSum n := by linarith
    linarith [(mul_le_mul_iff_right₀ nh).mp final]
  · have final : (n:ℝ) * primeSum n ≤ (n:ℝ)*(Real.log n + Real.log 4) := by
      linarith [sumlog_upper n, theta_bound n]
    linarith [(mul_le_mul_iff_right₀ nh).mp final]
end SelectedEnergy.Mertens
