module

public import SelectedAnalysis.W2Osc
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic.Positivity

@[expose] public section

open scoped BigOperators NNReal
open Finset
noncomputable section
namespace W2Circle
open W2Mean

/-- The normalized integral of the r-th Fourier character on one phase circle. -/
theorem fourier_character (r : ℤ) :
    oscMean 0 (2*Real.pi) (r : ℝ) = if r=0 then 1 else 0 := by
  by_cases hr : r=0
  · subst r
    simp [oscMean_zero,Real.pi_ne_zero]
  rw [if_neg hr]
  have hn : ((r:ℝ):ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr (by exact_mod_cast hr)) Complex.I_ne_zero
  unfold oscMean osc
  rw [integral_exp_mul_complex hn]
  have he : Complex.exp (((r:ℝ):ℂ)*Complex.I * (↑(0+2*Real.pi:ℝ):ℂ)) = 1 := by
    convert Complex.exp_int_mul_two_pi_mul_I r using 2
    push_cast
    ring
  rw [he]; simp

/-- Recurrence of balanced phase coefficients, with the k! scaling removed.
On inserting one amplitude with squared modulus x, an r-fold repetition gets
an additional 1/r! compared with the complex Gaussian recurrence. -/
def balanced : List ℝ≥0 → ℕ → ℝ
  | [], k => (0:ℝ)^k
  | x::xs, k => ∑ r ∈ range (k+1), (x:ℝ)^r * balanced xs (k-r) *
                   (k.choose r : ℝ) / (r.factorial:ℝ)

def variance (xs : List ℝ≥0) : ℝ := (xs.map fun x => (x:ℝ)).sum
def collision (xs : List ℝ≥0) : ℝ := (xs.map fun x => (x:ℝ)^2).sum

private lemma variance_nn (xs : List ℝ≥0) : 0 ≤ variance xs := by
  induction xs with
  | nil => simp [variance]
  | cons x xs ih => exact add_nonneg x.coe_nonneg ih

private lemma collision_nn (xs : List ℝ≥0) : 0 ≤ collision xs := by
  induction xs with
  | nil => simp [collision]
  | cons x xs ih => exact add_nonneg (sq_nonneg _) ih

theorem balanced_bounds (xs : List ℝ≥0) (k : ℕ) :
    0 ≤ balanced xs k ∧ balanced xs k ≤ variance xs ^ k := by
  induction xs generalizing k with
  | nil => simp [balanced,variance]
  | cons x xs ih =>
    constructor
    · apply sum_nonneg
      intro r _
      exact div_nonneg (mul_nonneg (mul_nonneg (pow_nonneg x.coe_nonneg _) (ih _).1)
        (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
    · change _ ≤ ((x:ℝ)+variance xs)^k
      rw [add_pow]
      unfold balanced
      apply sum_le_sum
      intro r _
      have h := mul_le_mul_of_nonneg_left (ih (k-r)).2 (pow_nonneg x.coe_nonneg r)
      have h' := mul_le_mul_of_nonneg_right h (show 0 ≤ (k.choose r:ℝ) by positivity)
      exact (div_le_self (mul_nonneg (mul_nonneg (pow_nonneg x.coe_nonneg _) (ih _).1)
        (Nat.cast_nonneg _)) (by exact_mod_cast Nat.factorial_pos r)).trans h'

private lemma discarded (x v : ℝ) (hx : 0≤x) (hv : 0≤v) (k r : ℕ) (hr : r≤k) :
    x^r * v^(k-r) * (k.choose r:ℝ) * (1 - 1/(r.factorial:ℝ)) ≤
      x^2 * (1+x+v)^k * (k.choose r:ℝ) := by
  by_cases h : r < 2
  · interval_cases r <;> simp <;> positivity
  have hr2 : 2≤r := by omega
  have B : 1≤1+x+v := by linarith
  have hb := B.trans' (by norm_num : (0:ℝ)≤1)
  have hpow : x^(r-2)*v^(k-r) ≤ (1+x+v)^k := by
    calc _ ≤ (1+x+v)^(r-2)*(1+x+v)^(k-r) :=
           mul_le_mul (pow_le_pow_left₀ hx (by linarith) _) (pow_le_pow_left₀ hv (by linarith) _)
             (pow_nonneg hv _) (pow_nonneg hb _)
         _ = _ := (pow_add _ _ _).symm
         _ ≤ _ := pow_le_pow_right₀ B (by omega)
  have hfac : 1 - 1/(r.factorial:ℝ) ≤ 1 := by linarith [one_div_nonneg.mpr (show 0 ≤ (r.factorial:ℝ) by positivity)]
  calc _ ≤ x^r * v^(k-r) * (k.choose r:ℝ) * 1 :=
           mul_le_mul_of_nonneg_left hfac (by positivity)
       _ = (x^2 * (x^(r-2)*v^(k-r))) * (k.choose r:ℝ) := by
           rw [← mul_assoc (x^2),← pow_add,show 2+(r-2)=r by omega,mul_one]
       _ ≤ _ := mul_le_mul_of_nonneg_right
             (mul_le_mul_of_nonneg_left hpow (sq_nonneg _)) (Nat.cast_nonneg _)

/-- For every fixed k the error is uniform in the number of independent
phases. Only a repeated prime can distinguish balanced coefficients from
the Gaussian coefficient. This quantitative version uses a coarse 2^k. -/
theorem balanced_collision (xs : List ℝ≥0) (k : ℕ) :
    variance xs ^ k - balanced xs k ≤
      collision xs * (2:ℝ)^k * (1+variance xs)^k := by
  induction xs generalizing k with
  | nil => simp [variance,collision,balanced]
  | cons x xs ih =>
    let v := variance xs
    let c := collision xs
    let B := 1+(x:ℝ)+v
    have hv : 0 ≤ v := variance_nn _
    have hc : 0 ≤ c := collision_nn _
    have hx : 0 ≤ (x:ℝ) := x.coe_nonneg
    change ((x:ℝ)+v)^k - balanced (x::xs) k ≤ (x^2+c)*(2:ℝ)^k*(1+(x+v))^k
    rw [add_pow,balanced,← Finset.sum_sub_distrib]
    let a (r : ℕ) := (x:ℝ)^r * (1+v)^(k-r) * (k.choose r:ℝ)
    have step (r : ℕ) (mem : r ∈ range (k+1)) :
        (x:ℝ)^r*v^(k-r)*(k.choose r:ℝ) -
          (x:ℝ)^r*balanced xs (k-r)*(k.choose r:ℝ)/(r.factorial:ℝ) ≤
          c*2^k*a r + (x:ℝ)^2*B^k*(k.choose r:ℝ) := by
      have hr := Nat.le_of_lt_succ (mem_range.mp mem)
      let z := balanced xs (k-r)
      have bz := (balanced_bounds xs (k-r)).2
      have hfac : 0 ≤ (1:ℝ)-1/(r.factorial:ℝ) := by
        have h1 : (1:ℝ)≤r.factorial := by exact_mod_cast Nat.factorial_pos r
        exact sub_nonneg.mpr ((div_le_one (by positivity : 0<(r.factorial:ℝ))).2 h1)
      have power : (2:ℝ)^(k-r) ≤ 2^k := pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)
      have ind : v^(k-r)-z ≤ c*2^k*(1+v)^(k-r) :=
        (ih (k-r)).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left power hc) (by positivity))
      have err := mul_le_mul_of_nonneg_left ind
        (mul_nonneg (pow_nonneg hx r) (show 0 ≤ (k.choose r:ℝ) by positivity))
      have loss := mul_le_mul_of_nonneg_left bz
        (mul_nonneg (mul_nonneg (pow_nonneg hx r) (show 0 ≤ (k.choose r:ℝ) by positivity)) hfac)
      have disc := discarded (x:ℝ) v hx hv k r hr
      change _ ≤ _ at disc
      dsimp [z] at err
      dsimp [a,B]
      dsimp [v] at *
      simp only [div_eq_mul_inv,one_mul] at *
      linarith only [err,loss,disc]
    have major := sum_le_sum step
    rw [Finset.sum_add_distrib, ← Finset.mul_sum,← Finset.mul_sum] at major
    have sumA : ∑ r ∈ range (k+1), a r = ((x:ℝ)+(1+v))^k := (add_pow _ _ _).symm
    have sumCh : ∑ r ∈ range (k+1), (k.choose r:ℝ) = (2:ℝ)^k := by
      exact_mod_cast Nat.sum_range_choose k
    rw [sumA,sumCh] at major
    dsimp [B] at major
    convert major using 1 <;> ring

end W2Circle
