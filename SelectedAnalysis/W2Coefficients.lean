module

public import Mathlib.NumberTheory.DirichletCharacter.Bounds
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

@[expose] public section

noncomputable section
open scoped BigOperators
namespace W2Coeff

def cT (T : ℝ) : ℝ := Real.log T / (2 * Real.pi)
def W (T : ℝ) : ℝ := Real.log (Real.log T)
def X (T : ℝ) : ℝ := T ^ ((W T) ^ (-(1 / 8 : ℝ)))
def Z (T : ℝ) : ℝ := T ^ ((W T) ^ (-(1 / 16 : ℝ)))
def taper (x : ℝ) (p : ℕ) : ℝ :=
  if (p : ℝ) ≤ x then 1 else if (p : ℝ) ≤ x^2 then Real.log (x^2 / p) / Real.log x else 0

variable {q : ℕ}

def longAt (χ : DirichletCharacter ℂ q) (Khat : ℝ → ℝ) (T z : ℝ) (p : ℕ) : ℂ :=
  if p.Prime ∧ z < (p:ℝ) then
    (((Real.log p * Khat (Real.log p / Real.log T)) / (Real.sqrt p * Real.log T) : ℝ) : ℂ)
      * χ p else 0

def shortAt (χ : DirichletCharacter ℂ q) (T x : ℝ) (p : ℕ) : ℂ :=
  if p.Prime then
    ((Real.sqrt (2 / W T) * taper x p * (p:ℝ)^(-(1 / 2 + 1 / Real.log x : ℝ)) : ℝ) : ℂ)
      * χ p else 0

def shortDerivAt (χ : DirichletCharacter ℂ q) (T x : ℝ) (p : ℕ) : ℂ :=
  shortAt χ T x p * (((-Real.log p / cT T : ℝ) : ℂ) * Complex.I)

def longVec (χ : DirichletCharacter ℂ q) (Khat : ℝ → ℝ) (T z : ℝ) (N : ℕ) (i : Fin N) :=
  longAt χ Khat T z (i.val+1)

def shortVec (χ : DirichletCharacter ℂ q) (T x : ℝ) (N : ℕ) (i : Fin N) :=
  shortAt χ T x (i.val+1)

def derivVec (χ : DirichletCharacter ℂ q) (T x : ℝ) (N : ℕ) (i : Fin N) :=
  shortDerivAt χ T x (i.val+1)

theorem longAt_one (χ : DirichletCharacter ℂ q) (Khat : ℝ → ℝ) (T z : ℝ) :
    longAt χ Khat T z 1 = 0 := by simp [longAt]

theorem longAt_sq (χ : DirichletCharacter ℂ q) (Khat : ℝ → ℝ) (T z : ℝ) (p : ℕ) :
    ‖longAt χ Khat T z p‖ ^ 2 =
      if p.Prime ∧ z < (p:ℝ) then
        Real.log p ^ 2 * ‖χ p‖ ^ 2 * Khat (Real.log p / Real.log T)^2 /
          (p * Real.log T ^ 2) else 0 := by
  by_cases hp : p.Prime ∧ z < (p:ℝ)
  · have hs : Real.sqrt p ^ 2 = (p : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
    simp only [longAt,if_pos hp,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,
      sq_abs,div_pow,hs]
    ring
  · simp [longAt,hp]

theorem longVec_sq (χ : DirichletCharacter ℂ q) (Khat : ℝ → ℝ) (T z : ℝ) (N : ℕ) :
    ∑ i, ‖longVec χ Khat T z N i‖^2 = ∑ i : Fin N,
      if (i.val+1).Prime ∧ z < ((i.val+1:ℕ):ℝ) then
        Real.log (i.val+1:ℕ)^2 * ‖χ (i.val+1:ℕ)‖^2 *
          Khat (Real.log (i.val+1:ℕ) / Real.log T)^2 /
          (((i.val+1:ℕ):ℝ) * Real.log T^2) else 0 := by
  apply Finset.sum_congr rfl
  intro i _
  exact longAt_sq _ _ _ _ _

theorem longAt_bound (χ : DirichletCharacter ℂ q) (Khat : ℝ → ℝ) {T z M : ℝ} {p : ℕ}
    (hT : 1 < T) (hp : 0 < p) (hcut : (p:ℝ) ≤ T) (hM : 0 ≤ M)
    (hK : |Khat (Real.log p / Real.log T)| ≤ M) :
    ‖longAt χ Khat T z p‖ ≤ M / Real.sqrt p := by
  by_cases h : p.Prime ∧ z < (p:ℝ)
  · have hlog : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hp)
    have hden := Real.log_pos hT
    have hle := Real.log_le_log (by exact_mod_cast hp) hcut
    have hs := Real.sqrt_pos.2 (show (0:ℝ)<p by exact_mod_cast hp)
    rw [longAt,if_pos h,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_div,abs_mul,abs_of_nonneg hlog,abs_of_pos (mul_pos hs hden)]
    calc
      _ ≤ (Real.log p * |Khat (Real.log p / Real.log T)|) / (Real.sqrt p * Real.log T) :=
        mul_le_of_le_one_right (by positivity) (χ.norm_le_one _)
      _ ≤ M / Real.sqrt p := by
        apply (div_le_div_iff₀ (mul_pos hs hden) hs).2
        nlinarith [mul_le_mul hle hK (abs_nonneg _) hden.le,
          mul_le_mul_of_nonneg_right (mul_le_mul hle hK (abs_nonneg _) hden.le) hs.le]
  · simp only [longAt,if_neg h,norm_zero]; positivity

private theorem inv_sqrt_le_delta (k : ℕ) :
    1 / Real.sqrt (k+1:ℕ) ≤ 2*(Real.sqrt (k+1:ℕ)-Real.sqrt k) := by
  have hy : 0 < Real.sqrt (k+1:ℕ) := Real.sqrt_pos.2 (by positivity)
  have hs : Real.sqrt (k:ℝ) ≤ Real.sqrt (k+1:ℕ) := Real.sqrt_le_sqrt (by norm_num)
  have a := Real.sq_sqrt (show (0:ℝ)≤(k+1:ℕ) by positivity)
  have b := Real.sq_sqrt (show (0:ℝ)≤(k:ℝ) by positivity)
  apply (div_le_iff₀ hy).2
  push_cast at *
  nlinarith [sq_nonneg (Real.sqrt ((k:ℝ)+1) - Real.sqrt k)]

theorem long_l1 (χ : DirichletCharacter ℂ q) (Khat : ℝ → ℝ) {T z M : ℝ} (N : ℕ)
    (hT : 1 < T) (hcut : (N:ℝ) ≤ T) (hM : 0 ≤ M)
    (hK : ∀ u ∈ Set.Icc (0:ℝ) 1, |Khat u| ≤ M) :
    ∑ i, ‖longVec χ Khat T z N i‖ ≤ 2*M*Real.sqrt N := by
  unfold longVec
  rw [Fin.sum_univ_eq_sum_range (fun i => ‖longAt χ Khat T z (i+1)‖) N]
  calc
    _ ≤ ∑ i ∈ Finset.range N, (2*M*Real.sqrt (i+1:ℕ)-2*M*Real.sqrt i) := by
      apply Finset.sum_le_sum
      intro i hi
      have hip : 0 < i+1 := Nat.succ_pos i
      have hcuti : ((i+1:ℕ):ℝ) ≤ T := (show ((i+1:ℕ):ℝ) ≤ N by exact_mod_cast Finset.mem_range.mp hi).trans hcut
      have hlt : 0 < Real.log T := Real.log_pos hT
      have hu : Real.log (i+1:ℕ) / Real.log T ∈ Set.Icc (0:ℝ) 1 :=
        ⟨div_nonneg (Real.log_nonneg (by norm_num)) hlt.le, (div_le_one hlt).2
          (Real.log_le_log (by positivity) hcuti)⟩
      have hb := longAt_bound χ Khat hT hip hcuti hM (hK _ hu) (z:=z)
      calc
        _ ≤ M / Real.sqrt (i+1:ℕ) := hb
        _ = M * (1/Real.sqrt (i+1:ℕ)) := by ring
        _ ≤ M * (2*(Real.sqrt (i+1:ℕ)-Real.sqrt i)) := mul_le_mul_of_nonneg_left (inv_sqrt_le_delta i) hM
        _ = _ := by ring
    _ = _ := by
      rw [Finset.sum_range_sub (fun i => 2*M*Real.sqrt i)]
      simp

/-- A1, the prime-power remainder of the smoothed log polynomial, prior to division by sqrt W. -/
def logPowerVec (χ : DirichletCharacter ℂ q) (x : ℝ) (N : ℕ) (i : Fin N) : ℂ :=
  let n := i.val+1
  if n.Prime then 0 else
    ((taper x n * ArithmeticFunction.vonMangoldt n / Real.log n *
        (n:ℝ)^(-(1 / 2 + 1 / Real.log x : ℝ)) : ℝ) : ℂ) * χ n

/-- The short-prime plus higher-prime-power portion removed from the explicit-formula polynomial. -/
def explicitErrorVec (χ : DirichletCharacter ℂ q) (Khat : ℝ → ℝ) (T z : ℝ)
    (N : ℕ) (i : Fin N) : ℂ :=
  let n := i.val+1
  if n.Prime ∧ z < (n:ℝ) then 0 else
    (((ArithmeticFunction.vonMangoldt n * Khat (Real.log n / Real.log T)) /
      (Real.sqrt n * Real.log T) : ℝ) : ℂ) * χ n

theorem taper_bounds {x : ℝ} (hx : 1 < x) (n : ℕ) :
    0 ≤ taper x n ∧ taper x n ≤ 1 := by
  unfold taper
  split_ifs with hn hm
  · norm_num
  · have hnx : x < (n:ℝ) := lt_of_not_ge hn
    have hp : 0 < (n:ℝ) := lt_trans (by linarith) hnx
    have hl : 0 < Real.log x := Real.log_pos hx
    have ha : 1 ≤ x^2/n := (one_le_div hp).2 hm
    have hb : x^2/n ≤ x := (div_le_iff₀ hp).2 (by nlinarith [mul_le_mul_of_nonneg_left hnx.le (by linarith : 0≤x)])
    exact ⟨div_nonneg (Real.log_nonneg ha) hl.le, (div_le_one hl).2 (Real.log_le_log (by linarith) hb)⟩
  · norm_num

theorem short_sq_bound (χ : DirichletCharacter ℂ q) {T x : ℝ} (hW : 0 < W T)
    (hx : 1 < x) {p : ℕ} (hp : 0 < p) :
    ‖shortAt χ T x p‖^2 ≤ 2 / W T / p := by
  by_cases h : p.Prime
  · have h1 : 1 ≤ (p:ℝ) := by exact_mod_cast hp
    have hw := taper_bounds hx p
    have h0 : 0 ≤ (p:ℝ)^(-(1/2+1/Real.log x : ℝ)) := Real.rpow_nonneg (by positivity) _
    have hxlog := Real.log_pos hx
    have hR : ((p:ℝ)^(-(1/2+1/Real.log x : ℝ)))^2 ≤ (p:ℝ)⁻¹ := by
      rw [←Real.rpow_mul_natCast (by positivity),←Real.rpow_neg_one]
      apply Real.rpow_le_rpow_of_exponent_le h1
      push_cast
      nlinarith [one_div_pos.mpr hxlog]
    have hn := χ.norm_le_one (p : ZMod q)
    have htn : 0 ≤ taper x p := hw.1
    have hnorm : ‖shortAt χ T x p‖ ≤ Real.sqrt (2/W T) * (p:ℝ)^(-(1/2 + 1/Real.log x : ℝ)) := by
      rw [shortAt,if_pos h,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
      apply le_trans (mul_le_of_le_one_right (by positivity) hn)
      exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (Real.sqrt_nonneg _) hw.2) h0
    calc _ ≤ (Real.sqrt (2 / W T) * (p:ℝ)^(-(1/2 + 1/Real.log x : ℝ)))^2 :=
          pow_le_pow_left₀ (norm_nonneg _) hnorm 2
         _ ≤ _ := by
            rw [mul_pow,Real.sq_sqrt (by positivity),div_eq_mul_inv (2/W T)]
            exact mul_le_mul_of_nonneg_left hR (by positivity)
  · simp [shortAt,h]; positivity

theorem deriv_sq_bound (χ : DirichletCharacter ℂ q) {T x : ℝ} (hW : 0<W T)
    (hx : 1<x) {p : ℕ} (hp : 0<p) :
    ‖shortDerivAt χ T x p‖^2 ≤ (2/W T / (cT T)^2) *
        (if p.Prime then (Real.log p)^2 / p else 0) := by
  by_cases h : p.Prime
  · rw [if_pos h,shortDerivAt,norm_mul,mul_pow,norm_mul,Complex.norm_I,mul_one,
      Complex.norm_real,Real.norm_eq_abs,sq_abs,div_pow,neg_sq]
    calc _ ≤ (2/W T / p) * ((Real.log p)^2 / (cT T)^2) :=
          mul_le_mul_of_nonneg_right (short_sq_bound χ hW hx hp) (by positivity)
         _ = _ := by ring
  · simp [shortDerivAt,shortAt,h]

end W2Coeff
