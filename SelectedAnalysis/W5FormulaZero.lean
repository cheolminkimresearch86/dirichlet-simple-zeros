/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Portions of Zeta23/WeilEF/ZeroSummability.lean, adapted under Apache-2.0.
New local statement on Work 4's carrier; no ZeroConfig structure or EF input.
-/
module

public import SelectedAnalysis.W5FormulaAssembly
public import Mathlib.Analysis.PSeries

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Complex Set Filter MeasureTheory Real W3Actual SelectedEnergy.Analytic
open scoped Topology BigOperators
namespace W5Formula

def gammaOf (z : ℂ) : ℂ := (z - 1/2)/I

lemma gammaOf_re (ρ : ℂ) : (gammaOf ρ).re = ρ.im := by
  simp [gammaOf, Complex.div_I]

lemma gammaOf_im (ρ : ℂ) : (gammaOf ρ).im = 1 / 2 - ρ.re := by
  simp [gammaOf, Complex.div_I]

lemma abs_im_le_norm_gammaOf (ρ : ℂ) : |ρ.im| ≤ ‖gammaOf ρ‖ := by
  rw [← gammaOf_re]; exact Complex.abs_re_le_norm _

/-- For a point of the open strip, |Im γ_ρ| < 1/2. -/
lemma abs_gammaOf_im_lt {ρ : ℂ} (h : 0 < ρ.re ∧ ρ.re < 1) : |(gammaOf ρ).im| < 1 / 2 := by
  rw [gammaOf_im, abs_lt]; constructor <;> linarith [h.1, h.2]

/-- For a point of the closed strip, |Im γ_ρ| ≤ 1/2. -/
lemma abs_gammaOf_im_le {ρ : ℂ} (h : 0 ≤ ρ.re ∧ ρ.re ≤ 1) : |(gammaOf ρ).im| ≤ 1 / 2 := by
  rw [gammaOf_im, abs_le]; constructor <;> linarith [h.1, h.2]


lemma weight_le (n : ℤ) (hn : n ≠ 0) :
    Real.log (|(n : ℝ)| + 3) / (1 + (n : ℝ) ^ 2) ≤ 4 * |(n : ℝ)| ^ (-(3 / 2 : ℝ)) := by
  have hn1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
  have hn0 : (0 : ℝ) < |(n : ℝ)| := by linarith
  -- log y ≤ 2 √y and |n| + 3 ≤ 4|n|, so log(|n|+3) ≤ 2√(4|n|) = 4√|n|
  have h1 := Real.log_le_rpow_div (show (0:ℝ) ≤ |(n:ℝ)| + 3 by positivity)
    (show (0:ℝ) < 1/2 by norm_num)
  have h2 : (|(n : ℝ)| + 3) ^ (1 / 2 : ℝ) ≤ (4 * |(n : ℝ)|) ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
  have h3 : (4 * |(n : ℝ)|) ^ (1 / 2 : ℝ) = 2 * |(n : ℝ)| ^ (1 / 2 : ℝ) := by
    rw [Real.mul_rpow (by norm_num) hn0.le, show (4:ℝ) ^ (1/2:ℝ) = 2 by
      rw [show (4:ℝ) = 2 ^ (2:ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num]
  have hA : Real.log (|(n : ℝ)| + 3) ≤ 4 * |(n : ℝ)| ^ (1 / 2 : ℝ) := by
    have : (|(n : ℝ)| + 3) ^ (1 / 2 : ℝ) / (1 / 2) = 2 * (|(n : ℝ)| + 3) ^ (1 / 2 : ℝ) := by ring
    rw [this] at h1; rw [h3] at h2; linarith
  have hB : 1 / (1 + (n : ℝ) ^ 2) ≤ |(n : ℝ)| ^ (-2 : ℝ) := by
    rw [Real.rpow_neg hn0.le, show (2:ℝ) = ((2:ℕ):ℝ) by norm_num, Real.rpow_natCast, sq_abs,
      one_div]
    exact inv_anti₀ (by positivity) (by linarith)
  calc Real.log (|(n : ℝ)| + 3) / (1 + (n : ℝ) ^ 2)
      = Real.log (|(n : ℝ)| + 3) * (1 / (1 + (n : ℝ) ^ 2)) := by ring
    _ ≤ (4 * |(n : ℝ)| ^ (1 / 2 : ℝ)) * |(n : ℝ)| ^ (-2 : ℝ) :=
        mul_le_mul hA hB (by positivity) (by positivity)
    _ = 4 * |(n : ℝ)| ^ (-(3 / 2 : ℝ)) := by
        rw [mul_assoc, ← Real.rpow_add hn0]; norm_num

lemma summable_weight :
    Summable (fun n : ℤ => Real.log (|(n : ℝ)| + 3) / (1 + (n : ℝ) ^ 2)) := by
  refine Summable.of_norm_bounded_eventually
    ((Real.summable_abs_int_rpow (show (1:ℝ) < 3/2 by norm_num)).mul_left 4) ?_
  filter_upwards [eventually_cofinite_ne 0] with n hn
  have h0 : 0 ≤ Real.log (|(n : ℝ)| + 3) / (1 + (n : ℝ) ^ 2) :=
    div_nonneg (Real.log_nonneg (by linarith [abs_nonneg (n : ℝ)])) (by positivity)
  rw [Real.norm_eq_abs, abs_of_nonneg h0]
  exact weight_le n hn

/-- The total weight W := Σ'_{n∈ℤ} log(|n|+3)/(1+n²). -/
def totalWeight : ℝ := ∑' n : ℤ, Real.log (|(n : ℝ)| + 3) / (1 + (n : ℝ) ^ 2)

/-! ### zero_sum_inv_sq -/

/-- unit-window key of an ordinate: n := ⌈y⌉ − 1, so that n < y ≤ n + 1. -/
def key (y : ℝ) : ℤ := ⌈y⌉ - 1

lemma key_lt (y : ℝ) : (key y : ℝ) < y := by
  have := Int.ceil_lt_add_one y; unfold key; push_cast; linarith

lemma le_key_add_one (y : ℝ) : y ≤ (key y : ℝ) + 1 := by
  have := Int.le_ceil y; unfold key; push_cast; linarith

/-- if n < y ≤ n+1 then 1 + y² ≥ (1 + n²)/4. -/
lemma one_add_sq_ge {y : ℝ} {n : ℤ} (h1 : (n : ℝ) < y) (h2 : y ≤ (n : ℝ) + 1) :
    (1 + (n : ℝ) ^ 2) / 4 ≤ 1 + y ^ 2 := by
  rcases le_or_gt 0 (n : ℝ) with hn | hn
  · nlinarith
  · have hn' : n < 0 := by exact_mod_cast hn
    have hn1 : (n : ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
    have hy : ((n : ℝ) + 1) ^ 2 ≤ y ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr h2) (by linarith : (0:ℝ) ≤ -(y + ((n : ℝ) + 1)))]
    nlinarith [hy, sq_nonneg ((n : ℝ) + 4 / 3)]

variable {q J : ℕ} [NeZero q]

def ord (d : Family q J) (j : Fin J) (z : carrier d j) : ℕ :=
  (analyticOrderAt (d.χ j).LFunction z.val).toNat

/-- Only integer, half-open unit windows of the genuine zero multiset are needed.
Both signs of the ordinate occur; it is enough to control each finite subsum. -/
def IntegerLocalCount (d : Family q J) (j : Fin J) (A₀ : ℝ) : Prop :=
  ∀ n : ℤ, ∀ S : Finset (carrier d j), (∀ z ∈ S, (n:ℝ) < z.val.im ∧ z.val.im ≤ (n:ℝ)+1) →
    ∑ z ∈ S, (ord d j z : ℝ) ≤ A₀ * Real.log (|(n:ℝ)|+3)

theorem zero_sum_inv_sq (d : Family q J) (j : Fin J) {A₀ : ℝ} (hA₀ : 1 ≤ A₀)
    (hloc : IntegerLocalCount d j A₀) :
    Summable (fun ρ : carrier d j => (ord d j ρ : ℝ) / (1 + Complex.normSq (gammaOf ρ))) := by
  classical
  have hW := summable_weight
  refine summable_of_sum_le (c := 4 * A₀ * totalWeight) (fun ρ => div_nonneg (Nat.cast_nonneg _)
    (by linarith [Complex.normSq_nonneg (gammaOf (ρ : ℂ))])) fun s => ?_
  -- group by the window key of Im ρ
  set κ : carrier d j → ℤ := fun ρ => key (ρ : ℂ).im with hκ
  rw [← Finset.sum_fiberwise_of_maps_to (g := κ) (t := s.image κ) (fun ρ hρ => Finset.mem_image_of_mem κ hρ)]
  have hfiber : ∀ n ∈ s.image κ,
      ∑ ρ ∈ s with κ ρ = n, (ord d j ρ : ℝ) / (1 + Complex.normSq (gammaOf ρ))
        ≤ 4 * A₀ * (Real.log (|(n : ℝ)| + 3) / (1 + (n : ℝ) ^ 2)) := by
    intro n _
    have hwin := hloc n (s.filter fun ρ => κ ρ = n) (fun ρ hρ => by
      simp only [Finset.mem_filter] at hρ
      rw [← hρ.2]; exact ⟨key_lt _, le_key_add_one _⟩)
    have hpt : ∀ ρ ∈ s.filter (fun ρ => κ ρ = n),
        (ord d j ρ : ℝ) / (1 + Complex.normSq (gammaOf ρ))
          ≤ (4 / (1 + (n : ℝ) ^ 2)) * (ord d j ρ : ℝ) := by
      intro ρ hρ
      simp only [Finset.mem_filter] at hρ
      have h1 : (n : ℝ) < (ρ : ℂ).im := by rw [← hρ.2]; exact key_lt _
      have h2 : (ρ : ℂ).im ≤ (n : ℝ) + 1 := by rw [← hρ.2]; exact le_key_add_one _
      have hge := one_add_sq_ge h1 h2
      have hnorm : 1 + ((ρ : ℂ).im) ^ 2 ≤ 1 + Complex.normSq (gammaOf ρ) := by
        rw [Complex.normSq_apply, gammaOf_re]; nlinarith [sq_nonneg ((gammaOf (ρ:ℂ)).im)]
      have hm : (0 : ℝ) ≤ ord d j ρ := Nat.cast_nonneg _
      have hN0 : 0 < 1 + Complex.normSq (gammaOf (ρ : ℂ)) := by
        linarith [Complex.normSq_nonneg (gammaOf (ρ : ℂ))]
      have hinv : 1 / (1 + Complex.normSq (gammaOf (ρ : ℂ))) ≤ 4 / (1 + (n : ℝ) ^ 2) := by
        rw [div_le_div_iff₀ hN0 (by positivity)]; nlinarith [hge, hnorm]
      calc (ord d j ρ : ℝ) / (1 + Complex.normSq (gammaOf ρ))
          = (ord d j ρ : ℝ) * (1 / (1 + Complex.normSq (gammaOf (ρ : ℂ)))) := by ring
        _ ≤ (ord d j ρ : ℝ) * (4 / (1 + (n : ℝ) ^ 2)) := mul_le_mul_of_nonneg_left hinv hm
        _ = (4 / (1 + (n : ℝ) ^ 2)) * (ord d j ρ : ℝ) := by ring
    calc ∑ ρ ∈ s with κ ρ = n, (ord d j ρ : ℝ) / (1 + Complex.normSq (gammaOf ρ))
        ≤ ∑ ρ ∈ s with κ ρ = n, (4 / (1 + (n : ℝ) ^ 2)) * (ord d j ρ : ℝ) :=
          Finset.sum_le_sum hpt
      _ = (4 / (1 + (n : ℝ) ^ 2)) * ∑ ρ ∈ s with κ ρ = n, (ord d j ρ : ℝ) := by
          rw [Finset.mul_sum]
      _ ≤ (4 / (1 + (n : ℝ) ^ 2)) * (A₀ * Real.log (|(n:ℝ)| + 3)) :=
          mul_le_mul_of_nonneg_left hwin (by positivity)
      _ = 4 * A₀ * (Real.log (|(n : ℝ)| + 3) / (1 + (n : ℝ) ^ 2)) := by ring
  calc ∑ n ∈ s.image κ, ∑ ρ ∈ s with κ ρ = n, (ord d j ρ : ℝ) / (1 + Complex.normSq (gammaOf ρ))
      ≤ ∑ n ∈ s.image κ, 4 * A₀ * (Real.log (|(n : ℝ)| + 3) / (1 + (n : ℝ) ^ 2)) :=
        Finset.sum_le_sum hfiber
    _ = 4 * A₀ * ∑ n ∈ s.image κ, Real.log (|(n : ℝ)| + 3) / (1 + (n : ℝ) ^ 2) := by
        rw [Finset.mul_sum]
    _ ≤ 4 * A₀ * totalWeight := by
        refine mul_le_mul_of_nonneg_left ?_ (by linarith)
        exact hW.sum_le_tsum _ fun n _ =>
          div_nonneg (Real.log_nonneg (by linarith [abs_nonneg (n : ℝ)])) (by positivity)

/-- Compact C² gives a single Fourier bound even at the central ordinate.
It does not assume the convergence clause of the explicit formula. -/
theorem summable_zeroTerm_of_count (d : Family q J) (j : Fin J) {A₀ : ℝ}
    (hA₀ : 1 ≤ A₀) (hloc : IntegerLocalCount d j A₀) {k : ℝ → ℂ}
    (hk : ContDiff ℝ 2 k) (hc : HasCompactSupport k) : Summable (zeroTerm d j k) := by
  obtain ⟨R, hR⟩ := exists_abs_le_of_hasCompactSupport hc
  let B := max R 0
  have hB : 0 ≤ B := le_max_right _ _
  have hsupport : ∀ u, k u ≠ 0 → |u| ≤ B := fun u hu => (hR u hu).trans (le_max_left _ _)
  let C := Real.exp (B/2) * ((∫ u : ℝ, ‖k u‖) + ∫ u : ℝ, ‖deriv (deriv k) u‖)
  refine Summable.of_norm_bounded ((zero_sum_inv_sq d j hA₀ hloc).mul_left C) (fun z => ?_)
  have hm : 0 ≤ (ord d j z : ℝ) := Nat.cast_nonneg _
  have h1 := norm_paperFT_le (hk.continuous.integrable_of_hasCompactSupport hc) hsupport (gammaOf z)
  have h2 := norm_paperFT_mul_sq_le hk hsupport (gammaOf z)
  have hσ := abs_gammaOf_im_le (ρ := z.val) ⟨z.property.2.1.le, z.property.2.2.le⟩
  have hexp : Real.exp (|(gammaOf z).im| * B) ≤ Real.exp (B/2) := by
    apply Real.exp_le_exp.mpr
    calc |(gammaOf z).im| * B ≤ (1/2)*B := mul_le_mul_of_nonneg_right hσ hB
         _ = B/2 := by ring
  have hd : 0 < 1 + Complex.normSq (gammaOf z) := by linarith [Complex.normSq_nonneg (gammaOf z)]
  have hb : ‖paperFT k (gammaOf z)‖ ≤ C / (1 + Complex.normSq (gammaOf z)) := by
    apply (le_div_iff₀ hd).mpr
    rw [Complex.normSq_eq_norm_sq, mul_add, mul_one]
    apply (add_le_add h1 h2).trans
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_right hexp (add_nonneg (integral_nonneg fun _ => norm_nonneg _)
      (integral_nonneg fun _ => norm_nonneg _))
  change ‖((ord d j z : ℕ) : ℂ) * paperFT k (gammaOf z)‖ ≤ C * ((ord d j z : ℝ) / _)
  rw [norm_mul, Complex.norm_natCast]
  calc (ord d j z : ℝ) * ‖paperFT k (gammaOf z)‖ ≤ (ord d j z : ℝ) * (C / _) :=
          mul_le_mul_of_nonneg_left hb hm
       _ = _ := by ring

/-- The remaining residue equation is needed only on the genuine carrier at c=5/4. -/
def RectangleIdentity (d : Family q J) (j : Fin J) : Prop :=
  ∀ k : ℝ → ℂ, ContDiff ℝ 2 k → HasCompactSupport k →
    contour (d.χ j) k (5/4) = ∑' z, zeroTerm d j k z

theorem formula_of_localCount_rectangle_shift (d : Family q J) (j : Fin J) {A₀ : ℝ}
    (hA₀ : 1 ≤ A₀) (hcount : IntegerLocalCount d j A₀) (hrect : RectangleIdentity d j)
    (harch : ArchimedeanShift (d.χ j)) : W3ClassicalBridge.ExplicitFormula d j :=
  explicitFormula_of_residue_and_shift d j (fun k hk hc =>
    ⟨summable_zeroTerm_of_count d j hA₀ hcount hk hc, hrect k hk hc⟩) harch

end W5Formula
