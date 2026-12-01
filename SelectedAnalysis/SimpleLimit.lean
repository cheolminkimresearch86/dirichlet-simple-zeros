module

public import Mathlib.Order.LiminfLimsup
public import Mathlib.Data.Real.Archimedean
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

@[expose] public section

namespace SelectedEnergy.Multiplicity

open Filter


noncomputable def proportion (n d : ℕ) : ℝ := (n : ℝ) / (d : ℝ)

theorem proportion_nonneg (n d : ℕ) : 0 ≤ proportion n d :=
  div_nonneg (Nat.cast_nonneg n) (Nat.cast_nonneg d)

theorem proportion_le_one {n d : ℕ} (h : n ≤ d) : proportion n d ≤ 1 := by
  by_cases hd : d = 0
  · simp [proportion, hd]
  · have hpos : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero hd
    apply (div_le_iff₀ hpos).mpr
    simpa using (show (n : ℝ) ≤ (d : ℝ) by exact_mod_cast h)

theorem normalized_multiplicity (N O S : ℕ) (h : 3*O ≤ N+2*S) :
    3 * proportion O N ≤ 1 + 2*proportion S N := by
  have hm : (3:ℝ) * O ≤ N + 2*(S:ℝ) := by exact_mod_cast h
  change 3*((O:ℝ)/N) ≤ 1+2*((S:ℝ)/N)
  by_cases hn : N = 0
  · simp [hn]
  · have hpos : (0:ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hn
    calc
      3 * ((O:ℝ) / N) = (3 * O) / N := (mul_div_assoc _ _ _).symm
      _ ≤ ((N:ℝ) + 2 * S) / N := (div_le_div_iff_of_pos_right hpos).mpr hm
      _ = 1 + 2 * ((S:ℝ) / N) := by rw [add_div, div_self hpos.ne', mul_div_assoc]

/-- The height parameter is real. Boundedness needed for the real liminf is
derived from the natural counts. The odd-position bound itself is an input. -/
theorem liminf_transfer (N O S : ℝ → ℕ)
    (h₁ : ∀ T, S T ≤ N T) (h₂ : ∀ T, 3 * O T ≤ N T + 2 * S T)
    (b : ℝ) (hOdd : b ≤ liminf (fun T => proportion (O T) (N T)) atTop) :
    (3*b-1)/2 ≤ liminf (fun T => proportion (S T) (N T)) atTop := by
  let o := fun T : ℝ => proportion (O T) (N T)
  let s := fun T : ℝ => proportion (S T) (N T)
  change b ≤ liminf o atTop at hOdd
  change (3*b-1)/2 ≤ liminf s atTop
  have ho₀ : (atTop : Filter ℝ).IsBoundedUnder (· ≥ ·) o :=
    isBoundedUnder_of_eventually_ge (Eventually.of_forall fun T => proportion_nonneg _ _)
  have hs₀ : (atTop : Filter ℝ).IsBoundedUnder (· ≥ ·) s :=
    isBoundedUnder_of_eventually_ge (Eventually.of_forall fun T => proportion_nonneg _ _)
  have hs₁ : (atTop : Filter ℝ).IsCoboundedUnder (· ≥ ·) s := by
    apply isCoboundedUnder_ge_of_le (atTop : Filter ℝ) (f := s) (x := (1:ℝ))
    intro T
    apply proportion_le_one
    exact h₁ T
  apply (le_liminf_iff hs₁ hs₀).mpr
  intro y hy
  have hz : (2*y+1)/3 < b := by linarith
  have hev := eventually_lt_of_lt_liminf (hz.trans_le hOdd) ho₀
  exact hev.mono (fun T hT => by
    have hfin : 3*o T ≤ 1+2*s T := normalized_multiplicity _ _ _ (h₂ T)
    linarith)

end SelectedEnergy.Multiplicity
