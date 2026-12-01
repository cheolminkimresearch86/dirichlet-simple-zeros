module

public import SelectedAnalysis.SimpleOriginal
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic.FieldSimp

@[expose] public section

noncomputable section
namespace W2Denominator
open Filter SelectedEnergy.Analytic SelectedEnergy.Multiplicity Topology

def scale (H : ℝ) := H * Real.log H / (2 * Real.pi)

theorem scale_eventually_pos : ∀ᶠ H : ℝ in atTop, 0 < scale H := by
  filter_upwards [eventually_gt_atTop (1:ℝ)] with H hh
  exact div_pos (mul_pos (by linarith) (Real.log_pos hh)) (by positivity)

theorem odd_le_whole {q J : ℕ} [NeZero q] (d : Family q J) (l r H : ℝ)
    (hl : l < 1/2) (hr : 1/2 < r) : oddCount d H ≤ wholeCount d l r H := by
  have h := finite_simple_bound d l r H hl hr
  have h' : simpleCount d H ≤ oddCount d H :=
    Set.ncard_le_ncard (simple_subset_odd d H) (finite_window_data d l r H).2
  omega

/-- Eventual one-sided envelopes suffice for both positivity and the ratio.
The upper-envelope formulation has the extended-real limsup semantics even
if a real-valued function were unbounded. No lower asymptotic for N is used. -/
theorem family_ratio {q J : ℕ} [NeZero q] (d : Family q J) (l r b : ℝ)
    (hl : l < 1/2) (hr : 1/2 < r) (hb : 0<b)
    (hO : ∀ y<b, ∀ᶠ H : ℝ in atTop, y < (oddCount d H:ℝ)/scale H)
    (hN : ∀ z>1, ∀ᶠ H : ℝ in atTop, (wholeCount d l r H:ℝ)/scale H < z) :
    (∀ᶠ H : ℝ in atTop, 0 < wholeCount d l r H) ∧
      b ≤ liminf (oddProportion d l r) atTop := by
  have posN : ∀ᶠ H : ℝ in atTop, 0 < wholeCount d l r H := by
    filter_upwards [hO 0 hb,scale_eventually_pos] with H hp hs
    have hc : 0 < (oddCount d H:ℝ) := by exact (div_pos_iff_of_pos_right hs).mp hp
    exact (show 0<oddCount d H by exact_mod_cast hc).trans_le (odd_le_whole d l r H hl hr)
  refine ⟨posN,?_⟩
  have hbot : (atTop : Filter ℝ).IsBoundedUnder (· ≥ ·) (oddProportion d l r) :=
    isBoundedUnder_of_eventually_ge (Eventually.of_forall fun _ => proportion_nonneg _ _)
  have htop : (atTop : Filter ℝ).IsCoboundedUnder (· ≥ ·) (oddProportion d l r) :=
    isCoboundedUnder_ge_of_le _ (fun H => proportion_le_one (odd_le_whole d l r H hl hr))
  apply (le_liminf_iff htop hbot).mpr
  intro y hy
  by_cases hy0 : y≤0
  · filter_upwards [hO (b/2) (by linarith), scale_eventually_pos,posN] with H ho hs hn
    have : 0 < (oddCount d H:ℝ) := (div_pos_iff_of_pos_right hs).mp (lt_trans (by linarith) ho)
    exact lt_of_le_of_lt hy0 (div_pos this (by exact_mod_cast hn))
  · have yp : 0<y := lt_of_not_ge hy0
    let z := ((b/y)+1)/2
    have hz : 1 < z := by dsimp [z]; linarith [(one_lt_div yp).mpr hy]
    have hyz : y*z < b := by
      have eqn : y*z = (b+y)/2 := by dsimp [z]; field_simp [yp.ne'] <;> ring
      rw [eqn]; linarith
    filter_upwards [hO (y*z) hyz,hN z hz,scale_eventually_pos,posN] with H ho hn hs hp
    apply (lt_div_iff₀ (show 0 < (wholeCount d l r H:ℝ) by exact_mod_cast hp)).mpr
    have h1 := (lt_div_iff₀ hs).mp ho
    have h2 := (div_lt_iff₀ hs).mp hn
    calc _ < y * (z * scale H) := mul_lt_mul_of_pos_left h2 yp
         _ = (y*z)*scale H := (mul_assoc _ _ _).symm
         _ < _ := h1
end W2Denominator
