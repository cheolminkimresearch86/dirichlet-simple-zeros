module

public import W10CGLParentTransfer
public import W10CGLSignProfile
public import SelectedAnalysis.W6Nonvacuity

public section

namespace W10CGLRaw
set_option maxRecDepth 16384

theorem original_statement : goal (6792/10000) :=
  of_transfer parent_transfer (fun t ht => (W10CGL.Q_pos t ht).le) W10CGL.inner W10CGL.outer

open Filter SelectedEnergy.Analytic

/-- The old fixed-family theorem supplies a strip, finite counts, and the
eventually positive denominator for every allowed size, including one. -/
theorem fixed_strip_counts {q J : ℕ} [NeZero q] (d : Family q J) (hg : ComponentGRH d) :
    (∃ l r : ℝ, FixedStrip d l r) ∧
    ∀ l r : ℝ, FixedStrip d l r →
      (∀ H : ℝ, (simpleLocations d H).Finite ∧ (occurrences d l r H).Finite) ∧
      (∀ᶠ H : ℝ in atTop, 0 < wholeCount d l r H) := by
  obtain ⟨_, strip, window⟩ := W6End.original_fixed_finite q J d hg
  refine ⟨strip, fun l r hs => ?_⟩
  obtain ⟨hf, hp, _⟩ := window l r hs
  exact ⟨fun H => ⟨(hf H).2.subset (simple_subset_odd d H), (hf H).1⟩, hp⟩

/-- The component-GRH implication specializes to an existing family at each
positive finite dimension.  Family existence itself is unconditional. -/
theorem families_at_each_size (J : ℕ) (hJ : 0 < J) :
    ∃ q : ℕ, Nat.Prime q ∧ ∃ hq : NeZero q, ∃ d : @Family q J hq,
      ComponentGRH d → ∀ l r : ℝ, FixedStrip d l r →
      (6792/10000:ℝ) ≤ liminf (fun H : ℝ => (simpleCount d H : ℝ)/wholeCount d l r H) atTop := by
  obtain ⟨q,hp,hq,⟨d⟩⟩ := W6Nonvacuity.family_exists J hJ
  exact ⟨q,hp,hq,d,(equivalent _).mpr original_statement q J d⟩

theorem singleton_mod_five :
    ∃ d : Family 5 1, ComponentGRH d → ∀ l r : ℝ, FixedStrip d l r →
      (6792/10000:ℝ) ≤ liminf (fun H : ℝ => (simpleCount d H : ℝ)/wholeCount d l r H) atTop := by
  obtain ⟨d⟩ := W6Nonvacuity.family_one
  exact ⟨d,(equivalent _).mpr original_statement 5 1 d⟩

end W10CGLRaw

#print W10CGLRaw.goal
#check W10CGLRaw.equivalent
#check W10CGLRaw.original_statement
#print axioms W10CGLRaw.original_statement
#check W10CGLRaw.fixed_strip_counts
#print axioms W10CGLRaw.fixed_strip_counts
