module

public import W7Geometry
public import W7ActualFilter

public section

open Filter Set Topology SelectedEnergy.Analytic W2CosineCost

namespace W7End
variable {q J : ℕ} [NeZero q]

/-- Once the analytic estimates and contour comparison have been supplied,
only the three simultaneous budgets on the original rows depend on the kernel. -/
theorem general_transfer (d : Family q J) (hg : ComponentGRH d) (j₀ : Fin J)
    (k : ℝ → ℝ) (hk : Continuous k) (h0 : k 0 = 1) (hn : ∀ x, 0 ≤ k x)
    (C : ℝ) (h : W7Limits.Budgets d j₀ k C) {l r : ℝ} (hs : FixedStrip d l r) :
    2-C ≤ liminf (fun H : ℝ => (simpleCount d H : ℝ) / wholeCount d l r H) atTop :=
  W7Transfer.general_transfer d hg j₀ (W7Transfer.Yplus d) k hk h0 hn C h
    (fun R hr => W7Filter.actual_discard_vanish d hg (R:=R) hr)
    (W7Geometry.border d hg j₀ k) hs

/-- Direct simple-position density for the actual sum in each admissible fixed strip. -/
theorem simple_fixed_finite (d : Family q J) (hg : ComponentGRH d) (l r : ℝ)
    (hs : FixedStrip d l r) :
    bStar ≤ liminf (fun H : ℝ => (simpleCount d H : ℝ) / wholeCount d l r H) atTop := by
  apply le_of_forall_lt
  intro y hy
  have hl : ∀ᶠ a : ℝ in nhdsWithin 1 (Iio 1), a<1 := self_mem_nhdsWithin
  have hr : ∀ᶠ a : ℝ in nhdsWithin 1 (Iio 1), 0<a :=
    eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds (by norm_num : (0:ℝ)<1))
  obtain ⟨a,ha,hp,hcost⟩ := (hl.and (hr.and (scaled_cost_limit.eventually_const_lt hy))).exists
  let j₀ := W2Completion.anchor d
  exact hcost.trans_le (general_transfer d hg j₀ (W4Cos.pair a) (W4Cos.pair_cont a)
    (W4Cos.pair_zero hp) (W4Cos.pair_nonneg a) _ (W7Limits.cosine_budgets d hg j₀ ⟨hp,ha⟩) hs)

theorem exact_target : W7Specification.Target := fun _ _ _ d hg l r hs =>
  simple_fixed_finite d hg l r hs

end W7End
