module

public import W7Limits
public import W7FilteredGrid
public import W7Singleton

@[expose] public section

noncomputable section
open Set Filter Topology SelectedEnergy.Analytic W2Coeff
namespace W7Arrays
variable {q J : ℕ} [NeZero q]

abbrev layout (d : Family q J) (j₀ : Fin J) (T R : ℝ) (S : Finset ℕ) :=
  W4Clusters.makeLayout (fun i => W4Clusters.sizes d j₀ T R (W4Clusters.blockId S i)) 0 S.card
abbrev ord (d : Family q J) (j₀ : Fin J) (T R : ℝ) (S : Finset ℕ) (b : ℕ) :=
  W4Clusters.ord d j₀ T R (W4Clusters.blockId S b)
abbrev cost (d : Family q J) (j₀ : Fin J) (T R : ℝ) (S : Finset ℕ) (k : ℝ → ℝ) :=
  SelectedEnergy.RealTransfer.energy (fun b i j =>
    k (cT T * ord d j₀ T R S b i - cT T * ord d j₀ T R S b j)) 0 (layout d j₀ T R S)

private theorem enum_sum {M : Type*} [AddCommMonoid M] (s : Finset ℕ) (f : ℕ → M) :
    (∑ i : Fin s.card, f (W4Clusters.blockId s i)) = ∑ i ∈ s, f i := by
  simp only [W4Clusters.active_id]
  calc _ = ∑ x ∈ Finset.univ.map (s.orderEmbOfFin rfl).toEmbedding, f x := (Finset.sum_map _ _ _).symm
       _ = _ := by rw [Finset.map_orderEmbOfFin_univ]

theorem count_eq (d : Family q J) (j₀ : Fin J) (T R : ℝ) (S : Finset ℕ) :
    (SelectedEnergy.Finite.n (layout d j₀ T R S) : ℝ) =
    ∑ b ∈ S, ((W4Clusters.slots d j₀ T R b).length : ℝ) := by
  rw [layout,W4Clusters.make_count,Nat.cast_sum]
  simp only [Nat.zero_add]
  simp_rw [(W4Clusters.actual_spec _ _ _ _ _).1]
  exact enum_sum S (fun b => ((W4Clusters.slots d j₀ T R b).length : ℝ))

theorem energy_eq (d : Family q J) (j₀ : Fin J) (T R : ℝ) (S : Finset ℕ) (k : ℝ → ℝ) :
    cost d j₀ T R S k = ∑ b ∈ S, W4Row.pairCost (W4Clusters.slots d j₀ T R b) k (cT T) := by
  rw [cost,layout,W4Clusters.make_energy,←enum_sum]
  apply Finset.sum_congr rfl
  intro b _
  simp only [Nat.zero_add]
  rw [(W4Clusters.actual_spec _ _ _ _ _).1]
  unfold W4Clusters.squareSum W4Row.pairCost
  rw [←Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i _
  rw [←Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro j _
  simp [ord,W4Clusters.ord,i.isLt,j.isLt]

theorem energy_full (d : Family q J) (j₀ : Fin J) (T R : ℝ) (k : ℝ → ℝ) :
    W7Limits.E d j₀ k T R = cost d j₀ T R (W4Blocks.keptIndices d T R) k :=
  (W4Regroup.layout_energy d j₀ T R k).symm

def FilterBudget (d : Family q J) (j₀ : Fin J) (Y : ℝ → Fin J → ℝ → ℝ) (k : ℝ → ℝ) (C : ℝ) : Prop :=
  ∀ ε > 0, ∃ R : ℝ, 0 < R ∧ ∀ᶠ T : ℝ in atTop,
    let S := W7Filter.remaining d (Y T) T R
    (1-ε)*W2Denominator.scale T ≤ (SelectedEnergy.Finite.n (layout d j₀ T R S):ℝ) ∧
    cost d j₀ T R S k ≤ (C+ε)*W2Denominator.scale T ∧
    ((layout d j₀ T R S).length:ℝ) ≤ ε*W2Denominator.scale T

/-- Full-array budgets and asymptotically few removed cells imply the surviving
slot bounds via Cauchy-Schwarz at the original fixed block width. -/
theorem filter_budget (d : Family q J) (j₀ : Fin J) (Y : ℝ → Fin J → ℝ → ℝ)
    (k : ℝ → ℝ) (hk : Continuous k) (h0 : k 0=1) (hn : ∀ z, 0≤k z) (C : ℝ)
    (bud : W7Limits.Budgets d j₀ k C)
    (rare : ∀ R>0, Tendsto (fun T => ((W7Filter.discarded d (Y T) T R).card:ℝ)/W2Selection.V T) atTop (𝓝 0)) :
    FilterBudget d j₀ Y k C := by
  intro ε hε
  have hp : 0<ε/2 := half_pos hε
  obtain ⟨R,hr,tail⟩ := bud (ε/2) hp
  refine ⟨R,hr,?_⟩
  let S := fun T => W7Filter.discarded d (Y T) T R
  let K := fun T => W4Blocks.keptIndices d T R
  have ce : ∀ᶠ T : ℝ in atTop,
      (∑ b ∈ K T, W4Row.pairCost (W4Clusters.slots d j₀ T R b) k (cT T)) ≤
      (max (C+ε/2) 0)*W2Selection.V T := by
    filter_upwards [tail,W4Blocks.V_infty.eventually_gt_atTop 0] with T ht hv
    rw [←energy_eq,←energy_full,W4LimitAlgebra.scale_eq]
    exact ht.2.1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      ((W4LimitAlgebra.scale_eq T) ▸ hv.le))
  have lim := W7Filter.loss_vanish d j₀ k hk.continuousAt h0 hn R S K
    (.of_forall (fun _ => Finset.sdiff_subset)) (le_max_right _ _) ce (rare R hr)
  filter_upwards [tail,lim.eventually_lt_const hp,W2Denominator.scale_eventually_pos] with T h hl hv
  dsimp only
  rw [W4LimitAlgebra.scale_eq] at hl
  have conservation := W7Filter.remaining_budgets d j₀ (Y T) T R k hn
  dsimp only at conservation
  have hh := h.1
  change (1-ε/2)*_ ≤ (SelectedEnergy.Finite.n (layout _ _ _ _ (K T)):ℝ) at hh
  rw [count_eq] at hh
  obtain ⟨cnt,en,nb⟩ := conservation
  rw [count_eq,energy_eq,layout,W4Clusters.make_length]
  have ee := h.2.1
  rw [energy_full,energy_eq] at ee
  have bb := h.2.2
  change ((W4Clusters.layout d j₀ T R).length:ℝ) ≤ _ at bb
  rw [W4Clusters.actual_length] at bb
  have lose := (div_lt_iff₀ hv).mp hl
  dsimp [S] at lose
  dsimp [K] at hh
  have nbl : ((W7Filter.remaining d (Y T) T R).card:ℝ) ≤ ((W4Blocks.keptIndices d T R).card:ℝ) := by exact_mod_cast nb
  refine ⟨?_,en.trans (ee.trans ?_),nbl.trans (bb.trans ?_)⟩
  · linarith only [cnt,hh,lose]
  · apply mul_le_mul_of_nonneg_right _ hv.le; linarith
  · apply mul_le_mul_of_nonneg_right _ hv.le; linarith

end W7Arrays
