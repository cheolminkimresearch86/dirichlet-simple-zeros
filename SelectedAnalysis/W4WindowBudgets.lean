module

public import SelectedAnalysis.W4Regroup
public import SelectedAnalysis.W4LimitAlgebra

@[expose] public section

noncomputable section
open Filter Set W2Selection W2Coeff SelectedEnergy.Analytic W2LayoutCost
namespace W4WindowBudgets

variable {q J : ℕ} [NeZero q]

/-- Ordered occurrence-pair energy in the retained rows with the specified winner. -/
def componentEnergy (d : Family q J) (j₀ j : Fin J) (k : ℝ → ℝ) (T R : ℝ) : ℝ :=
  ∑ i : Fin (W4Won.won d j₀ T R j).card,
      W4Row.pairCost (W4Row.row d j T (W4Won.edges d j₀ T R j i) R) k (cT T)

/-- Forward the two row estimates and geometry through the *same* window. -/
theorem costs (d : Family q J) (j₀ : Fin J) {T R ε C : ℝ} {k : ℝ→ℝ}
    (w : Window d T k) (hbs : w.bs = W4Clusters.layout d j₀ T R)
    (hord : w.ord = W4Clusters.actualOrd d j₀ T R) (hR : 0<R)
    (hVR : R≤V T) (he : 0<ε) (heR : 1/ε≤R)
    (count : (1-ε)*V T ≤ ∑ j, ((W4Won.slots d j₀ j T R).length:ℝ))
    (energy : (∑ j, componentEnergy d j₀ j k T R) ≤ (C+ε)*V T) :
    (1-ε)*W2Denominator.scale T ≤ (SelectedEnergy.Finite.n w.bs:ℝ) ∧
    pairEnergy w ≤ (C+ε)*W2Denominator.scale T ∧
    (w.bs.length:ℝ) ≤ ε*W2Denominator.scale T := by
  rw [←W4LimitAlgebra.scale_eq]
  refine ⟨?_,?_,?_⟩
  · rwa [hbs,W4Regroup.layout_count d j₀ T hR]
  · rwa [pairEnergy,hbs,hord,W4Regroup.layout_energy]
  · rw [hbs]
    exact W4LimitAlgebra.card_budget (hR.le.trans hVR) hR he heR
      (W4Clusters.actual_length_bound d j₀ T R hR hVR)

/-- Intersect all three true tails on a single grid; no selection after observing F. -/
theorem eventually_costs (d : Family q J) (j₀ : Fin J) {k : ℝ→ℝ} {C ε : ℝ} (he : 0<ε)
    (count : ∀ᶠ _L : ℝ in atTop, ∀ᶠ R : ℝ in atTop, ∀ᶠ T : ℝ in atTop,
      (1-ε)*V T ≤ ∑ j, ((W4Won.slots d j₀ j T R).length:ℝ))
    (energy : ∀ᶠ _L : ℝ in atTop, ∀ᶠ R : ℝ in atTop, ∀ᶠ T : ℝ in atTop,
      (∑ j, componentEnergy d j₀ j k T R) ≤ (C+ε)*V T)
    (geo : ∀ R : ℝ, 0<R → ∀ᶠ T : ℝ in atTop, ∃ w : Window d T k,
      w.bs = W4Clusters.layout d j₀ T R ∧ w.ord = W4Clusters.actualOrd d j₀ T R) :
    ∀ᶠ T : ℝ in atTop, ∃ w : Window d T k,
      (1-ε)*W2Denominator.scale T ≤ (SelectedEnergy.Finite.n w.bs:ℝ) ∧
      pairEnergy w ≤ (C+ε)*W2Denominator.scale T ∧ (w.bs.length:ℝ) ≤ ε*W2Denominator.scale T := by
  obtain ⟨R,h1,heR,tail⟩ := W4LimitAlgebra.fix_scales he count energy
  have hr : 0<R := by linarith
  filter_upwards [tail,geo R hr,W4Blocks.V_infty.eventually_ge_atTop R] with T hc hg hv
  obtain ⟨w,hbs,hord⟩ := hg
  exact ⟨w,costs d j₀ w hbs hord hr hv he heR hc.1 hc.2⟩

end W4WindowBudgets
