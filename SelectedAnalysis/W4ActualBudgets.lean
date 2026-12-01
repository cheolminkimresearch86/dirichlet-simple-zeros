module

public import SelectedAnalysis.W4WindowBudgets
public import SelectedAnalysis.W4WindowFromRoots
public import SelectedAnalysis.W4A7

public section

noncomputable section
open Filter Set W2Selection SelectedEnergy.Analytic W2LayoutCost W4Blocks W3ClassicalBridge
namespace W4ActualBudgets

/-- The actual sorted occurrence arrays, complete brackets and the actual A7 theorem
leave only the per-component square-root energy estimate to be supplied to this interface. -/
theorem family {q n : ℕ} [NeZero q] (d : Family q (n+1)) (grh : ComponentGRH d)
    (j₀ : Fin (n+1)) (ef : ∀ j, ExplicitFormula d j) {U S : ℝ}
    (shift : ShiftBound d U) (selberg : SelbergBound d S) (k : ℝ→ℝ) {C : ℝ}
    (hC : 0≤C)
    (h : ∀ j δ, 0<δ → ∀ᶠ _L : ℝ in atTop, ∀ᶠ R : ℝ in atTop, ∀ᶠ T : ℝ in atTop,
       Real.sqrt (W4WindowBudgets.componentEnergy d j₀ j k T R / V T) ≤
         Real.sqrt (C/((n+1:ℕ):ℝ)) + δ) :
    ∀ ε>0, ∀ᶠ T : ℝ in atTop, ∃ w : Window d T k,
      (1-ε)*W2Denominator.scale T ≤ (SelectedEnergy.Finite.n w.bs:ℝ) ∧
      pairEnergy w ≤ (C+ε)*W2Denominator.scale T ∧ (w.bs.length:ℝ) ≤ ε*W2Denominator.scale T := by
  intro ε he
  exact W4WindowBudgets.eventually_costs d j₀ he
    (W4A7.total d grh j₀ ef shift selberg he)
    (W4LimitAlgebra.sum_of_component_sqrt _ hC h he)
    (fun _ hr => W4Clusters.window_exists d j₀ grh hr k)

end W4ActualBudgets
