module

public import SelectedAnalysis.W4ActualBudgets
public import SelectedAnalysis.W4EndpointInputs
public import SelectedAnalysis.W4EnergyBudget
public import SelectedAnalysis.SimpleOriginal

public section

noncomputable section
open Filter Set SelectedEnergy.Analytic W2LayoutCost
namespace W4End

/-- Work 4 conditional endpoint. All selected means, retained-row geometry,
ordered pair estimates and successive limiting operations below are proved in the project. -/
theorem original_of_four (E : FormulaInput) (Lshift : ShiftInput)
    (Lselberg : SelbergInput) (D : DenominatorInput) : OriginalV3 := by
  refine W3End.original_of_layouts_one_strip ?_ D
  intro q J inst d grh a ha
  cases J with
  | zero =>
    exact (Nat.lt_irrefl 0 d.allowed_size).elim
  | succ n =>
    obtain ⟨U,shift⟩ := Lshift q (n+1) d grh
    obtain ⟨S,selberg⟩ := Lselberg q (n+1) d grh
    have ef := E q (n+1) d grh
    let j₀ : Fin (n+1) := 0
    refine ⟨W4Cos.pair a,W4Cos.pair_zero ha.1,W4Cos.pair_nonneg a,W4Cos.pair_cont a,?_⟩
    refine W4ActualBudgets.family d grh j₀ ef shift selberg _ (W4LimitAlgebra.cosine_cost_nonneg ha.1) ?_
    intro j δ hδ
    exact W4EnergyBudget.component_upper d grh j₀ j (ef j) shift selberg ha.1 ha.2 hδ

/-- The distinct simple-zero consequence, for the same fixed strip and whole count. -/
theorem simple_of_four (E : FormulaInput) (Lshift : ShiftInput)
    (Lselberg : SelbergInput) (D : DenominatorInput) {q J : ℕ} [NeZero q]
    (d : Family q J) (hg : ComponentGRH d) (l r : ℝ) (hf : FixedStrip d l r) :
    (3*bStar-1)/2 ≤ Filter.liminf
      (fun H => (simpleCount d H : ℝ) / (wholeCount d l r H : ℝ)) atTop :=
  simple_density_of_originalV3 (original_of_four E Lshift Lselberg D) d hg l r hf

end W4End
