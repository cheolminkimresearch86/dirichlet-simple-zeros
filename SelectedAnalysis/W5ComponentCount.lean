module

public import SelectedAnalysis.W5ComponentJensen
public import SelectedAnalysis.W5ComponentGrowth

public section

noncomputable section
open SelectedEnergy.Analytic
namespace W5ComponentCount

/-- Every actual component has a local logarithmic zero-count bound at every
real height, counting analytic multiplicities in the full critical strip. -/
theorem unit_count {q J : ℕ} [NeZero q] (d : Family q J) (j : Fin J) :
    ∃ C : ℝ, 0≤C ∧ W3ZeroShell.UnitCount (W3ZeroShell.mass d j) C := by
  obtain ⟨C,hC,hg⟩ := W5ComponentGrowth.component_disk_growth d j
  exact unit_count_of_disk_growth d j hC hg (W5ComponentGrowth.center_lower d j)

end W5ComponentCount
