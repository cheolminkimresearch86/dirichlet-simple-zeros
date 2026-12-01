module

public import W7Boundary
public import W7ActualFilter

public section

noncomputable section
open Set Filter MeasureTheory SelectedEnergy.Analytic W2Coeff W2Selection W4Blocks
open scoped Topology
namespace W7Boundary
variable {q J : ℕ} [NeZero q]

/-- Direct application of the actual shifted logarithms and the surviving kept cells;
every point of the closed analytic contour obeys strict Rouché dominance. -/
theorem surviving_border (d : Family q J) (hg : ComponentGRH d) (j₀ : Fin J)
    {R : ℝ} (hR : 0<R) :
    ∀ᶠ T : ℝ in atTop, ∀ i ∈ W7Filter.remaining d (fun j => W7Analytic.shifted (d.χ j) T) T R,
    ∀ l r : ℝ, l ≤ r → cT T*l ∈ block (left d T R i) R →
      cT T*r ∈ block (left d T R i) R → cT T*l ∉ bad d T → cT T*r ∉ bad d T →
      ∀ s ∈ W5Residue.RectangleBorder (lower T l) (upper T r),
        ‖W5Den.completed d s - term d (winner d j₀ T R i) s‖ < ‖term d (winner d j₀ T R i) s‖ := by
  classical
  filter_upwards [rectangle_border d hg j₀ hR,W2Scales.X_atTop.eventually_gt_atTop 1] with T h hx i hi
  have bound := W7Filter.R4 d hg hx hi
  apply h i (Finset.mem_filter.mp hi).1
  intro v hv j
  exact bound v (Ioc_subset_Icc_self hv) j

end W7Boundary
