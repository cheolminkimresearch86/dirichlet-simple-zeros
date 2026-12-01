module

public import W7Brackets
public import W7SingletonRectangle
public import W7Transfer
public import W7SurvivingBoundary
public import W7ActualFilter

public section

noncomputable section
open Set Filter Topology SelectedEnergy.Finite SelectedEnergy.Analytic SelectedAnalysis SelectedAnalysis.V3Finite
open W7Singleton W2Coeff W7Boundary
namespace W7Geometry
variable {q J : ℕ} [NeZero q] {d : Family q J}

/-- The physical boundaries are obtained from the same original rows used in the cost.
Shared clean cuts and the shifted-line estimates give strict domination at all boundary points. -/
theorem border (d : Family q J) (hg : ComponentGRH d) (j₀ : Fin J) (K : ℝ→ℝ) :
    W7Transfer.BorderSupply d j₀ (W7Transfer.Yplus d) K := by
  classical
  intro R hr
  have logX := Real.tendsto_log_atTop.comp W2Scales.X_atTop
  filter_upwards [W7Brackets.window_exists d j₀ hg hr K,
    W7Boundary.surviving_border d hg j₀ hr,logX.eventually_gt_atTop 2,eventually_gt_atTop (0:ℝ)]
    with T hw border hX ht
  change 2 < Real.log (X T) at hX
  let S := W7Filter.keptPlus d T R
  have sub : S ⊆ W4Blocks.keptIndices d T R := Finset.filter_subset _ _
  obtain ⟨w,hbs,hord,hwin,hb⟩ := hw S sub
  have hh : 0<width T := one_div_pos.mpr (by linarith)
  have hh' : width T<1/2 := (div_lt_div_iff₀ (by linarith : 0<Real.log (X T)) (by norm_num : 0<(2:ℝ))).mpr (by linarith)
  refine ⟨w,hbs,hord,hh,hh',?_⟩
  intro i _
  obtain ⟨mem,cl,cr,box⟩ := hb i
  let b := W4Clusters.blockId S (tag w.bs i).block
  have le := (w.ordered i).le
  have bd := border b mem _ _ le (box ⟨le_rfl,le⟩) (box ⟨le,le_rfl⟩) cl cr
  rw [hwin]
  have el : ll w i (width T) = lower T (w.left i) := by
    apply Complex.ext <;> simp [ll,lower,W5Shift.atHeight]
  have er : ur w i (width T) = upper T (w.right i) := by
    apply Complex.ext <;> simp [ur,upper,W5Shift.atHeight]
  change ∀ s ∈ W5Residue.RectangleBorder (ll w i (width T)) (ur w i (width T)), ‖W5Den.completed d s-term d (W7Brackets.actualWin d j₀ T R S (tag w.bs i).block) s‖ < ‖term d (W7Brackets.actualWin d j₀ T R S (tag w.bs i).block) s‖
  rw [el,er]
  exact bd

end W7Geometry
