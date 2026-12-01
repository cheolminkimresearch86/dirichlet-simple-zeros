module

public import SelectedAnalysis.W4LayoutArray

@[expose] public section

noncomputable section
open Set W2Coeff SelectedEnergy.Analytic
namespace W4Row

/-- The physical ordinates in one normalized row, in order with multiplicity. -/
def row {q J : ℕ} [NeZero q] (d : Family q J) (j : Fin J) (T left R : ℝ) : List ℝ :=
  W4Layout.ordinates d j T ((fun t : ℝ => cT T*t) ⁻¹' Ioc left (left+R))

/-- Every ordered pair of occurrence slots in this same row. -/
def pairCost (l : List ℝ) (k : ℝ → ℝ) (c : ℝ) : ℝ :=
  ∑ i : Fin l.length, ∑ h : Fin l.length, k (c*l[i.val]-c*l[h.val])

end W4Row
