module

public import SelectedAnalysis.W2FixedStrip
public import SelectedAnalysis.OriginalStatement

@[expose] public section

open SelectedEnergy.Analytic
open scoped Topology

namespace W5JensenObligations

/-- Unproved analytic obligation (G). The exponent of the negative real part
is uniform in the strip width. The multiplicative constant may depend on it. -/
def polynomialGrowth (q J : ℕ) [NeZero q] (d : Family q J) : Prop :=
  ∀ c R : ℝ, 0 < R → ∃ C : ℝ, 0 < C ∧
    ∀ s : ℂ, |s.re - c| ≤ R → 2 ≤ |s.im| →
      ‖familySum d s‖ ≤ C * (1 + |s.im|) ^ (1 + max 0 (-s.re))

/-- A sharp upper count for one preselected strip, as obtained on paper by
integrating Jensen disks. No assertion of an inhabitant is made here. -/
def averagedBudget (q J : ℕ) [NeZero q] (d : Family q J) (l r c : ℝ) : Prop :=
  ∀ R : ℝ, max 1 (c-l) < R → ∃ B : ℝ,
    ∀ᶠ H : ℝ in Filter.atTop,
      2 * (R - (c-l) - (c-l) * Real.log (R / (c-l))) *
          (wholeCount d l r H : ℝ) ≤
        (1 + R / Real.pi) * (H * Real.log H) + B * H

/-- A fixed additive loss of four in the vertical exponent still gives the
degree-one leading zero count after increasing the fixed Jensen radius. -/
def polynomialGrowth4 (q J : ℕ) [NeZero q] (d : Family q J) : Prop :=
  ∀ c R : ℝ, 0 < R → ∃ C : ℝ, 0 < C ∧
    ∀ s : ℂ, |s.re - c| ≤ R → 2 ≤ |s.im| →
      ‖familySum d s‖ ≤ C * (1 + |s.im|) ^ (4 + max 0 (-s.re))

end W5JensenObligations
