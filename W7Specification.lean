module

public import SelectedAnalysis.W6Final
public import SelectedAnalysis.W6Nonvacuity

@[expose] public section
open Filter SelectedEnergy.Analytic
namespace W7Specification
/-- Proposed strengthened conclusion at the original real heights and fixed strip. -/
def Target : Prop :=
  ∀ (q J : ℕ) [NeZero q] (d : Family q J), ComponentGRH d →
    ∀ (l r : ℝ), FixedStrip d l r →
      bStar ≤ liminf (fun H : ℝ => (simpleCount d H : ℝ) / wholeCount d l r H) atTop
#print Target
#check W6End.original_fixed_finite
#check W6End.simple_fixed_finite
#check W6Nonvacuity.family_exists
#check W6Nonvacuity.family_at_prime
end W7Specification
