module

public import SelectedAnalysis.OriginalStatement

@[expose] public section

noncomputable section
open Filter Set Complex SelectedEnergy.Analytic
namespace W10CGLRaw

/-- Work 10's threshold with the full linear combination and with the multiplicity
tag retained in the denominator. The GRH clause ranges over the components only. -/
def goal (v : ℝ) : Prop :=
  ∀ (q J : ℕ) [NeZero q] (d : Family q J),
    let F := fun z : ℂ =>
      ∑ j, ((d.b j : ℂ) * Complex.exp ((d.θ j : ℂ) * Complex.I)) * (d.χ j).LFunction z
    (∀ (j : Fin J) (z : ℂ), 0 < z.re → z.re < 1 → (d.χ j).LFunction z = 0 → z.re = 1/2) →
    ∀ l r : ℝ, (l < 1/2 ∧ 1/2 < r ∧ ∃ H₀ : ℝ, ∀ z : ℂ, H₀ < z.im → F z = 0 →
      l < z.re ∧ z.re < r) →
    v ≤ liminf (fun H : ℝ =>
      (({z : ℂ | z.re = 1/2 ∧ 0 < z.im ∧ z.im ≤ H ∧ F z = 0 ∧
        (analyticOrderAt F z).toNat = 1} : Set ℂ).ncard : ℝ) /
      (({m : ℂ × ℕ | l < m.1.re ∧ m.1.re < r ∧ 0 < m.1.im ∧ m.1.im ≤ H ∧
        F m.1 = 0 ∧ m.2 < (analyticOrderAt F m.1).toNat} : Set (ℂ × ℕ)).ncard : ℝ)) atTop

theorem equivalent (v : ℝ) :
    (∀ (q J : ℕ) [NeZero q] (d : Family q J), ComponentGRH d → ∀ l r : ℝ, FixedStrip d l r →
      v ≤ liminf (fun H : ℝ => (simpleCount d H : ℝ) / wholeCount d l r H) atTop) = goal v := rfl

end W10CGLRaw
