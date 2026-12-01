module
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Data.Set.Card
public import Mathlib.Order.LiminfLimsup

@[expose] public section
noncomputable section
open Filter
open scoped BigOperators

namespace DirichletStrict

/-- Conditions on the original data, with no assumption on their zeros. -/
def Admissible {q J : ℕ} [NeZero q] (χ : Fin J → DirichletCharacter ℂ q) (b θ : Fin J → ℝ) : Prop :=
  1 < q ∧ 0 < J ∧ Function.Injective χ ∧
  (∀ j, (χ j).IsPrimitive) ∧ (∀ j, χ j ≠ 1) ∧
  ((∀ j, (χ j).Even) ∨ (∀ j, (χ j).Odd)) ∧
  (∀ j, b j ≠ 0) ∧
  ∀ j, (Complex.exp ((θ j : ℂ) * Complex.I)) ^ 2 = star ((χ j).rootNumber)

variable {q J : ℕ} [NeZero q]

def actualSum (χ : Fin J → DirichletCharacter ℂ q) (b θ : Fin J → ℝ) (z : ℂ) : ℂ :=
  ∑ j, ((b j : ℂ) * Complex.exp ((θ j : ℂ) * Complex.I)) * (χ j).LFunction z

def ComponentGRH (χ : Fin J → DirichletCharacter ℂ q) : Prop :=
  ∀ (j : Fin J) (z : ℂ), 0 < z.re → z.re < 1 →
    (χ j).LFunction z = 0 → z.re = (1 : ℝ) / 2

def ValidStrip (F : ℂ → ℂ) (l r : ℝ) : Prop :=
  l < (1 : ℝ) / 2 ∧ (1 : ℝ) / 2 < r ∧
  ∃ H₀ : ℝ, ∀ z : ℂ, H₀ < z.im → F z = 0 → l < z.re ∧ z.re < r

def simpleSet (F : ℂ → ℂ) (H : ℝ) : Set ℂ :=
  {z | z.re = (1 : ℝ) / 2 ∧ 0 < z.im ∧ z.im ≤ H ∧ F z = 0 ∧ (analyticOrderAt F z).toNat = 1}

def taggedSet (F : ℂ → ℂ) (l r H : ℝ) : Set (ℂ × ℕ) :=
  {v | l < v.1.re ∧ v.1.re < r ∧ 0 < v.1.im ∧ v.1.im ≤ H ∧
    F v.1 = 0 ∧ v.2 < (analyticOrderAt F v.1).toNat}

theorem admissible_spec (χ : Fin J → DirichletCharacter ℂ q) (b θ : Fin J → ℝ) :
    Admissible χ b θ ↔ 1 < q ∧ 0 < J ∧ Function.Injective χ ∧
      (∀ j, (χ j).IsPrimitive) ∧ (∀ j, χ j ≠ 1) ∧
      ((∀ j, (χ j).Even) ∨ (∀ j, (χ j).Odd)) ∧
      (∀ j, b j ≠ 0) ∧
      ∀ j, (Complex.exp ((θ j : ℂ) * Complex.I)) ^ 2 = star ((χ j).rootNumber) := Iff.rfl

theorem sum_spec (χ : Fin J → DirichletCharacter ℂ q) (b θ : Fin J → ℝ) (z : ℂ) :
    actualSum χ b θ z =
      ∑ j, ((b j : ℂ) * Complex.exp ((θ j : ℂ) * Complex.I)) * (χ j).LFunction z := rfl

theorem component_grh_spec (χ : Fin J → DirichletCharacter ℂ q) :
    ComponentGRH χ ↔ ∀ (j : Fin J) (z : ℂ), 0 < z.re → z.re < 1 →
      (χ j).LFunction z = 0 → z.re = (1 : ℝ) / 2 := Iff.rfl

theorem strip_spec (F : ℂ → ℂ) (l r : ℝ) :
    ValidStrip F l r ↔ l < (1 : ℝ) / 2 ∧ (1 : ℝ) / 2 < r ∧
      ∃ H₀ : ℝ, ∀ z : ℂ, H₀ < z.im → F z = 0 → l < z.re ∧ z.re < r := Iff.rfl

theorem simple_set_spec (F : ℂ → ℂ) (H : ℝ) (z : ℂ) :
    z ∈ simpleSet F H ↔ z.re = (1 : ℝ) / 2 ∧ 0 < z.im ∧ z.im ≤ H ∧
      F z = 0 ∧ (analyticOrderAt F z).toNat = 1 := Iff.rfl

theorem tagged_set_spec (F : ℂ → ℂ) (l r H : ℝ) (v : ℂ × ℕ) :
    v ∈ taggedSet F l r H ↔ l < v.1.re ∧ v.1.re < r ∧ 0 < v.1.im ∧ v.1.im ≤ H ∧
      F v.1 = 0 ∧ v.2 < (analyticOrderAt F v.1).toNat := Iff.rfl

end DirichletStrict
