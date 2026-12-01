module

public import SelectedAnalysis.W2ExplicitBridge

@[expose] public section

noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace W3ZeroShell

/-- Unconditional (order-independent) sum over nontrivial zeros of every sign.
The analytic multiplicity is retained, even for a zero of ordinate zero. -/
def mass {q J : ℕ} [NeZero q] (d : SelectedEnergy.Analytic.Family q J) (j : Fin J) (z : ℂ) : ℝ := by
  classical
  exact if 0<z.re ∧ z.re<1 ∧ (d.χ j).LFunction z=0
    then ((analyticOrderAt (d.χ j).LFunction z).toNat : ℝ) else 0

theorem mass_nonneg {q J : ℕ} [NeZero q] (d : SelectedEnergy.Analytic.Family q J) (j : Fin J) (z : ℂ) :
    0 ≤ mass d j z := by classical unfold mass; split <;> positivity

def signedD {q J : ℕ} [NeZero q] (d : SelectedEnergy.Analytic.Family q J) (j : Fin J)
    (K : ℝ → ℝ) (T v : ℝ) : ℝ :=
  ∑' z : ℂ, mass d j z * K (v-W2Coeff.cT T*z.im)

/-- Classical input, stated for arbitrary finite subsets to avoid assuming a priori
summability of any global signed-ordinate series. Closed unit intervals suffice. -/
def UnitCount (w : ℂ → ℝ) (C : ℝ) : Prop :=
  ∀ u : ℝ, ∀ F : Finset ℂ, (∀ z ∈ F, z.im ∈ Icc u (u+1)) →
    ∑ z ∈ F, w z ≤ C*Real.log (2+|u|)

end W3ZeroShell
