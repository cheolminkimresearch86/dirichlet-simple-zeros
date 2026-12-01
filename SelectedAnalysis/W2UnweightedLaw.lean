module

public import SelectedAnalysis.W2UnweightedMoments
public import SelectedAnalysis.W2GaussianWeak

public section

noncomputable section
open Filter MeasureTheory W2Coeff SelectedEnergy.Analytic
open scoped Topology symmDiff NNReal
namespace W2Selection

theorem law_weak {q J : ℕ} [NeZero q] (d : Family q J) (j : Fin J) :
    Tendsto (law d.χ) atTop (𝓝 (gaussian J)) := by
  have h := W2GaussianWeak.weak_polynomials (law d.χ) 1 (law_integrable d) (fun P => by
    simpa only [NNReal.coe_one,one_mul] using law_polynomials d j P)
  have eq : (1:NNReal) • W2GaussianWeak.standard J = gaussian J := (one_smul NNReal _).trans (by rfl)
  rw [eq] at h
  exact h

theorem actual_near_time_vanish {q J : ℕ} [NeZero q] (d : Family q J) (j : Fin J) :
    Tendsto (fun T : ℝ => volume.real (nearTime d.χ T ∩ omega T) / V T) atTop (𝓝 0) :=
  near_time_vanish _ (law_weak d j)

/-- The only unresolved arithmetic input for the unweighted logarithm-selector
disagreement is A1 on the actual L-functions. -/
theorem actual_selector_vanish {q J : ℕ} [NeZero q] (d : Family q J) (j : Fin J) {C : ℝ}
    (hA1 : ∀ᶠ T : ℝ in atTop, ∀ j, IntegrableOn (logError (d.χ j) T) (omega T) ∧
      (∫ v in omega T, logError (d.χ j) T v) ≤ V T*C*W T^(-(3/8:ℝ))) :
    Tendsto (fun T : ℝ => (W2Window.mu T).real (trueWinner d T j ∆ proxyWinner d T j)) atTop (𝓝 0) :=
  selector_vanish d j (law_weak d j) hA1

end W2Selection
