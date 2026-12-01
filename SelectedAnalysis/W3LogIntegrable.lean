module

public import SelectedAnalysis.W2UnweightedLaw
public import Mathlib.Analysis.SpecialFunctions.Integrability.Log

public section

noncomputable section
open Filter MeasureTheory Set W2Coeff W2Selection SelectedEnergy.Analytic
open scoped Topology symmDiff Interval

namespace W3Log

/-- On every physical-height affine line, even at a zero, the total Lean logarithm
of the actual Dirichlet L-function modulus is integrable over a finite interval. -/
theorem logNorm_intervalIntegrable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hn : χ ≠ 1) (σ c a b : ℝ) :
    IntervalIntegrable (fun v : ℝ =>
      Real.log ‖χ.LFunction ((σ : ℂ) + (v / c : ℝ) * Complex.I)‖) volume a b := by
  apply MeromorphicOn.intervalIntegrable_log_norm
  intro x _
  apply AnalyticAt.meromorphicAt
  apply AnalyticAt.comp ((χ.differentiable_LFunction hn).analyticAt _).restrictScalars
  have hv : AnalyticAt ℝ (fun v : ℝ => ((v / c : ℝ) : ℂ)) x :=
    (Complex.ofRealCLM.analyticAt _).comp analyticAt_id.div_const
  exact analyticAt_const.add (hv.mul analyticAt_const)

/-- Supplies the integrability conjunct in the original analytic selector A1 input.
The quantitative integral bound is separate. -/
theorem logError_integrable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hn : χ ≠ 1) (T : ℝ) : IntegrableOn (logError χ T) (omega T) := by
  have hlog := logNorm_intervalIntegrable χ hn (1/2) (cT T) (V T) (2*V T)
  have hcrit : (fun v => Real.log ‖χ.LFunction (point T v)‖) =
      (fun v => Real.log ‖χ.LFunction (((1/2:ℝ):ℂ) + (v / cT T : ℝ) * Complex.I)‖) := by
    funext v
    simp [point,SelectedAnalysis.crit]
  have hp : Continuous (proxy χ T) := continuous_iff_continuousAt.mpr fun x =>
    (short_hasDerivAt χ T (X T) (W2A6.N T) x).continuousAt
  unfold logError omega
  have h : IntervalIntegrable (fun v => Real.log ‖χ.LFunction (point T v)‖) volume (V T) (2*V T) := by
    rw [hcrit]
    exact hlog
  exact ((h.const_mul (Real.sqrt (2/W T))).sub (hp.intervalIntegrable _ _)).abs.1

theorem selector_from_rate {q J : ℕ} [NeZero q] (d : Family q J) (j : Fin J) {C : ℝ}
    (hrate : ∀ᶠ T : ℝ in atTop, ∀ k,
      (∫ v in omega T, logError (d.χ k) T v) ≤ V T*C*W T^(-(3/8:ℝ))) :
    Tendsto (fun T : ℝ => (W2Window.mu T).real (trueWinner d T j ∆ proxyWinner d T j))
      atTop (𝓝 0) := by
  apply actual_selector_vanish d j
  exact hrate.mono fun T h k => ⟨logError_integrable _ (d.nonprincipal k) T, h k⟩

end W3Log
