module

public import SelectedAnalysis.W2CountWinner
public import SelectedAnalysis.W2UnweightedLaw

public section

noncomputable section
open Set Filter MeasureTheory W2FourierActual W2Calls W2Polynomial W2Window
open scoped Topology BigOperators
namespace W2ComponentCount
open SelectedEnergy.Analytic SelectedEnergy.WeightedGaussian W2Selection
variable {q J : ℕ} [NeZero q]

/-- Full weak convergence of the positive actual count-weighted law, before
winner selection, conditional only on the analytic dyadic-window L² approximation. -/
theorem count_weak (d : Family q J) (j : Fin J) (H : SchwartzMap ℝ ℝ)
    (hn : ∀v,0≤H v) (he : Function.Even (H : ℝ→ℝ)) (hm : (∫x:ℝ,H x)=1)
    {a : ℝ} (h0 : 0<a) (h1 : a<1) (hs : tsupport (transform H) ⊆ Ioo (-a) a)
    (happrox : Tendsto (fun T => ∫ v,(actualD d j H T v-D (d.χ j) (fourierWeight H) a T v)^2 ∂mu T)
      atTop (𝓝 0)) :
    Tendsto (finiteCount d j H) atTop (𝓝 (W2GaussianWeak.standard J)) := by
  have h := W2GaussianWeak.weak_polynomials (finiteCount d j H) 1
    (fun T P => countLaw_poly_integrable d j H hn P T)
    (fun P => by simpa [finiteCount_measure] using positive_count_moments d j H hn he hm h0 h1 hs happrox P)
  simpa using h

/-- A5 for the original family, with the two analytical V3 inputs shown as
inequalities. No weak law, exceptional-set bound, or moment hypothesis remains. -/
theorem A5 {C : ℝ} (d : Family q J) (j : Fin J) (H : SchwartzMap ℝ ℝ)
    (hn : ∀v,0≤H v) (he : Function.Even (H : ℝ→ℝ)) (hm : (∫x:ℝ,H x)=1)
    {a : ℝ} (h0 : 0<a) (h1 : a<1) (hs : tsupport (transform H) ⊆ Ioo (-a) a)
    (happrox : Tendsto (fun T => ∫ v,(actualD d j H T v-D (d.χ j) (fourierWeight H) a T v)^2 ∂mu T)
      atTop (𝓝 0))
    (hA1 : ∀ᶠ T : ℝ in atTop, ∀ k, IntegrableOn (logError (d.χ k) T) (omega T) ∧
      (∫ v in omega T,logError (d.χ k) T v) ≤ V T*C*W2Coeff.W T^(-(3/8:ℝ))) :
    Tendsto (fun T => ∫v in trueWinner d T j,actualD d j H T v ∂mu T) atTop (𝓝 (1/(J:ℝ))) := by
  cases J with
  | zero => exact Fin.elim0 j
  | succ n =>
    have hweak := count_weak d j H hn he hm h0 h1 hs happrox
    exact selected_from_disagreement d j H hn h0 h1 hs happrox hweak (actual_selector_vanish d j hA1)

end W2ComponentCount
