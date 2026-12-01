module

public import SelectedAnalysis.W3WideYoung
public import SelectedAnalysis.W3NarrowFourth
public import SelectedAnalysis.W3LogSelberg

public section

noncomputable section
open Set Filter MeasureTheory W2Coeff W2Calls W2FourierActual W2Window W2Selection
open SelectedEnergy.Analytic W3ClassicalBridge W3Log
open scoped Topology
namespace W3SelectedLimits

/-- Fourth-moment supply for any fixed real Schwartz kernel. Only the independent
classical formula and component GRH are invoked, even for large bandwidths. -/
theorem actual_fourth {q J : ℕ} [NeZero q] (d : Family q J) (grh : ComponentGRH d)
    (j : Fin J) (ef : ExplicitFormula d j) (K : SchwartzMap ℝ ℝ) :
    ∃ M : ℝ, ∀ᶠ T : ℝ in atTop, (∫ v,W2ComponentCount.actualD d j K T v^4 ∂mu T) ≤ M :=
  W3Wide.from_normalized_cell d j K (W3NarrowFourth.normalized_cell_fourth d grh j ef)

/-- Both true-winner limits for potentially different admissible kernels.
The two remaining raw log estimates need only hold componentwise on this family. -/
theorem true_winner_limits {q n : ℕ} [NeZero q] (d : Family q (n+1)) (grh : ComponentGRH d)
    (j : Fin (n+1)) (ef : ExplicitFormula d j)
    {A B : ℝ}
    (hshift : ∀ k, ∀ᶠ T : ℝ in atTop,
      (∫ v, |lineLog (d.χ k) (1/2) T v-lineLog (d.χ k) (1/2+1/Real.log (X T)) T v| ∂mu T)
        ≤ A*(Real.log T / Real.log (X T)))
    (hsel : ∀ k, ∀ᶠ T : ℝ in atTop,
      (∫ v, |lineLog (d.χ k) (1/2+1/Real.log (X T)) T v-selbergPoly (d.χ k) T v| ∂mu T)
        ≤ B*(Real.log T / Real.log (X T)))
    (K H : SchwartzMap ℝ ℝ) (he : Function.Even (K : ℝ→ℝ)) (heH : Function.Even (H : ℝ→ℝ))
    (hn : ∀v,0≤H v) (hm : (∫ x:ℝ,H x)=1)
    {a b : ℝ} (h0 : 0<a) (h1 : a<1) (b0 : 0<b) (b1 : b<1)
    (hs : tsupport (transform K) ⊆ Ioo (-a) a) (hsH : tsupport (transform H) ⊆ Ioo (-b) b) :
    Tendsto (fun T => ∫v in trueWinner d T j, W2ComponentCount.actualD d j K T v^2 ∂mu T)
        atTop (𝓝 (W2SquareWinner.fourierEnergy K a / ((n+1:ℕ):ℝ))) ∧
    Tendsto (fun T => ∫v in trueWinner d T j, W2ComponentCount.actualD d j H T v ∂mu T)
        atTop (𝓝 (1/((n+1:ℕ):ℝ))) := by
  obtain ⟨M,hM⟩ := actual_fourth d grh j ef K
  have rate := Filter.eventually_all.mpr fun k =>
    W3Log.rate_from_two_log_estimates (d.χ k) (d.nonprincipal k) (hshift k) (hsel k)
  exact ⟨selected_A4 d grh j ef K he h0 h1 hs hM rate,
    selected_A5 d grh j ef H hn heH hm b0 b1 hsH rate⟩

end W3SelectedLimits
