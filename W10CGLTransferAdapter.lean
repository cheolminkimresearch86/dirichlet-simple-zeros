module

public import W10CGLWitness
public import W10CGLRawTarget

@[expose] public section

noncomputable section
open MeasureTheory Filter SelectedEnergy.Analytic
open scoped ContDiff
namespace W10CGLRaw
open W10CGL W10CGLWitness
set_option maxRecDepth 8192

/-- The signature of the previous Work 8 density transfer, stated over the
same real-part inverse Fourier integral. -/
def UnitBandTransfer : Prop :=
  ∀ {q J : ℕ} [NeZero q] (d : Family q J), ComponentGRH d →
    ∀ (w : ℝ → ℝ), ContDiff ℝ ∞ w → Integrable w → Function.Even w →
    W10EPFour.invR w 0 = 1 → (∀ x, 0 ≤ W10EPFour.invR w x) →
    (∀ u, |u| ≤ 1 → 0 ≤ w u) → (∀ u, 1 ≤ |u| → w u ≤ 0) →
    ∀ {l r : ℝ}, FixedStrip d l r →
    2 - (w 0 + ∫ u in (-1:ℝ)..1, |u| * w u) ≤ liminf
      (fun H : ℝ => (simpleCount d H : ℝ)/wholeCount d l r H) atTop

theorem of_transfer (transfer : UnitBandTransfer)
    (hp : ∀ t : ℝ, 0 ≤ t → 0 ≤ Q t)
    (inner : ∀ u : ℝ, |u| ≤ 1 → 0 ≤ W10CGL.spectrum u)
    (outer : ∀ u : ℝ, 1 ≤ |u| → W10CGL.spectrum u ≤ 0) : goal (6792/10000) := by
  rw [← equivalent]
  intro q J _ d hg l r hstrip
  have admissible := test_admissible_of_signs hp outer
  have h := transfer d hg W10CGL.spectrum spectrum_smooth spectrum_integrable spectrum_even
    test_origin admissible.2.2.1 inner outer hstrip
  have hcost : W10CGL.spectrum 0 + (∫ u in (-1:ℝ)..1, |u| * W10CGL.spectrum u) < 6604/5000 :=
    W10CGL.cost_lt
  linarith only [h,hcost]

end W10CGLRaw
