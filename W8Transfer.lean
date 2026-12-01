module

public import W8Dilation
public import W8SpectralTransfer

public section
noncomputable section
open Filter Set MeasureTheory SelectedEnergy.Analytic
open scoped Topology ContDiff
namespace W8Transfer
/-- Unit-band transfer from a smooth spectrum with a nonnegative normalized inverse. -/
theorem density {q J : ℕ} [NeZero q] (d : Family q J) (hg : ComponentGRH d)
    (w : ℝ → ℝ) (cw : ContDiff ℝ ∞ w) (iw : Integrable w) (he : Function.Even w)
    (h0 : W4Four.invR w 0 = 1) (hn : ∀ x, 0 ≤ W4Four.invR w x)
    (hin : ∀ u, |u| ≤ 1 → 0 ≤ w u) (hout : ∀ u, 1 ≤ |u| → w u ≤ 0)
    {l r : ℝ} (hs : FixedStrip d l r) :
    2-(w 0 + (∫ u in (-1:ℝ)..1, |u| * w u)) ≤
      liminf (fun H : ℝ => (simpleCount d H : ℝ) / wholeCount d l r H) atTop := by
  rw [even_cost w cw.continuous he]
  apply density_of_dilated d hg (W2Completion.anchor d) w iw h0 hn _ hs
  intro a ha ha1
  refine W8SpectralTransfer.budgets d hg _ _ ?_ ?_ ?_ ha ha1 ?_ ?_
  · unfold dilate
    exact (cw.comp (contDiff_id.div_const a)).div_const a
  · exact (iw.comp_div ha.ne').div_const a
  · intro u
    change w (-u/a)/a = w (u/a)/a
    rw [neg_div, he]
  · intro u hu
    apply div_nonneg _ ha.le
    apply hin
    rw [abs_div,abs_of_pos ha]
    exact (div_le_one ha).2 hu
  · intro u hu
    apply div_nonpos_of_nonpos_of_nonneg _ ha.le
    apply hout
    rw [abs_div,abs_of_pos ha]
    exact (one_le_div ha).2 hu
end W8Transfer
