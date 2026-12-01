module

public import W8SpectralRows
public import W8SquareMajorant
public import W8EnergyProfile

public section

noncomputable section
open Filter Set Real MeasureTheory SelectedEnergy.Analytic
open scoped Topology ContDiff
namespace W8SpectralTransfer

/-- An integrable smooth real even profile with the indicated signs supplies the
Work 7 budgets at its inverse transform. Each comparison retains every row and slot. -/
theorem budgets {q J : ℕ} [NeZero q] (d : Family q J) (hg : ComponentGRH d) (j₀ : Fin J)
    (w : ℝ → ℝ) (cw : ContDiff ℝ ∞ w) (iw : Integrable w) (he : Function.Even w)
    {a : ℝ} (ha : 0<a) (ha1 : a<1)
    (hin : ∀ u, |u| ≤ a → 0 ≤ w u) (hout : ∀ u, a ≤ |u| → w u ≤ 0) :
    W7Limits.Budgets d j₀ (W4Four.invR w) (w 0+2*∫ u in (0:ℝ)..a, u*w u) := by
  intro ε hε
  let b := (a+1)/2
  have hab : a < b := by dsimp [b]; linarith
  have hb : b < 1 := by dsimp [b]; linarith
  let η := ε/8
  have hη : 0 < η := by positivity
  obtain ⟨g, eg, sg, lo, hi⟩ := W8SquareMajorant.majorant w cw he ha hab hη hout
  have costs := W8SquareMajorant.cost_le w cw.continuous g ha hab hb hη hin hout hi
  have bg := W8EnergyProfile.square_budgets d hg j₀ g eg (ha.trans hab) hb sg
  obtain ⟨R,hR,ht⟩ := bg (ε/2) (by positivity)
  refine ⟨R,hR,?_⟩
  filter_upwards [ht,W2Denominator.scale_eventually_pos] with T hr hT
  have e := W8SpectralRows.energy_le d j₀ cw.continuous iw (g.continuous.pow 2)
    ((g.memLp 2).integrable_sq) lo T R
  have heps : ε/2 ≤ ε := by linarith
  have cnt := mul_le_mul_of_nonneg_right (show 1-ε ≤ 1-ε/2 by linarith) hT.le
  have loss : (g 0^2+2*(∫ u in (0:ℝ)..b, u*g u^2))+ε/2 ≤
      (w 0+2*(∫ u in (0:ℝ)..a,u*w u))+ε := by dsimp only [η] at costs; linarith
  exact ⟨cnt.trans hr.1,e.trans (hr.2.1.trans (mul_le_mul_of_nonneg_right loss hT.le)),
    hr.2.2.trans (mul_le_mul_of_nonneg_right heps hT.le)⟩

end W8SpectralTransfer
