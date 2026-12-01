module

public import SelectedAnalysis.W4DecayEstimate
public import SelectedAnalysis.W4DecayFinish
public import SelectedAnalysis.W4EnvelopeTail

public section
noncomputable section
open W4Cos Real Set MeasureTheory

namespace W4Decay
/-- Decay on the full real line for the signed inverse transform of the
square root of the actual cosine self-convolution. -/
theorem K0_decay {a : ℝ} (ha : 0<a) (ha1 : a<1) :
    ∃ C : ℝ, 0<C ∧ ∀ v : ℝ, |K0 a v| ≤ C/(1+|v|)^(3/2:ℝ) := by
  obtain ⟨C,hC,hk,hd⟩ := weighted_bounds ha ha1
  apply global_of_half ha hC
  intro w hw δ hδ hδa hprod
  have he : (∫ x in (0:ℝ)..a,g a x*cos (w*x)) = ∫ x in (0:ℝ)..a,H a x*cos (w*x) := by
    apply intervalIntegral.integral_congr
    intro x hx
    change g a x * cos (w*x) = H a x * cos (w*x)
    rw [g_right ha (uIcc_of_le ha.le ▸ hx)]
  rw [he]
  exact osc_bound ha ha1 hδ hδa hw hprod hC hk hd

/-- The genuine bin suprema give a single summable cover for the signed cosine
kernel, with no Schwartz regularity assumption on this kernel. -/
theorem K0_cover {a : ℝ} (ha : 0<a) (ha1 : a<1) :
    ∃ w : ℤ → ℝ, (∀ n, 0≤w n) ∧ Summable w ∧ W4Envelope.Covers (K0 a) w := by
  obtain ⟨C,hC,h⟩ := K0_decay ha ha1
  have hc := W4Envelope.covers_of_decay (by norm_num : (0:ℝ)≤3/2) hC.le h
  exact ⟨_,W4Envelope.binSup_nonneg hc,
    W4Envelope.binSup_summable_of_decay (by norm_num : (1:ℝ)<3/2) hC.le h,
    W4Envelope.binSup_covers hc⟩

end W4Decay
