module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

noncomputable section
open Filter MeasureTheory Set
open scoped SchwartzMap Topology

namespace W10EPBandCost

/-- The objective applied to a real frequency profile on the unit band. -/
def objective (w : ℝ → ℝ) : ℝ := w 0 + ∫ u in (-1 : ℝ)..1, |u| * w u

/-- Actual cost convergence of the first cutoff. Global integrability of the
frequency profile is unnecessary. -/
theorem first_cutoff (w : ℝ → ℝ) (hw : Continuous w) (g : 𝓢(ℝ, ℝ)) (hg : g 0 = 1) :
    Tendsto (fun n : ℕ => objective (fun u => w u * g (u / (n : ℝ)))) atTop
      (𝓝 (objective w)) := by
  let μ : Measure ℝ := volume.restrict (Ioc (-1 : ℝ) 1)
  have hi : Integrable (fun u : ℝ => |u| * w u) μ := by
    apply ((continuous_abs.mul hw).integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have conv : Tendsto (fun n : ℕ => ∫ u : ℝ, |u| * (w u * g (u / (n : ℝ))) ∂μ)
      atTop (𝓝 (∫ u : ℝ, |u| * w u ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence
      (fun u : ℝ => ‖|u| * w u‖ * SchwartzMap.seminorm ℝ 0 0 g)
    · intro n
      exact (continuous_abs.mul (hw.mul (g.continuous.comp
        (continuous_id.div_const (n : ℝ))))).aestronglyMeasurable
    · exact hi.norm.mul_const _
    · intro n
      filter_upwards with u
      rw [← mul_assoc, norm_mul]
      exact mul_le_mul_of_nonneg_left (g.norm_le_seminorm ℝ _) (norm_nonneg _)
    · filter_upwards with u
      have pt := g.continuous.continuousAt.tendsto.comp
        (tendsto_const_nhds (x := u) |>.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))
      simpa [hg] using (tendsto_const_nhds (x := |u|)).mul ((tendsto_const_nhds (x := w u)).mul pt)
  simpa [objective, hg, intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1), μ]
    using (tendsto_const_nhds (x := w 0)).add conv

end W10EPBandCost
