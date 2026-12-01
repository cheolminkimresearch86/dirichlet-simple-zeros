module

public import SelectedAnalysis.W4FourSmooth
public import SelectedAnalysis.W5FormulaFourier
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Complex Set Filter W3Actual W4Four FourierTransform
open scoped Topology Convolution Pointwise
namespace W5Mollifier

def radius (n : ℕ) : ℝ := 1 / ((n:ℝ)+1)
lemma radius_pos (n : ℕ) : 0 < radius n := by unfold radius; positivity
lemma radius_le (n : ℕ) : radius n ≤ 1 := by
  unfold radius
  rw [div_le_iff₀ (by positivity)]
  simp

def smoothed (f : ℝ → ℂ) (n : ℕ) : ℝ → ℂ :=
  ψ (radius_pos n) ⋆[ContinuousLinearMap.lsmul ℝ ℝ] f

theorem smooth {f : ℝ → ℂ} (hf : Continuous f) (n : ℕ) : ContDiff ℝ 2 (smoothed f n) :=
  (bump (radius_pos n)).hasCompactSupport_normed.contDiff_convolution_left _
    (bump (radius_pos n)).contDiff_normed hf.locallyIntegrable

theorem compact {f : ℝ → ℂ} (hc : HasCompactSupport f) (n : ℕ) :
    HasCompactSupport (smoothed f n) :=
  (bump (radius_pos n)).hasCompactSupport_normed.convolution _ hc

theorem common_support {f : ℝ → ℂ} (hc : HasCompactSupport f) :
    ∃ B : ℝ, ∀ n t, smoothed f n t ≠ 0 → |t| ≤ B := by
  obtain ⟨B,hB⟩ := W5Formula.exists_abs_le_of_hasCompactSupport hc
  refine ⟨1+B,?_⟩
  intro n t ht
  have h := MeasureTheory.support_convolution_subset (ContinuousLinearMap.lsmul ℝ ℝ)
    (μ:=volume) (f:=ψ (radius_pos n)) (g:=f) ht
  obtain ⟨u,hu,v,hv,rfl⟩ := h
  change u ∈ Function.support ((bump (radius_pos n)).normed volume) at hu
  rw [(bump (radius_pos n)).support_normed_eq,Metric.mem_ball,Real.dist_eq,sub_zero] at hu
  exact (abs_add_le _ _).trans (add_le_add (hu.le.trans (radius_le n)) (hB v hv))

theorem point_limit {f : ℝ → ℂ} (hf : Continuous f) (t : ℝ) :
    Tendsto (fun n => smoothed f n t) atTop (𝓝 (f t)) :=
  ContDiffBump.convolution_tendsto_right_of_continuous (φ:=fun n => bump (radius_pos n))
    tendsto_one_div_add_atTop_nhds_zero_nat hf t

/-- Exact multiplier in the Work 3 paper transform convention. -/
theorem ft_mul {f : ℝ → ℂ} (hf : Continuous f) (hc : HasCompactSupport f) (n : ℕ) (r : ℝ) :
    paperFT (smoothed f n) r =
      (invR (ψ (radius_pos n)) (-r/(2*Real.pi)) : ℂ) * paperFT f r := by
  let φ := ψ (radius_pos n)
  have h : smoothed f n = liftR φ ⋆[ContinuousLinearMap.mul ℂ ℂ] f := by
    funext t
    change (∫ u : ℝ, φ u • f (t-u)) = ∫ u : ℝ, (φ u : ℂ) * f (t-u)
    simp [Complex.real_smul]
  rw [W5Formula.paperFT_ofReal_eq_fourier,W5Formula.paperFT_ofReal_eq_fourier,h,
    Real.fourier_mul_convolution_eq (f₁:=liftR φ) (f₂:=f) (bump (radius_pos n)).integrable_normed.ofReal
      (hf.integrable_of_hasCompactSupport hc)]
  have hφ := congrFun (lift_inv φ (ψ_even (radius_pos n))) (-r/(2*Real.pi))
  rw [even_inv_eq φ (ψ_even (radius_pos n))] at hφ
  rw [←hφ]
  rfl

theorem ft_bound {f : ℝ → ℂ} (hf : Continuous f) (hc : HasCompactSupport f) (n : ℕ) (r : ℝ) :
    ‖paperFT (smoothed f n) r‖ ≤ ‖paperFT f r‖ := by
  rw [ft_mul hf hc,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) (inv_bump_bound _ _)

theorem ft_limit {f : ℝ → ℂ} (hf : Continuous f) (hc : HasCompactSupport f) (r : ℝ) :
    Tendsto (fun n => paperFT (smoothed f n) r) atTop (𝓝 (paperFT f r)) := by
  let w := -r/(2*Real.pi)
  have hz : Tendsto radius atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have h := (tendsto_const_nhds (x:=2*Real.pi)).mul hz |>.mul (tendsto_const_nhds (x:=|w|))
  have h' : Tendsto (fun n => invR (ψ (radius_pos n)) w) atTop (𝓝 1) := by
    apply (tendsto_iff_dist_tendsto_zero).2
    apply squeeze_zero (fun n => dist_nonneg) (fun n => inv_bump_error (radius_pos n) w)
    simpa using h
  simpa only [ft_mul hf hc,Complex.ofReal_one,one_mul,w,Function.comp_apply] using
    ((Complex.continuous_ofReal.tendsto 1).comp h').mul (tendsto_const_nhds (x:=paperFT f r))

end W5Mollifier
