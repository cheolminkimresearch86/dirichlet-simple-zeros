module

public import SelectedAnalysis.WeightedGaussian
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.MeasureTheory.Function.L2Space

public section

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal
namespace SelectedEnergy.W2WeightTransfer
variable {α ι : Type*} [MeasurableSpace α]

private theorem real_cs (μ : Measure α) (f g : α → ℝ) (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (∫ x, |f x| * |g x| ∂μ) ≤ Real.sqrt (∫ x, f x^2 ∂μ) * Real.sqrt (∫ x, g x^2 ∂μ) := by
  have h := integral_mul_norm_le_Lp_mul_Lq (μ:=μ) (p:=2) (q:=2) (f:=f) (g:=g)
      Real.HolderConjugate.two_two (by simpa using hf) (by simpa using hg)
  simpa [Real.norm_eq_abs,Real.rpow_two,Real.sqrt_eq_rpow,one_div,sq_abs] using h

/-- Variation controls every restriction to a measurable winner event. -/
theorem square_variation (μ : Measure α) (f g : α → ℝ) (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (∫ x, |f x^2-g x^2| ∂μ) ≤
      Real.sqrt (∫ x, (f x-g x)^2 ∂μ) * Real.sqrt (∫ x, (f x+g x)^2 ∂μ) := by
  convert real_cs μ (fun x => f x-g x) (fun x => f x+g x) (hf.sub hg) (hf.add hg) using 1
  congr 1
  funext x
  rw [←abs_mul]
  ring_nf

theorem linear_variation (μ : Measure α) [IsProbabilityMeasure μ] (f g : α → ℝ)
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (∫ x, |f x-g x| ∂μ) ≤ Real.sqrt (∫ x, (f x-g x)^2 ∂μ) := by
  simpa using real_cs μ (fun x => f x-g x) (fun _ => 1) (hf.sub hg) (memLp_const 1)

theorem square_selector (μ : Measure α) (A : Set α) (f g : α → ℝ)
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    |∫ x in A, (f x^2-g x^2) ∂μ| ≤
      Real.sqrt (∫ x, (f x-g x)^2 ∂μ) * Real.sqrt (∫ x, (f x+g x)^2 ∂μ) := by
  have hi := (hf.integrable_sq.sub hg.integrable_sq).abs
  refine (abs_integral_le_integral_abs).trans ?_
  exact (setIntegral_le_integral hi (Eventually.of_forall fun x => abs_nonneg _)).trans
    (square_variation μ f g hf hg)

theorem square_selector_vanish {l : Filter ι} (μ : ι → Measure α) (A : ι → Set α)
    (f g : ι → α → ℝ) (hf : ∀ t, MemLp (f t) 2 (μ t)) (hg : ∀ t, MemLp (g t) 2 (μ t))
    (happrox : Tendsto (fun t => ∫ x, (f t x-g t x)^2 ∂(μ t)) l (𝓝 0))
    {B : ℝ} (hbound : ∀ᶠ t in l, Real.sqrt (∫ x, (f t x+g t x)^2 ∂(μ t)) ≤ B) :
    Tendsto (fun t => ∫ x in A t, (f t x^2 - g t x^2) ∂μ t) l (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have hs := (Real.continuous_sqrt.continuousAt.tendsto.comp happrox).mul_const B
  apply squeeze_zero' (Eventually.of_forall fun t => norm_nonneg _) _ (by simpa using hs)
  filter_upwards [hbound] with t ht
  exact (square_selector (μ t) (A t) (f t) (g t) (hf t) (hg t)).trans
    (mul_le_mul_of_nonneg_left ht (Real.sqrt_nonneg _))

end SelectedEnergy.W2WeightTransfer
