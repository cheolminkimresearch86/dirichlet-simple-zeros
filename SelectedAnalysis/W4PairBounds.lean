module

public import SelectedAnalysis.W4Pair
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

public section

noncomputable section
open MeasureTheory Real Set
namespace W4Cos

theorem K0_integrable_of_decay {a C s : ℝ} (ha : 0<a) (hs : 1<s)
    (h : ∀ v, |K0 a v| ≤ C/(1+|v|)^s) : Integrable (K0 a) := by
  have dim : (Module.finrank ℝ ℝ : ℝ) < s := by simpa using hs
  have D : Integrable (fun x : ℝ => (1+‖x‖)^(-s)) volume := integrable_one_add_norm dim
  apply (D.const_mul C).mono' (K0_continuous ha).aestronglyMeasurable
  filter_upwards with x
  simpa only [Real.norm_eq_abs,Real.rpow_neg (by positivity : (0:ℝ) ≤ 1+|x|),div_eq_mul_inv] using h x

theorem K0_memLp_of_integrable {a : ℝ} (ha : 0<a) (hK : Integrable (K0 a)) :
    MemLp (K0 a) 2 volume := by
  apply (memLp_two_iff_integrable_sq (K0_continuous ha).aestronglyMeasurable).mpr
  let B := ∫ u, |g a u|
  apply (hK.norm.const_mul B).mono' ((K0_continuous ha).pow 2).aestronglyMeasurable
  filter_upwards with x
  change ‖K0 a x ^ 2‖ ≤ B * ‖K0 a x‖
  rw [norm_pow,pow_two]
  exact mul_le_mul_of_nonneg_right (K0_abs_le a x) (norm_nonneg _)

theorem array_gram_of_decay {M : ℕ} (s : Finset (Fin M)) (x : Fin M → ℝ)
    {a C σ : ℝ} (ha : 0<a) (hs : 1<σ)
    (h : ∀ v, |K0 a v| ≤ C/(1+|v|)^σ) :
    (∫ v, (∑ i ∈ s, K0 a (v-x i))^2) = ∑ i ∈ s, ∑ j ∈ s, pair a (x i-x j) := by
  have hK := K0_integrable_of_decay ha hs h
  exact array_gram_of_integrable s x ha hK (K0_memLp_of_integrable ha hK)
end W4Cos
