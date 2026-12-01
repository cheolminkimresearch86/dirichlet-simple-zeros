module

public import W10EPDensity
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section

noncomputable section
open Filter MeasureTheory Set FourierTransform
open scoped SchwartzMap Topology Convolution
open W10EPFour W10EPFirstStage W10EPKernels W10EPDensity W10EPBandCost
namespace W10EPInfimum

def ratios : Set ℝ := {z | ∃ f : ℝ → ℝ, Admissible f ∧ cost f / f 0 = z}
def C₁ : ℝ := sInf ratios

theorem kernel_admissible : Admissible K := by
  have zero : 0 < K 0 := by
    have h := inverse_eq g
    change 0 < inverse g 0
    rw [h, show (g : ℝ → ℝ) = fun u => autocorr radius_positive u / autocorr radius_positive 0 from
      funext g_apply, inv_div, inv_autocorr, inv_psi_zero]
    exact div_pos (by positivity) (autocorr_zero_pos _)
  refine ⟨K.continuous, K_even, K_nonneg, K.integrable, zero, ?_⟩
  intro u hu
  change (transform K u).re ≤ 0
  rw [K_transform]
  change g u ≤ 0
  rw [g_outside _ (by linarith)]

theorem ratios_nonempty : ratios.Nonempty := ⟨_, K, kernel_admissible, rfl⟩

theorem hat_abs_bound {h : ℝ → ℝ} (hn : ∀ x, 0 ≤ h x) (u : ℝ) : |hat h u| ≤ hat h 0 := by
  change |(transform h u).re| ≤ (transform h 0).re
  rw [hat_zero]
  apply (Complex.abs_re_le_norm _).trans
  apply (Real.norm_fourier_le_integral_norm (liftR h) u).trans
  simp [liftR, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hn _)]

theorem cost_nonnegative {h : ℝ → ℝ} (ha : Admissible h) : 0 ≤ cost h := by
  rcases ha with ⟨_, he, hn, hi, _, _⟩
  let H := hat h 0
  let w := hat h
  have hw : Continuous w := hat_continuous _ hi he
  have le (u : ℝ) : -H ≤ w u := (abs_le.mp (hat_abs_bound hn u)).1
  have hI : (∫ u in (-1 : ℝ)..1, |u| * (-H)) ≤ ∫ u in (-1 : ℝ)..1, |u| * w u := by
    apply intervalIntegral.integral_mono_on (by norm_num)
      ((continuous_abs.mul continuous_const).intervalIntegrable _ _)
      ((continuous_abs.mul hw).intervalIntegrable _ _)
    intro u _
    exact mul_le_mul_of_nonneg_left (le _) (abs_nonneg _)
  have intAbs : (∫ u in (-1:ℝ)..1, |u|) = 1 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (continuous_abs.intervalIntegrable (-1:ℝ) 0) (continuous_abs.intervalIntegrable 0 1)]
    have left : (∫ u in (-1:ℝ)..0, |u|) = ∫ u in (-1:ℝ)..0, -u := by
      apply intervalIntegral.integral_congr
      intro u hu
      exact abs_of_nonpos ((show u ∈ Icc (-1:ℝ) 0 by simpa [uIcc_of_le (by norm_num : (-1:ℝ) ≤ 0)] using hu).2)
    have right : (∫ u in (0:ℝ)..1, |u|) = ∫ u in (0:ℝ)..1, u := by
      apply intervalIntegral.integral_congr
      intro u hu
      exact abs_of_nonneg ((show u ∈ Icc (0:ℝ) 1 by simpa [uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)] using hu).1)
    rw [left, right, intervalIntegral.integral_neg, integral_id, integral_id]
    norm_num
  rw [intervalIntegral.integral_mul_const, intAbs, one_mul] at hI
  change 0 ≤ H + ∫ u in (-1:ℝ)..1, |u| * w u
  linarith

theorem ratios_bdd : BddBelow ratios := by
  refine ⟨0, ?_⟩
  rintro z ⟨h, ha, rfl⟩
  exact div_nonneg (cost_nonnegative ha) ha.2.2.2.2.1.le

theorem infimum_lower (c : ℝ) (lower : ∀ s : 𝓢(ℝ,ℝ), Admissible s → c * s 0 ≤ cost s) :
    c ≤ C₁ := by
  apply le_csInf ratios_nonempty
  rintro z ⟨h, ha, rfl⟩
  exact (le_div_iff₀ ha.2.2.2.2.1).2 (full_class c lower h ha)

theorem upper_of_witness {b : ℝ} (h : ℝ → ℝ) (ha : Admissible h) (hc : cost h < b * h 0) :
    C₁ < b := (csInf_le ratios_bdd
      (show cost h / h 0 ∈ ratios from ⟨h, ha, rfl⟩)).trans_lt
    ((div_lt_iff₀ ha.2.2.2.2.1).2 hc)

end W10EPInfimum
