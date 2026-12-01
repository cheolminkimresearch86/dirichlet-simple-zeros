module

public import SelectedAnalysis.W3EndMajorant
public import Mathlib.Analysis.Fourier.FourierTransform

@[expose] public section

noncomputable section
open Set MeasureTheory W3EndMajorant W2FourierActual FourierTransform
namespace W4CountTest

def massH : ℝ := ∫ u : ℝ, H u
theorem mass_pos : 0 < massH :=
  integral_pos_of_integrable_nonneg_ne_zero H.continuous H.integrable H_nonneg
    (x:=0) (by linarith [H_majorizes (u:=0) (by norm_num)])

def Hcnt : SchwartzMap ℝ ℝ := massH⁻¹ • H

theorem even : Function.Even (Hcnt : ℝ → ℝ) := fun u => by
  change massH⁻¹ * H (-u) = massH⁻¹ * H u
  rw [H_even]

theorem nonnegative (u : ℝ) : 0 ≤ Hcnt u :=
  mul_nonneg (inv_nonneg.mpr mass_pos.le) (H_nonneg u)

theorem unit_mass : (∫u : ℝ, Hcnt u) = 1 := by
  change (∫u : ℝ, massH⁻¹ * H u) = 1
  rw [integral_const_mul]
  exact inv_mul_cancel₀ mass_pos.ne'

theorem band : tsupport (transform Hcnt) ⊆ Ioo (-(1/4):ℝ) (1/4) := by
  have e : transform Hcnt = (massH⁻¹:ℂ) • transform H := by
    unfold transform
    have eqn : (fun u : ℝ => (Hcnt u : ℂ)) = (massH⁻¹:ℂ) • (fun u : ℝ => (H u:ℂ)) := by
      ext u : 1
      change ((massH⁻¹ * H u : ℝ):ℂ) = (massH⁻¹:ℂ) * (H u:ℂ)
      push_cast
      rfl
    rw [eqn]
    funext u
    simp only [Pi.smul_apply,Real.fourier_real_eq_integral_exp_smul,smul_eq_mul]
    rw [←integral_const_mul]
    apply integral_congr_ae
    exact .of_forall fun x => by ring
  rw [e]
  exact (tsupport_smul_subset_right (fun _ : ℝ => (massH⁻¹:ℂ)) (transform H)).trans H_band

end W4CountTest
