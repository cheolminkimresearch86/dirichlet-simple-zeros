module

public import W10CGLSignProfile
public import W10CGLSchwartz

public section
noncomputable section
open Real
namespace W10CGL
set_option maxRecDepth 16384
set_option maxHeartbeats 1800000

theorem normalization_radius : Real.sqrt ((2 * cutoff)/(2*π)) = radius := by
  rw [show 2*cutoff/(2*π) = radius^2 by unfold cutoff; field_simp]
  exact Real.sqrt_sq radius_pos.le

theorem physical_original (x : ℝ) : W10CGLSchwartz.physical x =
    Q (π*(x/radius)^2)*exp (-π*(x/radius)^2)/Q 0 := by
  change (W10CGLSchwartz.physical : ℝ → ℝ) x = _
  rw [W10CGLSchwartz.physical_eq,inv_spectrum,normalization_radius]
  simp only [W10CGLNorm.wave,Qhalf]
  rw [show 2*π*(x/radius)^2/2 = π*(x/radius)^2 by ring]

theorem physical_origin : W10CGLSchwartz.physical 0 = 1 := by
  rw [physical_original]
  simp [Q_zero_pos.ne']

theorem physical_positive (x : ℝ) : 0 < W10CGLSchwartz.physical x := by
  rw [physical_original]
  exact div_pos (mul_pos (Q_pos _ (by positivity)) (exp_pos _)) Q_zero_pos

theorem spectrum_boundary (u : ℝ) (hu : |u| = 1) : spectrum u = 0 :=
  le_antisymm (outer _ hu.ge) (inner _ hu.le)

/-- A common nonzero scalar on raw CGL Fourier partners cancels in the physical test. -/
theorem common_scale_cancels (c x : ℝ) (hc : c ≠ 0) :
    (c*(Q (π*(x/radius)^2)*exp (-π*(x/radius)^2))) / (c*Q 0) =
      W10CGLSchwartz.physical x := by
  rw [physical_original]
  exact mul_div_mul_left _ _ hc

theorem exact_decimal_thresholds :
    (1.3208 : ℝ) = 6604/5000 ∧ (0.6792 : ℝ) = 6792/10000 ∧
      (2 : ℝ) - 6604/5000 = 6792/10000 := by norm_num

end W10CGL
