module

public import SelectedAnalysis.W4CosTransform

public section

noncomputable section
open MeasureTheory Real W4Cos
namespace W4Decay

/-- Convert the fixed-cosine half interval estimate into a two-sided, all-frequency bound. -/
theorem global_of_half {a C : ℝ} (ha : 0 < a) (hC : 0 < C)
    (half : ∀ w : ℝ, 0 < w → ∀ δ : ℝ, 0 < δ → δ ≤ a → w * δ = 1 →
      |∫ x in (0:ℝ)..a, g a x * cos (w*x)| ≤ 6*C*δ*√δ) :
    ∃ B : ℝ, 0 < B ∧ ∀ v : ℝ, |K0 a v| ≤ B/(1+|v|)^(3/2:ℝ) := by
  let p : ℝ := 3/2
  let R := max 1 (1/a)
  let M := ∫ x : ℝ, |g a x|
  let B := max (M*(1+R)^p) (12*C*(2:ℝ)^p)
  have hB : 0 < B := lt_of_lt_of_le (by positivity : 0 < 12*C*(2:ℝ)^p) (le_max_right ..)
  refine ⟨B,hB,fun v => ?_⟩
  let u := |v|
  have hu : 0 ≤ u := abs_nonneg _
  have den : 0 < (1+u)^p := Real.rpow_pos_of_pos (by linarith) _
  change |K0 a v| ≤ B/(1+u)^p
  apply (le_div_iff₀ den).mpr
  by_cases hsmall : u ≤ R
  · have Mnonneg : 0 ≤ M := integral_nonneg (fun x => abs_nonneg _)
    have hp := Real.rpow_le_rpow (by linarith : 0 ≤ 1+u) (by linarith : 1+u ≤ 1+R)
      (by norm_num [p] : 0 ≤ p)
    exact (mul_le_mul (K0_abs_le a v) hp den.le Mnonneg).trans (le_max_left ..)
  · have hu1 : 1 ≤ u := (le_max_left ..).trans (le_of_not_ge hsmall)
    have hua : 1/a ≤ u := (le_max_right ..).trans (le_of_not_ge hsmall)
    let w := 2*π*u
    have uw : u ≤ w := by
      have c := mul_le_mul_of_nonneg_right (by linarith [Real.two_le_pi] : 1 ≤ 2*π) hu
      simpa [w] using c
    have hw : 0 < w := by linarith
    let δ := 1/w
    have hd : 0 < δ := one_div_pos.mpr hw
    have hda : δ ≤ a := by
      apply (div_le_iff₀ hw).mpr
      have z := (div_le_iff₀ ha).mp hua
      nlinarith [mul_le_mul_of_nonneg_left uw ha.le]
    have hwd : w*δ = 1 := by dsimp [δ]; field_simp
    have eq : K0 a u = K0 a v := by
      rcases le_total 0 v with hv|hv
      · simp [u,abs_of_nonneg hv]
      · simpa [u,abs_of_nonpos hv] using K0_even a v
    have hi := half w hw δ hd hda hwd
    have bound : |K0 a v| ≤ 12*C*δ*√δ := by
      rw [←eq,K0_cos_integral ha,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
      change 2 * |∫ x in (0:ℝ)..a, g a x * cos (w*x)| ≤ _
      linarith only [hi]
    have hd' : δ ≤ 2/(1+u) := (div_le_div_iff₀ hw (by linarith : 0<1+u)).mpr (by linarith)
    have powD := Real.rpow_le_rpow hd.le hd' (by norm_num [p] : 0 ≤ p)
    rw [Real.div_rpow (by norm_num : (0:ℝ)≤2) (by linarith : 0≤1+u)] at powD
    have prod : δ*√δ = δ^p := by
      dsimp [p]
      rw [Real.sqrt_eq_rpow,show (3/2:ℝ) = 1/2+1 by norm_num,Real.rpow_add_one hd.ne']
      ring
    rw [mul_assoc (12*C),prod] at bound
    have all := bound.trans (mul_le_mul_of_nonneg_left powD (by positivity))
    rw [←mul_div_assoc] at all
    exact ((le_div_iff₀ den).mp all).trans (le_max_right ..)
end W4Decay
