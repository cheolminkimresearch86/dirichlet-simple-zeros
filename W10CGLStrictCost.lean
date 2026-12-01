module

public import W10CGLIntegralBound
public import W8Cost

@[expose] public section

noncomputable section
open Real Set W8Bernstein MeasureTheory
namespace W10CGL
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

private theorem radius_gt : 0 < radius := by norm_num [radius,radiusNum,radiusDen]
private theorem cutoff_gt : 0 < cutoff := mul_pos Real.pi_pos (sq_pos_of_pos radius_gt)

private theorem localP : positiveCoeffs (transform 0 4 1 1 PCoeffs).1 = true := by decide +kernel

theorem P_nonnegative_to_cutoff (x : ℝ) (hx : x ∈ Icc 0 cutoff) : 0 ≤ P x := by
  have q : x < 4 := by linarith only [in_slack_interval.2,hx.2]
  have h := positive_interval 0 4 1 (by decide) localP (x:=x) (by simpa using hx.1) (by simpa using q)
  exact (div_pos h (by exact_mod_cast (show 0 < PDen by decide))).le

theorem Q_zero_pos : 0 < Q 0 := by
  have ev (cs : List Int) : eval cs 0 = (cs.headD 0 : ℤ) := by cases cs <;> simp [eval]
  have b : (3:ℝ) < cutoff := by linarith only [in_slack_interval.1]
  have pos : 0 < Qp 0 := by
    rw [Qp,ev]; apply div_pos
    · exact_mod_cast (show 0 < qPCoeffs.headD 0 by decide)
    · exact_mod_cast (show 0 < qPDen by decide)
  have hm : (3:ℝ)*Qp 0 - Qtp 0 > 0 := by
    rw [Qp,Qtp,ev,ev]
    apply sub_pos.2
    have hd : (0:ℝ) < qtPDen := by exact_mod_cast (show 0 < qtPDen by decide)
    have he : (0:ℝ) < qPDen := by exact_mod_cast (show 0 < qPDen by decide)
    rw [mul_div_assoc', div_lt_div_iff₀ hd he]
    exact_mod_cast (show (qtPCoeffs.headD 0)*(qPDen:ℤ) < (3*qPCoeffs.headD 0)*(qtPDen:ℤ) by decide)
  exact hm.trans ((sub_lt_sub_iff_right _).2 (mul_lt_mul_of_pos_right b pos))

def costPoly (z : ℝ) := (cutoff - z/2)*P (z/2)
def certifiedSpectrum := W8Cost.profile costPoly (2*cutoff) (Q 0)

theorem cost_lt : certifiedSpectrum 0 + (∫ u in (-1:ℝ)..1, |u| * certifiedSpectrum u) < 6604/5000 := by
  have cp : Continuous P := (W8Cost.eval_continuous _).div_const _
  have ca : Continuous costPoly := (continuous_const.sub (continuous_id.div_const _)).mul
    (cp.comp (continuous_id.div_const _))
  unfold certifiedSpectrum
  rw [W8Cost.unit_cost costPoly ca (mul_pos (by norm_num) cutoff_gt) Q_zero_pos]
  have hs : Real.sqrt (2*π*(2*cutoff)) = 2*π*radius := by
    rw [show 2*π*(2*cutoff) = (2*π*radius)^2 by unfold cutoff; ring,
      Real.sqrt_sq (mul_pos (mul_pos (by norm_num) pi_pos) radius_gt).le]
  rw [hs]
  have hI : (∫ t in (0:ℝ)..(2*cutoff), costPoly t * exp (-t/2)) =
      2*(∫ t in (0:ℝ)..cutoff, (cutoff-t)*P t *exp (-t)) := by
    have eq := intervalIntegral.integral_comp_div
      (fun x : ℝ => (cutoff-x)*P x *exp (-x)) (a:=(0:ℝ)) (b:=2*cutoff) (c:=(2:ℝ)) (by norm_num)
    simpa only [costPoly,neg_div,zero_div,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0),smul_eq_mul] using eq
  rw [hI]
  have b := integral_majorant cutoff_gt.le P_nonnegative_to_cutoff
  have hslack : 0 < eval slackCoeffs cutoff/(slackDen:ℝ) :=
    div_pos (costSlackPositive _ in_slack_interval.1 in_slack_interval.2)
      (by exact_mod_cast (show 0 < slackDen by decide))
  have ident := cost_polynomial_eq cutoff
  change _ = (6604/5000)*cutoff*Q 0 - _ - _ at ident
  have denp : (0:ℝ) < momentDen := by exact_mod_cast (show 0 < momentDen by decide)
  have ht : cutoff = π * radius^2 := rfl
  have hp := mul_pos cutoff_gt hslack
  rw [ident] at hp
  apply (div_lt_iff₀ (mul_pos (mul_pos (mul_pos (by norm_num) pi_pos) radius_gt) Q_zero_pos)).2
  have h0 : costPoly 0 = cutoff * P 0 := by simp [costPoly]
  rw [h0]
  have bb := mul_le_mul_of_nonneg_left b radius_gt.le
  rw [mul_div_assoc'] at bb
  have rr : radius * (∫ t in (0:ℝ)..cutoff, (cutoff-t)*P t*exp (-t)) <
      (6604/5000)*cutoff*Q 0 - radius*cutoff^2*P 0 := by linarith only [hp,bb]
  apply (mul_lt_mul_iff_right₀ radius_gt).1
  rw [ht] at rr ⊢
  nlinarith only [rr]

end W10CGL
