module

public import W10CGLMomentData
public import W10CGLActualFourier
public import W10CGLSlack

@[expose] public section

noncomputable section
open W8Bernstein Real
namespace W10CGL
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def momentDen : ℤ := lcmDen * eDen * PDen

private def xmul (p : List Int) := (0:Int)::p
private def pp0 : Int := PCoeffs.headD 0
private def q0a : Int := qPCoeffs.headD 0
private def q0b : Int := qtPCoeffs.headD 0

/-- Coefficient equality after multiplying the slack identity by its common positive denominator. -/
theorem cost_polynomial_table :
  scale (5000*(qPDen:ℤ)*qtPDen*PDen*radiusDen*momentDen) ((0 : Int) :: slackCoeffs) =
    add (scale ((slackDen:ℤ)*6604*qtPDen*PDen*radiusDen*momentDen*(qPCoeffs.headD 0)) [0,0,1])
    (add (scale (-(slackDen:ℤ)*6604*qPDen*PDen*radiusDen*momentDen*(qtPCoeffs.headD 0)) [0,1])
    (add (scale (-(slackDen:ℤ)*5000*qPDen*qtPDen*radiusNum*momentDen*(PCoeffs.headD 0)) [0,0,1])
    (add (scale (-(slackDen:ℤ)*5000*qPDen*qtPDen*PDen*radiusNum) ((0 : Int) :: antiOne))
         (scale ((slackDen:ℤ)*5000*qPDen*qtPDen*PDen*radiusNum) antiTwo)))) := by decide +kernel

theorem cost_polynomial_eq (t : ℝ) :
    t*(eval slackCoeffs t/slackDen) =
      (6604/5000)*t*(t*Qp 0 - Qtp 0) - radius*t^2*P 0
        - radius*(t*eval antiOne t - eval antiTwo t)/(momentDen:ℝ) := by
  have tableForRewrite :
      scale (5000*(qPDen:ℤ)*qtPDen*PDen*radiusDen*momentDen) (xmul slackCoeffs) =
        add (scale ((slackDen:ℤ)*6604*qtPDen*PDen*radiusDen*momentDen*q0a) [0,0,1])
        (add (scale (-(slackDen:ℤ)*6604*qPDen*PDen*radiusDen*momentDen*q0b) [0,1])
        (add (scale (-(slackDen:ℤ)*5000*qPDen*qtPDen*radiusNum*momentDen*pp0) [0,0,1])
        (add (scale (-(slackDen:ℤ)*5000*qPDen*qtPDen*PDen*radiusNum) (xmul antiOne))
             (scale ((slackDen:ℤ)*5000*qPDen*qtPDen*PDen*radiusNum) antiTwo)))) := cost_polynomial_table
  have hc := congrArg (fun l => eval l t) tableForRewrite
  have x_spec (l : List Int) : eval (xmul l) t = t*eval l t := by simp only [xmul,eval,Int.cast_zero,zero_add]
  have i_spec : eval [0,1] t = t := by simp [eval]
  have ii_spec : eval [0,0,1] t = t^2 := by simp [eval,pow_two]
  simp only [eval_add,eval_scale,x_spec,i_spec,ii_spec,Int.cast_mul,Int.cast_neg,Int.cast_ofNat,Int.cast_natCast] at hc
  have ez (cs : List Int) : eval cs 0 = (cs.headD 0 : ℤ) := by cases cs <;> simp [eval]
  unfold Qp Qtp P radius
  rw [ez,ez,ez]
  have hs : (slackDen:ℝ) ≠ 0 := by exact_mod_cast (show slackDen ≠ 0 by decide)
  have hp : (PDen:ℝ) ≠ 0 := by exact_mod_cast (show PDen ≠ 0 by decide)
  have hq : (qPDen:ℝ) ≠ 0 := by exact_mod_cast (show qPDen ≠ 0 by decide)
  have hq' : (qtPDen:ℝ) ≠ 0 := by exact_mod_cast (show qtPDen ≠ 0 by decide)
  have hr : (radiusDen:ℝ) ≠ 0 := by exact_mod_cast (show radiusDen ≠ 0 by decide)
  have hd : (momentDen:ℝ) ≠ 0 := by exact_mod_cast (show momentDen ≠ 0 by decide)
  unfold pp0 q0a q0b at hc
  field_simp [hs,hp,hq,hq',hr,hd]
  linear_combination hc

end W10CGL
