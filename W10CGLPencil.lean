module

public import W10CGLActualFourier
public import W8CostMachin

@[expose] public section

noncomputable section
open W8Bernstein Real MeasureTheory Finset
namespace W10CGL
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

private theorem mixed_eval (p a b : List Int) (e n dA dB dP : Int)
    (he : 0 < e) (hA : 0 < dA) (hB : 0 < dB) (hP : 0 < dP)
    (id : scale (e*dA*dB) p =
      add (scale (n*dB*dP) a) (scale (-(e*dA*dP)) b)) (x : ℝ) :
    eval p x / dP = ((n : ℝ)/e)*(eval a x /dA) - eval b x /dB := by
  have h := congrArg (fun cs => eval cs x) id
  simp only [eval_scale,eval_add,Int.cast_mul,Int.cast_neg] at h
  have he' : (e : ℝ) ≠ 0 := by exact_mod_cast he.ne'
  have ha' : (dA : ℝ) ≠ 0 := by exact_mod_cast hA.ne'
  have hb' : (dB : ℝ) ≠ 0 := by exact_mod_cast hB.ne'
  have hp' : (dP : ℝ) ≠ 0 := by exact_mod_cast hP.ne'
  field_simp [he',ha',hb',hp']
  linear_combination h

theorem piUpper : π < 3.14159266 := by linarith only [Real.pi_lt_d20]

theorem signRadius_pos : 0 < radius := by norm_num [radius,radiusNum,radiusDen]

def QLn : Int := 6331965118271806427743981311825809041196483520639613805554215595287163384623469512633961444590370950763548379200650348658618213362235937972137453262834586649072978063342346500942672865636572442915892995139517
def QLd : Int := 2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def QLpoint : ℝ := (QLn : ℝ) / QLd
private theorem QLidentity : scale (QLd*(qPDen : Int)*qtPDen) QLCoeffs =
    add (scale (QLn*(qtPDen : Int)*QLDen) qPCoeffs)
      (scale (-(QLd*(qPDen : Int)*QLDen)) qtPCoeffs) := by decide +kernel

theorem QLspec (x : ℝ) :
    eval QLCoeffs x / QLDen = QLpoint * Qp x - Qtp x := by
  simpa [Qp,Qtp,QLpoint] using mixed_eval QLCoeffs qPCoeffs qtPCoeffs QLd QLn
    (qPDen : Int) (qtPDen : Int) (QLDen : Int)
    (by decide) (by decide) (by decide) (by decide) QLidentity x

theorem QLvalue : QLpoint = (62831853/20000000 : ℝ) * radius^2 := by
  norm_num [QLpoint,QLn,QLd,radius,radiusNum,radiusDen]

def QUn : Int := 15829912846067693529857628143172168487840482952374784519536445110262531236627581781349525487532658065643858206482991837414341277537298115274017390257147269085683071998638438082144564601226246036562727531587937
def QUd : Int := 5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def QUpoint : ℝ := (QUn : ℝ) / QUd
private theorem QUidentity : scale (QUd*(qPDen : Int)*qtPDen) QUCoeffs =
    add (scale (QUn*(qtPDen : Int)*QUDen) qPCoeffs)
      (scale (-(QUd*(qPDen : Int)*QUDen)) qtPCoeffs) := by decide +kernel

theorem QUspec (x : ℝ) :
    eval QUCoeffs x / QUDen = QUpoint * Qp x - Qtp x := by
  simpa [Qp,Qtp,QUpoint] using mixed_eval QUCoeffs qPCoeffs qtPCoeffs QUd QUn
    (qPDen : Int) (qtPDen : Int) (QUDen : Int)
    (by decide) (by decide) (by decide) (by decide) QUidentity x

theorem QUvalue : QUpoint = (157079633/50000000 : ℝ) * radius^2 := by
  norm_num [QUpoint,QUn,QUd,radius,radiusNum,radiusDen]



end W10CGL
