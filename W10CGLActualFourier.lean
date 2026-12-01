module

public import W10CGLFourier
public import W10CGLData
public import W10CGLGram

@[expose] public section

noncomputable section
open W8Bernstein W8GaussianFourier W10CGLFourier Real MeasureTheory FourierTransform
open scoped Polynomial FourierTransform Real
namespace W10CGL
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

def radius : ℝ := (radiusNum : ℝ) / radiusDen
def cutoff : ℝ := π * radius^2
def P (x : ℝ) := eval PCoeffs x / PDen
def Qp (x : ℝ) := eval qPCoeffs x / qPDen
def Qtp (x : ℝ) := eval qtPCoeffs x / qtPDen
def Q (x : ℝ) := cutoff * Qp x - Qtp x

def doubleVar (k : Nat) : List Int → List Int
  | [] => []
  | a :: as => (2^k * a) :: doubleVar (k+1) as

theorem eval_doubleVar (k : Nat) (l : List Int) (x : ℝ) :
    eval (doubleVar k l) x = (2:ℝ)^k * eval l (2*x) := by
  induction l generalizing k with
  | nil => simp [doubleVar, eval]
  | cons a as ih => simp only [doubleVar,eval,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,ih,pow_succ]; ring

theorem profileCheck {cs ps : List Int} {d e : Int} (hc : scale e (doubleVar 0 cs) = scale d ps)
    (hd : 0 < d) (he : 0 < e) (t : ℝ) :
    eval cs (2*t) / d = eval ps t / e := by
  have ht := congrArg (fun l => eval l t) hc
  simp only [eval_scale,eval_doubleVar,pow_zero,one_mul] at ht
  apply (div_eq_div_iff (by exact_mod_cast hd.ne') (by exact_mod_cast he.ne')).2
  linear_combination ht

theorem env_profile (cs : List Int) (d : Int) (x : ℝ) :
    envelope (normalized d cs) x =
      eval cs (2*π*x^2) / d * Real.exp (-π*x^2) := by
  simp only [envelope,normalized,map_mul,Polynomial.aeval_C,W8GaussianHorner.aeval_poly]
  change ((_ : ℚ) : ℝ) * _ * _ = _
  push_cast
  ring

private theorem scale_f1 : scale (PDen : Int) (doubleVar 0 f1) =
    scale den1 PCoeffs := by decide +kernel

theorem eval_f1 (t : ℝ) : eval f1 (2*t) / den1 = P t := by
  have h := profileCheck scale_f1 (by decide) (by decide) t
  simpa [P,Qp,Qtp,eval,mul_div_assoc] using h

private theorem scale_f2 : scale (PDen : Int) (doubleVar 0 f2) =
    scale den2 (0 :: PCoeffs) := by decide +kernel

theorem eval_f2 (t : ℝ) : eval f2 (2*t) / den2 = t * P t := by
  have h := profileCheck scale_f2 (by decide) (by decide) t
  simpa [P,Qp,Qtp,eval,mul_div_assoc] using h

private theorem scale_q1 : scale (qPDen : Int) (doubleVar 0 q1) =
    scale den1 qPCoeffs := by decide +kernel

theorem eval_q1 (t : ℝ) : eval q1 (2*t) / den1 = Qp t := by
  have h := profileCheck scale_q1 (by decide) (by decide) t
  simpa [P,Qp,Qtp,eval,mul_div_assoc] using h

private theorem scale_q2 : scale (qtPDen : Int) (doubleVar 0 q2) =
    scale den2 qtPCoeffs := by decide +kernel

theorem eval_q2 (t : ℝ) : eval q2 (2*t) / den2 = Qtp t := by
  have h := profileCheck scale_q2 (by decide) (by decide) t
  simpa [P,Qp,Qtp,eval,mul_div_assoc] using h


/-- Actual unscaled CGL primal and its Fourier partner. The radius is the unrounded source rational. -/
def primal (x : ℝ) : ℂ := ((cutoff - π*x^2)*P (π*x^2)*Real.exp (-π*x^2) : ℝ)
def dual (x : ℝ) : ℂ := (Q (π*x^2)*Real.exp (-π*x^2) : ℝ)

theorem actual_fourier : 𝓕 primal = dual := by
  have hf : primal = affineWave cutoff (normalized den1 f1) (normalized den2 f2) := by
    funext x
    simp only [primal,affineWave,wave,env_profile]
    rw [show 2*π*x^2 = 2*(π*x^2) by ring, eval_f1, eval_f2]
    push_cast
    ring
  have hq : dual = affineWave cutoff (normalized den1 q1) (normalized den2 q2) := by
    funext x
    simp only [dual,Q,affineWave,wave,env_profile]
    rw [show 2*π*x^2 = 2*(π*x^2) by ring, eval_q1, eval_q2]
    push_cast
    ring
  rw [hf,hq,fourierPrimal]

end W10CGL
