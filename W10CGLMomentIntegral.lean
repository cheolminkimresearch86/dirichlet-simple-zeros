module

public import W10CGLMomentData

public section

noncomputable section
open Real Set MeasureTheory W8Bernstein W8Cost
namespace W10CGL
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

lemma eval_pcAdd (p q : List Int) (x : ℝ) : eval (pcAdd p q) x = eval p x + eval q x := by
  induction p generalizing q with
  | nil => simp [pcAdd,eval]
  | cons a as ih =>
    cases q with
    | nil => simp [pcAdd,eval]
    | cons b bs => simp only [pcAdd,eval,Int.cast_add,ih]; ring

lemma eval_pcMul (p q : List Int) (x : ℝ) : eval (pcMul p q) x = eval p x * eval q x := by
  induction p with
  | nil => simp [pcMul,eval]
  | cons a as ih =>
    change eval (pcAdd (scale a q) (if (pcMul as q).isEmpty then [] else 0 :: pcMul as q)) x = _
    rw [eval_pcAdd,eval_scale]
    cases h : pcMul as q with
    | nil => rw [h] at ih; change (0 : ℝ) = eval as x * eval q x at ih; simp only [List.isEmpty_nil,if_true,eval,add_zero]; linear_combination x * ih
    | cons b bs =>
      simp only [List.isEmpty_cons, Bool.false_eq_true, if_false,eval,Int.cast_zero,zero_add]
      rw [h] at ih
      simp only [eval] at ih
      linear_combination x*ih

lemma eval_monomial (n : Nat) (x : ℝ) : eval (List.replicate n 0 ++ [1]) x = x^n := by
  induction n with
  | zero => simp [eval]
  | succ n ih => simp [List.replicate_succ,eval,ih,pow_succ,mul_comm]

/-- 22! exp(-x) is bounded by its even Taylor polynomial, for every real x≥0. -/
theorem taylor_majorizes {x : ℝ} (hx : 0 ≤ x) :
    (eDen : ℝ)*exp (-x) ≤ eval eNum x := by
  have derivAt (t : ℝ) : HasDerivAt (fun t => exp t * eval eNum t) (exp t*t^22) t := by
    have hh := (Real.hasDerivAt_exp t).mul (eval_deriv eNum t)
    have hs := congrArg (fun cs => eval cs t) taylor_derivative
    simp only [eval_add,eval_monomial] at hs
    convert hh using 1 <;> first | rfl | (rw [← hs]; ring)
  have hh := monotone_of_hasDerivAt_nonneg derivAt (fun t => mul_nonneg (exp_pos t).le (by positivity))
  have h := hh hx
  have h0 : eval eNum 0 = eDen := by norm_num [eNum,eDen,eval]
  simp only [exp_zero,one_mul,h0] at h
  rw [Real.exp_neg]
  calc
    (eDen : ℝ) * (exp x)⁻¹ = (eDen : ℝ) / exp x := by ring
    _ ≤ _ := (div_le_iff₀ (exp_pos x)).2 (by simpa [mul_comm] using h)

lemma primitive_integral (T : ℝ) :
    (∫ x in (0:ℝ)..T, (T-x)* ((lcmDen:ℝ)*eval pTimesE x)) =
      T*eval antiOne T - eval antiTwo T := by
  have h1 (x : ℝ) := eval_deriv antiOne x
  have h2 (x : ℝ) := eval_deriv antiTwo x
  simp only [antiOne_table,antiTwo_table,eval_scale,eval,Int.cast_zero,zero_add] at h1 h2
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=(0:ℝ)) (b:=T)
    (f:=fun x : ℝ => T*eval antiOne x - eval antiTwo x)
    (f':=fun x : ℝ => (T-x)*((lcmDen:ℝ)*eval pTimesE x)) (fun x _ => by
      convert ((h1 x).const_mul T).sub (h2 x) using 1 <;> first | rfl | ring)
    (((continuous_const.sub continuous_id).mul (continuous_const.mul (eval_continuous pTimesE))).intervalIntegrable _ _)
  have ha : eval antiOne 0 = 0 := by
    rw [antiOne, W8Bernstein.eval]
    simp only [Int.cast_zero, zero_mul, add_zero]
  have hb : eval antiTwo 0 = 0 := by
    rw [antiTwo, W8Bernstein.eval]
    simp only [Int.cast_zero, zero_mul, add_zero]
  simpa only [ha,hb,mul_zero,sub_zero] using h

end W10CGL
