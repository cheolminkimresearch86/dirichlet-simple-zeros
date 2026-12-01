module

public import SelectedAnalysis.OriginalStatement
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section
set_option backward.isDefEq.respectTransparency false


noncomputable section
open Real MeasureTheory Set SelectedEnergy.Analytic
namespace W2CosineCost
def k : ℝ := Real.sqrt 2
def coeff : ℝ := k / (2*Real.sin (k/2))
/-- Used only on [-1/2,1/2]; both variational integrals restrict to this support. -/
def f (x : ℝ) := coeff * Real.cos (k*x)
def potential (x : ℝ) := ∫ y in (-(1/2):ℝ)..(1/2), |x-y| *f y
def cost : ℝ := ∫ x in (-(1/2):ℝ)..(1/2), f x*(f x+potential x)
private theorem kpos : 0<k := Real.sqrt_pos.mpr (by norm_num)
private theorem ksq : k^2=2 := Real.sq_sqrt (by norm_num)
private theorem sinpos : 0<sin (k/2) := by
  apply Real.sin_pos_of_pos_of_lt_pi (half_pos kpos)
  have hk : k<2 := by nlinarith [ksq,kpos]
  linarith [Real.two_le_pi]
private def primitive (x y : ℝ) := coeff*((x-y)*sin (k*y)/k-cos (k*y)/k^2)
private theorem deriv_primitive (x y : ℝ) : HasDerivAt (primitive x) ((x-y)*f y) y := by
  have h := (hasDerivAt_id y).const_mul k
  have hd := (((((hasDerivAt_const y x).sub (hasDerivAt_id y)).mul h.sin).div_const k).sub
    (h.cos.div_const (k^2))).const_mul coeff
  convert hd using 1
  all_goals try funext w
  all_goals simp [primitive,f,Pi.mul_apply,Pi.sub_apply,id_eq] <;> field_simp [kpos.ne'] <;> ring

private theorem signed_integral (x a b : ℝ) :
    (∫ y in a..b, (x-y)*f y) = primitive x b-primitive x a := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => deriv_primitive x y)
  apply Continuous.intervalIntegrable; unfold f; fun_prop

theorem mass_one : (∫ x in (-(1/2):ℝ)..(1/2), f x) = 1 := by
  have hd (y : ℝ) : HasDerivAt (fun t => coeff*sin (k*t)/k) (f y) y := by
    have h := ((((hasDerivAt_id y).const_mul k).sin).const_mul coeff).div_const k
    convert h using 1 <;> simp [f,id_eq] <;> field_simp [kpos.ne'] <;> ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hd y) (by
    apply Continuous.intervalIntegrable; unfold f; fun_prop)]
  simp only [mul_neg,Real.sin_neg,mul_one_div,coeff]
  field_simp [sinpos.ne',kpos.ne']
  <;> ring

theorem potential_identity (x : ℝ) (hx : x ∈ Icc (-(1/2):ℝ) (1/2)) :
    f x + potential x = 1/2 + Real.cos (k/2)/(k*Real.sin (k/2)) := by
  have cont : Continuous (fun y => |x-y| *f y) := by unfold f; fun_prop
  unfold potential
  rw [← intervalIntegral.integral_add_adjacent_intervals (cont.intervalIntegrable (μ:=volume) (-(1/2)) x)
    (cont.intervalIntegrable (μ:=volume) x (1/2))]
  have e₁ : (∫ y in (-(1/2):ℝ)..x, |x-y| *f y) = ∫ y in (-(1/2):ℝ)..x, (x-y)*f y := by
    apply intervalIntegral.integral_congr
    intro y hy; rw [uIcc_of_le hx.1] at hy; dsimp only; rw [abs_of_nonneg (sub_nonneg.mpr hy.2)]
  have e₂ : (∫ y in x..(1/2:ℝ), |x-y| *f y) = -(∫ y in x..(1/2:ℝ), (x-y)*f y) := by
    rw [←intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro y hy; rw [uIcc_of_le hx.2] at hy
    dsimp only
    rw [abs_of_nonpos (sub_nonpos.mpr hy.1),neg_mul]
  rw [e₁,e₂,signed_integral,signed_integral]
  have hi : k⁻¹=k/2 := by rw [inv_eq_one_div]; apply (div_eq_iff kpos.ne').mpr; nlinarith [ksq]
  calc _ = coeff * (Real.sin (k/2)/k + Real.cos (k/2)) := by
          simp only [f,primitive,ksq,sub_self,zero_mul,zero_div,mul_neg,Real.cos_neg,
            Real.sin_neg,mul_one_div,div_eq_mul_inv,hi]
          ring
       _ = _ := by
         unfold coeff
         field_simp [kpos.ne',sinpos.ne']
         <;> linear_combination (cos (k/2))*ksq

theorem exact_cost : 2 - cost = bStar := by
  have ht : cost = ∫ x in (-(1/2):ℝ)..(1/2), f x*(1/2 + Real.cos (k/2)/(k*Real.sin (k/2))) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le (by norm_num : (-(1/2):ℝ) ≤ (1/2))] at hx
    exact congrArg (fun z => f x*z) (potential_identity x hx)
  rw [ht,intervalIntegral.integral_mul_const,mass_one,one_mul]
  have e : 1 / Real.sqrt 2 = k/2 := by change 1/k=k/2; apply (div_eq_iff kpos.ne').mpr; nlinarith [ksq]
  unfold bStar
  rw [e]
  change 2-(1/2+cos (k/2)/(k*sin (k/2))) = 3/2-cos (k/2)/sin (k/2)/k
  ring

private theorem dilation (g : ℝ → ℝ) {a : ℝ} (ha : a≠0) :
    (∫ x in (-a/2)..(a/2), g (x/a)) = a*(∫ x in (-(1/2):ℝ)..(1/2), g x) := by
  rw [intervalIntegral.integral_comp_div _ ha]
  simp only [smul_eq_mul]
  rw [show -a/2/a= -(1/2) by field_simp <;> ring,show a/2/a=1/2 by field_simp <;> ring]

def scaled (a x : ℝ) := f (x/a)/a
def A (a : ℝ) := ∫ x in (-a/2)..(a/2), (scaled a x)^2
def V (a x : ℝ) := ∫ y in (-a/2)..(a/2), |x-y| * scaled a y
def B (a : ℝ) := ∫ x in (-a/2)..(a/2), scaled a x * V a x
private def A₁ : ℝ := ∫ x in (-(1/2):ℝ)..(1/2), f x ^ 2
private def B₁ : ℝ := ∫ x in (-(1/2):ℝ)..(1/2), f x * potential x

theorem scale_cost {a : ℝ} (ha : 0<a) : A a = (∫ x in (-(1/2):ℝ)..(1/2), f x ^ 2)/a ∧ B a = a*(∫ x in (-(1/2):ℝ)..(1/2), f x * potential x) := by
  change A a = A₁/a ∧ B a = a*B₁
  have hv (x : ℝ) : V a x = a*potential (x/a) := by
    unfold V scaled potential
    rw [←dilation (fun y => |x/a-y| * f y) ha.ne']
    apply intervalIntegral.integral_congr
    intro y _
    dsimp only
    rw [←sub_div,abs_div,abs_of_pos ha]; ring
  constructor
  · unfold A scaled
    simp_rw [div_pow]
    rw [intervalIntegral.integral_div, dilation (fun y => f y^2) ha.ne']
    unfold A₁
    field_simp <;> ring
  · unfold B scaled
    calc _ = ∫ x in (-a/2)..(a/2), (fun y => f y*potential y) (x/a) := by
              apply intervalIntegral.integral_congr
              intro x _; dsimp only; rw [hv]; field_simp <;> ring
         _ = _ := dilation (fun y => f y * potential y) ha.ne'

theorem scaled_cost_limit :
    Filter.Tendsto (fun a => 2-(A a+B a)) (nhdsWithin (1:ℝ) (Iio 1)) (nhds bStar) := by
  have eq : A₁+B₁=cost := by
    have hpot : Set.EqOn potential (fun x => 1/2 + Real.cos (k/2)/(k*Real.sin (k/2))-f x)
        (Set.Icc (-(1/2):ℝ) (1/2)) := fun x hx => by linarith [potential_identity x hx]
    have hi : IntervalIntegrable (fun x => f x*potential x) volume (-(1/2):ℝ) (1/2) := by
      have h0 : Continuous (fun x => f x*(1/2+Real.cos (k/2)/(k*Real.sin (k/2))-f x)) := by unfold f; fun_prop
      apply ContinuousOn.intervalIntegrable_of_Icc (by norm_num)
      apply h0.continuousOn.congr
      exact fun x hx => congrArg (fun y => f x*y) (hpot hx)
    unfold A₁ B₁ cost
    rw [←intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold f; fun_prop) hi]
    apply intervalIntegral.integral_congr; intro x _; dsimp; ring
  have e : 2-(A₁/1+1*B₁)=bStar := by simpa [eq] using exact_cost
  rw [←e]
  have hc : ContinuousAt (fun a : ℝ => 2-(A₁/a+a*B₁)) 1 := by fun_prop (disch:=norm_num)
  apply hc.continuousWithinAt.tendsto.congr'
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds (by norm_num : (0:ℝ)<1))] with a ha
  rw [(scale_cost ha).1,(scale_cost ha).2]
  rfl

end W2CosineCost
