module

public import SelectedAnalysis.W5SelbergArchSeries
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

public section

noncomputable section
open Complex Set MeasureTheory
namespace W5SelbergArch

theorem integrable_laplace_abs {b : ℝ} (hb : 0<b) :
    Integrable (fun v : ℝ => Real.exp (-b*|v|)) := by
  have hneg : IntegrableOn (fun v : ℝ => Real.exp (-b*|v|)) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hb) 0).congr_fun
      (fun _ hx => by rw [abs_of_pos hx]) measurableSet_Ioi
  have hpos : IntegrableOn (fun v : ℝ => Real.exp (-b*|v|)) (Iic 0) :=
    (integrableOn_exp_mul_Iic hb 0).congr_fun
      (fun _ hx => by rw [abs_of_nonpos hx,neg_mul_neg]) measurableSet_Iic
  simpa only [Iic_union_Ioi,integrableOn_univ] using hpos.union hneg

/-- Laplace's bilateral exponential kernel in the Fourier convention with
phase −irv. The two half-line integrals are evaluated absolutely. -/
theorem laplace_poisson {b : ℝ} (hb : 0<b) (r : ℝ) :
    (∫ v : ℝ, (Real.exp (-b*|v|) : ℂ) * Complex.exp (-Complex.I*(r:ℂ)*(v:ℂ))) =
      ((poisson b r : ℝ):ℂ) := by
  let f := fun v : ℝ => (Real.exp (-b*|v|) : ℂ) * Complex.exp (-Complex.I*(r:ℂ)*(v:ℂ))
  let a := (b:ℂ)-I*r
  let c := -(b:ℂ)-I*r
  have ha : 0<a.re := by simpa [a,Complex.mul_re] using hb
  have hc : c.re<0 := by simpa [c,Complex.mul_re] using hb
  have ea : EqOn f (fun v : ℝ => Complex.exp (a*v)) (Iic 0) := by
    intro v hv
    dsimp only [f,a]
    rw [abs_of_nonpos hv,Complex.ofReal_exp,←Complex.exp_add]
    congr 1
    push_cast
    ring
  have ec : EqOn f (fun v : ℝ => Complex.exp (c*v)) (Ioi 0) := by
    intro v hv
    dsimp only [f,c]
    rw [abs_of_pos hv,Complex.ofReal_exp,←Complex.exp_add]
    congr 1
    push_cast
    ring
  have had := (integrableOn_exp_mul_complex_Iic ha 0).congr_fun ea.symm measurableSet_Iic
  have hcd := (integrableOn_exp_mul_complex_Ioi hc 0).congr_fun ec.symm measurableSet_Ioi
  change (∫ v : ℝ, f v) = _
  rw [←intervalIntegral.integral_Iic_add_Ioi had hcd,
    setIntegral_congr_fun measurableSet_Iic ea,setIntegral_congr_fun measurableSet_Ioi ec,
    integral_exp_mul_complex_Iic ha,integral_exp_mul_complex_Ioi hc]
  have hna : a≠0 := by intro he; simp [he] at ha
  have hnc : c≠0 := by intro he; simp [he] at hc
  have hd : (b:ℂ)^2 + (r:ℂ)^2 ≠ 0 := by
    exact_mod_cast (show (0:ℝ)<b^2+r^2 by nlinarith [sq_nonneg r,mul_pos hb hb]).ne'
  simp only [Complex.ofReal_zero,mul_zero,Complex.exp_zero,poisson,Complex.ofReal_div,
    Complex.ofReal_mul,Complex.ofReal_ofNat,Complex.ofReal_add,Complex.ofReal_pow]
  field_simp [hna,hnc,hd]
  dsimp only [a,c]
  ring_nf
  simp [Complex.I_sq]
  <;> ring

end W5SelbergArch
