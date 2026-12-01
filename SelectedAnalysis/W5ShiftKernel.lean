module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

@[expose] public section

noncomputable section
open Real MeasureTheory Set
namespace W5Shift

/-- At the sole exceptional ordinate r = 0 the expression uses Lean's totalized division. -/
def loss (h r : ℝ) : ℝ := Real.log (1+(h/r)^2)/2

def poisson (u r : ℝ) : ℝ := u/(u^2+r^2)

theorem loss_nonneg (h r : ℝ) : 0 ≤ loss h r :=
  div_nonneg (Real.log_nonneg (by linarith [sq_nonneg (h/r)])) (by norm_num)

theorem loss_le_sq (h r : ℝ) : loss h r ≤ (h/r)^2/2 := by
  unfold loss
  have hlog := Real.log_le_sub_one_of_pos (by positivity : (0:ℝ)<1+(h/r)^2)
  linarith

theorem loss_even (h r : ℝ) : loss h (-r) = loss h r := by simp [loss,div_neg]

theorem poisson_scaled {u : ℝ} (hu : 0<u) :
    poisson u = fun r : ℝ => u⁻¹ * (1+(u⁻¹*r)^2)⁻¹ := by
    funext r
    unfold poisson
    field_simp [hu.ne',show (u^2+r^2) ≠ 0 by positivity,show 1+(u⁻¹*r)^2≠0 by positivity]
    <;> ring

theorem poisson_integrable {u : ℝ} (hu : 0<u) : Integrable (poisson u) := by
  rw [poisson_scaled hu]
  exact (integrable_inv_one_add_mul_sq (inv_ne_zero hu.ne')).const_mul _

theorem poisson_vertical {u : ℝ} (hu : 0<u) :
    (∫ r : ℝ, poisson u r) = Real.pi := by
  rw [poisson_scaled hu,integral_const_mul,integral_univ_inv_one_add_mul_sq,abs_inv,abs_of_pos hu]
  field_simp [hu.ne']

theorem poisson_horizontal {r : ℝ} (hr : r ≠ 0) (h : ℝ) :
    (∫ u in (0:ℝ)..h, poisson u r) = loss h r := by
  have hd (u : ℝ) : HasDerivAt (fun x : ℝ => Real.log (x^2+r^2)/2) (poisson u r) u := by
    have p : 0 < u^2+r^2 := add_pos_of_nonneg_of_pos (sq_nonneg u) (sq_pos_of_ne_zero hr)
    have d := (((hasDerivAt_id u).pow 2).add_const (r^2)).log p.ne'
    convert d.div_const 2 using 1
    <;> simp [poisson,id_eq] <;> field_simp [p.ne'] <;> ring
  have c : Continuous (fun u => poisson u r) := by
    unfold poisson
    fun_prop (disch := intro x; exact (add_pos_of_nonneg_of_pos (sq_nonneg x) (sq_pos_of_ne_zero hr)).ne')
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hd u) (c.intervalIntegrable _ _)]
  have eq : 1+(h/r)^2 = (h^2+r^2)/r^2 := by field_simp [hr]; ring
  rw [loss,eq,Real.log_div (by positivity) (pow_ne_zero _ hr)]
  simp only [zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_add]
  ring

end W5Shift
