module

public import SelectedAnalysis.W2Osc
public import SelectedAnalysis.W2GaussianMoments

@[expose] public section
noncomputable section
open MeasureTheory Filter Finset Complex
open scoped Topology
namespace W2Characteristic
def Q (n : ℕ) (z : ℂ) : ℂ := ∑ k ∈ range n, z^k / k.factorial

theorem cont_Q (n : ℕ) : Continuous (Q n) := continuous_finsetSum _ fun _ _ => by fun_prop

private theorem int_mono (z : ℂ) (k : ℕ) :
    (∫ t in (0:ℝ)..1, z * ((z*(t:ℂ))^k / k.factorial)) = z^(k+1)/(k+1).factorial := by
  have eq (t : ℝ) : z * ((z*(t:ℂ))^k / k.factorial) = (z^(k+1)/k.factorial) * ((t^k : ℝ):ℂ) := by
    push_cast; ring
  simp_rw [eq]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,integral_pow]
  simp only [one_pow,zero_pow (Nat.succ_ne_zero _),sub_zero,Nat.factorial_succ,Nat.cast_mul,
    Nat.cast_succ,ofReal_div,ofReal_one,ofReal_add,ofReal_natCast]
  rw [div_eq_mul_inv,div_eq_mul_inv,div_eq_mul_inv,mul_inv]
  ring

private theorem int_Q (n : ℕ) (z : ℂ) :
    (∫ t in (0:ℝ)..1, z*Q n (z*(t:ℂ))) = Q (n+1) z - 1 := by
  unfold Q
  simp_rw [mul_sum]
  rw [intervalIntegral.integral_finsetSum (fun k _ => (show Continuous (fun t:ℝ => z*((z*(t:ℂ))^k/k.factorial)) by fun_prop).intervalIntegrable _ _)]
  simp_rw [int_mono]
  rw [sum_range_succ',pow_zero,Nat.factorial_zero,Nat.cast_one,div_one,add_sub_cancel_right]

theorem char_remainder (n : ℕ) (x : ℝ) :
    ‖Complex.exp ((x:ℂ)*I) - Q n ((x:ℂ)*I)‖ ≤ |x|^n/n.factorial := by
  induction n generalizing x with
  | zero => simp [Q,norm_exp_ofReal_mul_I]
  | succ n ih =>
    let z : ℂ := (x:ℂ)*I
    have contQ : Continuous (fun t : ℝ => z * Q n (z*(t:ℂ))) :=
      continuous_const.mul ((cont_Q n).comp (continuous_const.mul continuous_ofReal))
    have contE : Continuous (fun t : ℝ => z * Complex.exp (z*(t:ℂ))) := by fun_prop
    have eqexp : (∫ t in (0:ℝ)..1, z * Complex.exp (z*(t:ℂ))) = Complex.exp z - 1 := by
      by_cases hz : z=0
      · simp [hz]
      rw [intervalIntegral.integral_const_mul,integral_exp_mul_complex hz]
      simp only [ofReal_one,mul_one,ofReal_zero,mul_zero,exp_zero]
      field_simp
    have integral : Complex.exp z - Q (n+1) z =
        ∫ t in (0:ℝ)..1, z * (Complex.exp (z*(t:ℂ)) - Q n (z*(t:ℂ))) := by
      simp_rw [mul_sub]
      rw [intervalIntegral.integral_sub (contE.intervalIntegrable _ _) (contQ.intervalIntegrable _ _),
        eqexp,int_Q]; ring
    change ‖Complex.exp z - Q (n+1) z‖ ≤ _
    rw [integral]
    let C := |x|^(n+1)/n.factorial
    have bound (t : ℝ) (ht : 0 ≤ t) : ‖z * (Complex.exp (z*(t:ℂ))-Q n (z*(t:ℂ)))‖ ≤ C*t^n := by
      rw [norm_mul,show z*(t:ℂ) = ((x*t:ℝ):ℂ)*I by dsimp [z]; push_cast; ring]
      calc
        _ ≤ ‖z‖ * (|x*t|^n/n.factorial) := mul_le_mul_of_nonneg_left (ih (x*t)) (norm_nonneg _)
        _ = _ := by simp [z,C,norm_mul,Real.norm_eq_abs,abs_mul,abs_of_nonneg ht,mul_pow,pow_succ]; ring
    have h := intervalIntegral.norm_integral_le_of_norm_le (μ:=volume) (a:=(0:ℝ)) (b:=1) (g:=fun t => C*t^n)
      zero_le_one (Filter.Eventually.of_forall fun t ht => bound t ht.1.le)
      ((show Continuous (fun t : ℝ => C*t^n) by fun_prop).intervalIntegrable _ _)
    have ev : (∫ t in (0:ℝ)..1, C*t^n) = C*((1^(n+1)-0^(n+1))/(n+1)) := by
      rw [intervalIntegral.integral_const_mul,integral_pow]
    rw [ev] at h
    apply h.trans_eq
    simp only [one_pow,zero_pow (Nat.succ_ne_zero _),sub_zero,C,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
    rw [div_eq_mul_inv,div_eq_mul_inv,div_eq_mul_inv,mul_inv]
    ring

theorem gaussian_tail (v : NNReal) :
    Tendsto (fun k : ℕ => (∫ x : ℝ, x^(2*k) ∂(ProbabilityTheory.gaussianReal 0 v))/(2*k).factorial)
      atTop (𝓝 0) := by
  apply (Real.summable_pow_div_factorial ((v:ℝ)/2)).tendsto_atTop_zero.congr
  intro k
  rw [SelectedEnergy.W2GaussianMoments.even_moment]
  have hp := Nat.choose_mul_factorial_mul_factorial (n:=2*k) (k:=k) (by omega)
  rw [show 2*k-k=k by omega] at hp
  have e : ((2*k).choose k:ℝ) * k.factorial * k.factorial = (2*k).factorial := by exact_mod_cast hp
  rw [←e,show 2*k=k+k by omega,pow_add,div_pow,mul_pow]
  have hn : (k+k).choose k ≠ 0 := (Nat.choose_pos (by omega)).ne'
  field_simp
  <;> ring
end W2Characteristic
