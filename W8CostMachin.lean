module

public import W8Cost

@[expose] public section

noncomputable section
open Real MeasureTheory Finset
namespace W8Cost

def atanIntegrand (n : ℕ) (t : ℝ) : ℝ := ∑ j ∈ range n, (-1:ℝ)^j*t^(2*j)

theorem atanPolynomial (n : ℕ) (x : ℝ) :
    (∫ t in (0:ℝ)..x, atanIntegrand n t) =
      ∑ j ∈ range n, (-1:ℝ)^j * (x^(2*j+1)/(2*j+1)) := by
  unfold atanIntegrand
  rw [intervalIntegral.integral_finsetSum]
  · apply sum_congr rfl
    intro i hi
    rw [intervalIntegral.integral_const_mul,integral_pow]
    simp
  · intro j hj
    exact (by fun_prop : Continuous (fun t : ℝ => (-1:ℝ)^j*t^(2*j))).intervalIntegrable _ _

theorem pi_machin_lower : 3.14159265 < π := by
  have hc : Continuous (fun x : ℝ => 1/(1+x^2)) :=
    (continuous_const : Continuous (fun _ : ℝ => (1:ℝ))).div (by fun_prop : Continuous (fun x : ℝ => 1+x^2)) (fun x => by positivity)
  have hc' : ∀ n, Continuous (atanIntegrand n) := by intro n; unfold atanIntegrand; fun_prop
  have ha := intervalIntegral.integral_mono_on (μ:=volume) (a:=(0:ℝ)) (b:=1/5) (by norm_num)
    ((hc' 8).intervalIntegrable _ _) (hc.intervalIntegrable _ _) (fun x _ => by
      apply (le_div_iff₀ (show 0 < 1+x^2 by positivity)).2
      norm_num [atanIntegrand, Finset.sum_range_succ]
      nlinarith only [sq_nonneg (x^8)])
  have hb := intervalIntegral.integral_mono_on (μ:=volume) (a:=(0:ℝ)) (b:=1/239) (by norm_num)
    (hc.intervalIntegrable _ _) ((hc' 3).intervalIntegrable _ _) (fun x _ => by
      apply (div_le_iff₀ (show 0 < 1+x^2 by positivity)).2
      norm_num [atanIntegrand, Finset.sum_range_succ]
      nlinarith only [sq_nonneg (x^3)])
  rw [atanPolynomial,integral_one_div_one_add_sq] at ha
  rw [atanPolynomial,integral_one_div_one_add_sq] at hb
  norm_num [Finset.sum_range_succ] at ha hb
  have hm := Real.four_mul_arctan_inv_5_sub_arctan_inv_239
  linarith only [ha,hb,hm]

end W8Cost
