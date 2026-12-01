module

public import SelectedAnalysis.W5SelbergHorizontal

public section

noncomputable section
open Filter Set MeasureTheory W3Log SelectedEnergy.Analytic
open scoped Topology BigOperators
namespace W5Selberg

/-- CHS (2.1), contribution from one trivial zero -2n-b, b the parity.
The uniform majorant uses the full physical height and a geometric tail in n. -/
theorem trivial_term {x σ b t : ℝ} (hx : 2 ≤ x) (hσ : 0 < σ) (hb : 0 ≤ b)
    (ht : 0<t) (n : ℕ) :
    ‖smoothingKernel x (horizontal (-(σ+(2*(n:ℝ)+b))) (-t))‖ ≤
      (2*x^(-σ)/(Real.log x*t^2)) * (1/4:ℝ)^n := by
  have hx' : 1<x := by linarith
  have xp : 0<x := by linarith
  have vpos : 0<σ+(2*(n:ℝ)+b) := by positivity
  have xpown : x^(-(2*(n:ℝ))) = (1/(x^2))^n := by
    rw [show -(2*(n:ℝ)) = (-2)*(n:ℝ) by ring,Real.rpow_mul_natCast xp.le]
    congr 1
    rw [Real.rpow_neg xp.le (2:ℝ),Real.rpow_two,one_div]
  have geom : (1/(x^2))^n ≤ (1/4:ℝ)^n := by
    apply pow_le_pow_left₀ (by positivity)
    apply one_div_le_one_div_of_le (by norm_num)
    nlinarith [sq_nonneg (x-2)]
  have ex : x^(-(σ+(2*(n:ℝ)+b))) ≤ x^(-σ)*(1/4:ℝ)^n := by
    calc _ ≤ x^(-σ + -(2*(n:ℝ))) := Real.rpow_le_rpow_of_exponent_le hx'.le (by linarith)
         _ = x^(-σ)*(1/(x^2))^n := by rw [Real.rpow_add xp,xpown]
         _ ≤ _ := mul_le_mul_of_nonneg_left geom (Real.rpow_nonneg xp.le _)
  have est := smoothing_cauchy (y:= -t) hx' vpos
  apply est.trans
  rw [neg_sq]
  have lg := Real.log_pos hx'
  have dt : 0 < Real.log x*t^2 := mul_pos lg (sq_pos_of_pos ht)
  calc _ ≤ 2*x^(-(σ+(2*(n:ℝ)+b))) / (Real.log x*t^2) :=
      div_le_div_of_nonneg_left (by positivity) dt
        (mul_le_mul_of_nonneg_left (by linarith [sq_nonneg (σ+(2*(n:ℝ)+b))]) lg.le)
       _ ≤ _ := by
         calc _ ≤ 2*(x^(-σ)*(1/4:ℝ)^n)/(Real.log x*t^2) :=
                div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ex (by norm_num)) dt.le
              _ = _ := by ring

/-- Absolute summability of every trivial-zero term; the infinite sum has no
residual truncation parameter. Its bound decays as T⁻² at physical height T. -/
theorem trivial_series {x σ b t : ℝ} (hx : 2 ≤ x) (hσ : 0<σ) (hb : 0≤b) (ht : 0<t) :
    Summable (fun n : ℕ => smoothingKernel x (horizontal (-(σ+(2*(n:ℝ)+b))) (-t))) ∧
    ‖∑' n : ℕ, smoothingKernel x (horizontal (-(σ+(2*(n:ℝ)+b))) (-t))‖ ≤
      (2*x^(-σ)/(Real.log x*t^2)) * (1-(1/4:ℝ))⁻¹ := by
  let C := 2*x^(-σ)/(Real.log x*t^2)
  have sg := summable_geometric_of_lt_one (by norm_num : (0:ℝ)≤1/4) (by norm_num : (1/4:ℝ)<1)
  have bd := trivial_term hx hσ hb ht
  have sn := Summable.of_nonneg_of_le (fun n => norm_nonneg _) bd (sg.mul_left C)
  refine ⟨sn.of_norm, (norm_tsum_le_tsum_norm sn).trans ?_⟩
  calc _ ≤ ∑' n : ℕ, C*(1/4:ℝ)^n := sn.tsum_le_tsum bd (sg.mul_left C)
       _ = _ := by rw [tsum_mul_left,tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
end W5Selberg
