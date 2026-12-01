module

public import SelectedAnalysis.W2Calls
public import SelectedAnalysis.W2Mertens
public import SelectedAnalysis.W2Scales
public import Mathlib.Tactic.FieldSimp

public section

noncomputable section
namespace W2PowerCosts
open Finset Filter Topology W2Coeff W2Calls SelectedEnergy.Mertens ArithmeticFunction
open scoped ArithmeticFunction

theorem extra_sum_fin (N : ℕ) : ∑ i : Fin N, extra (i.val+1) ≤ ∑' k,extra k := by
  rw [Fin.sum_univ_eq_sum_range (fun k => extra (k+1)) N]
  simpa [Finset.sum_range_succ',extra] using summable_extra.sum_le_tsum (range (N+1))
    (fun j _ => extra_nonneg j)

theorem log_power_single {q : ℕ} (χ : DirichletCharacter ℂ q) {x : ℝ} (hx : 1 < x)
    {N : ℕ} (i : Fin N) :
    ‖logPowerVec χ x N i‖^2 ≤ extra (i.val+1) / Real.log 2 := by
  let n := i.val+1
  have np : 0 < (n:ℝ) := by exact_mod_cast Nat.succ_pos _
  change ‖(if n.Prime then 0 else _ : ℂ)‖^2 ≤ extra n / _
  by_cases hp : n.Prime
  · simp [hp,extra]
  by_cases he : n=1
  · have he' : i.val+1 = 1 := he
    simp [he,he',extra,Nat.not_prime_one]
  have nh : 2 ≤ n := by dsimp [n] at *; omega
  have hl2 : 0<Real.log 2 := Real.log_pos (by norm_num)
  have hl : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) (by exact_mod_cast nh)
  have hlog : 0 < Real.log n := hl2.trans_le hl
  let R := (n:ℝ)^(-(1/2+1/Real.log x : ℝ))
  have hR : 0 ≤ R := Real.rpow_nonneg np.le _
  have hR2 : R^2 ≤ (n:ℝ)⁻¹ := by
    unfold R
    rw [←Real.rpow_mul_natCast np.le,←Real.rpow_neg_one]
    apply Real.rpow_le_rpow_of_exponent_le (by linarith [show (2:ℝ)≤n by exact_mod_cast nh])
    push_cast
    linarith [one_div_pos.mpr (Real.log_pos hx)]
  have hn := χ.norm_le_one (n : ZMod q)
  have ht := taper_bounds hx n
  have hv : 0 ≤ Λ n := vonMangoldt_nonneg
  have ratio : Λ n / Real.log n ≤ 1 := (div_le_one hlog).mpr vonMangoldt_le_log
  have rr : 0 ≤ Λ n / Real.log n := div_nonneg hv hlog.le
  have tr : taper x n * Λ n / Real.log n ≤ Λ n / Real.log n :=
    div_le_div_of_nonneg_right (mul_le_of_le_one_left hv ht.2) hlog.le
  rw [if_neg hp,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  change (|taper x n * Λ n / Real.log n * R| * _)^2 ≤ _
  rw [abs_of_nonneg (mul_nonneg (div_nonneg (mul_nonneg ht.1 hv) hlog.le) hR)]
  have hnm := mul_le_of_le_one_right (mul_nonneg (div_nonneg (mul_nonneg ht.1 hv) hlog.le) hR) hn
  calc _ ≤ ((Λ n / Real.log n)*R)^2 := by
            apply pow_le_pow_left₀ (mul_nonneg (mul_nonneg (div_nonneg (mul_nonneg ht.1 hv) hlog.le) hR) (norm_nonneg _))
            exact hnm.trans (mul_le_mul_of_nonneg_right tr hR)
       _ ≤ (Λ n / Real.log n)*(n:ℝ)⁻¹ := by
            rw [mul_pow]
            exact mul_le_mul (by nlinarith [mul_nonneg rr (sub_nonneg.mpr ratio)] : (Λ n/Real.log n)^2 ≤ _) hR2 (sq_nonneg _) rr
       _ ≤ _ := by
            simp only [extra,if_neg hp]
            rw [show Λ n / Real.log n * (n:ℝ)⁻¹ = (Λ n / n) / Real.log n by ring]
            exact div_le_div_of_nonneg_left (div_nonneg hv np.le) hl2 hl

theorem log_power_diagonal {q : ℕ} (χ : DirichletCharacter ℂ q) {x : ℝ} (hx : 1<x) (N : ℕ) :
    ∑ i, ‖logPowerVec χ x N i‖^2 ≤ (∑' k,extra k) / Real.log 2 := by
  calc _ ≤ ∑ i : Fin N, extra (i.val+1) / Real.log 2 := sum_le_sum fun i _ => log_power_single χ hx i
       _ ≤ _ := by
         rw [← sum_div]
         exact div_le_div_of_nonneg_right (extra_sum_fin N) (Real.log_nonneg (by norm_num))

theorem log_power_mean_bound {q : ℕ} (χ : DirichletCharacter ℂ q) :
    ∀ᶠ T : ℝ in atTop, meanSquare (logPowerVec χ (X T) ⌊(X T)^2⌋₊) T T ≤
      2*((∑' k,extra k)/Real.log 2) := by
  have hlen := W2Scales.length_loss (a:=0) (by norm_num) 1 (fun T:ℝ => ⌊(X T)^2⌋₊) (by
    filter_upwards with T
    simpa [X,W,W2Scales.X,W2Scales.W] using Nat.floor_le (sq_nonneg (X T)))
  have herr : Tendsto (fun T : ℝ => loss ⌊(X T)^2⌋₊ T) atTop (𝓝 0) := by
    convert (tendsto_const_nhds (x:=(4:ℝ))).mul hlen using 1
    · ext T; unfold loss; ring
    · ring
  have hx : Tendsto X atTop atTop := W2Scales.X_atTop
  filter_upwards [eventually_gt_atTop (0:ℝ),hx.eventually_gt_atTop 1,
    herr.eventually_lt_const (by norm_num : (0:ℝ)<1)] with T hT hX he
  let N := ⌊(X T)^2⌋₊
  have hn : 0<N := Nat.floor_pos.2 (one_le_pow₀ hX.le)
  have h := (le_abs_self _).trans (log_prime_powers χ T (X T) N hn hT)
  have d := log_power_diagonal χ hX N
  have nn : 0 ≤ ∑ i, ‖logPowerVec χ (X T) N i‖^2 := sum_nonneg (fun _ _ => sq_nonneg _)
  have z := mul_le_of_le_one_left nn he.le
  change _ ≤ 2*((∑' k,extra k)/Real.log 2)
  change meanSquare (logPowerVec χ (X T) N) T T ≤ _
  linarith
end W2PowerCosts
