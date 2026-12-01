module

public import SelectedAnalysis.W2Calls
public import SelectedAnalysis.W2Scales
public import SelectedAnalysis.W2Mertens
public import Mathlib.Tactic.FieldSimp

@[expose] public section

open scoped BigOperators
open Filter Topology
noncomputable section
namespace W2A6
open W2Coeff W2Calls SelectedEnergy.Mertens

theorem derivative_coefficient_sum {q : ℕ} (χ : DirichletCharacter ℂ q) {T x : ℝ}
    (hW : 0 < W T) (hx : 1 < x) (N : ℕ) :
    ∑ i, ‖derivVec χ T x N i‖^2 ≤ (2 / W T / (cT T)^2) * (Real.log N * primeSum N) := by
  have ed : ∑ i : Fin N, coeff (i.val+1) = primeSum N := by
    unfold primeSum
    rw [Fin.sum_univ_eq_sum_range (fun i => coeff (i+1)) N, Finset.sum_range_succ']
    simp [coeff,primeLog]
  calc
    _ ≤ ∑ i : Fin N, (2 / W T / (cT T)^2) * (Real.log N * coeff (i.val+1)) := by
      apply Finset.sum_le_sum
      intro i _
      apply le_trans (deriv_sq_bound χ hW hx (Nat.succ_pos i.val))
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      by_cases h : (i.val+1).Prime
      · simp only [if_pos h, coeff,primeLog]
        have hi : ((i.val+1:ℕ):ℝ) ≤ N := by exact_mod_cast i.isLt
        have hl := Real.log_le_log (by positivity : 0<((i.val+1:ℕ):ℝ)) hi
        have hp : 0 ≤ Real.log (i.val+1:ℕ) := Real.log_nonneg (by norm_num)
        rw [sq, mul_div_assoc]
        exact mul_le_mul_of_nonneg_right hl (div_nonneg hp (by positivity))
      · simp [h,coeff,primeLog]
    _ = _ := by rw [←Finset.mul_sum,←Finset.mul_sum,ed]

def N (T : ℝ) : ℕ := ⌊(X T)^2⌋₊

def avg {q : ℕ} (χ : DirichletCharacter ℂ q) (T : ℝ) :=
  ((cT T)*T)⁻¹ * ∫ v in (cT T)*T..(cT T)*(T+T), (deriv (shortU χ T (X T) (N T)) v)^2

theorem shrinking_loss : Tendsto (fun T : ℝ => loss (N T) T) atTop (𝓝 0) := by
  have h := W2Scales.length_loss (a:=0) (by norm_num) 1 N (by
    filter_upwards with T
    simpa [N,W2Scales.X,W2Scales.W,X,W] using (Nat.floor_le (sq_nonneg (X T))))
  convert (tendsto_const_nhds (x:=(4:ℝ))).mul h using 1
  · ext T; unfold loss; ring
  · ring

theorem scale_identity {T : ℝ} (ht : 1 < T) (hw : 0 < W T) :
    (2 / W T / (cT T)^2) * (Real.log (X T))^2 =
      8*Real.pi^2 * W T ^ (-(5/4:ℝ)) := by
  have h : 0<T := by linarith
  have hlog := Real.log_pos ht
  have hex : (W T ^ (-(1/8:ℝ)))^2 = W T ^ (-(1/4:ℝ)) := by
    rw [←Real.rpow_mul_natCast hw.le]; norm_num
  have he : W T ^ (-(5/4:ℝ)) = W T ^ (-(1/4:ℝ)) / W T := by
    rw [show -(5/4:ℝ) = -(1/4:ℝ) - 1 by norm_num, Real.rpow_sub hw,Real.rpow_one]
  rw [X,Real.log_rpow h,mul_pow,hex,he]
  unfold cT
  field_simp [hlog.ne',hw.ne',Real.pi_ne_zero]
  <;> ring

/-- Actual V3 A6 at alpha=1/8, with a fixed numerical factor. No prime-sum,
mean-value or differentiated-polynomial estimate is assumed. -/
theorem normalized_derivative_A6 {q : ℕ} (χ : DirichletCharacter ℂ q) :
    ∀ᶠ T : ℝ in atTop, avg χ T ≤ (96*Real.pi^2) * W T ^ (-(5/4:ℝ)) := by
  obtain ⟨C,hCp,hC⟩ := prime_mertens
  have hx : Tendsto X atTop atTop := W2Scales.X_atTop
  have hw : Tendsto W atTop atTop := W2Scales.W_atTop
  have hl := (Real.tendsto_log_atTop.comp hx).eventually_ge_atTop C
  filter_upwards [eventually_gt_atTop (1:ℝ),hw.eventually_gt_atTop 0,
      hx.eventually_gt_atTop 1,hl,shrinking_loss.eventually_lt_const (by norm_num : (0:ℝ)<1)]
    with T ht hwt hxt hlg herr
  have hn : 0 < N T := Nat.floor_pos.2 (one_le_pow₀ hxt.le)
  have hlx := Real.log_pos hxt
  have hlogN : Real.log (N T) ≤ 2*Real.log (X T) := by
    calc _ ≤ Real.log ((X T)^2) := Real.log_le_log (by exact_mod_cast hn) (Nat.floor_le (sq_nonneg _))
         _ = _ := by rw [Real.log_pow]; norm_num
  have hpl : 0 ≤ primeSum (N T) := Finset.sum_nonneg fun p _ => div_nonneg (primeLog_nonneg p) (Nat.cast_nonneg _)
  have hpn : primeSum (N T) ≤ 3*Real.log (X T) := by
    have h := (le_abs_self _).trans (hC (N T) hn)
    change C ≤ Real.log (X T) at hlg
    linarith
  have hco : 0 ≤ 2 / W T / cT T ^ 2 := by positivity
  have hdi := derivative_coefficient_sum χ hwt hxt (N T)
  have ht0 : 0 ≤ loss (N T) T := by
    unfold loss
    have := Real.log_nonneg (show 1 ≤ ((N T):ℝ) by exact_mod_cast hn)
    positivity
  have hh := normalized_derivative_mean χ T (X T) (N T) hn ht
  calc avg χ T ≤ (1+loss (N T) T) * _ := hh
       _ ≤ 2 * ((2 / W T / (cT T)^2) * (Real.log (N T) * primeSum (N T))) :=
         mul_le_mul (by linarith) hdi (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (by norm_num)
       _ ≤ 2 * ((2 / W T / (cT T)^2) * ((2*Real.log (X T))*(3*Real.log (X T)))) := by
         gcongr
       _ = _ := by
         calc _ = 12 * ((2 / W T / (cT T)^2) * Real.log (X T)^2) := by ring
              _ = _ := by rw [scale_identity ht hwt]; ring

end W2A6
