module

public import SelectedAnalysis.W2PowerCosts
public import SelectedAnalysis.W2Variance
public import SelectedAnalysis.W2MomentsConstant

public section

noncomputable section
namespace W2ExplicitCosts
open Finset Filter Topology W2Coeff W2Calls SelectedEnergy.Mertens ArithmeticFunction W2Variance
open scoped ArithmeticFunction

private def truncated (K : ℝ → ℝ) (T z : ℝ) (n : ℕ) :=
  if n ≤ ⌊z⌋₊ then coeff n / Real.log T * weight K (Real.log n / Real.log T) else 0

private theorem single {q : ℕ} (χ : DirichletCharacter ℂ q) {K : ℝ → ℝ}
    {T z M : ℝ} (hT : 1<T) (hz : 0≤z)
    (hK : ∀ u ∈ Set.Icc (0:ℝ) 1, |K u| ≤ M) {N : ℕ} (hN : (N:ℝ)≤T) (i : Fin N) :
    ‖explicitErrorVec χ K T z N i‖^2 ≤ truncated K T z (i.val+1) +
      (M^2/Real.log T) * extra (i.val+1) := by
  let n := i.val+1
  have hn : 0 < (n:ℝ) := by exact_mod_cast Nat.succ_pos _
  have hlog := Real.log_pos hT
  have hng : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast Nat.succ_pos i.val)
  have hnt := Real.log_le_log hn ((by exact_mod_cast i.isLt : (n:ℝ)≤N).trans hN)
  have hK' := hK _ ⟨div_nonneg hng hlog.le, (div_le_one hlog).mpr hnt⟩
  have hb : ‖χ (n:ZMod q)‖^2 ≤ 1 := by
    simpa using pow_le_pow_left₀ (norm_nonneg _) (χ.norm_le_one (n:ZMod q)) 2
  have hs := Real.sq_sqrt hn.le
  have hΛ : 0 ≤ Λ n := vonMangoldt_nonneg
  have hu : Λ n ≤ Real.log T := (vonMangoldt_le_log (n:=n)).trans hnt
  have hx : ‖explicitErrorVec χ K T z N i‖^2 =
    if n.Prime ∧ z<(n:ℝ) then 0 else
      (Λ n)^2 * K (Real.log n / Real.log T)^2 / (n * Real.log T^2) * ‖χ (n:ZMod q)‖^2 := by
    change ‖(if n.Prime ∧ z<(n:ℝ) then 0 else
      (((Λ n * K (Real.log n / Real.log T)) / (Real.sqrt n * Real.log T) : ℝ) : ℂ) * χ n : ℂ)‖^2 = _
    split_ifs <;> simp [norm_mul,Complex.norm_real,Real.norm_eq_abs,div_pow,sq_abs,mul_pow,hs]
  rw [hx]
  change _ ≤ truncated K T z n + (M^2/Real.log T)*extra n
  by_cases hp : n.Prime
  · by_cases hz' : z<(n:ℝ)
    · simp [hp,hz',truncated,extra,not_le_of_gt ((Nat.floor_lt hz).mpr hz')]
    · have hz2 : n ≤ ⌊z⌋₊ := Nat.le_floor (not_lt.mp hz')
      simp only [hp,hz',and_false,if_false,truncated,hz2,if_true,coeff,primeLog,
        vonMangoldt_apply_prime hp,extra,zero_div,mul_zero,add_zero,weight]
      calc _ ≤ Real.log n ^2 * K (Real.log n / Real.log T)^2 / (n * Real.log T ^ 2) :=
        mul_le_of_le_one_right (by positivity) hb
           _ = _ := by ring
  · have rhs : truncated K T z n = 0 := by simp [truncated,coeff,primeLog,hp]
    simp only [hp,false_and,if_false,rhs,zero_add,extra]
    have hK2 : K (Real.log n/Real.log T)^2 ≤ M^2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hK' 2
    calc _ ≤ (Λ n)^2 * K (Real.log n/Real.log T)^2 / (n * Real.log T^2) :=
          mul_le_of_le_one_right (by positivity) hb
         _ ≤ ((Λ n)*Real.log T) * M^2 / (n * Real.log T^2) := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          exact mul_le_mul (by nlinarith [mul_nonneg hΛ (sub_nonneg.mpr hu)]) hK2 (sq_nonneg _) (mul_nonneg hΛ hlog.le)
         _ = _ := by field_simp <;> ring

private theorem trunc_sum (K : ℝ → ℝ) (T z : ℝ) (N : ℕ)
    (hcut : ⌊z⌋₊ ≤ N) :
    ∑ i : Fin N, truncated K T z (i.val+1) = weighted (weight K) (Real.log T) ⌊z⌋₊ := by
  rw [Fin.sum_univ_eq_sum_range (fun i => truncated K T z (i+1))]
  have h0 : truncated K T z 0 = 0 := by simp [truncated,coeff,primeLog]
  have sh : ∑ i ∈ range (N+1), truncated K T z i = ∑ i ∈ range N, truncated K T z (i+1) := by
    rw [Finset.sum_range_succ',h0,add_zero]
  rw [← sh,weighted]
  unfold truncated
  rw [← sum_filter]
  congr 1
  ext i
  simp only [mem_filter,mem_range]
  omega

theorem diagonal_vanish {q : ℕ} (χ : DirichletCharacter ℂ q) (K : ℝ → ℝ)
    (hk : ContDiff ℝ 1 K) (hc : HasCompactSupport K) {a : ℝ} (ha : 0<a) (ha1 : a<1) :
    Tendsto (fun T : ℝ => ∑ i, ‖explicitErrorVec χ K T (W2Scales.Z T) ⌊T^a⌋₊ i‖^2)
      atTop (𝓝 0) := by
  obtain ⟨M,_,hK⟩ := W2Moments.kernel_bound hk.continuous.continuousOn
  obtain ⟨D,hD⟩ := weight_lipschitz hk hc
  have low := weighted_limit (weight K) hD Real.tendsto_log_atTop
    ((tendsto_nat_floor_atTop.comp W2Scales.Z_atTop).eventually_ge_atTop 1) W2Scales.low_log_ratio
  simp only [intervalIntegral.integral_same] at low
  have invL := tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop
  have he := (low.add ((invL.const_mul (M^2)).mul_const (∑' k,extra k)))
  simp only [mul_zero,zero_mul,add_zero] at he
  apply squeeze_zero' _ _ he
  · filter_upwards with T
    exact sum_nonneg (fun _ _ => sq_nonneg _)
  · have h := (tendsto_rpow_neg_atTop (by norm_num : 0<(1/16:ℝ))).comp W2Scales.W_atTop
    filter_upwards [eventually_gt_atTop (1:ℝ),h.eventually_lt_const ha] with T hT hz
    let N := ⌊T^a⌋₊
    let z := W2Scales.Z T
    have zpos : 0≤z := Real.rpow_nonneg (by linarith) _
    have hzm : ⌊z⌋₊ ≤ N := Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hT.le hz.le)
    have cut : (N:ℝ) ≤ T := W2Moments.length_le ha1.le hT.le
    have ss := sum_le_sum (fun i (_ : i ∈ (univ : Finset (Fin N))) => single χ hT zpos hK cut i)
    rw [sum_add_distrib,←mul_sum,trunc_sum K T z N hzm] at ss
    apply ss.trans
    simp only [div_eq_mul_inv,Function.comp_apply]
    exact add_le_add_right (mul_le_mul_of_nonneg_left (W2PowerCosts.extra_sum_fin N)
      (mul_nonneg (sq_nonneg M) (inv_nonneg.mpr (Real.log_pos hT).le))) _

theorem mean_vanish {q : ℕ} (χ : DirichletCharacter ℂ q) (K : ℝ → ℝ)
    (hk : ContDiff ℝ 1 K) (hc : HasCompactSupport K) {a : ℝ} (ha : 0<a) (ha1 : a<1) :
    Tendsto (fun T : ℝ => meanSquare (explicitErrorVec χ K T (W2Scales.Z T) ⌊T^a⌋₊) T T)
      atTop (𝓝 0) := by
  have hl := W2Scales.length_loss (a:=a) ha1 0 (fun T:ℝ => ⌊T^a⌋₊) (by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with T ht
    simpa using Nat.floor_le (Real.rpow_nonneg ht.le a))
  have herr : Tendsto (fun T : ℝ => loss ⌊T^a⌋₊ T) atTop (𝓝 0) := by
    convert (tendsto_const_nhds (x:=(4:ℝ))).mul hl using 1
    · ext T; unfold loss; ring
    · ring
  have hd := diagonal_vanish χ K hk hc ha ha1
  have hb := ((tendsto_const_nhds (x:=(1:ℝ))).add herr).mul hd
  simp only [add_zero,mul_zero] at hb
  apply squeeze_zero' _ _ hb
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT
    apply mul_nonneg (inv_nonneg.mpr hT.le)
    apply intervalIntegral.integral_nonneg (by linarith) (fun _ _ => sq_nonneg _)
  · filter_upwards [eventually_gt_atTop (1:ℝ)] with T hT
    have h := relative_square (explicitErrorVec χ K T (W2Scales.Z T) ⌊T^a⌋₊) T T
      (Nat.floor_pos.mpr (Real.one_le_rpow hT.le ha.le)) (by linarith)
    have h' := (le_abs_self _).trans h
    linarith

end W2ExplicitCosts
