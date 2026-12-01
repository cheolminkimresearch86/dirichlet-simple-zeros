module

public import SelectedAnalysis.W2MomentsWaves
public import SelectedAnalysis.W2Scales
public import SelectedAnalysis.W2Mean
public import Mathlib.NumberTheory.Harmonic.Bounds

@[expose] public section

noncomputable section
open scoped BigOperators Topology
open Filter W2Mean
namespace W2Moments

def length (a T : ℝ) := ⌊T ^ a⌋₊

def longCoeff {q : ℕ} (χ : DirichletCharacter ℂ q) (Khat : ℝ → ℝ) (a T : ℝ) :=
  W2Coeff.longVec χ Khat T (W2Scales.Z T) (length a T)

def B {q : ℕ} (χ : DirichletCharacter ℂ q) (Khat : ℝ → ℝ) (a T : ℝ) :=
  dp (longCoeff χ Khat a T)

def longVariance {q : ℕ} (χ : DirichletCharacter ℂ q) (Khat : ℝ → ℝ) (a T : ℝ) : ℝ :=
  ∑ i, ‖longCoeff χ Khat a T i‖ ^ 2

theorem avg_rescale (c S H : ℝ) (hc : c ≠ 0) (f : ℝ → ℂ) :
    avg (c*S) (c*H) (fun v => f (v/c)) = avg S H f := by
  unfold avg
  rw [intervalIntegral.integral_comp_div _ hc, ← mul_add, mul_div_cancel_left₀ _ hc,
    mul_div_cancel_left₀ _ hc, Complex.real_smul,Complex.ofReal_mul,mul_inv_rev]
  rw [mul_assoc,← mul_assoc (c:ℂ)⁻¹,inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hc),one_mul]

theorem kernel_bound {K : ℝ → ℝ} (hK : ContinuousOn K (Set.Icc 0 1)) :
    ∃ M ≥ (0:ℝ), ∀ u ∈ Set.Icc (0:ℝ) 1, |K u| ≤ M := by
  obtain ⟨x,hx,hm⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr (by norm_num)) hK.abs
  exact ⟨_,abs_nonneg (K x),fun _ h => hm h⟩

theorem length_le {a T : ℝ} (ha : a ≤ 1) (hT : 1 ≤ T) : (length a T : ℝ) ≤ T :=
  (Nat.floor_le (Real.rpow_nonneg (by linarith) a)).trans
    ((Real.rpow_le_rpow_of_exponent_le hT ha).trans (Real.rpow_one T).le)

theorem small_length {a : ℝ} (ha : a < 1) :
    Tendsto (fun T : ℝ => (length a T:ℝ)/T) atTop (𝓝 0) := by
  apply squeeze_zero' _ _ (W2Scales.length_loss_fixed ha)
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with T h
    positivity
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with T hT
    have p : 0 ≤ T := by linarith
    exact div_le_div_of_nonneg_right ((Nat.floor_le (Real.rpow_nonneg p a)).trans
      (le_mul_of_one_le_right (Real.rpow_nonneg p a) (by linarith [Real.log_nonneg hT]))) p

theorem sqrt_nat_le (n : ℕ) : Real.sqrt n ≤ (n : ℝ) := by
  cases n with
  | zero => simp
  | succ n =>
    have h := Real.sq_sqrt (show (0:ℝ)≤(n+1:ℕ) by positivity)
    by_contra! hn
    have one : (1:ℝ) ≤ (n+1:ℕ) := by norm_num
    nlinarith [mul_self_lt_mul_self (by positivity : (0:ℝ)≤(n+1:ℕ)) hn,
      mul_le_mul_of_nonneg_right one (show (0:ℝ)≤(n+1:ℕ) by positivity)]

theorem means_vanish {q : ℕ} (χ : DirichletCharacter ℂ q) {K : ℝ → ℝ} {a : ℝ}
    (ha : a < 1) (hc : ContinuousOn K (Set.Icc 0 1)) :
    Tendsto (fun T => avg T T (B χ K a T)) atTop (𝓝 0) ∧
    Tendsto (fun T => avg T T (fun t => B χ K a T t ^ 2)) atTop (𝓝 0) := by
  obtain ⟨M,hM,hK⟩ := kernel_bound hc
  have bound : ∀ᶠ T : ℝ in atTop,
      ‖avg T T (B χ K a T)‖ ≤ 4*M*((length a T:ℝ)/T) ∧
      ‖avg T T (fun t => B χ K a T t^2)‖ ≤ 8*M^2*((length a T:ℝ)/T) := by
    filter_upwards [eventually_gt_atTop (1:ℝ),W2Scales.Z_atTop.eventually_ge_atTop (Real.exp 1)]
      with T hT hz
    let b := longCoeff χ K a T
    have hp : 0 < T := by linarith
    have h1 := any_linear_bound b T T hp (long_freq χ K T hz)
    have h2 := any_same_sign_bound b T T hp (long_freq χ K T hz)
    have h3 := W2Coeff.long_l1 χ K (length a T) hT (length_le ha.le hT.le) hM hK (z:=W2Scales.Z T)
    have hs : (∑ i, ‖b i‖)^2 ≤ (2*M*Real.sqrt (length a T))^2 :=
      pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => norm_nonneg _) h3 2
    have hlin := h1.trans (mul_le_mul_of_nonneg_left h3 (show 0≤2/T by positivity))
    have hquad := h2.trans (mul_le_mul_of_nonneg_left hs (show 0≤2/T by positivity))
    constructor
    · refine hlin.trans ?_
      have hsq := mul_le_mul_of_nonneg_left (sqrt_nat_le (length a T)) (show 0≤(2/T)*(2*M) by positivity)
      linarith only [show 2/T*(2*M*Real.sqrt (length a T)) ≤ 2/T*(2*M)*(length a T) by simpa only [mul_assoc] using hsq,
        show (2/T)*(2*M)*(length a T) = 4*M*((length a T:ℝ)/T) by ring]
    · refine hquad.trans_eq ?_
      rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
      ring
  constructor
  · apply tendsto_zero_iff_norm_tendsto_zero.mpr
    exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) (bound.mono fun _ h => h.1)
      (by simpa using (small_length ha).const_mul (4*M))
  · apply tendsto_zero_iff_norm_tendsto_zero.mpr
    exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) (bound.mono fun _ h => h.2)
      (by simpa using (small_length ha).const_mul (8*M^2))

/-- P=1 in A3, in the normalized physical window, with the stated long
prime coefficients and no prime asymptotic whatsoever. -/
theorem A3_one {q : ℕ} (χ : DirichletCharacter ℂ q) {K : ℝ → ℝ} {a : ℝ}
    (ha : a < 1) (hc : ContinuousOn K (Set.Icc 0 1)) :
    Tendsto (fun T => avg T T (Dpoly (K 0) (longCoeff χ K a T))) atTop (𝓝 (K 0 : ℂ)) := by
  have h := (means_vanish χ ha hc).1
  have he : ∀ᶠ T : ℝ in atTop, avg T T (Dpoly (K 0) (longCoeff χ K a T)) =
      (K 0 : ℂ) - avg T T (B χ K a T) - star (avg T T (B χ K a T)) := by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with T ht
    have eq := first_identity (longCoeff χ K a T) (K 0) T T ht
    unfold B
    linear_combination eq
  apply Filter.Tendsto.congr' (he.mono fun _ e => e.symm)
  simpa using (((tendsto_const_nhds (x:=(K 0:ℂ))).sub h).sub h.star)

end W2Moments
