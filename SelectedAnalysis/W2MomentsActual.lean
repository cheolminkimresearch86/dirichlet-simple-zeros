module

public import SelectedAnalysis.W2MomentsSeparated
public import SelectedAnalysis.W2MomentsSquare

@[expose] public section

set_option maxHeartbeats 500000
noncomputable section
namespace W2Moments
open scoped BigOperators Topology
open W2Mean Filter

def shortC {q : ℕ} (χ : DirichletCharacter ℂ q) (T : ℝ) :=
  W2Coeff.shortVec χ T (W2Scales.X T) ⌊(W2Scales.X T)^2⌋₊

def Umon {q r : ℕ} (χs : Fin r → DirichletCharacter ℂ q) (T t : ℝ) : ℂ :=
  ∏ i, ((dp (shortC (χs i) T) t).re : ℂ)

theorem short_l1_monomial {q r : ℕ} (χs : Fin r → DirichletCharacter ℂ q) {T : ℝ}
    (hw : 2 ≤ W2Scales.W T) (hx : 1 < W2Scales.X T) :
    (∏ i, ∑ j, ‖shortC (χs i) T j‖) ≤ (W2Scales.X T)^(2*r) := by
  let x := W2Scales.X T
  let n := ⌊x^2⌋₊
  have each (i : Fin r) : (∑ j, ‖shortC (χs i) T j‖) ≤ x^2 := by
    calc _ ≤ ∑ _j : Fin n, (1:ℝ) := by
           apply Finset.sum_le_sum; intro j _
           have b := W2Coeff.short_sq_bound (χs i) (T:=T) (by change 0 < W2Scales.W T; linarith)
             hx (Nat.succ_pos j.val)
           have h1 : 2 / W2Coeff.W T ≤ 1 := (div_le_one (by change 0 < W2Scales.W T; linarith)).2 hw
           have h2 : 2 / W2Coeff.W T / ((j.val+1:ℕ):ℝ) ≤ 1 := (div_le_one (by positivity)).2 (by
             exact h1.trans (by norm_num))
           change ‖W2Coeff.shortAt _ _ _ _‖ ≤ 1
           nlinarith only [b,h2,sq_nonneg (‖W2Coeff.shortAt (χs i) T x (j.val+1)‖-1)]
         _ = (n:ℝ) := by simp
         _ ≤ _ := Nat.floor_le (sq_nonneg x)
  rw [pow_mul]
  calc _ ≤ ∏ _i : Fin r, x^2 := Finset.prod_le_prod₀
         (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (fun i _ => each i)
       _ = _ := by simp [x]

private theorem log_separated (r k : ℕ) (hk : 1 ≤ k) :
    ∀ᶠ T : ℝ in atTop, 1 ≤ (k:ℝ)*Real.log (W2Scales.Z T) -
      (r:ℝ)*Real.log ((W2Scales.X T)^2) := by
  filter_upwards [W2Scales.X_atTop.eventually_gt_atTop 1,W2Scales.Z_atTop.eventually_gt_atTop 1,
    (W2Scales.separated r).eventually_ge_atTop (Real.exp 1)] with T hx hz he
  have hp : 0 < W2Scales.X T := by linarith
  have hpz : 0 < W2Scales.Z T := by linarith
  have h := Real.log_le_log (Real.exp_pos 1) he
  rw [Real.log_div hpz.ne' (pow_ne_zero _ hp.ne'), Real.log_pow,Real.log_exp] at h
  rw [Real.log_pow]
  push_cast at *
  have hk' : (1:ℝ)≤k := by exact_mod_cast hk
  nlinarith [mul_le_mul_of_nonneg_right hk' (Real.log_nonneg hz.le)]

private theorem long_power_l1 {q : ℕ} (χ : DirichletCharacter ℂ q) (K : ℝ → ℝ) {a T M : ℝ}
    (hT : 1 < T) (ha : a < 1) (hM : 0≤M) (hK : ∀ u ∈ Set.Icc (0:ℝ) 1, |K u| ≤ M)
    (k : ℕ) (hk : k=1 ∨ k=2) :
    (∑ j, ‖longCoeff χ K a T j‖)^k ≤ (2*M+(2*M)^2) * T^a := by
  let N := length a T
  have hN : (N:ℝ) ≤ T^a := Nat.floor_le (Real.rpow_nonneg (by linarith) _)
  have hp : 0≤T^a := Real.rpow_nonneg (by linarith) _
  have hl := W2Coeff.long_l1 χ K N hT (length_le ha.le hT.le) hM hK (z:=W2Scales.Z T)
  rcases hk with rfl|rfl
  · rw [pow_one]
    exact hl.trans ((mul_le_mul_of_nonneg_left ((sqrt_nat_le N).trans hN) (by positivity)).trans
      (mul_le_mul_of_nonneg_right (by nlinarith only [sq_nonneg (2*M)]) hp))
  · refine (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => norm_nonneg _) hl 2).trans ?_
    rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
    exact (mul_le_mul_of_nonneg_left hN (sq_nonneg _)).trans (mul_le_mul_of_nonneg_right (by linarith) hp)

/-- For every fixed ordered monomial in actual real short sums, both the
linear and the same-sign quadratic long terms vanish, with no Gaussian
moment assumption. This argument does not apply the mean theorem at T^(2a). -/
theorem mixed_vanish {q r : ℕ} (χs : Fin r → DirichletCharacter ℂ q) (χ : DirichletCharacter ℂ q)
    {K : ℝ → ℝ} {a : ℝ} (ha : a < 1) (hc : ContinuousOn K (Set.Icc 0 1))
    (k : ℕ) (hk : k=1 ∨ k=2) :
    Tendsto (fun T => avg T T (fun t => Umon χs T t * B χ K a T t ^ k)) atTop (𝓝 0) := by
  obtain ⟨M,hM,hK⟩ := kernel_bound hc
  let C := 2*(2*M+(2*M)^2)
  let a' := (a+1)/2
  have ha' : a < a' := by dsimp [a']; linarith
  have ha'' : a' < 1 := by dsimp [a']; linarith
  have hc' : Tendsto (fun T:ℝ => C*(T^a'*(1+Real.log T)/T)) atTop (𝓝 0) := by
    simpa using (W2Scales.length_loss_fixed ha'').const_mul C
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ hc'
  filter_upwards [W2Scales.W_atTop.eventually_ge_atTop 2,W2Scales.X_atTop.eventually_gt_atTop 1,
    W2Scales.Z_atTop.eventually_gt_atTop 1, eventually_gt_atTop (1:ℝ),
    log_separated r k (by omega),W2Scales.fixed_length ha' r] with T hw hx hz hT hsep hlen
  have ht : 0<T := by linarith
  let x := W2Scales.X T
  let z := W2Scales.Z T
  have sh (i : Fin ⌊x^2⌋₊) : freq i ≤ Real.log (x^2) := by
    apply Real.log_le_log (by have h : (0:ℝ) ≤ i.val := Nat.cast_nonneg _; linarith)
    exact (show (i.val:ℝ)+1 ≤ (⌊x^2⌋₊:ℝ) by exact_mod_cast i.isLt).trans (Nat.floor_le (sq_nonneg x))
  have lo (i : Fin (length a T)) (hi : longCoeff χ K a T i ≠ 0) : Real.log z ≤ freq i := by
    have hp : (i.val+1).Prime ∧ z < ((i.val+1:ℕ):ℝ) := by
      by_contra he
      exact hi (by unfold longCoeff W2Coeff.longVec W2Coeff.longAt; exact if_neg he)
    exact Real.log_le_log (by dsimp [z]; linarith) (by exact_mod_cast hp.2.le)
  have h := mixed_one_sided (k:=k) (fun i => shortC (χs i) T) (longCoeff χ K a T) T T
    (Real.log (x^2)) (Real.log z) ht (Real.log_nonneg (by dsimp [x]; nlinarith [sq_nonneg (W2Scales.X T-1)])) sh lo hsep
  refine h.trans ?_
  have hR := short_l1_monomial χs hw hx
  have hL := long_power_l1 χ K hT ha hM hK k hk
  have hP : 0 ≤ x^(2*r) := pow_nonneg (by dsimp [x]; linarith) _
  have hp : 0≤C := by dsimp [C]; positivity
  calc
    _ ≤ (2/T)*x^(2*r)*((2*M+(2*M)^2)*T^a) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hR (by positivity)) hL
        (pow_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _) _) (mul_nonneg (by positivity) hP)
    _ = C*(T^a*x^(2*r)/T) := by dsimp [C]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (hlen.trans (le_mul_of_one_le_right (Real.rpow_nonneg ht.le _) (by linarith [Real.log_nonneg hT.le]))) ht.le) hp

theorem Umon_cont {q r : ℕ} (χs : Fin r → DirichletCharacter ℂ q) (T : ℝ) :
    Continuous (Umon χs T) :=
  continuous_finsetProd _ fun i _ => Complex.continuous_ofReal.comp
    (Complex.continuous_re.comp (dp_cont (shortC (χs i) T)))

theorem star_Umon {q r : ℕ} (χs : Fin r → DirichletCharacter ℂ q) (T t : ℝ) :
    star (Umon χs T t) = Umon χs T t := by simp [Umon,Complex.star_def]

/-- Linear-weight A3 with the *actual unweighted short monomial mean* as
moving main term; determining its Gaussian limit is a separate problem. -/
theorem A3_monomial_remainder {q r : ℕ} (χs : Fin r → DirichletCharacter ℂ q) (χ : DirichletCharacter ℂ q)
    {K : ℝ → ℝ} {a : ℝ} (ha : a < 1) (hc : ContinuousOn K (Set.Icc 0 1)) :
    Tendsto (fun T => avg T T (fun t => Umon χs T t * Dpoly (K 0) (longCoeff χ K a T) t)
      - (K 0:ℂ) * avg T T (Umon χs T)) atTop (𝓝 0) := by
  have h := mixed_vanish χs χ ha hc 1 (Or.inl rfl)
  simp only [pow_one] at h
  have eq (T : ℝ) : avg T T (fun t => Umon χs T t * Dpoly (K 0) (longCoeff χ K a T) t)
      - (K 0:ℂ)*avg T T (Umon χs T) =
      -avg T T (fun t => Umon χs T t * B χ K a T t) -
      star (avg T T (fun t => Umon χs T t * B χ K a T t)) := by
    have ex (t : ℝ) : Umon χs T t * Dpoly (K 0) (longCoeff χ K a T) t =
        (K 0:ℂ)*Umon χs T t - Umon χs T t * B χ K a T t - star (Umon χs T t * B χ K a T t) := by
      simp only [Dpoly,B,star_mul,star_Umon]; ring
    have hU := Umon_cont χs T
    have hB : Continuous (B χ K a T) := dp_cont (longCoeff χ K a T)
    simp_rw [ex]
    erw [avg_sub T T (((continuous_const (y:=(K 0:ℂ))).mul hU).sub (hU.mul hB)) (hU.mul hB).star,
      avg_sub T T ((continuous_const (y:=(K 0:ℂ))).mul hU) (hU.mul hB)]
    change avg T T (fun t => (K 0:ℂ) * Umon χs T t) - avg T T (fun t => Umon χs T t * B χ K a T t) - avg T T (fun t => star (Umon χs T t * B χ K a T t)) - _ = _
    rw [avg_mul_const T T (K 0:ℂ) (Umon χs T),avg_star T T (fun t => Umon χs T t * B χ K a T t)]
    ring
  simp_rw [eq]
  simpa using h.neg.sub h.star

end W2Moments
