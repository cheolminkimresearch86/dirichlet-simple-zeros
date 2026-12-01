module

public import SelectedAnalysis.W2Covariance
public import SelectedAnalysis.W2Coefficients
public import SelectedAnalysis.W2Scales

@[expose] public section

noncomputable section
open Filter Topology
open scoped Classical
namespace SelectedEnergy.Covariance
variable {q : ℕ} [NeZero q]

/-- A difference of two Abel prime sums pays the discarded tail. -/
private theorem tail_term {X : ℝ} (hX : 1 < X) (p : Nat.Primes) (hp : X < p.val) :
    weight (sigma 2 X) p ≤ weight (sigma 1 X) p - weight (sigma 2 X) p := by
  have hx := Real.log_pos hX
  have hl : Real.log X ≤ Real.log (p.val:ℝ) :=
    Real.log_le_log (zero_lt_one.trans hX) hp.le
  have ht : (2:ℝ) ≤ (p.val:ℝ)^(1 / Real.log X) := by
    rw [Real.rpow_def_of_pos (Nat.cast_pos.mpr p.property.pos)]
    apply le_trans (show (2:ℝ) ≤ Real.exp 1 by linarith [Real.add_one_le_exp 1])
    apply Real.exp_le_exp.mpr
    rwa [← div_eq_mul_one_div, le_div_iff₀ hx, one_mul]
  have eq : weight (sigma 1 X) p = weight (sigma 2 X) p * (p.val:ℝ)^(1/Real.log X) := by
    rw [weight,weight,← Real.rpow_add (Nat.cast_pos.mpr p.property.pos)]
    congr 1; unfold sigma; ring
  rw [eq]
  nlinarith [mul_le_mul_of_nonneg_left ht (weight_pos (sigma 2 X) p).le]

private theorem weight_mono12 {X : ℝ} (hX : 1<X) (p : Nat.Primes) :
    weight (sigma 2 X) p ≤ weight (sigma 1 X) p := by
  apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast p.property.one_le)
  unfold sigma
  linarith [div_le_div_of_nonneg_right (show (1:ℝ)≤2 by norm_num) (Real.log_pos hX).le]

private theorem norm_re_term (χ : DirichletCharacter ℂ q) (s : ℝ) (p : Nat.Primes) :
    |(term χ s p).re| ≤ weight s p :=
  (Complex.abs_re_le_norm _).trans (term_norm_le χ s p)

private theorem principal_mod_one (s : ℝ) :
    abel (1 : DirichletCharacter ℂ 1) s = ∑' p, weight s p := by
  unfold abel
  apply tsum_congr
  intro p
  have hu : IsUnit (p.val : ZMod 1) := (ZMod.isUnit_prime_iff_not_dvd p.property).mpr p.property.not_dvd_one
  simp [term,MulChar.one_apply hu]

def tapered (χ : DirichletCharacter ℂ q) (X : ℝ) :=
  ∑' p : Nat.Primes, W2Coeff.taper X p.val ^ 2 * (term χ (sigma 2 X) p).re

theorem taper_difference (χ : DirichletCharacter ℂ q) {X : ℝ} (hX : 1<X) :
    |tapered χ X - abel χ (sigma 2 X)| ≤
      abel (1 : DirichletCharacter ℂ 1) (sigma 1 X) -
      abel (1 : DirichletCharacter ℂ 1) (sigma 2 X) := by
  let f := fun p : Nat.Primes => W2Coeff.taper X p.val ^ 2 * (term χ (sigma 2 X) p).re
  let g := fun p : Nat.Primes => (term χ (sigma 2 X) p).re
  have sw1 := weight_summable (show 1 < sigma 1 X by unfold sigma; linarith [one_div_pos.mpr (Real.log_pos hX)])
  have sw2 := weight_summable (show 1 < sigma 2 X by unfold sigma; linarith [div_pos zero_lt_two (Real.log_pos hX)])
  have tf (p : Nat.Primes) : W2Coeff.taper X p.val ^ 2 ≤ 1 := by
    have h := W2Coeff.taper_bounds hX p.val
    nlinarith [mul_nonneg h.1 (sub_nonneg.mpr h.2)]
  have gf (p : Nat.Primes) : |g p| ≤ weight (sigma 2 X) p := norm_re_term χ _ p
  have sf : Summable f := Summable.of_norm_bounded sw2 (fun p => by
    rw [Real.norm_eq_abs]; unfold f; rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (tf p)).trans (gf p))
  have sg : Summable g := Summable.of_norm_bounded sw2 (fun p => (Real.norm_eq_abs _).symm ▸ gf p)
  have hg (p : Nat.Primes) : |f p - g p| ≤ weight (sigma 1 X) p - weight (sigma 2 X) p := by
    by_cases hp : (p.val:ℝ) ≤ X
    · simpa [f,g,W2Coeff.taper,hp] using sub_nonneg.mpr (weight_mono12 hX p)
    · change |W2Coeff.taper X p.val ^ 2 * g p - g p| ≤ _
      rw [← sub_one_mul, abs_mul,abs_of_nonpos (sub_nonpos.mpr (tf p))]
      refine le_trans ?_ (tail_term hX p (lt_of_not_ge hp))
      exact (mul_le_of_le_one_left (abs_nonneg _) (by nlinarith [sq_nonneg (W2Coeff.taper X p.val)])).trans (gf p)
  unfold tapered abel
  change |(∑' p, f p) - ∑' p, g p| ≤ _
  rw [← sf.tsum_sub sg]
  calc
    |∑' p, (f p - g p)| ≤ ∑' p, |f p - g p| := by simpa using norm_tsum_le_tsum_norm (sf.sub sg).norm
    _ ≤ _ := ((sf.sub sg).abs).tsum_le_tsum hg (sw1.sub sw2)
    _ = _ := by rw [sw1.tsum_sub sw2, ← principal_mod_one, ← principal_mod_one]; rfl

/-- Discarded taper mass is O(1) even for an arbitrary modulus and character. -/
theorem taper_bounded_error (χ : DirichletCharacter ℂ q) :
    ∃ C : ℝ, ∀ᶠ X : ℝ in atTop, |tapered χ X - abel χ (sigma 2 X)| ≤ C := by
  obtain ⟨C,h⟩ := principal_abel_bound 1 (show (0:ℝ)<1 by norm_num)
  obtain ⟨D,h'⟩ := principal_abel_bound 1 (show (0:ℝ)<2 by norm_num)
  refine ⟨C+D,?_⟩
  filter_upwards [h,h',eventually_gt_atTop (1:ℝ)] with X h h' hx
  have e := taper_difference χ hx
  rw [abs_le] at h h'
  linarith

theorem covariance_bounded_error (χ ξ : DirichletCharacter ℂ q) :
    ∃ C : ℝ, ∀ᶠ X : ℝ in atTop,
      |tapered (pairChar χ ξ) X - (if χ = ξ then Real.log (Real.log X) else 0)| ≤ C := by
  classical
  by_cases eq : χ = ξ
  · subst ξ
    have hp : pairChar χ χ = 1 := by simp [pairChar]
    obtain ⟨C,h⟩ := principal_abel_bound q (show (0:ℝ)<2 by norm_num)
    obtain ⟨D,h'⟩ := taper_bounded_error (1 : DirichletCharacter ℂ q)
    refine ⟨C+D,?_⟩
    filter_upwards [h,h'] with X h h'
    simp only [hp,if_true]
    exact (abs_sub_le _ (abel (1 : DirichletCharacter ℂ q) (sigma 2 X)) _).trans (by linarith)
  · obtain ⟨C,h⟩ := nonprincipal_abel_bound (pairChar_ne_one eq) (show (0:ℝ)<2 by norm_num)
    obtain ⟨D,h'⟩ := taper_bounded_error (pairChar χ ξ)
    refine ⟨C+D,?_⟩
    filter_upwards [h,h'] with X h h'
    simp only [eq,if_false,sub_zero]
    rw [abs_le] at h h' ⊢
    constructor <;> linarith



/-- V3's actual taper and height scales, with the full complex character
product rather than an independence assumption on the primes. -/
theorem covariance_limit (χ ξ : DirichletCharacter ℂ q) :
    Tendsto (fun T : ℝ => tapered (pairChar χ ξ) (W2Scales.X T) / W2Scales.W T)
      atTop (𝓝 (if χ = ξ then 1 else 0)) := by
  obtain ⟨C,hC⟩ := covariance_bounded_error χ ξ
  let ref := fun T : ℝ => if χ = ξ then Real.log (Real.log (W2Scales.X T)) else 0
  have hsmall : Tendsto (fun T : ℝ =>
      (tapered (pairChar χ ξ) (W2Scales.X T) - ref T) / W2Scales.W T) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ (W2Scales.W_atTop.const_div_atTop C)
    filter_upwards [W2Scales.X_atTop.eventually hC, W2Scales.W_atTop.eventually_gt_atTop 0] with T ht hw
    rw [Real.norm_eq_abs,abs_div,abs_of_pos hw]
    exact div_le_div_of_nonneg_right ht hw.le
  have hmain : Tendsto (fun T : ℝ => ref T / W2Scales.W T) atTop (𝓝 (if χ = ξ then 1 else 0)) := by
    by_cases h : χ = ξ
    · simpa [ref,h] using W2Scales.loglogX_ratio
    · simp [ref,h,tendsto_const_nhds]
  simpa only [sub_div, sub_add_cancel, zero_add] using hsmall.add hmain

def summand (χ : DirichletCharacter ℂ q) (X : ℝ) (n : ℕ) : ℝ :=
  if n.Prime then W2Coeff.taper X n ^ 2 * (χ n * (((n:ℝ)^(-(sigma 2 X)) : ℝ):ℂ)).re else 0

theorem tapered_eq_finsum (χ : DirichletCharacter ℂ q) {X : ℝ} (hX : 1<X) :
    tapered χ X = ∑ i : Fin ⌊X^2⌋₊, summand χ X (i.val+1) := by
  classical
  let f : ℕ → ℝ := summand χ X
  let pr : Set ℕ := {n | n.Prime}
  have h1 : tapered χ X = ∑' p : pr, f p := by
    apply tsum_congr
    intro p
    simp [f,summand,term,weight,show p.val.Prime from p.property]
  have h2 : pr.indicator f = f := by
    funext n
    by_cases h : n.Prime
    · exact Set.indicator_of_mem (show n ∈ pr from h) _
    · simp [f,pr,Set.indicator,summand,h]
  rw [h1,tsum_subtype pr f,h2,tsum_eq_sum (s:=Finset.range (⌊X^2⌋₊+1)),
    Finset.sum_range_succ',show f 0 = 0 by simp [f,summand,Nat.not_prime_zero],add_zero]
  · exact (Fin.sum_univ_eq_sum_range (fun n => f (n+1)) _).symm
  · intro n hn
    have hn' : ⌊X^2⌋₊ < n := by simpa using hn
    have ht : X^2 < (n:ℝ) := Nat.lt_of_floor_lt hn'
    have hx : X < (n:ℝ) := by nlinarith [sq_nonneg (X-1)]
    simp [f,summand,W2Coeff.taper,not_le.mpr ht,not_le.mpr hx]

private theorem short_inner (χ ξ : DirichletCharacter ℂ q) (T X : ℝ) (hW : 0 < W2Coeff.W T) (n : ℕ) :
    (W2Coeff.shortAt χ T X n * star (W2Coeff.shortAt ξ T X n)).re / 2 =
      summand (pairChar χ ξ) X n / W2Coeff.W T := by
  by_cases hp : n.Prime
  · let r := Real.sqrt (2/W2Coeff.W T) * W2Coeff.taper X n * (n:ℝ)^(-(1/2+1/Real.log X):ℝ)
    have e : (r:ℂ) * χ n * star ((r:ℂ) * ξ n) = ((r^2:ℝ):ℂ) * (χ n * star (ξ n)) := by
      simp [sq,star_mul',mul_assoc,mul_left_comm,mul_comm]
    have r2 : r^2 = (2/W2Coeff.W T)*W2Coeff.taper X n ^ 2 * (n:ℝ)^(-(sigma 2 X)) := by
      dsimp [r]
      rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity),← Real.rpow_mul_natCast (Nat.cast_nonneg n)]
      congr 2
      unfold sigma
      push_cast
      ring
    simp only [W2Coeff.shortAt,if_pos hp]
    change (((r:ℂ) * χ n * star ((r:ℂ) * ξ n)).re / 2) = _
    rw [e]
    simp only [summand,if_pos hp,pairChar_apply,Complex.re_ofReal_mul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero,sub_zero,r2]
    ring
  · simp [W2Coeff.shortAt,summand,hp]

/-- Actual V3 short coefficients. Multiplication by one half is the real
covariance of two real parts of a common uniform phase. -/
theorem finite_short_covariance (χ ξ : DirichletCharacter ℂ q) :
    Tendsto (fun T : ℝ =>
      ∑ i : Fin ⌊(W2Coeff.X T)^2⌋₊, (W2Coeff.shortVec χ T (W2Coeff.X T) _ i *
        star (W2Coeff.shortVec ξ T (W2Coeff.X T) _ i)).re / 2)
      atTop (𝓝 (if χ = ξ then 1 else 0)) := by
  apply (covariance_limit χ ξ).congr'
  filter_upwards [W2Scales.X_atTop.eventually_gt_atTop 1,W2Scales.W_atTop.eventually_gt_atTop 0] with T hX hw
  rw [tapered_eq_finsum _ hX, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  exact (short_inner χ ξ T (W2Coeff.X T) hw (i.val+1)).symm

end SelectedEnergy.Covariance
