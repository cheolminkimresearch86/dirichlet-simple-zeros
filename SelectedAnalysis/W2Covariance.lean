module

public import Mathlib.NumberTheory.LSeries.Nonvanishing
public import Mathlib.NumberTheory.MulChar.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

@[expose] public section

noncomputable section
open Filter Complex Topology
namespace SelectedEnergy.Covariance
variable {q : ℕ} [NeZero q]

def pairChar (χ ξ : DirichletCharacter ℂ q) : DirichletCharacter ℂ q := χ * ξ⁻¹

theorem pairChar_apply (χ ξ : DirichletCharacter ℂ q) (n : ℕ) :
    pairChar χ ξ n = χ n * star (ξ n) := by
  rw [MulChar.star_apply']; rfl

theorem pairChar_ne_one {χ ξ : DirichletCharacter ℂ q} (h : χ ≠ ξ) : pairChar χ ξ ≠ 1 := by
  intro e
  apply h
  have := congrArg (fun c : DirichletCharacter ℂ q => c * ξ) e
  simpa [pairChar, mul_assoc] using this

def weight (s : ℝ) (p : Nat.Primes) : ℝ := (p.val : ℝ) ^ (-s)
def term (χ : DirichletCharacter ℂ q) (s : ℝ) (p : Nat.Primes) : ℂ :=
  χ (p.val : ZMod q) * (weight s p : ℝ)
def abel (χ : DirichletCharacter ℂ q) (s : ℝ) : ℝ :=
  ∑' p : Nat.Primes, (term χ s p).re
def remainderBound : ℝ := ∑' p : Nat.Primes, weight 2 p

theorem weight_pos (s : ℝ) (p : Nat.Primes) : 0 < weight s p :=
  Real.rpow_pos_of_pos (Nat.cast_pos.mpr p.property.pos) _
theorem weight_summable {s : ℝ} (hs : 1 < s) : Summable (weight s) :=
  Nat.Primes.summable_rpow.mpr (by linarith)
theorem term_norm_le (χ : DirichletCharacter ℂ q) (s : ℝ) (p : Nat.Primes) :
    ‖term χ s p‖ ≤ weight s p := by
  simpa [term, norm_mul, Real.norm_eq_abs, abs_of_pos (weight_pos s p)]
    using mul_le_of_le_one_left (weight_pos s p).le (χ.norm_le_one p.val)
theorem term_summable (χ : DirichletCharacter ℂ q) {s : ℝ} (hs : 1 < s) :
    Summable (term χ s) := Summable.of_norm_bounded (weight_summable hs) (term_norm_le χ s)
private theorem cpow_form (χ : DirichletCharacter ℂ q) (s : ℝ) (p : Nat.Primes) :
    term χ s p = χ p * (p : ℂ) ^ (-(s : ℂ)) := by
  simp [term, weight, Complex.ofReal_cpow (Nat.cast_nonneg p.val)]
private theorem err_norm (χ : DirichletCharacter ℂ q) {s : ℝ} (hs : 1 ≤ s) (p : Nat.Primes) :
    ‖-Complex.log (1 - term χ s p) - term χ s p‖ ≤ weight 2 p := by
  let z := term χ s p
  have hp : (2 : ℝ) ≤ p.val := by exact_mod_cast p.property.two_le
  have hi : ‖z‖ ≤ (p.val:ℝ)⁻¹ := calc
    _ ≤ weight s p := term_norm_le χ s p
    _ ≤ (p.val:ℝ)^(-(1:ℝ)) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    _ = _ := Real.rpow_neg_one _
  have hh : ‖z‖ ≤ 1/2 := hi.trans (by rw [inv_eq_one_div]; gcongr)
  have hz : ‖-z‖ < 1 := by rw [norm_neg]; linarith
  have hx := Complex.norm_log_one_add_sub_self_le hz
  rw [norm_neg] at hx
  have hL : ‖-Complex.log (1-z)-z‖ ≤ ‖z‖^2 := by
    calc
      _ = ‖Complex.log (1 + -z) - -z‖ := by rw [show -Complex.log (1-z)-z = -(Complex.log (1 + -z) - -z) by rw [sub_eq_add_neg 1 z]; ring, norm_neg]
      _ ≤ _ := hx
      _ ≤ _ := by rw [inv_eq_one_div, ← div_eq_mul_one_div, div_div]; apply (div_le_iff₀ (by linarith : 0 < (1-‖z‖)*2)).2; nlinarith [sq_nonneg ‖z‖, mul_nonneg (sq_nonneg ‖z‖) (show 0 ≤ 1-2*‖z‖ by linarith)]
  refine hL.trans ?_
  rw [weight, show (-(2:ℝ)) = (-1:ℝ)*2 by norm_num, Real.rpow_mul (Nat.cast_nonneg p.val), Real.rpow_neg_one, Real.rpow_two]
  exact pow_le_pow_left₀ (norm_nonneg _) hi _

/-- Uniformly down to the pole boundary, the real prime sum differs from log |L| by at most Σp⁻². -/
theorem euler_remainder (χ : DirichletCharacter ℂ q) {s : ℝ} (hs : 1 < s) :
    |Real.log ‖χ.LFunction (s : ℂ)‖ - abel χ s| ≤ remainderBound := by
  let g := fun p : Nat.Primes => -Complex.log (1 - term χ s p)
  have gs : Summable g := by simpa [g,cpow_form] using χ.summable_neg_log_one_sub_mul_prime_cpow (s:=(s:ℂ)) hs
  have iden : Real.log ‖χ.LFunction (s:ℂ)‖ = (∑' p, g p).re := by
    rw [χ.LFunction_eq_LSeries hs, ← χ.LSeries_eulerProduct_exp_log hs, Complex.norm_exp,Real.log_exp]
    simp [g,cpow_form]
  have es := (weight_summable (show (1:ℝ)<2 by norm_num)).of_nonneg_of_le
    (fun p => norm_nonneg (g p - term χ s p)) (err_norm χ hs.le)
  calc
    _ = |(∑' p, (g p - term χ s p)).re| := by
      rw [iden, gs.tsum_sub (term_summable χ hs), Complex.sub_re, abel, Complex.re_tsum (term_summable χ hs)]
    _ ≤ _ := Complex.abs_re_le_norm _
    _ ≤ _ := norm_tsum_le_tsum_norm es
    _ ≤ remainderBound := es.tsum_le_tsum (err_norm χ hs.le) (weight_summable (by norm_num : (1:ℝ)<2))



def sigma (c X : ℝ) := 1 + c / Real.log X

private theorem sigma_gt {c X : ℝ} (hc : 0 < c) (hX : 1 < X) : 1 < sigma c X := by
  unfold sigma
  linarith [div_pos hc (Real.log_pos hX)]

private theorem sigma_limit (c : ℝ) : Tendsto (fun X : ℝ => (sigma c X : ℂ)) atTop (𝓝 1) := by
  have hr : Tendsto (sigma c) atTop (𝓝 1) := by
    change Tendsto (fun X : ℝ => 1 + c / Real.log X) atTop (𝓝 1)
    simpa using (tendsto_const_nhds (x:=(1:ℝ))).add (Real.tendsto_log_atTop.const_div_atTop c)
  simpa [Function.comp_def] using Complex.continuous_ofReal.continuousAt.tendsto.comp hr

private theorem log_bound_near {f : ℂ → ℂ} (h : ContinuousAt f 1) (hn : f 1 ≠ 0) (c : ℝ) :
    ∃ M : ℝ, ∀ᶠ X : ℝ in atTop, |Real.log ‖f (sigma c X)‖| ≤ M := by
  have hh := (h.norm.log (norm_ne_zero_iff.mpr hn)).abs.tendsto.comp
    (sigma_limit c)
  exact ⟨_, hh.eventually_le_const (lt_add_one _)⟩

theorem nonprincipal_abel_bound {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) {c : ℝ} (hc : 0<c) :
    ∃ C : ℝ, ∀ᶠ X : ℝ in atTop, |abel χ (sigma c X)| ≤ C := by
  obtain ⟨M,h⟩ := log_bound_near (χ.differentiable_LFunction hχ).continuous.continuousAt
    (χ.LFunction_apply_one_ne_zero hχ) c
  refine ⟨remainderBound + M, ?_⟩
  filter_upwards [h,eventually_gt_atTop (1:ℝ)] with X hM hX
  have hr := euler_remainder χ (sigma_gt hc hX)
  rw [abs_le] at hr hM ⊢
  constructor <;> linarith

theorem principal_abel_bound (q : ℕ) [NeZero q] {c : ℝ} (hc : 0<c) :
    ∃ C : ℝ, ∀ᶠ X : ℝ in atTop,
      |abel (1 : DirichletCharacter ℂ q) (sigma c X) - Real.log (Real.log X)| ≤ C := by
  obtain ⟨M,h⟩ := log_bound_near
    (DirichletCharacter.differentiable_LFunctionTrivChar₁ q).continuous.continuousAt
    (DirichletCharacter.LFunctionTrivChar₁_apply_one_ne_zero q) c
  let χ : DirichletCharacter ℂ q := 1
  refine ⟨remainderBound + M + |Real.log c|, ?_⟩
  filter_upwards [h,eventually_gt_atTop (1:ℝ)] with X hM hX
  have hs := sigma_gt hc hX
  have hsz : (sigma c X : ℂ) ≠ 1 := by exact_mod_cast (ne_of_gt hs)
  have hn := χ.LFunction_ne_zero_of_one_le_re (.inr hsz) (s := (sigma c X : ℂ)) hs.le
  have hr := euler_remainder χ hs
  have he : Real.log ‖DirichletCharacter.LFunctionTrivChar₁ q (sigma c X)‖ =
      Real.log c - Real.log (Real.log X) + Real.log ‖χ.LFunction (sigma c X)‖ := by
    rw [DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hsz, norm_mul,
      show (sigma c X : ℂ) - 1 = ((c / Real.log X : ℝ):ℂ) by simp [sigma],
      Complex.norm_real, Real.norm_of_nonneg (div_pos hc (Real.log_pos hX)).le,
      Real.log_mul (div_pos hc (Real.log_pos hX)).ne' (norm_ne_zero_iff.mpr hn),
      Real.log_div hc.ne' (Real.log_pos hX).ne']
  rw [he] at hM
  change |abel χ (sigma c X) - _| ≤ _
  rw [abs_le] at hr hM ⊢
  constructor <;> linarith [le_abs_self (Real.log c), neg_le_abs (Real.log c)]

end SelectedEnergy.Covariance
