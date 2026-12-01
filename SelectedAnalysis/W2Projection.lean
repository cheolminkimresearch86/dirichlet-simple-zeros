module

public import SelectedAnalysis.W2CovarianceTaper

@[expose] public section
set_option backward.isDefEq.respectTransparency false


noncomputable section
open Filter Topology Finset
open scoped Classical
namespace SelectedEnergy.Covariance
variable {q J : ℕ} [NeZero q]

def count (T : ℝ) : ℕ := ⌊(W2Coeff.X T)^2⌋₊
def col (χ : DirichletCharacter ℂ q) (T : ℝ) : Fin (count T) → ℂ :=
  W2Coeff.shortVec χ T (W2Coeff.X T) _
def projected (χ : Fin J → DirichletCharacter ℂ q) (u : Fin J → ℝ)
    (T : ℝ) (i : Fin (count T)) : ℂ := ∑ j, (u j : ℂ) * col (χ j) T i

private theorem fin_square (c : Fin J → ℂ) (u : Fin J → ℝ) :
    ‖∑ j, (u j : ℂ) * c j‖ ^ 2 / 2 =
    ∑ j, ∑ k, u j * u k * ((c j * star (c k)).re / 2) := by
  rw [Complex.sq_norm]
  have hh (z : ℂ) : Complex.normSq z = (z * star z).re := by
    rw [Complex.star_def,Complex.mul_conj,Complex.ofReal_re]
  rw [hh,star_sum,sum_mul]
  simp only [mul_sum,Complex.re_sum,sum_div]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro k _
  simp only [star_mul', Complex.star_def,Complex.conj_ofReal]
  have h : (u j : ℂ) * c j * ((u k : ℂ) * (starRingEnd ℂ) (c k)) =
      ((u j * u k : ℝ):ℂ) * (c j * (starRingEnd ℂ) (c k)) := by push_cast; ring
  rw [h, Complex.re_ofReal_mul]; ring

theorem projected_variance (χ : Fin J → DirichletCharacter ℂ q) (hi : Function.Injective χ)
    (u : Fin J → ℝ) :
    Tendsto (fun T => ∑ i, ‖projected χ u T i‖^2 / 2) atTop (𝓝 (∑ j, u j ^ 2)) := by
  let A := fun (j k : Fin J) (T : ℝ) =>
    ∑ i, (col (χ j) T i * star (col (χ k) T i)).re / 2
  have hA (j k : Fin J) : Tendsto (A j k) atTop (𝓝 (if j=k then 1 else 0)) := by
    simpa only [A, col, hi.eq_iff] using! finite_short_covariance (χ j) (χ k)
  have h := tendsto_finsetSum univ (fun j _ => tendsto_finsetSum univ
    (fun k _ => (hA j k).const_mul (u j * u k)))
  convert h using 1
  · funext T
    simp only [projected,fin_square,A]
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    rw [sum_comm]
    simp only [mul_sum]
  · congr 1
    simp [mul_ite, sq]

/-- Collision estimate for the actual short coefficients in every fixed real
projection. The fourfold repeated-prime terms vanish. -/
theorem projected_fourth_collision (χ : Fin J → DirichletCharacter ℂ q) (hi : Function.Injective χ)
    (u : Fin J → ℝ) :
    Tendsto (fun T => ∑ i, ‖projected χ u T i‖ ^ 4) atTop (𝓝 0) := by
  let C := ∑ j, |u j|
  have hbound : ∀ᶠ T : ℝ in atTop, ∀ i, ‖projected χ u T i‖^2 ≤ C^2*(2/W2Coeff.W T) := by
    filter_upwards [W2Scales.X_atTop.eventually_gt_atTop 1, W2Scales.W_atTop.eventually_gt_atTop 0]
      with T hX hW i
    have sqc (j : Fin J) : ‖col (χ j) T i‖^2 ≤ 2/W2Coeff.W T := by
      have hw : 0<W2Coeff.W T := hW
      have e := W2Coeff.short_sq_bound (χ j) hw hX (p := i.val+1) (Nat.succ_pos _)
      exact e.trans (div_le_self (by positivity) (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le i.val)))
    have hb : ‖projected χ u T i‖ ≤ C * Real.sqrt (2/W2Coeff.W T) := by
      refine (norm_sum_le _ _).trans ?_
      change _ ≤ (∑ j, |u j|) * _
      rw [sum_mul]
      apply sum_le_sum
      intro j _
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left ((Real.le_sqrt (norm_nonneg _) (div_nonneg (by norm_num) (le_of_lt (show 0 < W2Coeff.W T from hW)))).2 (sqc j))
        (abs_nonneg _)
    have hw : 0<W2Coeff.W T := hW
    simpa only [mul_pow,Real.sq_sqrt (by positivity : 0 ≤ 2/W2Coeff.W T)] using
      pow_le_pow_left₀ (norm_nonneg _) hb 2
  have hsum : Tendsto (fun T => ∑ i, ‖projected χ u T i‖^2) atTop (𝓝 (2 * ∑ j, u j^2)) := by
    convert (projected_variance χ hi u).const_mul 2 using 1
    funext T; rw [mul_sum]; apply sum_congr rfl; intro i _; ring
  have hsmall := ((W2Scales.W_atTop.const_div_atTop 2).const_mul (C^2)).mul hsum
  apply squeeze_zero' (Eventually.of_forall fun _ => sum_nonneg fun _ _ => by positivity)
    _ (by simpa using hsmall)
  filter_upwards [hbound] with T h
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  calc ‖projected χ u T i‖^4 = ‖projected χ u T i‖^2 * ‖projected χ u T i‖^2 := by ring
       _ ≤ _ := mul_le_mul_of_nonneg_right (h i) (sq_nonneg _)

end SelectedEnergy.Covariance
