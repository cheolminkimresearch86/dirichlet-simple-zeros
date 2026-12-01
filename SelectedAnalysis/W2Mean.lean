module

public import SelectedAnalysis.W2Osc
public import SelectedAnalysis.W2Schur
public import Mathlib.Tactic.Positivity

public section

open scoped BigOperators
open MeasureTheory
noncomputable section
namespace W2Mean

private theorem gap_aux {x y M : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hyM : y ≤ M) :
    y-x ≤ M*(Real.log y-Real.log x) := by
  have hy : 0 < y := hx.trans_le hxy
  have h := Real.log_le_sub_one_of_pos (div_pos hx hy)
  rw [Real.log_div hx.ne' hy.ne'] at h
  have ha := mul_le_mul_of_nonneg_right h hy.le
  rw [sub_mul,sub_mul,div_mul_cancel₀ _ hy.ne',one_mul] at ha
  have hg := Real.log_le_log hx hxy
  calc y-x ≤ y*(Real.log y-Real.log x) := by linarith
       _ ≤ M*(Real.log y-Real.log x) := mul_le_mul_of_nonneg_right hyM (sub_nonneg.mpr hg)

theorem log_gap {N : ℕ} (i j : Fin N) :
    |(i.val:ℝ)-(j.val:ℝ)| ≤ (N:ℝ)*|freq j - freq i| := by
  unfold freq
  have bound (k : Fin N) : (k.val : ℝ) + 1 ≤ (N:ℝ) := by exact_mod_cast k.isLt
  rcases le_total i.val j.val with h | h
  · have hle : (i.val : ℝ) ≤ (j.val : ℝ) := by exact_mod_cast h
    have hl := Real.log_le_log (show 0<(i.val:ℝ)+1 by positivity) (show (i.val:ℝ)+1≤(j.val:ℝ)+1 by linarith)
    rw [abs_of_nonpos (sub_nonpos.mpr hle),abs_of_nonneg (sub_nonneg.mpr hl)]
    have g := gap_aux (show 0<(i.val:ℝ)+1 by positivity) (show (i.val:ℝ)+1≤(j.val:ℝ)+1 by linarith) (bound j)
    linarith only [g]
  · have hle : (j.val:ℝ) ≤ (i.val:ℝ) := by exact_mod_cast h
    have hl := Real.log_le_log (show 0<(j.val:ℝ)+1 by positivity) (show (j.val:ℝ)+1≤(i.val:ℝ)+1 by linarith)
    rw [abs_of_nonneg (sub_nonneg.mpr hle),abs_of_nonpos (sub_nonpos.mpr hl)]
    have g := gap_aux (show 0<(j.val:ℝ)+1 by positivity) (show (j.val:ℝ)+1≤(i.val:ℝ)+1 by linarith) (bound i)
    linarith only [g]

/-- Expansion of the genuine time integral into ordered frequency pairs. -/
theorem cross_expand {N : ℕ} (a b : Fin N → ℂ) (S H : ℝ) :
    crossMean a b S H = ∑ i, ∑ j, (a i * star (b j)) * oscMean S H (freq j - freq i) := by
  classical
  have point (t : ℝ) : dp a t * star (dp b t) =
      ∑ i, ∑ j, (a i * star (b j)) * osc (freq j-freq i) t := by
    unfold dp
    rw [star_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [star_mul,osc_star,neg_neg]
    rw [show freq j-freq i = -freq i+freq j by ring, ← osc_mul]
    ring
  have summand (i j : Fin N) : Continuous (fun t => (a i * star (b j)) * osc (freq j-freq i) t) :=
    continuous_const.mul (osc_continuous _)
  unfold crossMean
  simp_rw [point]
  rw [intervalIntegral.integral_finsetSum (fun i _ => (continuous_finsetSum _
    fun j _ => summand i j).intervalIntegrable _ _),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [intervalIntegral.integral_finsetSum (fun j _ => (summand i j).intervalIntegrable _ _),
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [intervalIntegral.integral_const_mul]
  unfold oscMean
  ring

theorem cross_error_eq {N : ℕ} (a b : Fin N → ℂ) (S H : ℝ) (hH : 0 < H) :
    crossMean a b S H - diag a b =
      ∑ i, ∑ j, if i=j then 0 else (a i * star (b j)) * oscMean S H (freq j - freq i) := by
  classical
  rw [cross_expand]
  unfold diag
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have e : a i * star (b i) = ∑ j : Fin N, if j=i then a i * star (b j) else 0 := by simp
  rw [e,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : i=j
  · subst j; simp [hH.ne']
  · simp [h,Ne.symm h]

theorem cross_error_gap {N : ℕ} (a b : Fin N → ℂ) (S H : ℝ) (hH : 0<H) :
    ‖crossMean a b S H - diag a b‖ ≤
      (2*(N:ℝ)/H) * ∑ i, ∑ j, ‖a i‖ * ‖b j‖ / |(i.val:ℝ)-(j.val:ℝ)| := by
  classical
  rw [cross_error_eq _ _ _ _ hH,Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  by_cases he : i=j
  · subst j; simp
  rw [if_neg he,norm_mul,norm_mul,norm_star]
  have hg := log_gap i j
  have hd : 0 < |(i.val:ℝ)-(j.val:ℝ)| := by
    apply abs_pos.mpr; apply sub_ne_zero.mpr
    exact_mod_cast fun h : i.val = j.val => he (Fin.ext h)
  have hf : freq j - freq i ≠ 0 := by
    intro hz
    rw [hz,abs_zero,mul_zero] at hg
    exact (not_le_of_gt hd) hg
  have hden : 0 < |freq j - freq i| := abs_pos.mpr hf
  have est := oscMean_bound S H (freq j-freq i) hH hf
  calc _ ≤ (‖a i‖ * ‖b j‖) * (2 / (H * |freq j-freq i|)) :=
          mul_le_mul_of_nonneg_left est (mul_nonneg (norm_nonneg _) (norm_nonneg _))
       _ ≤ (‖a i‖ * ‖b j‖) * ((2*(N:ℝ)/H)/|(i.val:ℝ)-(j.val:ℝ)|) := by
          apply mul_le_mul_of_nonneg_left _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
          rw [div_div]
          apply (div_le_div_iff₀ (mul_pos hH hden) (mul_pos hH hd)).2
          nlinarith only [mul_le_mul_of_nonneg_right hg hH.le]
       _ = _ := by ring

/-- Elementary cross mean for the positive frequencies log 1,...,log N,
uniform in the origin S of the integration interval. -/
theorem elementary_harmonic {N : ℕ} (a b : Fin N → ℂ) (S H : ℝ) (hH : 0<H) :
    ‖crossMean a b S H - diag a b‖ ≤ (4*(N:ℝ)/H) *
      (∑ d ∈ Finset.range (N-1), 1/((d:ℝ)+1)) * size a * size b := by
  refine (cross_error_gap a b S H hH).trans ?_
  calc _ ≤ (2*(N:ℝ)/H) * _ :=
           mul_le_mul_of_nonneg_left (W2Schur.cross_schur a b) (by positivity)
       _ = _ := by unfold size; ring

theorem elementary_log {N : ℕ} (a b : Fin N → ℂ) (S H : ℝ) (hN : 0<N) (hH : 0<H) :
    ‖crossMean a b S H - diag a b‖ ≤ (4*(N:ℝ)/H)*(1+Real.log N)*size a*size b := by
  refine (elementary_harmonic a b S H hH).trans ?_
  apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
  apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
  exact mul_le_mul_of_nonneg_left (W2Schur.harmonic_le hN) (by positivity)

theorem length_one (a b : Fin 1 → ℂ) (S H : ℝ) (hH : 0 < H) :
    crossMean a b S H = diag a b := by
  have h := elementary_harmonic a b S H hH
  simp only [Nat.sub_self,Finset.range_zero,Finset.sum_empty,mul_zero,zero_mul,norm_le_zero_iff] at h
  exact sub_eq_zero.mp h

end W2Mean
