module

public import SelectedAnalysis.W5SelbergArchSeries
public import SelectedAnalysis.W5SelbergCompact
public import SelectedAnalysis.W5FormulaAssembly

public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Complex Set Filter MeasureTheory W3Actual W5Formula W3Log
open scoped Topology FourierTransform
namespace W5SelbergArch
variable {q : ℕ} [NeZero q]

theorem poisson_continuous {b : ℝ} (hb : 0<b) : Continuous (poisson b) := by
  unfold poisson
  exact continuous_const.div (continuous_const.add (continuous_id.pow 2))
    (fun r => (add_pos_of_pos_of_nonneg (sq_pos_of_pos hb) (sq_nonneg r)).ne')

theorem dual_zero_mode {x : ℝ} (hx : 1<x) {a : ℂ} (ha : a.re<0)
    (hi : Integrable (fun r : ℝ => paperFT (W5Selberg.dual x a) r)) :
    (∫ r : ℝ, paperFT (W5Selberg.dual x a) r) = 0 := by
  let k := W5Selberg.dual x a
  have hFk : Integrable (𝓕 k) := by
    have h := hi.comp_mul_left' (neg_ne_zero.mpr (mul_ne_zero two_ne_zero Real.pi_ne_zero))
    apply h.congr
    exact .of_forall fun w => by
      change paperFT k ((-(2*Real.pi)*w:ℝ):ℂ) = 𝓕 k w
      rw [W5Formula.fourier_eq_paperFT]
      congr 1; push_cast; ring
  have v := paper_inversion (W5Selberg.dual_cont hx a) (W5Selberg.dual_integrable hx ha) hFk 0
  have hk : k 0=0 := by simp [k,W5Selberg.dual,W5Selberg.ramp,(Real.log_pos hx).le]
  change k 0 = _ at v
  rw [hk] at v
  simp only [Complex.ofReal_zero,mul_zero,Complex.exp_zero,mul_one] at v
  exact (mul_eq_zero.mp v.symm).resolve_left (one_div_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)))

/-- Integrate the grouped real parts of the digamma series before removing the
zero Fourier mode. Each grouped term is nonnegative. Its full sum is controlled
by the actual integrable bracket and the integrable Fourier transform. -/
theorem arch_eq_neg_tsum_of_poles (χ : DirichletCharacter ℂ q) (k : ℝ→ℂ)
    (hi : Integrable (fun r : ℝ => paperFT k r))
    (hg : Integrable (fun r : ℝ => ‖paperFT k r‖ * |W3Gamma.bracket χ r|))
    (h0 : (∫ r : ℝ, paperFT k r)=0) (A : ℕ→ℂ)
    (hA : ∀ n, (1/(2*Real.pi):ℂ) * (∫ r : ℝ, paperFT k r * (poisson (poleHeight χ n) r:ℂ)) = A n) :
    arch χ k = -(∑' n, A n) := by
  let H := fun r : ℝ => paperFT k r
  let B := W3Gamma.bracket χ
  let P := fun n : ℕ => poisson (poleHeight χ n)
  let D := fun n r => P n 0 - P n r
  let M : ℂ := 1 / (2 * Real.pi)
  have hp n : Continuous (P n) := poisson_continuous (poleHeight_pos χ n)
  have hd n : Continuous (D n) := continuous_const.sub (hp n)
  have hdn (n : ℕ) (r : ℝ) : 0≤D n r := sub_nonneg.mpr (poisson_le_at_zero (poleHeight_pos χ n) r)
  have hpc (n : ℕ) (r : ℝ) : 0≤P n r := by dsimp [P,poisson]; positivity [poleHeight_pos χ n]
  have hs (r : ℝ) : HasSum (fun n => D n r) (B r - B 0) := centered_bracket χ r
  have hbb : Integrable (fun r => H r * (B r : ℂ)) := by
    apply hg.mono' (hi.1.mul ((Complex.continuous_ofReal.comp (W3Gamma.bracket_continuous χ)).aestronglyMeasurable))
    exact .of_forall fun r => by simp [H,B]
  have hcc (n : ℕ) : Integrable (fun r => H r * (P n r : ℂ)) := by
    apply (hi.norm.mul_const (P n 0)).mono' (hi.1.mul ((Complex.continuous_ofReal.comp (hp n)).aestronglyMeasurable))
    exact .of_forall fun r => by
      change ‖H r * (P n r : ℂ)‖ ≤ ‖H r‖ * P n 0
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hpc n r)]
      exact mul_le_mul_of_nonneg_left (sub_nonneg.mp (hdn n r)) (norm_nonneg _)
  have hbound : Integrable (fun r : ℝ => ‖H r‖ * (B r - B 0)) := by
    apply (hg.add (hi.norm.mul_const |B 0|)).mono' (hi.1.norm.mul
      ((W3Gamma.bracket_continuous χ).sub continuous_const).aestronglyMeasurable)
    refine .of_forall fun r => ?_
    change ‖‖H r‖*(B r-B 0)‖ ≤ ‖H r‖ * |B r| + ‖H r‖ * |B 0|
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (norm_nonneg _),←mul_add]
    exact mul_le_mul_of_nonneg_left (abs_sub _ _) (norm_nonneg _)
  have hsum : HasSum (fun n => ∫ r : ℝ, H r * ((D n r : ℝ) : ℂ))
      (∫ r : ℝ, H r * ((B r-B 0 : ℝ) : ℂ)) := by
    apply hasSum_integral_of_dominated_convergence (fun n r => ‖H r‖*D n r)
    · intro n
      exact hi.1.mul ((Complex.continuous_ofReal.comp (hd n)).aestronglyMeasurable)
    · intro n
      exact .of_forall fun r => by simp [abs_of_nonneg (hdn n r)]
    · exact .of_forall fun r => ((hs r).mul_left ‖H r‖).summable
    · exact hbound.congr (.of_forall fun r => ((hs r).mul_left ‖H r‖).tsum_eq.symm)
    · exact .of_forall fun r => (Complex.ofRealCLM.hasSum (hs r)).mul_left (H r)
  have eval (n : ℕ) : M * (∫ r : ℝ, H r * ((D n r : ℝ) : ℂ)) = -A n := by
    simp only [D,Complex.ofReal_sub,mul_sub]
    rw [integral_sub (hi.mul_const _) (hcc n),integral_mul_const_C,h0,zero_mul,zero_sub,mul_neg]
    exact congrArg Neg.neg (hA n)
  have total : M*(∫ r : ℝ, H r * ((B r-B 0 : ℝ) : ℂ)) = arch χ k := by
    simp only [Complex.ofReal_sub,mul_sub]
    rw [integral_sub hbb (hi.mul_const _),integral_mul_const_C,h0,zero_mul,sub_zero]
    rfl
  have w := hsum.mul_left M
  simp_rw [eval] at w
  rw [total] at w
  simpa [tsum_neg] using w.tsum_eq.symm

end W5SelbergArch
