module

public import SelectedAnalysis.W2Osc
public import SelectedAnalysis.W2Coefficients
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

@[expose] public section
set_option backward.isDefEq.respectTransparency false


noncomputable section
open scoped BigOperators
open W2Mean
namespace W2Moments

def avg (S H : ℝ) (f : ℝ → ℂ) : ℂ := (H : ℂ)⁻¹ * ∫ t in S..S+H, f t

theorem avg_const (S : ℝ) {H : ℝ} (hH : H ≠ 0) (c : ℂ) :
    avg S H (fun _ => c) = c := by
  simp [avg,intervalIntegral.integral_const,Complex.real_smul,hH]

theorem avg_sub (S H : ℝ) {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g) :
    avg S H (fun t => f t - g t) = avg S H f - avg S H g := by
  simp [avg,intervalIntegral.integral_sub (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _),mul_sub]

theorem avg_star (S H : ℝ) (f : ℝ → ℂ) :
    avg S H (fun t => star (f t)) = star (avg S H f) := by
  simp [avg, intervalIntegral, Complex.star_def, integral_conj, map_sub]

theorem dp_cont {N : ℕ} (b : Fin N → ℂ) : Continuous (dp b) := by
  unfold dp
  exact continuous_finsetSum _ (fun i _ => continuous_const.mul (osc_continuous _))

/-- For arbitrary finite frequency families, off zero coefficients whose
individual logarithmic frequency has absolute value ≥1, integrated values
are at most (2/H) times their total absolute coefficient mass. -/
theorem waves_bound {ι : Type*} (s : Finset ι) (c : ι → ℂ) (w : ι → ℝ)
    (S H : ℝ) (hH : 0 < H) (hh : ∀ i ∈ s, c i ≠ 0 → 1 ≤ |w i|) :
    ‖avg S H (fun t => ∑ i ∈ s, c i * osc (w i) t)‖ ≤
      (2/H) * ∑ i ∈ s, ‖c i‖ := by
  have eq : avg S H (fun t => ∑ i ∈ s, c i * osc (w i) t) =
      ∑ i ∈ s, c i * oscMean S H (w i) := by
    unfold avg oscMean
    rw [intervalIntegral.integral_finsetSum (f := fun i t => c i * osc (w i) t) (fun i _ => (continuous_const.mul (osc_continuous (w i))).intervalIntegrable _ _)]
    simp only [intervalIntegral.integral_const_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  rw [eq,Finset.mul_sum]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro i hi
  by_cases hz : c i = 0
  · simp [hz]
  have hu := hh i hi hz
  have hn : w i ≠ 0 := by intro h; norm_num [h] at hu
  have hk := oscMean_bound S H (w i) hH hn
  rw [norm_mul,mul_comm (2/H)]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  exact hk.trans (div_le_div_of_nonneg_left (by norm_num) hH (by nlinarith))

theorem any_linear_bound {N : ℕ} (b : Fin N → ℂ) (S H : ℝ) (hH : 0 < H)
    (hg : ∀ i, b i ≠ 0 → 1 ≤ freq i) :
    ‖avg S H (dp b)‖ ≤ (2/H)*(∑ i, ‖b i‖) := by
  apply waves_bound _ _ _ _ _ hH
  intro i _ hn
  exact (hg i hn).trans (by simpa using le_abs_self (freq i))

theorem any_same_sign_bound {N : ℕ} (b : Fin N → ℂ) (S H : ℝ) (hH : 0 < H)
    (hg : ∀ i, b i ≠ 0 → 1 ≤ freq i) :
    ‖avg S H (fun t => dp b t ^ 2)‖ ≤ (2/H)*(∑ i, ‖b i‖)^2 := by
  let c := fun ij : Fin N × Fin N => b ij.1 * b ij.2
  let w := fun ij : Fin N × Fin N => -freq ij.1 + -freq ij.2
  have ex (t : ℝ) : dp b t ^ 2 = ∑ ij, c ij * osc (w ij) t := by
    unfold dp
    rw [sq,Fintype.sum_mul_sum,Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    change _ = (b i * b j) * osc (-freq i + -freq j) t
    rw [← osc_mul]
    ring
  have hb := waves_bound Finset.univ c w S H hH (by
    rintro ⟨i,j⟩ _ hn
    have h1 : b i ≠ 0 := fun h => hn (by simp [c,h])
    have h2 : b j ≠ 0 := fun h => hn (by simp [c,h])
    have h := hg i h1
    have h' := hg j h2
    change 1 ≤ |-_ + -_|
    exact le_trans (by linarith : 1 ≤ -(-freq i + -freq j)) (neg_le_abs _))
  simp_rw [ex]
  convert hb using 1
  rw [sq,Fintype.sum_mul_sum,Fintype.sum_prod_type]
  simp [c,norm_mul]

theorem long_freq {q N : ℕ} (χ : DirichletCharacter ℂ q) (Khat : ℝ → ℝ)
    (T : ℝ) {z : ℝ} (hz : Real.exp 1 ≤ z) (i : Fin N)
    (hn : W2Coeff.longVec χ Khat T z N i ≠ 0) : 1 ≤ freq i := by
  have h : (i.val+1).Prime ∧ z < ((i.val+1:ℕ):ℝ) := by
    by_contra h
    exact hn (by unfold W2Coeff.longVec W2Coeff.longAt; exact if_neg h)
  have h' := Real.log_le_log (Real.exp_pos 1) (hz.trans h.2.le)
  simpa [freq,Real.log_exp] using h'

/-- Real part subtraction in the explicit formula is encoded as d-B-conj B,
with the genuine prime coefficients from W2Coeff. -/
def Dpoly {N : ℕ} (d : ℝ) (b : Fin N → ℂ) (t : ℝ) :=
  (d : ℂ) - dp b t - star (dp b t)

theorem first_identity {N : ℕ} (b : Fin N → ℂ) (d S H : ℝ) (hH : 0 < H) :
    avg S H (Dpoly d b) - d = -avg S H (dp b) - star (avg S H (dp b)) := by
  unfold Dpoly
  rw [avg_sub S H (f := fun t => (d:ℂ) - dp b t) (g := fun t => star (dp b t)) (continuous_const.sub (dp_cont b)) (dp_cont b).star,
    avg_sub S H (f := fun _ => (d:ℂ)) continuous_const (dp_cont b), avg_const S hH.ne', avg_star]
  ring

theorem long_first_bound {q N : ℕ} (χ : DirichletCharacter ℂ q) (Khat : ℝ → ℝ)
    {T z M : ℝ} (hT : 1 < T) (hz : Real.exp 1 ≤ z) (hcut : (N:ℝ) ≤ T)
    (hM : 0 ≤ M) (hK : ∀ u ∈ Set.Icc (0:ℝ) 1, |Khat u| ≤ M) :
    ‖avg T T (Dpoly (Khat 0) (W2Coeff.longVec χ Khat T z N)) - Khat 0‖ ≤
      (8*M) * Real.sqrt N / T := by
  let b := W2Coeff.longVec χ Khat T z N
  have hp : 0 < T := lt_trans zero_lt_one hT
  have h1 := any_linear_bound b T T hp (long_freq χ Khat T hz)
  have h2 := W2Coeff.long_l1 χ Khat N hT hcut hM hK (z:=z)
  have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 2/T by positivity)
  have ht := norm_sub_le (-avg T T (dp b)) (star (avg T T (dp b)))
  rw [first_identity _ _ _ _ hp]
  simp only [norm_neg,norm_star] at ht
  change ‖-avg T T (dp b)-star (avg T T (dp b))‖ ≤ _
  refine ht.trans ?_
  calc _ ≤ (2/T)*(2*M*Real.sqrt N) + (2/T)*(2*M*Real.sqrt N) :=
              add_le_add (h1.trans h3) (h1.trans h3)
       _ = _ := by ring

end W2Moments
