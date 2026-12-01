module

public import SelectedAnalysis.W3EndMajorant
public import SelectedAnalysis.W3ZeroMass

@[expose] public section

noncomputable section
open Set Filter W3ZeroShell W3EndMajorant W2ExplicitBridge W2Coeff W2Mean W2Calls
open SelectedEnergy.Analytic
namespace W3EndUnit

/-- The height scale is frozen to one for probing a closed unit interval
centered anywhere on the full signed ordinate axis. -/
def T₀ : ℝ := Real.exp (2*Real.pi)

theorem one_lt_T₀ : 1 < T₀ := Real.one_lt_exp_iff.mpr (by positivity)
theorem cT_T₀ : cT T₀ = 1 := by
  simp [T₀,cT,Real.pi_ne_zero]

/-- Merely absolute summability at this one test and center, together with
positivity, dominates every finite subset, including both end ordinates.
Neither a Riemann--von Mangoldt bound nor a cutoff estimate is used. -/
theorem finite_le_signed {q J : ℕ} [NeZero q] (d : Family q J) (j : Fin J) (u : ℝ)
    (hs : Summable (fun z : ℂ => mass d j z * H ((u+1/2)-cT T₀*z.im)))
    (F : Finset ℂ) (hF : ∀ z ∈ F, z.im ∈ Icc u (u+1)) :
    ∑ z ∈ F, mass d j z ≤ signedD d j H T₀ (u+1/2) := by
  calc _ ≤ ∑ z ∈ F, mass d j z * H ((u+1/2)-cT T₀*z.im) := by
          apply Finset.sum_le_sum
          intro z hz
          rw [cT_T₀,one_mul]
          have h := hF z hz
          exact le_mul_of_one_le_right (mass_nonneg d j z)
            (H_majorizes (abs_le.mpr ⟨by linarith [h.2], by linarith [h.1]⟩))
       _ ≤ _ := hs.sum_le_tsum F (fun z _ => mul_nonneg (mass_nonneg d j z) (H_nonneg _))

def primeBudget {q : ℕ} (χ : DirichletCharacter ℂ q) : ℝ :=
  2 * ∑ i, ‖allCoeff χ (fourierWeight H) (1/4) T₀ i‖

theorem primeBudget_nonneg {q : ℕ} (χ : DirichletCharacter ℂ q) : 0 ≤ primeBudget χ := by
  unfold primeBudget
  positivity

/-- Uniform in every real translation. At fixed T₀ the full prime-power
polynomial is finite and the complex oscillatory factor has norm one. -/
theorem fullD_offset_le {q : ℕ} (χ : DirichletCharacter ℂ q) (v : ℝ) :
    |fullD χ (fourierWeight H) (1/4) T₀ v - fourierWeight H 0| ≤ primeBudget χ := by
  let a := allCoeff χ (fourierWeight H) (1/4) T₀
  have h (t : ℝ) : ‖dp a t‖ ≤ ∑ i, ‖a i‖ := by
    unfold dp
    exact (norm_sum_le _ _).trans_eq (by simp [norm_mul,norm_osc])
  have r := (Complex.abs_re_le_norm (dp a (v/cT T₀))).trans (h _)
  change |fourierWeight H 0 - 2*(dp a (v/cT T₀)).re - fourierWeight H 0| ≤ 2 * ∑ i, ‖a i‖
  rw [show fourierWeight H 0 - 2*(dp a (v/cT T₀)).re - fourierWeight H 0 =
    -(2*(dp a (v/cT T₀)).re) by ring, abs_neg,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith

#print axioms finite_le_signed
#print axioms fullD_offset_le
end W3EndUnit
