module

public import SelectedAnalysis.W5SelbergRamp
public import SelectedAnalysis.W3ExtGamma

@[expose] public section

noncomputable section
open Complex W3Log W3Actual
namespace W5SelbergArch
variable {q : ℕ} [NeZero q]

def center (χ : DirichletCharacter ℂ q) (r : ℝ) : ℂ :=
  1 / 4 + (W3Gamma.parity χ : ℂ) / 2 + I * r / 2

def poleHeight (χ : DirichletCharacter ℂ q) (n : ℕ) : ℝ :=
  2 * (n : ℝ) + (W3Gamma.parity χ : ℝ) + 1 / 2

def poisson (b r : ℝ) : ℝ := 2 * b / (b^2 + r^2)

theorem poleHeight_pos (χ : DirichletCharacter ℂ q) (n : ℕ) : 0 < poleHeight χ n := by
  dsimp [poleHeight]; positivity

private theorem center_off (χ : DirichletCharacter ℂ q) (r : ℝ) :
    center χ r ∈ Complex.integerComplement := by
  rintro ⟨k, hk⟩
  have h := congrArg Complex.re hk
  have hp : (W3Gamma.parity χ : ℝ) ≤ 1 := by exact_mod_cast W3Gamma.parity_le_one χ
  have h0 : 0 ≤ (W3Gamma.parity χ : ℝ) := by positivity
  simp [center] at h
  have hp' : (0 : ℝ) < (k : ℝ) := by linarith
  have h1 : (k : ℝ) < 1 := by linarith
  have kp : (0 : ℤ) < k := by exact_mod_cast hp'
  have k1 : k < (1 : ℤ) := by exact_mod_cast h1
  omega

private theorem centered_series {z w : ℂ} (hz : z ∈ integerComplement) (hw : w ∈ integerComplement) :
    HasSum (fun n : ℕ => 1 / (w+n) - 1 / (z+n)) (digamma z - digamma w) := by
  apply (hasSum_nat_add_iff' 1).mp
  have h := (Zeta23.DigammaSeries.hasSum_digamma_series hz).sub
    (Zeta23.DigammaSeries.hasSum_digamma_series hw)
  convert h using 1
  · ext n; push_cast; ring_nf
  · simp; ring

theorem inv_center_real (χ : DirichletCharacter ℂ q) (r : ℝ) (n : ℕ) :
    (1 / (center χ r + n)).re = poisson (poleHeight χ n) r := by
  have h : 0 < poleHeight χ n := poleHeight_pos _ _
  have hr : (center χ r + n).re = poleHeight χ n / 2 := by simp [center,poleHeight]; ring
  have hi : (center χ r + n).im = r / 2 := by simp [center]
  rw [one_div, Complex.inv_re, Complex.normSq_apply, hr, hi, poisson]
  have hn : 0 < (poleHeight χ n)^2 + r^2 := by positivity
  have hn' : 0 < (poleHeight χ n / 2)*(poleHeight χ n / 2)+(r/2)*(r/2) := by nlinarith
  field_simp

/-- Subtracting the value at zero removes the constant harmonic counterterms. -/
theorem centered_bracket (χ : DirichletCharacter ℂ q) (r : ℝ) :
    HasSum (fun n : ℕ => poisson (poleHeight χ n) 0 - poisson (poleHeight χ n) r)
      (W3Gamma.bracket χ r - W3Gamma.bracket χ 0) := by
  have h := Complex.reCLM.hasSum (centered_series (center_off χ r) (center_off χ 0))
  simp only [Complex.reCLM_apply, Complex.sub_re, inv_center_real] at h
  simpa only [W3Gamma.bracket, add_sub_add_right_eq_sub, center] using h

theorem poisson_le_at_zero {b : ℝ} (hb : 0 < b) (r : ℝ) : poisson b r ≤ poisson b 0 := by
  unfold poisson
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  nlinarith [sq_nonneg r]

/-- Fourier evaluation at each actual parity-shifted trivial pole, with the paper sign. -/
theorem paperFT_at_pole (χ : DirichletCharacter ℂ q) {x : ℝ} (hx : 1 < x) {s : ℂ}
    (hs : 1 < s.re) (n : ℕ) :
    paperFT (W5Selberg.dual x (1/2-s)) (I * (poleHeight χ n : ℝ)) =
      smoothingKernel x (-(2*(n:ℂ)+(W3Gamma.parity χ:ℂ))-s) := by
  have h : (1/2-s) + I*(I*(poleHeight χ n:ℝ)) = -(2*(n:ℂ)+(W3Gamma.parity χ:ℂ))-s := by
    dsimp [poleHeight]; push_cast; ring_nf; simp [Complex.I_sq]; ring
  rw [W5Selberg.paperFT_dual hx, h]
  rw [h]
  simp; linarith [show 0 ≤ (n:ℝ) by positivity, show 0 ≤ (W3Gamma.parity χ:ℝ) by positivity]

end W5SelbergArch
