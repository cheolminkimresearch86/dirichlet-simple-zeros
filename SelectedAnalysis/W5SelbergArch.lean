module

public import SelectedAnalysis.W5SelbergArchInterchange
public import SelectedAnalysis.W5SelbergArchFourier
public import SelectedAnalysis.W5SelbergDominated

public section

noncomputable section
open Complex W3Actual W5Formula W3Log W5Selberg
namespace W5SelbergArch
variable {q : ℕ} [NeZero q]

/-- The archimedean contribution for the one-sided logarithmic taper equals
the negative of the actual series of parity-specific trivial-pole kernels. -/
theorem arch_dual (χ : DirichletCharacter ℂ q) {x : ℝ} (hx : 1<x) {s : ℂ} (hs : 1<s.re) :
    arch χ (dual x (1/2-s)) = -(∑' n : ℕ, smoothingKernel x (-(2*(n:ℂ)+(W3Gamma.parity χ:ℂ))-s)) := by
  have ha : (1/2-s).re<0 := by simp; linarith
  have hF := dual_paperFT_integrable hx hs
  apply arch_eq_neg_tsum_of_poles χ _ hF (dual_arch_integrable χ hx hs) (dual_zero_mode hx ha hF)
  intro n
  rw [poisson_evaluate (dual_cont hx _) (dual_integrable hx ha) hF (fun v hv => by
    simp [dual, ramp_nonpos (Real.log_pos hx).le hv]) (poleHeight_pos χ n)]
  exact paperFT_at_pole χ hx hs n

end W5SelbergArch
