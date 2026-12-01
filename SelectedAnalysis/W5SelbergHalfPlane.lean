module

public import SelectedAnalysis.W5SelbergContinuation

public section

noncomputable section
open Real Complex Set Filter W3Log W3Actual W3ZeroShell W5Formula SelectedEnergy.Analytic W2Coeff
open scoped Topology
namespace W5Selberg
variable {q J : ℕ} [NeZero q]

/-- Extending the carrier-indexed series by zero agrees exactly with the
original CHS nontrivial-zero term over the full complex plane. -/
private theorem nontriv_indicator (d : Family q J) (j : Fin J) (T σ t : ℝ) :
    (carrier d j).indicator (fun z : ℂ => (↑(analyticOrderAt (d.χ j).LFunction z).toNat : ℂ) *
      smoothingKernel (X T) (z-horizontal σ t)) = nontrivTerm d j T σ t := by
  classical
  funext z
  by_cases hz : z∈carrier d j
  · obtain ⟨hh,ha,hb⟩ := hz
    have hz : z∈carrier d j := ⟨hh,ha,hb⟩
    simp [nontrivTerm,indicator_of_mem hz,mass,ha,hb,hh]
  · have hn : ¬(0<z.re ∧ z.re<1 ∧ (d.χ j).LFunction z=0) := fun e => hz ⟨e.2.2,e.1,e.2.1⟩
    simp [nontrivTerm,indicator_of_notMem hz,mass,hn]

/-- Eventual right-half-plane CHS on its nontrivial-zero carrier implies
the original signed full-line CHS derivative relation on the required ray. -/
theorem chs_of_right (d : Family q J) (j : Fin J) (grh : ComponentGRH d)
    (right : ∀ᶠ T : ℝ in atTop, ∀ s : ℂ, 1<s.re → ComplexChsAt d j T s) :
    ChsIdentity d j := by
  filter_upwards [right,W2Scales.X_atTop.eventually_gt_atTop 1] with T id hx
  intro t _ σ hσ
  have hx' : 1 < X T := hx
  have hs0 : (1/2:ℝ)<σ := by linarith [one_div_pos.mpr (Real.log_pos hx')]
  have hs : 1/2<(horizontal σ t).re := by simpa [horizontal] using hs0
  have eqn := chs_extend d j grh hx id hs
  have sum := (actual_normal d j grh hx hs).1
  let g := fun z : ℂ => (↑(analyticOrderAt (d.χ j).LFunction z).toNat : ℂ) * smoothingKernel (X T) (z-horizontal σ t)
  change Summable (g ∘ ((↑) : carrier d j → ℂ)) at sum
  change deriv (d.χ j).LFunction (horizontal σ t)/(d.χ j).LFunction (horizontal σ t) + truncated (d.χ j) T (horizontal σ t) =
    (∑' v : carrier d j,g v) + ∑' n : ℕ, parityTerm _ _ _ n at eqn
  have ind := nontriv_indicator d j T σ t
  rw [summable_subtype_iff_indicator] at sum
  change (carrier d j).indicator g=nontrivTerm d j T σ t at ind
  rw [ind] at sum
  rw [tsum_subtype _ g,ind] at eqn
  have eqv (n : ℕ) : parityTerm (W3Gamma.parity (d.χ j)) (X T) (horizontal σ t) n = trivTerm d j T σ t n := by
    unfold parityTerm trivTerm horizontal
    congr 1
    push_cast
    ring
  simp_rw [eqv] at eqn
  exact ⟨sum,by simpa [truncated_re] using congrArg Complex.re eqn⟩

end W5Selberg
