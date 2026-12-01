module

public import SelectedAnalysis.W5SelbergMollified
public import SelectedAnalysis.W5SelbergLimit

public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory Filter W3Log W3Actual W2Coeff W5Formula SelectedEnergy.Analytic
open scoped Topology
namespace W5Selberg

theorem explicit_dual_of_dom {q J : ℕ} [NeZero q] (d : Family q J) (grh : ComponentGRH d)
    (j : Fin J) (E : W3ClassicalBridge.ExplicitFormula d j)
    {x : ℝ} (hx : 1<x) {s : ℂ} (hs : 1<s.re)
    (hz : Summable (fun z : carrier d j =>
      (ord d j z : ℝ)*‖paperFT (dual x (1/2-s)) (gammaOf z)‖))
    (ha : Integrable (fun r : ℝ => ‖paperFT (dual x (1/2-s)) r‖*|W3Gamma.bracket (d.χ j) r|)) :
    (∑' z, zeroTerm d j (dual x (1/2-s)) z) =
      -(∑' n, W3WeilPrime.term (d.χ j) (dual x (1/2-s)) n) + arch (d.χ j) (dual x (1/2-s)) := by
  let a : ℂ := 1/2-s
  have an : a.re<0 := by dsimp [a]; norm_num; linarith
  have eqn (m : ℕ) : (∑' z, zeroTerm d j (finiteDual x a m) z) =
      -(∑' n, W3WeilPrime.term (d.χ j) (finiteDual x a m) n) + arch (d.χ j) (finiteDual x a m) := by
    apply explicit_compact_continuous d grh j E (finiteDual_cont hx _ _)
      (finiteDual_compact hx _ (Nat.cast_nonneg _))
    · apply Summable.of_nonneg_of_le (fun z => mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _)) _ (hz.mul_left 2)
      intro z
      rw [gamma_real d grh j z]
      have h := mul_le_mul_of_nonneg_left (transform_dom hx an z.val.im m) (Nat.cast_nonneg (α:=ℝ) (ord d j z))
      dsimp [a] at h ⊢
      linarith only [h]
    · have cc := (differentiable_paperFT (finiteDual_cont hx a m)
        (finiteDual_compact hx a (Nat.cast_nonneg m))).continuous.comp Complex.continuous_ofReal
      apply (ha.const_mul 2).mono' ((cc.norm.mul (W3Gamma.bracket_continuous _).abs).aestronglyMeasurable)
      apply Filter.Eventually.of_forall
      intro r
      change ‖‖paperFT (finiteDual x a m) (r:ℂ)‖*|W3Gamma.bracket (d.χ j) r|‖ ≤ _
      rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (norm_nonneg _) (abs_nonneg _))]
      have h := mul_le_mul_of_nonneg_right (transform_dom hx an r m) (abs_nonneg (W3Gamma.bracket (d.χ j) r))
      dsimp [a] at h ⊢
      linarith only [h]
  apply tendsto_nhds_unique (zero_limit d grh j hx an hz)
  exact (((prime_limit (d.χ j) hx hs).neg.add (arch_limit (d.χ j) hx an ha)).congr (fun m => (eqn m).symm))

/-- The literal logarithmic derivative plus full finite Selberg polynomial.
Here E is tested on its true dual ramp; the remaining correction is the
archimedean integral, with its sign fixed. -/
theorem right_eq_arch {q J : ℕ} [NeZero q] (d : Family q J) (grh : ComponentGRH d)
    (j : Fin J) (E : W3ClassicalBridge.ExplicitFormula d j) {T : ℝ} (hx : 1<X T) {s : ℂ}
    (hs : 1<s.re)
    (hz : Summable (fun z : carrier d j =>
      (ord d j z : ℝ)*‖paperFT (dual (X T) (1/2-s)) (gammaOf z)‖))
    (ha : Integrable (fun r : ℝ => ‖paperFT (dual (X T) (1/2-s)) r‖*|W3Gamma.bracket (d.χ j) r|)) :
    deriv (d.χ j).LFunction s/(d.χ j).LFunction s + truncated (d.χ j) T s =
      (∑' z : carrier d j, ((ord d j z:ℕ):ℂ)*smoothingKernel (X T) (z.val-s)) -
        arch (d.χ j) (dual (X T) (1/2-s)) := by
  have eqn := explicit_dual_of_dom d grh j E hx hs hz ha
  rw [(euler_complement _ (d.nonprincipal j) hx hs).2] at eqn
  have item (z : carrier d j) : zeroTerm d j (dual (X T) (1/2-s)) z =
      ((ord d j z:ℕ):ℂ)*smoothingKernel (X T) (z.val-s) := by
    unfold zeroTerm Hfn
    rw [dual_at_zero d grh j hx (show 1/2<s.re by linarith) z]; rfl
  simp_rw [item] at eqn
  exact eq_sub_of_add_eq eqn.symm
end W5Selberg
