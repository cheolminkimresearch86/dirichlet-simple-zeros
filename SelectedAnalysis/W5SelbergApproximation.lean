module

public import SelectedAnalysis.W5FormulaLineLimit
import Mathlib.Analysis.Normed.Group.Tannery

public section

noncomputable section
open Filter Topology Set MeasureTheory W5Formula W3Actual SelectedEnergy.Analytic
namespace W5Selberg
variable {q J : ℕ} [NeZero q]

theorem prime_cutoff {χ : DirichletCharacter ℂ q} {g : ℝ→ℂ} {B : ℝ}
    (hs : ∀ t, g t ≠ 0 → |t|≤B) :
    ∑' n, W3WeilPrime.term χ g n = ∑ n∈Finset.range (⌈Real.exp B⌉₊+1), W3WeilPrime.term χ g n := by
  apply tsum_eq_sum
  intro n hn
  have hgt : ⌈Real.exp B⌉₊ < n := by simpa [Finset.mem_range] using hn
  have hx : Real.exp B < (n:ℝ) := (Nat.le_ceil _).trans_lt (by exact_mod_cast hgt)
  have hp := (Real.exp_pos _).trans hx
  have hl : B<Real.log n := (Real.lt_log_iff_exp_lt hp).mpr hx
  have a : g (Real.log n)=0 := by
    by_contra H
    exact hl.not_ge ((le_abs_self _).trans (hs _ H))
  have b : g (-Real.log n)=0 := by
    by_contra H
    have h := hs _ H
    rw [abs_neg] at h
    exact hl.not_ge ((le_abs_self _).trans h)
  simp [W3WeilPrime.term,a,b]

theorem explicit_of_approximation (d : Family q J) (grh : ComponentGRH d) (j : Fin J)
    (E : W3ClassicalBridge.ExplicitFormula d j) (f : ℝ→ℂ) (g : ℕ→ℝ→ℂ)
    (hf : HasCompactSupport f) (hcomp : ∀ n, HasCompactSupport (g n))
    (hcd : ∀ n, ContDiff ℝ 2 (g n))
    (hB : ∃ B : ℝ, ∀ n t, g n t≠0 → |t|≤B)
    (hp : ∀ t, Tendsto (fun n => g n t) atTop (𝓝 (f t)))
    (hm : ∀ n (r : ℝ), ‖paperFT (g n) r‖ ≤ ‖paperFT f r‖)
    (ht : ∀ r : ℝ, Tendsto (fun n => paperFT (g n) r) atTop (𝓝 (paperFT f r)))
    (hz : Summable (fun z : carrier d j => (ord d j z : ℝ)*‖paperFT f (gammaOf z)‖))
    (ha : Integrable (fun r : ℝ => ‖paperFT f r‖*|W3Gamma.bracket (d.χ j) r|)) :
    (∑' z, zeroTerm d j f z) = -(∑' n, W3WeilPrime.term (d.χ j) f n) + arch (d.χ j) f := by
  have γ (z : carrier d j) : gammaOf z = (z.val.im:ℂ) := by
    apply Complex.ext
    · simp [gammaOf_re]
    · rw [gammaOf_im,Complex.ofReal_im,grh j z z.property.2.1 z.property.2.2 z.property.1,sub_self]
  have pt (z : carrier d j) : Tendsto (fun n => zeroTerm d j (g n) z) atTop (𝓝 (zeroTerm d j f z)) := by
    unfold zeroTerm Hfn
    change Tendsto (fun n => _*paperFT (g n) (gammaOf z)) _ (𝓝 (_*paperFT f (gammaOf z)))
    rw [γ]
    exact (ht _).const_mul _
  have bound (n : ℕ) (z : carrier d j) :
      ‖zeroTerm d j (g n) z‖ ≤ (ord d j z : ℝ)*‖paperFT f (gammaOf z)‖ := by
    change ‖((ord d j z:ℕ):ℂ)*paperFT (g n) (gammaOf z)‖≤_
    rw [norm_mul,Complex.norm_natCast,γ]
    exact mul_le_mul_of_nonneg_left (hm _ _) (Nat.cast_nonneg _)
  have zl := tendsto_tsum_of_dominated_convergence hz pt (Eventually.of_forall bound)
  let χ := d.χ j
  let val := fun (u : ℝ→ℂ) (r : ℝ) => paperFT u r * ((W3Gamma.bracket χ r : ℝ):ℂ)
  have al : Tendsto (fun n => arch χ (g n)) atTop (𝓝 (arch χ f)) := by
    apply Tendsto.const_mul
    apply tendsto_integral_of_dominated_convergence _ _ ha _ _
    · intro n
      have hh := (differentiable_paperFT (hcd n).continuous (hcomp n)).continuous
      exact (hh.comp Complex.continuous_ofReal).aestronglyMeasurable.mul
        (Complex.continuous_ofReal.comp (W3Gamma.bracket_continuous χ)).aestronglyMeasurable
    · intro n
      apply Eventually.of_forall
      intro r
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hm n r) (abs_nonneg _)
    · exact Eventually.of_forall (fun r => (ht r).mul_const _)
  obtain ⟨B,hB⟩ := hB
  obtain ⟨A,hA⟩ := exists_abs_le_of_hasCompactSupport hf
  let N := Finset.range (⌈Real.exp (max A B)⌉₊+1)
  have hcut n : (∑' k, W3WeilPrime.term χ (g n) k) = ∑ k∈N, W3WeilPrime.term χ (g n) k :=
    prime_cutoff (fun t hz => (hB _ _ hz).trans (le_max_right A B))
  have fcut : (∑' k, W3WeilPrime.term χ f k) = ∑ k∈N, W3WeilPrime.term χ f k :=
    prime_cutoff (fun t hz => (hA _ hz).trans (le_max_left A B))
  have prime : Tendsto (fun n => ∑' k, W3WeilPrime.term χ (g n) k) atTop (𝓝 (∑' k, W3WeilPrime.term χ f k)) := by
    simp only [hcut,fcut]
    apply tendsto_finsetSum
    intro k _
    exact (((hp _).const_mul _).add ((hp _).const_mul _)).const_mul _
  apply tendsto_nhds_unique zl
  exact (prime.neg.add al).congr (fun n => (E (g n) (hcd n) (hcomp n)).2.symm)

end W5Selberg
