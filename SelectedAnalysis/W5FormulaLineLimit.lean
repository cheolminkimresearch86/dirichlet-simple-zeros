/-
Adapted from Zeta23.ThmE.CountByIntegralChi and FullLineChiFold, Apache-2.0,
copyright (c) 2026 Anthropic, PBC. Uses the project's actual zero carrier and completion.
-/
module

public import SelectedAnalysis.W5FormulaReduced
public import SelectedAnalysis.W5ShiftCanonical

@[expose] public section

noncomputable section
open Complex MeasureTheory Real Set Filter Topology DirichletCharacter W3Actual SelectedEnergy.Analytic
open scoped BigOperators
namespace W5Formula
variable {q J : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}

theorem completed_diff (hχ : χ≠1) : Differentiable ℂ (completed χ) := by
  intro z
  have hn : (q:ℂ)≠0 := by exact_mod_cast (NeZero.ne q)
  have h1 : DifferentiableAt ℂ (fun w : ℂ => (q:ℂ)^(w/2)) z := by
    simp only [Complex.cpow_def_of_ne_zero hn]
    fun_prop
  exact h1.mul (differentiable_completedLFunction hχ z)

theorem completed_fold (hprim : χ.IsPrimitive) (w : ℂ) :
    completed χ (1-w) = χ.rootNumber * completed χ⁻¹ w := by
  have hn : (q:ℂ)≠0 := by exact_mod_cast (NeZero.ne q)
  unfold completed
  rw [hprim.completedLFunction_one_sub w]
  have hh : (q:ℂ)^((1-w)/2) * (q:ℂ)^(w-1/2) = (q:ℂ)^(w/2) := by
    rw [←Complex.cpow_add _ _ hn]
    congr 1
    ring
  linear_combination χ.rootNumber * (χ⁻¹).completedLFunction w * hh

theorem completed_log_fold (d : Family q J) (j : Fin J) (s : ℂ) :
    logDeriv (completed (d.χ j)) (1-s) = -logDeriv (completed (d.χ j)⁻¹) s := by
  let χ := d.χ j
  have hcomp : completed χ ∘ (fun u : ℂ => 1-u) = fun w => χ.rootNumber*completed χ⁻¹ w :=
    funext (completed_fold (d.primitive j))
  have h := logDeriv_comp (x:=s) (completed_diff (d.nonprincipal j) (1-s))
    ((differentiableAt_const (1:ℂ)).sub (differentiableAt_id (x:=s)))
  change logDeriv (completed χ ∘ fun u : ℂ => 1-u) s = _ at h
  rw [hcomp,logDeriv_const_mul _ _ (W5Shift.rootNumber_nonzero d j),deriv_const_sub,deriv_id''] at h
  change _ = -logDeriv (completed χ⁻¹) s
  linear_combination h

def linePart (χ : DirichletCharacter ℂ q) (k : ℝ→ℂ) (c t : ℝ) : ℂ :=
  Hfn k ((c:ℂ)+t*I) * logDeriv (completed χ) ((c:ℂ)+t*I) +
  Hfn k (1-(c:ℂ)-t*I) * logDeriv (completed χ⁻¹) ((c:ℂ)+t*I)

theorem linePart_integrable (hq : 1<q) (hχ : χ≠1) {k : ℝ→ℂ} (hk : ContDiff ℝ 2 k)
    (hc : HasCompactSupport k) {c : ℝ} (hc₁ : 1<c) (hc₂ : c≤3/2) :
    Integrable (linePart χ k c) := by
  let κ := W3Gamma.parity χ
  let z := fun t : ℝ => (c:ℂ)+t*I
  have hri : χ⁻¹≠1 := inv_ne_one.mpr hχ
  have hg := (line_shift_generic (fun s hs => differentiableAt_logDeriv_archChi q κ hs)
    (norm_logDeriv_archChi_le q κ (W3Gamma.parity_le_one χ)) hk hc hc₁ hc₂).1
  have hl := integrable_L_leg hχ hk hc hc₁
  have hm := integrable_L_leg hri (k:=fun u => k (-u)) (hk.comp contDiff_neg)
    (hc.comp_homeomorph (Homeomorph.neg ℝ)) hc₁
  apply ((hg.add hl).add hm).congr
  filter_upwards with t
  have hσ : 1 < (z t).re := by simpa [z] using hc₁
  have hg₁ := completed_logDeriv_split hq hχ hσ
  have hg₂ := completed_logDeriv_split hq hri hσ
  rw [parity_inv] at hg₂
  unfold linePart
  dsimp only [z] at hg₁ hg₂
  rw [hg₁,hg₂]
  simp only [Pi.add_apply,Hfn_mirror,κ]
  ring

theorem completed_line_cont (hq : 1<q) (hχ : χ≠1) {c : ℝ} (hc : 1<c) :
    Continuous (fun t : ℝ => logDeriv (completed χ) ((c:ℂ)+t*I)) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  let z : ℂ := c+t*I
  have hz : 1<z.re := by simpa [z] using hc
  have hγ := W3Actual.gamma_ne_zero χ (lt_trans zero_lt_one hz)
  have hL := χ.LFunction_ne_zero_of_one_le_re (Or.inl hχ) hz.le
  have hC : χ.completedLFunction z ≠ 0 := by
    intro h
    apply hL
    rw [χ.LFunction_eq_completed_div_gammaFactor z (Or.inr hq.ne'),h,zero_div]
  have hn := mul_ne_zero (q_cpow_ne_zero (q:=q) z) hC
  have ha := (completed_diff hχ).analyticAt z
  apply (ha.deriv.continuousAt.div ha.continuousAt hn).comp (f:=fun t : ℝ => (c:ℂ)+t*I) (by fun_prop)

theorem vertical_fold_integrals (d : Family q J) (j : Fin J) {k : ℝ→ℂ} (hk : ContDiff ℝ 2 k)
    (hc : HasCompactSupport k) {c : ℝ} (hc₁ : 1<c) (R : ℝ) :
    (∫ t in -R..R, Hfn k ((c:ℂ)+t*I)*logDeriv (completed (d.χ j)) ((c:ℂ)+t*I)) -
    (∫ t in -R..R, Hfn k (((1-c:ℝ):ℂ)+t*I)*logDeriv (completed (d.χ j)) (((1-c:ℝ):ℂ)+t*I)) =
    ∫ t in -R..R, linePart (d.χ j) k c t := by
  let u := fun t : ℝ => Hfn k ((c:ℂ)+t*I)*logDeriv (completed (d.χ j)) ((c:ℂ)+t*I)
  let v := fun t : ℝ => Hfn k (1-(c:ℂ)-t*I)*logDeriv (completed (d.χ j)⁻¹) ((c:ℂ)+t*I)
  have hh : Continuous (Hfn k) := ((differentiable_paperFT hk.continuous hc).comp
    ((differentiable_id.sub_const _).div_const _)).continuous
  have hu : Continuous u := (hh.comp (by fun_prop : Continuous fun t : ℝ => (c:ℂ)+t*I)).mul
    (completed_line_cont d.conductor_gt_one (d.nonprincipal j) hc₁)
  have hv : Continuous v := (hh.comp (by fun_prop : Continuous fun t : ℝ => 1-(c:ℂ)-t*I)).mul
    (completed_line_cont d.conductor_gt_one (inv_ne_one.mpr (d.nonprincipal j)) hc₁)
  have left (t : ℝ) : Hfn k (((1-c:ℝ):ℂ)+t*I)*logDeriv (completed (d.χ j)) (((1-c:ℝ):ℂ)+t*I) = -v (-t) := by
    have he : ((1-c:ℝ):ℂ)+t*I = 1-((c:ℂ)+((-t:ℝ):ℂ)*I) := by push_cast; ring
    rw [he,completed_log_fold]
    dsimp only [v]
    push_cast
    ring_nf
  simp_rw [left]
  rw [intervalIntegral.integral_neg, intervalIntegral.integral_comp_neg,neg_neg,sub_neg_eq_add]
  exact (intervalIntegral.integral_add (hu.intervalIntegrable _ _) (hv.intervalIntegrable _ _)).symm

theorem truncated_zeros_tendsto (d : Family q J) (j : Fin J) {k : ℝ→ℂ}
    (hs : Summable (zeroTerm d j k)) {R : ℕ→ℝ} (hR : Tendsto R atTop atTop)
    (Z : ℕ → Finset (carrier d j)) (hZ : ∀ n z, z∈Z n ↔ |z.val.im|<R n) :
    Tendsto (fun n => ∑ z ∈ Z n, zeroTerm d j k z) atTop (𝓝 (∑' z, zeroTerm d j k z)) := by
  apply hs.hasSum.comp
  apply tendsto_atTop.mpr
  intro b
  have h := hR.eventually_gt_atTop (∑ z∈b, |z.val.im|)
  filter_upwards [h] with n hn
  intro z hz
  exact (hZ n z).mpr ((Finset.single_le_sum (fun w _ => abs_nonneg w.val.im) hz).trans_lt hn)

end W5Formula
