/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Apache-2.0. Selected bounds on L'/L from Zeta23/ThmE/FullLineChiProof.
The completion split and assembly below use the literal Work 4 definitions.
-/
module

public import SelectedAnalysis.W5FormulaAssembly
public import SelectedAnalysis.W5FormulaGammaFactor
public import SelectedAnalysis.W5FormulaGammaVertical

public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Complex MeasureTheory Real Set Filter Topology DirichletCharacter W3Actual
open scoped BigOperators ArithmeticFunction ComplexConjugate
namespace W5Formula
variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}

theorem norm_logDeriv_L_le_of_one_lt_re (hχ1 : χ ≠ 1) {c : ℝ} (hc1 : 1 < c) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, ‖logDeriv χ.LFunction ((c : ℂ) + t * I)‖ ≤ M := by
  have hre : ∀ t : ℝ, ((c : ℂ) + t * I).re = c := fun t => by simp
  -- majorant series Σ Λ(n) n^{-c}
  have hs : LSeriesSummable (fun n => (Λ n : ℂ)) (c : ℂ) :=
    ArithmeticFunction.LSeriesSummable_vonMangoldt (by simpa using hc1)
  have hns : Summable (fun n : ℕ => ‖LSeries.term (fun n => (Λ n : ℂ)) (c : ℂ) n‖) :=
    summable_norm_iff.mpr hs
  refine ⟨∑' n : ℕ, ‖LSeries.term (fun n => (Λ n : ℂ)) (c : ℂ) n‖,
    tsum_nonneg fun _ => norm_nonneg _, fun t => ?_⟩
  have hre1 : 1 < ((c : ℂ) + t * I).re := by rw [hre]; exact hc1
  have h1 : logDeriv χ.LFunction ((c : ℂ) + t * I)
      = -LSeries (fun n => (χ n : ℂ) * (Λ n : ℂ)) ((c : ℂ) + t * I) := by
    rw [← neg_logDeriv_LFunction_eq hχ1 hre1]; ring
  have hle : ∀ n : ℕ, ‖LSeries.term (fun n => (χ n : ℂ) * (Λ n : ℂ)) ((c : ℂ) + t * I) n‖
      ≤ ‖LSeries.term (fun n => (Λ n : ℂ)) (c : ℂ) n‖ := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simp [LSeries.term_zero]
    · rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, norm_div, norm_div, norm_mul,
        Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn),
        Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn), hre, Complex.ofReal_re]
      have hχb := DirichletCharacter.norm_le_one χ (n : ZMod q)
      have hΛ : 0 ≤ ‖((Λ n : ℝ) : ℂ)‖ := norm_nonneg _
      have hrp : (0:ℝ) < (n:ℝ) ^ c := by positivity
      apply div_le_div_of_nonneg_right _ hrp.le
      calc ‖(χ (n : ZMod q) : ℂ)‖ * ‖((Λ n : ℝ) : ℂ)‖ ≤ 1 * ‖((Λ n : ℝ) : ℂ)‖ := by gcongr
        _ = _ := one_mul _
  have hsum' : Summable (fun n : ℕ => ‖LSeries.term (fun n => (χ n : ℂ) * (Λ n : ℂ)) ((c : ℂ) + t * I) n‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle hns
  rw [h1, norm_neg, LSeries]
  exact (norm_tsum_le_tsum_norm hsum').trans (Summable.tsum_le_tsum hle hsum' hns)

/-- `t ↦ L'/L(χ)(c+it)` is continuous for c > 1 (χ ≠ 1). -/
theorem continuous_logDeriv_L_line (hχ1 : χ ≠ 1) {c : ℝ} (hc1 : 1 < c) :
    Continuous (fun t : ℝ => logDeriv χ.LFunction ((c : ℂ) + t * I)) := by
  have hline : Continuous (fun t : ℝ => ((c : ℂ) + t * I)) := by fun_prop
  refine continuous_iff_continuousAt.mpr fun t => ?_
  have hre1 : 1 < ((c : ℂ) + t * I).re := by simp; linarith
  have hL : χ.LFunction ((c : ℂ) + t * I) ≠ 0 :=
    DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ1) hre1.le
  have han : AnalyticAt ℂ χ.LFunction ((c : ℂ) + t * I) :=
    (DirichletCharacter.differentiable_LFunction hχ1).analyticAt _
  have : ContinuousAt (fun s => deriv χ.LFunction s / χ.LFunction s) ((c : ℂ) + t * I) :=
    han.deriv.continuousAt.div han.continuousAt hL
  show ContinuousAt ((fun s => deriv χ.LFunction s / χ.LFunction s) ∘ (fun t : ℝ => (c : ℂ) + t * I)) t
  exact ContinuousAt.comp this hline.continuousAt


theorem integrable_L_leg (hχ : χ ≠ 1) {k : ℝ → ℂ} (hk : ContDiff ℝ 2 k)
    (hc : HasCompactSupport k) {c : ℝ} (h₁ : 1 < c) :
    Integrable (fun t : ℝ => Hfn k (c + t * I) * logDeriv χ.LFunction (c + t * I)) := by
  obtain ⟨C, _, hC⟩ := norm_logDeriv_L_le_of_one_lt_re hχ h₁
  simp only [Hfn_line]
  exact (integrable_paperFT_ofReal (integrable_fourier_of_contDiff_two
    (tilt_contDiff hk _) (tilt_hasCompactSupport hc _))).mul_bdd
      (c := C) (continuous_logDeriv_L_line hχ h₁).aestronglyMeasurable (Eventually.of_forall hC)

theorem parity_inv (χ : DirichletCharacter ℂ q) : W3Gamma.parity χ⁻¹ = W3Gamma.parity χ := by
  classical
  have he : χ⁻¹.Even ↔ χ.Even := by
    change χ⁻¹ (-1) = 1 ↔ χ (-1) = 1
    rw [← MulChar.star_apply', Complex.star_def]
    simpa only [map_one] using ((starRingEnd ℂ).injective.eq_iff (a:=χ (-1)) (b:=1))
  simp [W3Gamma.parity, he]

theorem gammaFactor_parity (χ : DirichletCharacter ℂ q) (z : ℂ) :
    χ.gammaFactor z = Gammaℝ (z + W3Gamma.parity χ) := by
  classical
  by_cases he : χ.Even
  · simp [W3Gamma.parity, he, he.gammaFactor_def]
  · have ho := χ.even_or_odd.resolve_left he
    simp [W3Gamma.parity, he, ho.gammaFactor_def]

theorem completed_logDeriv_split (hq : 1 < q) (hχ : χ ≠ 1) {s : ℂ} (hre : 1 < s.re) :
    logDeriv (completed χ) s =
      logDeriv (archChi q (W3Gamma.parity χ)) s + logDeriv χ.LFunction s := by
  let A := archChi q (W3Gamma.parity χ)
  have hs : 0 < s.re := by linarith
  have hA : DifferentiableAt ℂ A s :=
    ((archChi_differentiableOn q (W3Gamma.parity χ)) s hs).differentiableAt (isOpen_rightHalfPlane.mem_nhds hs)
  have hl := χ.LFunction_ne_zero_of_one_le_re (Or.inl hχ) hre.le
  have he : completed χ =ᶠ[𝓝 s] A * χ.LFunction := by
    filter_upwards [isOpen_rightHalfPlane.mem_nhds hs] with z hz
    have hz0 : 0 < z.re := hz
    have hΓ := W3Actual.gamma_ne_zero χ hz0
    have h := χ.LFunction_eq_completed_div_gammaFactor z (Or.inr hq.ne')
    rw [eq_div_iff hΓ] at h
    simp only [Pi.mul_apply, completed, A, archChi, ←gammaFactor_parity]
    rw [←h]
    ring
  have hd : logDeriv (completed χ) s = logDeriv (A * χ.LFunction) s := by
    simp only [logDeriv_apply, he.deriv_eq, he.eq_of_nhds]
  rw [hd, logDeriv_mul s (archChi_ne_zero q (W3Gamma.parity χ) hs) hl hA (differentiable_LFunction hχ s)]

set_option maxHeartbeats 800000 in
/-- The gamma and conductor give the original Work 4 bracket for every compact C² test.
No zero-count, explicit formula, residue equation, GRH, or primitive-character hypothesis occurs. -/
theorem archimedeanShift (hq : 1 < q) (hχ : χ ≠ 1) : ArchimedeanShift χ := by
  intro k hk hc
  let c : ℝ := 5 / 4
  let κ := W3Gamma.parity χ
  let z := fun t : ℝ => (c : ℂ) + t*I
  let l := fun t : ℝ => Hfn k (z t) * logDeriv χ.LFunction (z t)
  let m := fun t : ℝ => Hfn (fun u => k (-u)) (z t) * logDeriv χ⁻¹.LFunction (z t)
  let a := fun t : ℝ => (Hfn k (z t) + Hfn k (1 - (c:ℂ) - t*I)) * logDeriv (archChi q κ) (z t)
  have hc₁ : 1<c := by norm_num [c]
  have hc₂ : c ≤ 3/2 := by norm_num [c]
  have hri : χ⁻¹ ≠ 1 := inv_ne_one.mpr hχ
  have hg := line_shift_generic (fun s hs => differentiableAt_logDeriv_archChi q κ hs)
    (norm_logDeriv_archChi_le q κ (W3Gamma.parity_le_one χ)) hk hc hc₁ hc₂
  have hi : Integrable a := hg.1
  have ha : (∫ t, a t) = ∫ r : ℝ, paperFT k r * ((W3Gamma.bracket χ r : ℝ):ℂ) := by
    refine hg.2.trans (integral_congr_ae (Eventually.of_forall fun t => ?_))
    dsimp only
    rw [archChi_bracket q κ (W3Gamma.parity_le_one χ) hq.le]
    rfl
  have hl : Integrable l := integrable_L_leg hχ hk hc hc₁
  have hm : Integrable m := integrable_L_leg hri (k := fun u => k (-u)) (hk.comp contDiff_neg)
      (hc.comp_homeomorph (Homeomorph.neg ℝ)) hc₁
  have hsum : contour χ k c = (1/(2*π):ℂ) * ((∫ t, a t) + (∫ t, l t) + ∫ t, m t) := by
    unfold contour
    have h12 : (∫ t : ℝ, (a + l) t) = (∫ t, a t) + ∫ t, l t := integral_add hi hl
    have h123 : (∫ t : ℝ, (a + l + m) t) = (∫ t, (a + l) t) + ∫ t, m t :=
      integral_add (hi.add hl) hm
    rw [←h12, ←h123]
    refine congrArg (fun u : ℂ => (1/(2*π) : ℂ) * u) (integral_congr_ae ?_)
    filter_upwards with t
    have hσ : 1 < (z t).re := by simpa [z] using hc₁
    have hg₁ := completed_logDeriv_split hq hχ hσ
    have hg₂ := completed_logDeriv_split hq hri hσ
    rw [parity_inv] at hg₂
    change Hfn k (z t) * logDeriv (completed χ) (z t) +
      Hfn k (1 - (c:ℂ) - t*I) * logDeriv (completed χ⁻¹) (z t) = _
    rw [hg₁, hg₂]
    simp only [Pi.add_apply, a, l, m, Hfn_mirror]
    dsimp only [κ, z]
    ring
  have hprime (ψ : DirichletCharacter ℂ q) (f : ℝ → ℂ) :
      primeLeg ψ f c = -(1/(2*π):ℂ) * ∫ t : ℝ, Hfn f (z t) * logDeriv ψ.LFunction (z t) := by
    unfold primeLeg
    simp only [mul_neg, integral_neg]
    ring
  change contour χ k c + primeLeg χ k c + primeLeg χ⁻¹ (fun u => k (-u)) c = arch χ k
  rw [hsum, hprime, hprime]
  change _ * ((∫ t, a t) + (∫ t, l t) + ∫ t, m t) +
    _ * (∫ t, l t) + _ * (∫ t, m t) = _
  unfold arch
  rw [ha]
  ring

end W5Formula
