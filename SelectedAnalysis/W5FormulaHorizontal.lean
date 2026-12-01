/-
Copyright (c) 2026 Anthropic, PBC. Apache-2.0.
Adapted from Zeta23/ThmE/HorizontalChi on the pinned Work 5 definitions.
-/
module

public import SelectedAnalysis.W5FormulaLineLimit
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Complex.ExponentialBounds

public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Complex MeasureTheory Real Set Filter Topology DirichletCharacter W3Actual SelectedEnergy.Analytic
open scoped BigOperators ComplexConjugate
namespace W5Formula
variable {q J : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}

theorem logDeriv_L_inv_conj (hχ : χ ≠ 1) (s : ℂ) :
    logDeriv (χ⁻¹).LFunction (conj s) = conj (logDeriv χ.LFunction s) := by
  have h : (χ⁻¹).LFunction = conj ∘ χ.LFunction ∘ conj := by
    funext w
    simpa [Function.comp_def] using W2Completion.L_conjugation χ hχ (conj w)
  simp only [logDeriv_apply, h, deriv_conj_conj, Function.comp_apply, conj_conj, map_div₀]

set_option maxHeartbeats 800000 in
theorem norm_Hfn_fixed_strip {k : ℝ → ℂ} (hk : ContDiff ℝ 2 k) (hc : HasCompactSupport k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x y : ℝ, 1 - 5/4 ≤ x → x ≤ 5/4 →
      ‖Hfn k ((x:ℂ) + y*I)‖ ≤ C / (1 + y^2) := by
  obtain ⟨B, hb⟩ := exists_abs_le_of_hasCompactSupport hc
  let L := max B 0
  have hl : 0≤L := le_max_right _ _
  have hs : ∀ u, k u ≠ 0 → |u| ≤ L := fun u hu => (hb u hu).trans (le_max_left _ _)
  have h₀ : 0 ≤ ∫ u, ‖k u‖ := integral_nonneg (fun u : ℝ => norm_nonneg (k u))
  have h₂ : 0 ≤ ∫ u, ‖deriv (deriv k) u‖ := integral_nonneg (fun u : ℝ => norm_nonneg (deriv (deriv k) u))
  refine ⟨2 * Real.exp L * ((∫ u, ‖k u‖) + ∫ u, ‖deriv (deriv k) u‖), by positivity, ?_⟩
  intro x y hx₁ hx₂
  let z : ℂ := (((x:ℂ)+y*I)-1/2)/I
  have hi : z.im = 1/2 - x := by simp [z]
  have hr : z.re = y := by simp [z]
  have hh := norm_paperFT_le_uniform hk (hk.continuous.integrable_of_hasCompactSupport hc)
    hl hs (z:=z) (by rw [hi,abs_le]; constructor <;> linarith)
  rw [hr] at hh
  exact hh

theorem completed_logDeriv_split_at (hq : 1 < q) (hχ : χ ≠ 1) {s : ℂ} (hs : 0 < s.re) (hl : χ.LFunction s ≠ 0) :
    logDeriv (completed χ) s =
      logDeriv (archChi q (W3Gamma.parity χ)) s + logDeriv χ.LFunction s := by
  let A := archChi q (W3Gamma.parity χ)
  have hA : DifferentiableAt ℂ A s :=
    ((archChi_differentiableOn q (W3Gamma.parity χ)) s hs).differentiableAt (isOpen_rightHalfPlane.mem_nhds hs)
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

/-- Both horizontal sides, including the reflected half, have the same uniform majorant. -/
theorem completed_edges_bound (d : Family q J) (i : Fin J) {k : ℝ → ℂ}
    (hk : ContDiff ℝ 2 k) (hc : HasCompactSupport k) {Cg : ℝ} (hCg : 0<Cg) {R : ℕ → ℝ}
    (hR : ∀ j : ℕ, (j : ℝ) + 7 ≤ R j ∧ R j ≤ (j : ℝ) + 8 ∧
      ∀ s : ℂ, (s.im = R j ∨ s.im = -R j) → 1/2 ≤ s.re → s.re ≤ 2 →
        (d.χ i).LFunction s ≠ 0 ∧ ‖logDeriv (d.χ i).LFunction s‖ ≤
          Cg * (Real.log ((q:ℝ) * ((j : ℝ) + 10))) ^ 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (x y : ℝ), (y=R n ∨ y= -R n) →
      1 - 5/4 ≤ x → x ≤ 5/4 →
      ‖Hfn k ((x:ℂ)+y*I) * logDeriv (completed (d.χ i)) ((x:ℂ)+y*I)‖ ≤
        C * (Real.log ((q:ℝ)*((n:ℝ)+10)))^2 / (1+(R n)^2) := by
  let χ := d.χ i
  let κ := W3Gamma.parity χ
  let Lg := fun n : ℕ => Real.log ((q:ℝ)*((n:ℝ)+10))
  have hq : 1 < q := d.conductor_gt_one
  have hq₁ : (1:ℝ) ≤ q := by exact_mod_cast (Nat.le_of_lt hq)
  have hχ : χ ≠ 1 := d.nonprincipal i
  obtain ⟨CH, hCH, hH⟩ := norm_Hfn_fixed_strip hk hc
  obtain ⟨Ca, hCa, harch⟩ := norm_logDeriv_archChi_le q κ (W3Gamma.parity_le_one χ)
  have hLg1 (j : ℕ) : 1 ≤ Lg j := by
    refine (Real.le_log_iff_exp_le (by positivity)).2 ?_
    have hj := Nat.cast_nonneg (α:=ℝ) j
    nlinarith [Real.exp_one_lt_three, mul_nonneg (by linarith : 0 ≤ (q:ℝ)-1) (by linarith : 0 ≤ (j:ℝ)+10)]
  have hright (n : ℕ) (s : ℂ) (hs : s.im=R n ∨ s.im= -R n) (h₁ : 1/2 ≤ s.re) (h₂ : s.re ≤ 5/4) :
      ‖logDeriv (completed χ) s‖ ≤ (Ca+Cg) * (Lg n)^2 ∧
      ‖logDeriv (completed χ⁻¹) (conj s)‖ ≤ (Ca+Cg) * (Lg n)^2 := by
    obtain ⟨hn₁,hn₂,hn⟩ := hR n
    obtain ⟨hL,hLD⟩ := hn s hs h₁ (by linarith)
    have hj := Nat.cast_nonneg (α:=ℝ) n
    have habs : |s.im|≤(n:ℝ)+8 := by
      rcases hs with e|e <;> rw [e] <;> simp [abs_of_nonneg (show 0≤R n by linarith),hn₂]
    have hlog : Real.log (2+|s.im|) ≤ Lg n := by
      apply Real.log_le_log (by positivity)
      nlinarith [mul_nonneg (by linarith : 0 ≤ (q:ℝ)-1) (by linarith : 0 ≤ (n:ℝ)+10)]
    have hLg : Lg n ≤ (Lg n)^2 := by nlinarith [hLg1 n]
    have hab (w : ℂ) (hw : w.re=s.re) (ht : |w.im|=|s.im|) :
        ‖logDeriv (archChi q κ) w‖ ≤ Ca*(Lg n)^2 := by
      have hh := harch w.re w.im (by rw [hw]; exact h₁) (by rw [hw]; linarith)
      rw [Complex.re_add_im,ht] at hh
      exact hh.trans <| mul_le_mul_of_nonneg_left (hlog.trans hLg) hCa.le
    have hLi : (χ⁻¹).LFunction (conj s) ≠ 0 := by
      simpa only [W2Completion.L_conjugation χ hχ,ne_eq,map_eq_zero] using hL
    constructor
    · rw [completed_logDeriv_split_at hq hχ (by linarith) hL]
      exact (norm_add_le _ _).trans (by simpa [add_mul] using add_le_add (hab s rfl rfl) hLD)
    · rw [completed_logDeriv_split_at hq (inv_ne_one.mpr hχ) (by simp; linarith) hLi,
          parity_inv,logDeriv_L_inv_conj hχ]
      refine (norm_add_le _ _).trans ?_
      rw [Complex.norm_conj]
      simpa [κ,add_mul] using add_le_add (hab (conj s) (by simp) (by simp)) hLD
  refine ⟨CH*(Ca+Cg), by positivity, ?_⟩
  intro n x y hy hx₁ hx₂
  have hld : ‖logDeriv (completed χ) ((x:ℂ)+y*I)‖ ≤ (Ca+Cg)*(Lg n)^2 := by
    by_cases hx : 1/2 ≤ x
    · exact (hright n _ (by simpa using hy) (by simpa using hx) (by simpa using hx₂)).1
    · let s : ℂ := ((1-x:ℝ):ℂ) + y*I
      have e : ((x:ℂ)+y*I) = 1-conj s := by apply Complex.ext <;> simp [s]
      rw [e,completed_log_fold d i,norm_neg]
      exact (hright n s (by simpa [s] using hy) (by simp [s]; linarith) (by simp [s]; linarith)).2
  have ey : y^2=(R n)^2 := by rcases hy with e|e <;> simp [e]
  have hH' := hH x y hx₁ hx₂
  rw [ey] at hH'
  rw [norm_mul]
  exact (mul_le_mul hH' hld (norm_nonneg _) (by positivity)).trans_eq (by dsimp [Lg]; ring)

end W5Formula
