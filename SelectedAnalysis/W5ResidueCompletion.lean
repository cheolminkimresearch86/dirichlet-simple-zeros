/-
Copyright (c) 2026 Anthropic, PBC. Released under Apache-2.0.
Selected from Zeta23/ThmE/{SeamL,CountByIntegralChi} at
11b6c7e3c927df2658f513b6b68ea7f8929c62c5 and adapted to the Work 5 completion.
-/
module

public import SelectedAnalysis.W5FormulaAssembly
public import SelectedAnalysis.W5FormulaGammaVertical
public import Mathlib.NumberTheory.LSeries.Nonvanishing

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open Complex MeasureTheory Real Set Topology Filter DirichletCharacter
open scoped BigOperators
namespace W5Formula.ResidueSource
variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}

lemma ne_one_of_primitive (hq : 1 < q) (hprim : χ.IsPrimitive) : χ ≠ 1 := by
  intro h
  rw [IsPrimitive, h, conductor_one] at hprim
  omega

omit [NeZero q] in
lemma gammaFactor_analyticAt {w : ℂ} (h0 : 0 < w.re) :
    AnalyticAt ℂ (gammaFactor χ) w ∧ gammaFactor χ w ≠ 0 := by
  have key : ∀ a : ℂ, 0 < (w + a).re → AnalyticAt ℂ (fun z => Gammaℝ (z + a)) w ∧
      Gammaℝ (w + a) ≠ 0 := by
    intro a ha
    constructor
    · have hπ : AnalyticAt ℂ (fun z : ℂ => (Real.pi : ℂ) ^ (-(z + a) / 2)) w := by
        rw [analyticAt_iff_eventually_differentiableAt]
        filter_upwards with z
        exact (((differentiableAt_id.add_const a).neg).div_const 2).const_cpow
          (Or.inl (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      have hΓ : AnalyticAt ℂ (fun z : ℂ => Complex.Gamma ((z + a) / 2)) w := by
        rw [analyticAt_iff_eventually_differentiableAt]
        have hopen : IsOpen {z : ℂ | 0 < (z + a).re} := by
          have : Continuous fun z : ℂ => (z + a).re :=
            Complex.continuous_re.comp (continuous_add_const a)
          exact isOpen_lt continuous_const this
        filter_upwards [hopen.mem_nhds ha] with z hz
        have hd : DifferentiableAt ℂ Complex.Gamma ((z + a) / 2) := by
          refine Complex.differentiableAt_Gamma _ fun m => ?_
          intro h
          have h2 : z + a = -2 * (m : ℂ) := by
            rw [div_eq_iff (two_ne_zero (α := ℂ))] at h
            rw [h]; ring
          have h3 : (z + a).re = -2 * (m : ℝ) := by
            rw [h2]
            simp [Complex.mul_re]
          rw [h3] at hz
          have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
          nlinarith
        exact hd.comp z ((differentiableAt_id.add_const a).div_const 2)
      have := hπ.mul hΓ
      refine this.congr ?_
      filter_upwards with z
      simp [Complex.Gammaℝ_def]
    · exact Complex.Gammaℝ_ne_zero_of_re_pos ha
  rcases χ.even_or_odd with he | ho
  · have h := key 0 (by simpa using h0)
    refine ⟨?_, ?_⟩
    · refine h.1.congr ?_
      filter_upwards with z
      simp [he.gammaFactor_def]
    · simpa [he.gammaFactor_def] using h.2
  · have h := key 1 (by simp only [Complex.add_re, Complex.one_re]; linarith)
    refine ⟨?_, ?_⟩
    · refine h.1.congr ?_
      filter_upwards with z
      simp [ho.gammaFactor_def]
    · simpa [ho.gammaFactor_def] using h.2

/-- `Λ = γ·L` on the right half plane (`q > 1`), as an eventual equality near strip points. -/
lemma completed_eq_gamma_mul_L (hq : 1 < q) {w : ℂ} (h0 : 0 < w.re) :
    completedLFunction χ =ᶠ[nhds w] gammaFactor χ * χ.LFunction := by
  have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  filter_upwards [hopen.mem_nhds h0] with z hz
  have hγ : gammaFactor χ z ≠ 0 := by
    rcases χ.even_or_odd with he | ho
    · simpa [he.gammaFactor_def] using Complex.Gammaℝ_ne_zero_of_re_pos hz
    · have h1 : 0 < (z + 1).re := by
        simp only [Complex.add_re, Complex.one_re]
        linarith [hz]
      simpa [ho.gammaFactor_def] using Complex.Gammaℝ_ne_zero_of_re_pos h1
  have hL := LFunction_eq_completed_div_gammaFactor χ z (Or.inr (by omega : q ≠ 1))
  show completedLFunction χ z = gammaFactor χ z * χ.LFunction z
  rw [hL]
  field_simp

lemma natCast_q_ne_zero : (q : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne q

lemma qpow_ne_zero (s : ℂ) : (q : ℂ) ^ (s / 2) ≠ 0 := by
  intro h
  exact natCast_q_ne_zero (q := q) ((cpow_eq_zero_iff _ _).mp h).1

lemma differentiable_qpow : Differentiable ℂ (fun s : ℂ => (q : ℂ) ^ (s / 2)) := fun _ =>
  ((differentiableAt_id.div_const 2).const_cpow (Or.inl natCast_q_ne_zero))

lemma differentiable_completed (hχ1 : χ ≠ 1) : Differentiable ℂ (completed χ) :=
  differentiable_qpow.mul (differentiable_completedLFunction hχ1)

lemma completed_eq_zero_iff' (s : ℂ) : completed χ s = 0 ↔ completedLFunction χ s = 0 := by
  unfold completed
  rw [mul_eq_zero]
  simp only [qpow_ne_zero s, false_or]

def nontrivial (χ : DirichletCharacter ℂ q) (s : ℂ) : Prop :=
  χ.LFunction s=0 ∧ 0<s.re ∧ s.re<1

lemma completedLFunction_eq_zero_iff_of_re_pos (hq : 1 < q) {s : ℂ} (hs : 0 < s.re) :
    completedLFunction χ s = 0 ↔ χ.LFunction s = 0 := by
  have h := (completed_eq_gamma_mul_L (χ := χ) hq hs).eq_of_nhds
  obtain ⟨_, hγ⟩ := gammaFactor_analyticAt (χ := χ) hs
  rw [h, Pi.mul_apply, mul_eq_zero]
  simp [hγ]

lemma completedLFunction_ne_zero_of_one_le_re (hq : 1 < q) (hχ1 : χ ≠ 1) {s : ℂ} (hs : 1 ≤ s.re) :
    completedLFunction χ s ≠ 0 := by
  rw [Ne, completedLFunction_eq_zero_iff_of_re_pos hq (by linarith)]
  exact LFunction_ne_zero_of_one_le_re χ (Or.inl hχ1) hs

lemma completedLFunction_ne_zero_of_re_nonpos (hq : 1 < q) (hprim : χ.IsPrimitive) {s : ℂ}
    (hs : s.re ≤ 0) : completedLFunction χ s ≠ 0 := by
  have hχ1 := ne_one_of_primitive hq hprim
  have e : s = 1 - (1 - s) := by ring
  rw [e, hprim.completedLFunction_one_sub (1 - s)]
  refine mul_ne_zero (mul_ne_zero ?_ (DirichletCharacter.rootNumber_ne_zero hprim)) ?_
  · intro h
    exact natCast_q_ne_zero (q := q) ((cpow_eq_zero_iff _ _).mp h).1
  · exact completedLFunction_ne_zero_of_one_le_re (χ := χ⁻¹) hq (inv_ne_one.mpr hχ1)
      (by simp; linarith)

/-- The zeros of Λ(·,χ) are exactly the nontrivial zeros of L(·,χ) (primitive χ mod q > 1). -/
lemma completedLFunction_eq_zero_iff (hq : 1 < q) (hprim : χ.IsPrimitive) {s : ℂ} :
    completedLFunction χ s = 0 ↔ nontrivial χ s := by
  have hχ1 := ne_one_of_primitive hq hprim
  constructor
  · intro h
    have h1 : 0 < s.re := by
      by_contra hle
      exact completedLFunction_ne_zero_of_re_nonpos hq hprim (not_lt.mp hle) h
    have h2 : s.re < 1 := by
      by_contra hle
      exact completedLFunction_ne_zero_of_one_le_re hq hχ1 (not_lt.mp hle) h
    exact ⟨(completedLFunction_eq_zero_iff_of_re_pos hq h1).mp h, h1, h2⟩
  · rintro ⟨hz, h1, _⟩
    exact (completedLFunction_eq_zero_iff_of_re_pos hq h1).mpr hz

lemma completed_eq_zero_iff (hq : 1 < q) (hprim : χ.IsPrimitive) {s : ℂ} :
    completed χ s = 0 ↔ nontrivial χ s := by
  rw [completed_eq_zero_iff', completedLFunction_eq_zero_iff hq hprim]

/-- On Re ρ > 0 the analytic order of Λ(·,χ) equals analyticOrderNatAt χ.LFunction ρ. -/
lemma analyticOrderNatAt_completedLFunction (hq : 1 < q) (hχ1 : χ ≠ 1) {ρ : ℂ} (h : 0 < ρ.re) :
    analyticOrderNatAt (completedLFunction χ) ρ = analyticOrderNatAt χ.LFunction ρ := by
  have hev := completed_eq_gamma_mul_L (χ := χ) hq h
  obtain ⟨hγan, hγ0⟩ := gammaFactor_analyticAt (χ := χ) h
  have hLan : AnalyticAt ℂ χ.LFunction ρ := (differentiable_LFunction hχ1).analyticAt ρ
  unfold analyticOrderNatAt
  rw [analyticOrderAt_congr hev, analyticOrderAt_mul hγan hLan,
    hγan.analyticOrderAt_eq_zero.mpr hγ0, zero_add]

/-- On Re ρ > 0 the analytic order of Λ_sym(·,χ) equals analyticOrderNatAt χ.LFunction ρ. -/
lemma analyticOrderNatAt_completed (hq : 1 < q) (hχ1 : χ ≠ 1) {ρ : ℂ} (h : 0 < ρ.re) :
    analyticOrderNatAt (completed χ) ρ = analyticOrderNatAt χ.LFunction ρ := by
  have hqan : AnalyticAt ℂ (fun s : ℂ => (q : ℂ) ^ (s / 2)) ρ := differentiable_qpow.analyticAt ρ
  have hΛan : AnalyticAt ℂ (completedLFunction χ) ρ :=
    (differentiable_completedLFunction hχ1).analyticAt ρ
  have hmul : completed χ = (fun s : ℂ => (q : ℂ) ^ (s / 2)) * completedLFunction χ := rfl
  rw [← analyticOrderNatAt_completedLFunction hq hχ1 h]
  unfold analyticOrderNatAt
  rw [hmul, analyticOrderAt_mul hqan hΛan, hqan.analyticOrderAt_eq_zero.mpr (qpow_ne_zero ρ),
    zero_add]

end W5Formula.ResidueSource
