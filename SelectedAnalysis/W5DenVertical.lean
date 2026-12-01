module

public import SelectedAnalysis.W5DenAnchor

@[expose] public section

noncomputable section
open Filter Topology Set Complex DirichletCharacter SelectedEnergy.Analytic W2FixedStrip
open scoped ComplexConjugate Classical
namespace W5Den
variable {q J : ℕ} [NeZero q]

def conductorFactor (q : ℕ) (s : ℂ) := Complex.exp (((Real.log q : ℝ):ℂ)*s/2)

def factor (d : Family q J) (s : ℂ) :=
  conductorFactor q s * (d.χ (W2Completion.anchor d)).gammaFactor s

def completed (d : Family q J) (s : ℂ) := factor d s * familySum d s

theorem gamma_nonreal (χ : DirichletCharacter ℂ q) (s : ℂ) (h : s.im ≠ 0) :
    χ.gammaFactor s ≠ 0 := by
  have hn (w : ℂ) (hw : w.im≠0) : Gammaℝ w ≠ 0 := by
    rw [Ne, Gammaℝ_eq_zero_iff]
    rintro ⟨n, rfl⟩
    simp at hw
  unfold gammaFactor
  split_ifs
  · exact hn s h
  · exact hn (s+1) (by simpa using h)

theorem factor_nonreal {d : Family q J} {s : ℂ} (hs : s.im ≠ 0) : factor d s ≠ 0 :=
  mul_ne_zero (Complex.exp_ne_zero _) (gamma_nonreal _ _ hs)

theorem factor_analytic (d : Family q J) {s : ℂ} (hs : s.im ≠ 0) :
    AnalyticAt ℂ (factor d) s := by
  have hE : AnalyticAt ℂ (conductorFactor q) s := by
    have h : AnalyticAt ℂ (fun z : ℂ => ((Real.log q : ℝ):ℂ)*z*(2:ℂ)⁻¹) s :=
      (analyticAt_const.mul analyticAt_id).mul analyticAt_const
    unfold conductorFactor
    simp_rw [div_eq_mul_inv]
    simpa only [Function.comp_def] using
      (Complex.differentiable_exp.analyticAt _).comp h
  have hg (z : ℂ) (hn : Gammaℝ z ≠ 0) : AnalyticAt ℂ Gammaℝ z := by
    have h := (differentiable_Gammaℝ_inv.analyticAt z).inv (inv_ne_zero hn)
    change AnalyticAt ℂ (fun t => ((Gammaℝ t)⁻¹)⁻¹) z at h
    simpa only [inv_inv] using h
  let χ := d.χ (W2Completion.anchor d)
  have hn := gamma_nonreal χ s hs
  apply hE.mul
  change AnalyticAt ℂ (fun t => χ.gammaFactor t) s
  by_cases he : χ.Even
  · simp only [he.gammaFactor_def] at hn ⊢
    exact hg s hn
  · simp only [gammaFactor,if_neg he] at hn ⊢
    have hplus : AnalyticAt ℂ (fun t : ℂ => t+1) s := analyticAt_id.add analyticAt_const
    exact AnalyticAt.comp (g:=Gammaℝ) (f:=fun t : ℂ => t+1) (x:=s) (hg (s+1) hn) hplus

/-- Multiplication by the common completion preserves every actual zero order
in the upper rectangle, not just the support of the zero set. -/
theorem order_completed (d : Family q J) {s : ℂ} (hs : s.im ≠ 0) :
    analyticOrderAt (completed d) s = analyticOrderAt (familySum d) s := by
  have hf := factor_analytic d hs
  have hz := hf.order_eq_zero_iff.mpr (factor_nonreal hs)
  change (hf.mul (analytic_familySum d s)).order = _
  exact (hf.order_mul (analytic_familySum d s)).trans (by simp only [hz,zero_add])

theorem completed_eq_zero_iff (d : Family q J) {s : ℂ} (hs : s.im ≠ 0) :
    completed d s = 0 ↔ familySum d s = 0 := by
  simp [completed,factor_nonreal (d:=d) hs]

theorem reflected (d : Family q J) {z : ℂ} (hz : z.im ≠ 0) :
    completed d (1-conj z) = conj (completed d z) := by
  let χ := d.χ (W2Completion.anchor d)
  change conductorFactor q (1-conj z) * χ.gammaFactor (1-conj z) * familySum d (1-conj z) =
    conj (conductorFactor q z * χ.gammaFactor z * familySum d z)
  rw [mul_assoc,W2FixedStrip.reflection d z hz,←mul_assoc]

  have e : conductorFactor q (1-conj z) * (q:ℂ)^(conj z-1/2) =
      conj (conductorFactor q z) := by
    rw [conductorFactor,conductorFactor,cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne q)),
      ←natCast_log,←exp_add,←exp_conj]
    congr 1
    simp only [map_div₀,map_mul,map_ofNat,conj_ofReal]
    ring
  rw [e]
  simp only [map_mul,mul_assoc,χ]

/-- Negative orientation on the left edge cancels the conjugation sign
of its phase. Both vertical contributions equal the right one. -/
theorem vertical_lift (d : Family q J) {R A B : ℝ} (hA : 0<A)
    (φ : ℝ → ℝ) (ρ : ℝ → ℝ)
    (h : ∀ t ∈ Icc A B, completed d ((R:ℂ)+(t:ℂ)*I) =
      (ρ t:ℂ)*Complex.exp ((φ t:ℂ)*I)) :
    ∀ t ∈ Icc A B, completed d (((1-R:ℝ):ℂ)+(t:ℂ)*I) =
      (ρ t:ℂ)*Complex.exp ((-(φ t):ℂ)*I) := by
  intro t ht
  have him : (((R:ℂ)+(t:ℂ)*I):ℂ).im ≠ 0 := by simpa using (hA.trans_le ht.1).ne'
  have e : 1-conj ((R:ℂ)+(t:ℂ)*I) = ((1-R:ℝ):ℂ)+(t:ℂ)*I := by
    simp [map_mul]; ring
  rw [←e,reflected d him,h t ht,map_mul,conj_ofReal,←exp_conj,map_mul,conj_ofReal,conj_I]
  congr 2
  ring

end W5Den
