module

public import SelectedAnalysis.W5ShiftCanonical

public section

noncomputable section
open Complex Set Filter
open scoped Topology ComplexConjugate
namespace W5Shift

private theorem atHeight_ne {t γ : ℝ} (ht : t ≠ γ) (h : ℝ) :
    atHeight (1/2) t + (h:ℂ) ≠ atHeight (1/2) γ := by
  intro e
  apply ht
  simpa [atHeight] using congrArg Complex.im e

private theorem rho_ne_zero (γ : ℝ) : atHeight (1/2) γ ≠ 0 := by
  intro e
  have := congrArg Complex.re e
  norm_num [atHeight] at this

/-- The real logarithms of the three single-factor norms have no branch ambiguity. -/
theorem balanced_factor_log (h t γ : ℝ) (ht : t ≠ γ) :
    let s := atHeight (1/2) t
    let r := atHeight (1/2) γ
    let E := fun z : ℂ => weierstrassFactor 1 (z/r)
    loss h (t-γ) = (Real.log ‖E (s+h)‖ + Real.log ‖E (s-h)‖ - 2*Real.log ‖E s‖)/2 := by
  let s := atHeight (1/2) t
  let r := atHeight (1/2) γ
  let E := fun z : ℂ => weierstrassFactor 1 (z/r)
  change loss h (t-γ) = (Real.log ‖E (s+h)‖ + Real.log ‖E (s-h)‖ - 2*Real.log ‖E s‖)/2
  have hr : r≠0 := rho_ne_zero γ
  have hs : s≠r := by simpa [s,r] using atHeight_ne ht 0
  have hn (z : ℂ) (hz : z≠r) : E z ≠ 0 :=
    (weierstrassFactor_div_ne_zero_iff (m:=1) (a:=r) (z:=z) hr).2 hz
  have ep := hn (s+h) (atHeight_ne ht h)
  have em := hn (s-h) (by simpa [s,r,sub_eq_add_neg] using atHeight_ne ht (-h))
  have ec := hn s hs
  have f := factor_symmetric r s h hr
  have e : E (s+h)*E (s-h) = ((1+(h/(t-γ))^2 : ℝ) : ℂ) * (E s)^2 := by
    rw [←ratio_on_line h t γ ht]
    show _ = (((s-r)^2-(h:ℂ)^2)/(s-r)^2) * (E s)^2
    field_simp [sub_ne_zero.mpr hs]
    simpa [E,mul_comm,mul_left_comm,mul_assoc] using f
  have leq := congrArg (fun z : ℂ => Real.log ‖z‖) e
  have hp : 0<1+(h/(t-γ))^2 := by positivity
  simp only [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp,
    Real.log_mul (norm_ne_zero_iff.mpr ep) (norm_ne_zero_iff.mpr em),
    Real.log_mul hp.ne' (pow_ne_zero _ (norm_ne_zero_iff.mpr ec)),
    Real.log_pow] at leq
  unfold loss
  linarith

/-- Genuine PNT+ canonical-product connection on any genus-one zero sequence.
All three products converge without a separate logarithmic-derivative summability input. -/
theorem general_log_hasSum {ι : Type*} (γ : ι → ℝ) (P : ℂ → ℂ) (t h : ℝ) (ht : ∀ n, t≠γ n)
    (prod : ∀ z, HasProd (fun n => weierstrassFactor 1 (z/atHeight (1/2) (γ n))) (P z))
    (nonzero : ∀ z, z ∉ range (fun n => atHeight (1/2) (γ n)) → P z ≠ 0) :
    let s := atHeight (1/2) t
    HasSum (fun n => loss h (t-γ n))
      ((Real.log ‖P (s+h)‖ + Real.log ‖P (s-h)‖ - 2*Real.log ‖P s‖)/2) := by
  let ρ := fun n => atHeight (1/2) (γ n)
  let s := atHeight (1/2) t
  let E := fun n (z:ℂ) => weierstrassFactor 1 (z/ρ n)
  have hn (n) : ρ n ≠ 0 := rho_ne_zero _
  have z0 (u : ℝ) : s+(u:ℂ) ∉ range ρ := by
    rintro ⟨n,he⟩
    exact atHeight_ne (ht n) u he.symm
  have ev (z : ℂ) (hz : z ∉ range ρ) :
      HasSum (fun n => Real.log ‖E n z‖) (Real.log ‖P z‖) := by
    have hh := prod z
    have nz := nonzero z hz
    have fe (i : ι) : E i z≠0 := (weierstrassFactor_div_ne_zero_iff (m:=1) (hn i)).2
      (fun e => hz ⟨i,e.symm⟩)
    change Tendsto (fun F : Finset ι => ∏ i ∈ F, E i z) atTop (𝓝 (P z)) at hh
    have lim := (Real.continuousAt_log (norm_ne_zero_iff.mpr nz)).tendsto.comp hh.norm
    change Tendsto (fun F : Finset ι => ∑ i ∈ F, Real.log ‖E i z‖) atTop (𝓝 _)
    convert lim using 1
    funext F
    simp only [Function.comp_apply,norm_prod]
    exact (Real.log_prod (fun i _ => norm_ne_zero_iff.mpr (fe i))).symm
  have hp := ev (s+h) (z0 h)
  have hm := ev (s-h) (by simpa [sub_eq_add_neg] using z0 (-h))
  have hc := ev s (by simpa using z0 0)
  have lim := ((hp.add hm).sub (hc.mul_left 2)).mul_right (1/2)
  change HasSum _ ((Real.log ‖P (s+h)‖ + Real.log ‖P (s-h)‖ - 2*Real.log ‖P s‖)/2)
  convert lim using 1
  · funext n
    simpa [s,ρ,E,div_eq_mul_inv] using balanced_factor_log h t (γ n) (ht n)
  · ring


theorem canonical_log_hasSum (γ : ℕ → ℝ) (t h : ℝ) (ht : ∀ n, t≠γ n)
    (hsum : Summable (fun n => ‖atHeight (1/2) (γ n)‖⁻¹ ^ (1+1))) :
    let s := atHeight (1/2) t
    let P := canonicalProduct 1 (fun n => atHeight (1/2) (γ n))
    HasSum (fun n => loss h (t-γ n))
      ((Real.log ‖P (s+h)‖ + Real.log ‖P (s-h)‖ - 2*Real.log ‖P s‖)/2) := by
  let ρ := fun n => atHeight (1/2) (γ n)
  have hn (n) : ρ n ≠ 0 := rho_ne_zero _
  exact general_log_hasSum γ _ t h ht
    (fun z => (hasProdLocallyUniformlyOn_canonicalProduct hsum hn).hasProd (mem_univ z))
    (fun _ hz => canonicalProduct_ne_zero hsum hn hz)

/-- The algebraic adapter to the actual component. Its factorization argument
is still open for that component. No shift, count, or mean bound is an argument. -/
theorem actual_general_log_hasSum {ι : Type*} {q J : ℕ} [NeZero q]
    (d : SelectedEnergy.Analytic.Family q J) (j : Fin J)
    (γ : ι → ℝ) (P : ℂ → ℂ) (A B : ℂ)
    (prod : ∀ z, HasProd (fun n => weierstrassFactor 1 (z/atHeight (1/2) (γ n))) (P z))
    (nonzero : ∀ z, z ∉ range (fun n => atHeight (1/2) (γ n)) → P z ≠ 0)
    (fac : ∀ z : ℂ, (d.χ j).completedLFunction z =
      Complex.exp (A*z+B) * P z)
    (t h : ℝ) (hh : 0<h) (ht : ∀ n, t≠γ n) :
    let C := (d.χ j).completedLFunction
    let s := atHeight (1/2) t
    HasSum (fun n => loss h (t-γ n))
      (Real.log ‖C (s+h)‖-Real.log ‖C s‖+(h/2)*Real.log (q:ℝ)) := by
  let C := (d.χ j).completedLFunction
  let s := atHeight (1/2) t
  let ρ := fun n => atHeight (1/2) (γ n)
  have p0 (u : ℝ) : P (s+(u:ℂ)) ≠ 0 := by
    apply nonzero
    rintro ⟨n,e⟩
    exact atHeight_ne (ht n) u e.symm
  have conv (u : ℝ) : Real.log ‖C (s+(u:ℂ))‖ =
      (A*(s+(u:ℂ))+B).re + Real.log ‖P (s+(u:ℂ))‖ := by
    change Real.log ‖(d.χ j).completedLFunction _‖ = _
    rw [fac,norm_mul,Real.log_mul (norm_ne_zero_iff.mpr (Complex.exp_ne_zero _))
      (norm_ne_zero_iff.mpr (p0 u)), Complex.norm_exp, Real.log_exp]
  have hs0 : Real.log ‖C s‖ = (A*s+B).re + Real.log ‖P s‖ := by simpa using conv 0
  have hsm : Real.log ‖C (s-h)‖ = (A*(s-h)+B).re + Real.log ‖P (s-h)‖ := by
    simpa [sub_eq_add_neg] using conv (-h)
  have height : (s+(h:ℂ)).re = 1/2+h := by simp [s,atHeight]
  have refpt : 1-conj (s+(h:ℂ)) = s-(h:ℂ) := by
    dsimp [s,atHeight]
    simp only [map_add,map_mul,map_div₀,map_one,map_ofNat,conj_I,conj_ofReal]
    push_cast
    ring
  have refl := completed_norm_reflect d j (z:=s+(h:ℂ)) (by rw [height]; linarith)
  rw [refpt,height,show (1/2+h:ℝ)-1/2=h by ring] at refl
  have hq : 0 < (q:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hC : C (s+h) ≠ 0 := by
    change (d.χ j).completedLFunction _ ≠ 0
    rw [fac]
    exact mul_ne_zero (Complex.exp_ne_zero _) (p0 _)
  have lf := congrArg Real.log refl
  change Real.log ‖C (s-h)‖ = Real.log ((q:ℝ)^h * ‖C (s+h)‖) at lf
  rw [Real.log_mul (Real.rpow_pos_of_pos hq h).ne' (norm_ne_zero_iff.mpr hC),
    Real.log_rpow hq] at lf
  have balance : (A*(s+(h:ℂ))+B).re + (A*(s-(h:ℂ))+B).re = 2*(A*s+B).re := by
    rw [←Complex.add_re,show (A*(s+(h:ℂ))+B)+(A*(s-(h:ℂ))+B) = (A*s+B)+(A*s+B) by ring,Complex.add_re]
    ring
  have e := general_log_hasSum γ P t h ht prod nonzero
  change HasSum _ ((Real.log ‖P (s+h)‖ + Real.log ‖P (s-h)‖ - 2*Real.log ‖P s‖)/2) at e
  change HasSum _ (Real.log ‖C (s+h)‖-Real.log ‖C s‖ + (h/2)*Real.log (q:ℝ))
  convert e using 1
  linarith only [lf,conv h,hsm,hs0,balance]

theorem actual_log_hasSum_of_factorization {q J : ℕ} [NeZero q]
    (d : SelectedEnergy.Analytic.Family q J) (j : Fin J)
    (γ : ℕ → ℝ) (A B : ℂ)
    (hsum : Summable (fun n => ‖atHeight (1/2) (γ n)‖⁻¹ ^ (1+1)))
    (fac : ∀ z : ℂ, (d.χ j).completedLFunction z =
      Complex.exp (A*z+B) * canonicalProduct 1 (fun n => atHeight (1/2) (γ n)) z)
    (t h : ℝ) (hh : 0<h) (ht : ∀ n, t≠γ n) :
    let C := (d.χ j).completedLFunction
    let s := atHeight (1/2) t
    HasSum (fun n => loss h (t-γ n))
      (Real.log ‖C (s+h)‖-Real.log ‖C s‖+(h/2)*Real.log (q:ℝ)) := by
  let ρ := fun n => atHeight (1/2) (γ n)
  have hn (n) : ρ n ≠ 0 := rho_ne_zero _
  exact actual_general_log_hasSum d j γ _ A B
    (fun z => (hasProdLocallyUniformlyOn_canonicalProduct hsum hn).hasProd (mem_univ z))
    (fun _ hz => canonicalProduct_ne_zero hsum hn hz) fac t h hh ht

end W5Shift
