module

public import SelectedAnalysis.W2Blocks
public import Mathlib.NumberTheory.MulChar.Lemmas
public import Mathlib.NumberTheory.LSeries.Nonvanishing
public import Mathlib.Analysis.Calculus.Deriv.Slope

@[expose] public section
set_option backward.isDefEq.respectTransparency false


noncomputable section
open Filter Topology Set Complex DirichletCharacter SelectedAnalysis SelectedEnergy.Analytic
open scoped ComplexConjugate
namespace W2Completion
variable {q J : ℕ} [NeZero q]

private theorem reflect_analytic {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
    Differentiable ℂ (fun z => conj (f (conj z))) := by
  intro z
  apply HasDerivAt.differentiableAt (f':=conj (deriv f (conj z)))
  rw [hasDerivAt_iff_tendsto_slope]
  have h : Tendsto (conj : ℂ → ℂ) (𝓝[≠] z) (𝓝[≠] (conj z)) :=
    tendsto_nhdsWithin_iff.mpr ⟨continuous_conj.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall (fun _ hn eq => hn ((starRingEnd ℂ).injective eq))⟩
  have e := continuous_conj.continuousAt.tendsto.comp (((hasDerivAt_iff_tendsto_slope.mp (hf (conj z)).hasDerivAt)).comp h)
  simpa [slope_fun_def_field, Function.comp_def] using e

theorem L_conjugation (χ : DirichletCharacter ℂ q) (hχ : χ≠1) (z : ℂ) :
    (χ⁻¹).LFunction (conj z) = conj (χ.LFunction z) := by
  have hp : Differentiable ℂ (fun s => conj ((χ⁻¹).LFunction (conj s))) :=
    reflect_analytic (differentiable_LFunction (inv_ne_one.mpr hχ))
  have same : Set.EqOn (χ.LFunction) (fun s => conj ((χ⁻¹).LFunction (conj s))) Set.univ := by
    apply AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (fun s _ => (differentiable_LFunction hχ).analyticAt s)
      (fun s _ => hp.analyticAt s) isPreconnected_univ (Set.mem_univ (2:ℂ))
    filter_upwards [(continuous_re.isOpen_preimage (Set.Ioi (1:ℝ)) isOpen_Ioi).mem_nhds
      (show (1:ℝ) < (2:ℂ).re by norm_num)] with s hs
    rw [LFunction_eq_LSeries _ hs,LFunction_eq_LSeries _ (by simpa using hs)]
    unfold LSeries
    rw [conj_tsum]
    apply tsum_congr
    intro n
    by_cases hn : n=0
    · simp [LSeries.term,hn]
    simp only [LSeries.term,if_neg hn,map_div₀]
    rw [← MulChar.star_apply', Complex.star_def,conj_conj, ←conj_cpow _ _ (by simpa using Real.pi_ne_zero.symm)]
    simp
  have eq := same (Set.mem_univ z)
  simpa using congrArg conj eq.symm

private theorem gamma_conj (z : ℂ) : Gammaℝ (conj z) = conj (Gammaℝ z) := by
  rw [Gammaℝ_def,Gammaℝ_def,map_mul,←Gamma_conj]
  congr 1
  · have e := Complex.conj_cpow ((Real.pi:ℝ):ℂ) (-conj z / 2)
      (by rw [arg_ofReal_of_nonneg Real.pi_pos.le]; exact Real.pi_ne_zero.symm)
    simpa [map_ofNat] using e
  · simp [map_ofNat]

private theorem inv_even_iff (χ : DirichletCharacter ℂ q) : χ⁻¹.Even ↔ χ.Even := by
  change (χ⁻¹) (-1) = 1 ↔ χ (-1) = 1
  rw [←MulChar.star_apply', Complex.star_def]
  simpa only [map_one] using ((starRingEnd ℂ).injective.eq_iff (a:=χ (-1)) (b:=1))

theorem gammaFactor_reflect (χ : DirichletCharacter ℂ q) (z : ℂ) :
    χ⁻¹.gammaFactor (conj z) = conj (χ.gammaFactor z) := by
  classical
  simp only [gammaFactor,inv_even_iff]
  split_ifs
  · exact gamma_conj _
  · simpa only [map_add,map_one] using gamma_conj (z+1)

private theorem crit_re (t : ℝ) : (crit t).re = 1/2 := by simp [crit]
private theorem crit_nonzero (t : ℝ) : crit t ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  rw [crit_re] at this
  norm_num at this

theorem gamma_factor_nonzero (χ : DirichletCharacter ℂ q) (t : ℝ) : χ.gammaFactor (crit t) ≠ 0 := by
  classical
  unfold gammaFactor
  split_ifs <;> apply Gammaℝ_ne_zero_of_re_pos <;> norm_num [crit_re]

theorem gamma_factor_analytic (χ : DirichletCharacter ℂ q) (t : ℝ) :
    AnalyticAt ℝ (fun u => χ.gammaFactor (crit u)) t := by
  classical
  have localGamma {f : ℝ → ℂ} (hf : AnalyticAt ℝ f t) (hp : 0 < (f t).re) :
      AnalyticAt ℝ (fun u => Gammaℝ (f u)) t := by
    have hg := ((differentiable_Gammaℝ_inv.analyticAt (f t)).restrictScalars.comp hf).inv
      (inv_ne_zero (Gammaℝ_ne_zero_of_re_pos hp))
    change AnalyticAt ℝ (fun u => ((Gammaℝ (f u))⁻¹)⁻¹) t at hg
    simpa using hg
  by_cases he : χ.Even
  · simp only [he.gammaFactor_def]; exact localGamma (analytic_crit t) (by norm_num [crit_re])
  · simp only [gammaFactor,if_neg he]
    exact localGamma ((analytic_crit t).add analyticAt_const) (by norm_num [crit_re])

def anchor (d : Family q J) : Fin J := ⟨0, d.allowed_size⟩
def unit (φ : ℝ) : ℂ := Complex.exp ((φ:ℂ)*Complex.I)
def u (q : ℕ) (t : ℝ) := unit (t * Real.log q / 2)
def common (d : Family q J) (t : ℝ) := u q t * (d.χ (anchor d)).gammaFactor (crit t)

theorem common_gamma (d : Family q J) (j : Fin J) (z : ℂ) :
    (d.χ (anchor d)).gammaFactor z = (d.χ j).gammaFactor z := by
  rcases d.sameParity with h|h
  · rw [(h _).gammaFactor_def,(h _).gammaFactor_def]
  · rw [(h _).gammaFactor_def,(h _).gammaFactor_def]

theorem common_analytic (d : Family q J) (t : ℝ) : AnalyticAt ℝ (common d) t := by
  have ht : AnalyticAt ℝ (fun t:ℝ => (t:ℂ) * ((Real.log q:ℝ):ℂ) / 2 * Complex.I) t :=
    (((Complex.ofRealCLM.analyticAt t).mul analyticAt_const).mul analyticAt_const).mul analyticAt_const
  have hu := ((Complex.differentiable_exp.analyticAt _).restrictScalars.comp ht)
  have e := hu.mul (gamma_factor_analytic (d.χ (anchor d)) t)
  change AnalyticAt ℝ (fun y => unit (y * Real.log q / 2) * _) t
  change AnalyticAt ℝ (fun y : ℝ => cexp ((y:ℂ) * ((Real.log q:ℝ):ℂ) / 2 * I) * (d.χ (anchor d)).gammaFactor (crit y)) t at e
  simpa only [unit,Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_ofNat] using e

theorem common_ne_zero (d : Family q J) (t : ℝ) : common d t ≠ 0 :=
  mul_ne_zero (Complex.exp_ne_zero _) (gamma_factor_nonzero _ t)

theorem completed_on_crit (χ : DirichletCharacter ℂ q) (t : ℝ) :
    χ.completedLFunction (crit t) = χ.gammaFactor (crit t) * χ.LFunction (crit t) := by
  rw [LFunction_eq_completed_div_gammaFactor _ _ (Or.inl (crit_nonzero _))]
  field_simp [gamma_factor_nonzero χ t]

private theorem conj_crit (t : ℝ) : conj (crit t) = crit (-t) := by
  simp [crit,map_ofNat]

private theorem inverse_completed (χ : DirichletCharacter ℂ q) (hχ : χ≠1) (t : ℝ) :
    (χ⁻¹).completedLFunction (conj (crit t)) = conj (χ.completedLFunction (crit t)) := by
  rw [conj_crit,completed_on_crit,←conj_crit,gammaFactor_reflect,L_conjugation _ hχ,completed_on_crit,map_mul]

theorem unit_conj (φ : ℝ) : conj (unit φ) = (unit φ)⁻¹ := by
  unfold unit
  rw [←exp_conj, ←exp_neg]
  simp [mul_neg]

private theorem arch_power (t : ℝ) :
    ((q:ℂ) ^ (conj (crit t) - 1/2) : ℂ) = ((u q t)⁻¹)^2 := by
  rw [cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne q)),←natCast_log]
  unfold u unit
  rw [←exp_neg, pow_two, ←exp_add]
  congr 1
  simp only [crit,map_add,map_mul, map_div₀, map_one,map_ofNat,conj_ofReal,conj_I,
    Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_ofNat]
  ring

theorem functional_on_line {χ : DirichletCharacter ℂ q} (hp : χ.IsPrimitive) (hn : χ≠1) (t : ℝ) :
    χ.completedLFunction (crit t) =
      (u q t)⁻¹^2 * χ.rootNumber * conj (χ.completedLFunction (crit t)) := by
  have e := hp.completedLFunction_one_sub (conj (crit t))
  rw [inverse_completed χ hn, arch_power] at e
  have z : 1-conj (crit t) = crit t := by simp [crit,map_ofNat]; ring
  rwa [z] at e

private theorem root_from_angle (d : Family q J) (j : Fin J) :
    (d.χ j).rootNumber = (unit (d.θ j))⁻¹^2 := by
  have h := congrArg conj (d.phase_compatible j)
  change conj (unit (d.θ j)^2) = conj (conj _) at h
  simpa only [map_pow,unit_conj,conj_conj] using h.symm

theorem component_real (d : Family q J) (j : Fin J) (t : ℝ) :
    conj (common d t * SelectedAnalysis.V3Finite.component d j (crit t)) =
      common d t * SelectedAnalysis.V3Finite.component d j (crit t) := by
  let F := (d.χ j).completedLFunction (crit t)
  have eq : common d t * SelectedAnalysis.V3Finite.component d j (crit t) =
      (d.b j : ℂ) * unit (d.θ j) * u q t * F := by
    unfold common SelectedAnalysis.V3Finite.component F
    rw [common_gamma d j,completed_on_crit]
    unfold unit u
    ring
  rw [eq,map_mul,map_mul,map_mul,conj_ofReal,unit_conj,show conj (u q t) = _ from unit_conj _]
  have e : F = (u q t)⁻¹^2 * (unit (d.θ j))⁻¹^2 * conj F := by
    rw [← root_from_angle]
    exact functional_on_line (d.primitive j) (d.nonprincipal j) t
  have hU : u q t ≠ 0 := exp_ne_zero _
  have hθ : unit (d.θ j) ≠ 0 := exp_ne_zero _
  calc _ = (d.b j : ℂ) * unit (d.θ j) * u q t * ((u q t)⁻¹^2 * (unit (d.θ j))⁻¹^2 * conj F) := by
         have alg (b v w A : ℂ) (hv : v ≠ 0) (hw : w ≠ 0) :
             b * v⁻¹ * w⁻¹ * A = b*v*w*(w⁻¹^2*v⁻¹^2*A) := by field_simp <;> ring
         exact alg _ _ _ _ hθ hU
       _ = _ := by rw [←e]

theorem family_real_phase (d : Family q J) (t : ℝ) :
   ((SelectedAnalysis.V3Finite.realForm (common d) (familySum d) t : ℝ) : ℂ) =
      common d t * familySum d (crit t) := by
  apply Complex.conj_eq_iff_re.mp
  unfold familySum
  rw [Finset.mul_sum,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  exact component_real d j t

open W2Blocks SelectedEnergy.Finite SelectedAnalysis.V3Finite

private theorem component_nonzero_factor (d : Family q J) (j : Fin J) :
    (d.b j : ℂ) * Complex.exp ((d.θ j : ℂ)*I) ≠ 0 :=
  mul_ne_zero (Complex.ofReal_ne_zero.mpr (d.coeff_ne_zero j)) (exp_ne_zero _)

theorem component_order (d : Family q J) (j : Fin J) (z : ℂ) :
    (component_analytic d j z).order = ((differentiable_LFunction (d.nonprincipal j)).analyticAt z).order := by
  have hf := (differentiable_LFunction (d.nonprincipal j)).analyticAt z
  have hc : AnalyticAt ℂ (fun _ : ℂ => (d.b j : ℂ) * Complex.exp ((d.θ j : ℂ) * I)) z := analyticAt_const
  exact (hc.order_mul hf).trans (by rw [hc.order_eq_zero_iff.mpr (component_nonzero_factor d j), zero_add])

theorem carrier_order (d : Family q J) (j : Fin J) (t : ℝ) :
    (form_analytic _ _ t (common_analytic d t) (component_analytic d j _)).order =
      ((differentiable_LFunction (d.nonprincipal j)).analyticAt (crit t)).order := by
  apply Eq.trans _ (component_order d j (crit t))
  apply critical_order _ _ (common_analytic d t) (common_ne_zero d t)
    (Eventually.of_forall (fun u => Complex.conj_eq_iff_re.mp (component_real d j u)))
  let h : AnalyticOnNhd ℂ (component d j) Set.univ := fun z _ => component_analytic d j z
  apply h.analyticOrderAt_ne_top_of_isPreconnected isPreconnected_univ (Set.mem_univ 2) (Set.mem_univ _)
  have hz : component d j 2 ≠ 0 := mul_ne_zero (component_nonzero_factor d j)
    (LFunction_ne_zero_of_one_le_re _ (.inl (d.nonprincipal j)) (by norm_num))
  rw [(h 2 (Set.mem_univ 2)).analyticOrderAt_eq_zero.mpr hz]
  exact ENat.zero_ne_top

theorem endpoint_dominance (d : Family q J) (j : Fin J) (t : ℝ)
    (major : (∑ h ∈ Finset.univ.erase j, ‖component d h (crit t)‖) < ‖component d j (crit t)‖) :
    |realForm (common d) (familySum d) t - realForm (common d) (component d j) t| <
      |realForm (common d) (component d j) t| := by
  have sumrest : familySum d (crit t) - component d j (crit t) =
      ∑ h ∈ Finset.univ.erase j, component d h (crit t) := by
    change (∑ h, component d h (crit t)) - _ = _
    rw [←Finset.sum_erase_add _ _ (Finset.mem_univ j),add_sub_cancel_right]
  have hb := (norm_sum_le _ _).trans_lt major
  rw [←sumrest] at hb
  have restr := Complex.conj_eq_iff_re.mp (component_real d j t)
  change ((realForm (common d) (component d j) t : ℝ):ℂ) = _ at restr
  calc
    _ = ‖common d t * (familySum d (crit t)-component d j (crit t))‖ := by
      rw [mul_sub,←family_real_phase d,←restr,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    _ < ‖common d t * component d j (crit t)‖ := by
      rw [norm_mul,norm_mul]; exact mul_lt_mul_of_pos_left hb (norm_pos_iff.mpr (common_ne_zero d t))
    _ = _ := by rw [←restr,Complex.norm_real,Real.norm_eq_abs]

/-- The actual common completion discharges all three phase-factor hypotheses
of the V3 finite dyadic bridge. Bracket geometry, actual carrier root lists
and strict dominance at endpoints remain explicit obligations. -/
theorem dyadic_with_completion {q J : ℕ} [NeZero q] (d : Family q J) (T : ℝ) (hT : 0≤T)
    (bs : Layout) (ord : ℕ → ℕ → ℝ) (winner : ℕ → Fin J)
    (k : ℝ → ℝ) (hz : k 0=1) (hn : ∀ t, 0≤k t)
    (hc : Continuous k)
    (small : SelectedEnergy.RealTransfer.gaps (fun b r => W2Coeff.cT T * ord b r) (tau T) 0 bs)
    (a b : Fin (internal bs) → ℝ) (hab : ∀ i, a i < b i)
    (range : ∀ i, T≤a i ∧ b i≤2*T)
    (sep : Pairwise fun i j => Disjoint (Ioo (a i) (b i)) (Ioo (a j) (b j)))
    (listed : ∀ i, ∀ z ∈ clusterZeros bs ord i, z ∈ Ioo (a i) (b i))
    (complete : ∀ i t, t ∈ Ioo (a i) (b i) →
      ((differentiable_LFunction (d.nonprincipal (winner (tag bs i).block))).analyticAt (crit t)).order =
        (CarrierParity.multiplicity t (clusterZeros bs ord i) : ℕ∞))
    (dom : ∀ i, ∀ t ∈ ({a i,b i} : Set ℝ),
      (∑ h ∈ Finset.univ.erase (winner (tag bs i).block), ‖component d h (crit t)‖) <
        ‖component d (winner (tag bs i).block) (crit t)‖) :
    2*(n bs:ℝ) - SelectedEnergy.RealTransfer.energy
      (fun b i j => k (W2Coeff.cT T * ord b i - W2Coeff.cT T * ord b j)) 0 bs -
      2*(bs.length:ℝ) - 2*(P bs:ℝ)*kernelErr k (tau T) ≤ (oddCount d (2*T):ℝ) - (oddCount d T:ℝ) := by
  exact dyadic_family_transfer d T hT bs ord winner k hz hn hc small
    (common d) (common_analytic d) (common_ne_zero d) (family_real_phase d)
    a b hab range sep listed
    (fun i t ht => (carrier_order d _ t).trans (complete i t ht))
    (fun i t ht => endpoint_dominance d _ t (dom i t ht))

end W2Completion
