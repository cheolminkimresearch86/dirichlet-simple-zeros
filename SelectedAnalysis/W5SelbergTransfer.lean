module

public import SelectedAnalysis.W5SelbergEstimate
public import SelectedAnalysis.W4ComponentInputs
public import SelectedAnalysis.W4EndpointInputs

public section

set_option backward.isDefEq.respectTransparency false

noncomputable section
open Set Filter MeasureTheory W2Coeff W2Window W3Log SelectedEnergy.Analytic
open scoped Topology BigOperators
namespace W5Selberg

theorem component_mean_of_unitCount_chs {q J : ℕ} [NeZero q] (d : Family q J) (grh : ComponentGRH d)
    (j : Fin J) {C : ℝ} (hC : 0≤C) (hcnt : W3ZeroShell.UnitCount (W3ZeroShell.mass d j) C)
    (hs : ChsIdentity d j) :
    ∃ B : ℝ, ∀ᶠ T : ℝ in atTop,
      (∫ v, |lineLog (d.χ j) (1/2+1/Real.log (X T)) T v-selbergPoly (d.χ j) T v| ∂mu T) ≤
        B*(Real.log T/Real.log (X T)) := by
  have sm := summable_mass_inv_sq d grh j hC hcnt
  let D := 36*invTotal d j+3
  have dp : 0≤D := by
    have h : 0 ≤ invTotal d j := tsum_nonneg (invMass_nonneg d j)
    dsimp [D]
    linarith
  refine ⟨42*Real.pi*C+D,?_⟩
  filter_upwards [log_pointwise d grh j hs sm,eventually_ge_atTop (3:ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop 1,
    (Real.tendsto_log_atTop.comp W2Scales.X_atTop).eventually_ge_atTop 1] with T hp hT hlog hx
  let l := Real.log (X T)
  let h := 1/l
  change 1≤l at hx
  have hl : 0<l := by linarith
  have ht : 1<T := by linarith
  have hr : 0<T := by linarith
  have hh : 0<h := one_div_pos.mpr hl
  have hc : 0<cT T := div_pos (Real.log_pos ht) (by positivity)
  let f := fun v => |lineLog (d.χ j) (1/2+h) T v-selbergPoly (d.χ j) T v|
  have rwmean : (∫ v, f v ∂mu T) = (∫ t in Ioc T (2*T), f (t*cT T))/T := by
    simpa only [div_mul_cancel₀ _ hc.ne'] using physical_mean ht (fun t => f (t*cT T))
  change (∫ v, f v ∂mu T) ≤ _
  rw [rwmean]
  let K := cauchyBank d j T h
  have cK : Continuous K := cauchyBank_cont d j T hh
  have hK := cauchyBank_window d j hC hcnt hT hh
  have cc : Continuous (fun t => (2*K t+D)/l^2) := (continuous_const.mul cK).add continuous_const |>.div_const _
  have mi : (∫ t in Ioc T (2*T), f (t*cT T)) ≤ ∫ t in Ioc T (2*T), (2*K t+D)/l^2 := by
    apply integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _) cc.integrableOn_Ioc
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with t ht'
    have e := hp (t*cT T) (by simpa only [mul_div_cancel_right₀ t hc.ne'] using ht')
    simp only [mul_div_cancel_right₀ _ hc.ne'] at e
    simpa only [f,K,D,l,h,add_assoc] using e
  have hb := div_le_div_of_nonneg_right mi hr.le
  apply hb.trans
  have iK : Integrable (fun t => 2*K t) (volume.restrict (Ioc T (2*T))) :=
    ((cK.const_mul 2).integrableOn_Ioc (μ:=volume) (a:=T) (b:=2*T)).integrable
  have iD : Integrable (fun _ : ℝ => D) (volume.restrict (Ioc T (2*T))) :=
    ((continuous_const (y:=D)).integrableOn_Ioc (μ:=volume) (a:=T) (b:=2*T)).integrable
  rw [integral_div,integral_add iK iD,integral_const_mul,setIntegral_const,
    Measure.real,Real.volume_Ioc,ENNReal.toReal_ofReal (by linarith : 0≤2*T-T),smul_eq_mul]
  change _ ≤ (42*Real.pi*C+D)*(Real.log T/l)
  have m := mul_le_mul_of_nonneg_left hK (by norm_num : (0:ℝ)≤2)
  change 2*(∫ t in Ioc T (2*T), K t) ≤ _ at m
  calc _ ≤ ((2*((21*C*T*Real.log T)*(Real.pi/h))+(2*T-T)*D)/l^2)/T :=
       div_le_div_of_nonneg_right (div_le_div_of_nonneg_right (add_le_add m le_rfl) (sq_nonneg _)) hr.le
       _ = (42*Real.pi*C)*(Real.log T/l)+D/l^2 := by dsimp [h]; field_simp [hr.ne',hl.ne']; ring
       _ ≤ _ := by
         have e : 1/l≤Real.log T := (one_div_le_one_div_of_le (by norm_num) hx).trans (by simpa using hlog)
         have v := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right e hl.le) dp
         calc _ ≤ (42*Real.pi*C)*(Real.log T/l)+D*(Real.log T/l) := by
                exact add_le_add le_rfl (le_trans (le_of_eq (by ring)) v)
              _ = _ := by ring

theorem component_mean_of_chs {q J : ℕ} [NeZero q] (d : Family q J) (grh : ComponentGRH d)
    (j : Fin J) (ef : W3ClassicalBridge.ExplicitFormula d j) (hs : ChsIdentity d j) :
    ∃ B : ℝ, ∀ᶠ T : ℝ in atTop,
      (∫ v, |lineLog (d.χ j) (1/2+1/Real.log (X T)) T v-selbergPoly (d.χ j) T v| ∂mu T) ≤
        B*(Real.log T/Real.log (X T)) := by
  obtain ⟨C,hC,hcnt⟩ := W3ClassicalBridge.count_from_explicit d grh j ef
  exact component_mean_of_unitCount_chs d grh j hC hcnt hs

/-- Alternative entry using the actual local count directly, independently of E. -/
theorem selbergInput_of_unitCount_chs
    (unit : ∀ (q J : ℕ) [NeZero q] (d : Family q J), ComponentGRH d → ∀ j,
      ∃ C : ℝ, 0≤C ∧ W3ZeroShell.UnitCount (W3ZeroShell.mass d j) C)
    (chs : ∀ (q J : ℕ) [NeZero q] (d : Family q J), ComponentGRH d → ∀ j, ChsIdentity d j) :
    W4End.SelbergInput := by
  intro q J _ d grh
  apply (W4ComponentInputs.selberg_iff d).mpr
  intro j
  obtain ⟨C,hC,hcnt⟩ := unit q J d grh j
  exact component_mean_of_unitCount_chs d grh j hC hcnt (chs q J d grh j)

/-- An independent proof of the short CHS identity, together with E already
used elsewhere in Work 4, would supply the entire Lselberg input. -/
theorem selbergInput_of_chs (E : W4End.FormulaInput)
    (chs : ∀ (q J : ℕ) [NeZero q] (d : Family q J), ComponentGRH d → ∀ j, ChsIdentity d j) :
    W4End.SelbergInput := by
  intro q J _ d grh
  apply (W4ComponentInputs.selberg_iff d).mpr
  exact fun j => component_mean_of_chs d grh j (E q J d grh j) (chs q J d grh j)

end W5Selberg
