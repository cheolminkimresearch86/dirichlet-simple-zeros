module

public import SelectedAnalysis.W2A6
public import SelectedAnalysis.W2Blocks
public import Mathlib.NumberTheory.LSeries.Nonvanishing
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.MeasureTheory.Measure.Real

@[expose] public section

noncomputable section
open scoped BigOperators Topology
open Filter Set MeasureTheory SelectedEnergy.Analytic W2Coeff SelectedAnalysis
namespace W2Selection

def V (T : ℝ) := cT T*T
def omega (T : ℝ) := Ioc (V T) (2*V T)
def eps (T : ℝ) := W T ^ (-(1/16:ℝ))
def point (T v : ℝ) := crit (v / cT T)
def proxy {q : ℕ} (χ : DirichletCharacter ℂ q) (T : ℝ) := shortU χ T (X T) (W2A6.N T)
def logError {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T v : ℝ) :=
  |Real.sqrt (2/W T) * Real.log ‖χ.LFunction (point T v)‖ - proxy χ T v|

def zeros {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T : ℝ) : Set ℝ :=
  {v | v ∈ omega T ∧ χ.LFunction (point T v) = 0}

def bad {q J : ℕ} [NeZero q] (d : Family q J) (T : ℝ) : Set ℝ :=
  ⋃ j, ({v | eps T < logError (d.χ j) T v} ∩ omega T) ∪ zeros (d.χ j) T

private theorem point_cont (T : ℝ) : Continuous (point T) := by
  unfold point crit
  fun_prop

theorem zeros_finite {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hn : χ ≠ 1) {T : ℝ}
    (ht : 1<T) : (zeros χ T).Finite := by
  have hc : cT T ≠ 0 := (div_pos (Real.log_pos ht) (mul_pos (by norm_num) Real.pi_pos)).ne'
  have hin : Function.Injective (point T) := by
    intro u v h
    have hi := congrArg Complex.im h
    simp [point,crit] at hi
    exact (div_left_inj' hc).mp hi
  apply Set.Finite.of_finite_image (f:=point T) _ hin.injOn
  by_contra hz
  obtain ⟨z,_,hz⟩ := (show (point T '' zeros χ T).Infinite from hz).exists_accPt_of_subset_isCompact
    (isCompact_Icc.image (point_cont T))
    (image_mono (show zeros χ T ⊆ Icc (V T) (2*V T) from fun v hv => ⟨hv.1.1.le,hv.1.2⟩))
  have hfreq : ∃ᶠ x in 𝓝[≠] z, χ.LFunction x = 0 := by
    rw [frequently_nhdsWithin_iff]
    apply (accPt_iff_frequently.mp hz).mono
    rintro x ⟨hx,v,hv,rfl⟩
    exact ⟨hv.2,hx⟩
  have hA : AnalyticOnNhd ℂ χ.LFunction univ := fun z _ => (χ.differentiable_LFunction hn).analyticAt z
  exact χ.LFunction_apply_one_ne_zero hn
    (hA.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ (mem_univ z) hfreq (mem_univ 1))

theorem logError_meas {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hn : χ ≠ 1) (T : ℝ) :
    Measurable (logError χ T) := by
  have p : Continuous (proxy χ T) := continuous_iff_continuousAt.mpr fun x =>
    (short_hasDerivAt χ T (X T) (W2A6.N T) x).continuousAt
  apply continuous_abs.measurable.comp
  exact (measurable_const.mul (Real.measurable_log.comp
    (((χ.differentiable_LFunction hn).continuous.comp (point_cont T)).norm.measurable))).sub p.measurable

theorem bad_meas {q J : ℕ} [NeZero q] (d : Family q J) {T : ℝ} (ht : 1<T) :
    MeasurableSet (bad d T) := MeasurableSet.iUnion fun j =>
  ((measurableSet_lt measurable_const (logError_meas _ (d.nonprincipal j) T)).inter measurableSet_Ioc).union
    ((zeros_finite _ (d.nonprincipal j) ht).measurableSet)

private theorem markov {f : ℝ → ℝ} {T c : ℝ} (hc : 0<c) (hi : IntegrableOn f (omega T))
    (hn : ∀ v,0≤f v) :
    volume.real ({v | c < f v} ∩ omega T) ≤ (∫ v in omega T, f v) / c := by
  let μ := volume.restrict (omega T)
  have h := (hi.div_const c).measure_le_integral (ae_of_all μ (fun v => div_nonneg (hn v) hc.le))
    (s:={v | c < f v}) (fun v hv => (one_le_div hc).2 (le_of_lt hv))
  have h' := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  rw [ENNReal.toReal_ofReal (integral_nonneg (fun v => div_nonneg (hn v) hc.le))] at h'
  simpa only [←measureReal_def,μ,omega,measureReal_restrict_apply' measurableSet_Ioc,integral_div] using h'

/-- A1 is explicitly the finite L¹ error bound on the actual component logarithm.
The added component zeros are proved finite on this window. -/
theorem bad_length {q J : ℕ} [NeZero q] (d : Family q J) {T C : ℝ} (ht : 1<T) (hw : 0<W T)
    (hi : ∀ j, IntegrableOn (logError (d.χ j) T) (omega T))
    (hA1 : ∀ j, (∫ v in omega T, logError (d.χ j) T v) ≤ V T*C*W T^(-(3/8:ℝ))) :
    volume.real (bad d T) ≤ (J:ℝ)*V T*C * W T^(-(5/16:ℝ)) := by
  have he : 0<eps T := Real.rpow_pos_of_pos hw _
  calc _ ≤ ∑ j, volume.real (({v | eps T < logError (d.χ j) T v} ∩ omega T) ∪ zeros (d.χ j) T) :=
          measureReal_iUnion_fintype_le _
       _ ≤ ∑ _ : Fin J, V T*C * W T^(-(5/16:ℝ)) := by
          apply Finset.sum_le_sum
          intro j _
          apply (measureReal_union_le _ _).trans
          simp only [measureReal_def,(zeros_finite _ (d.nonprincipal j) ht).measure_zero volume,
            ENNReal.toReal_zero,add_zero]
          apply (markov he (hi j) (fun _ => abs_nonneg _)).trans
          apply (div_le_div_of_nonneg_right (hA1 j) he.le).trans_eq
          rw [mul_div_assoc,eps,←Real.rpow_sub hw]
          norm_num
       _ = _ := by simp; ring

def block (a R : ℝ) := Ioc a (a+R)
def high (s : Finset ℕ) (x : ℕ → ℝ) (R τ : ℝ) (E : Set ℝ) : Finset ℕ := by
  classical
  exact s.filter fun i => τ < volume.real (block (x i) R ∩ E)

theorem retained {s : Finset ℕ} {x : ℕ → ℝ} {R τ : ℝ} {E : Set ℝ} {i : ℕ}
    (h : i ∈ s \ high s x R τ E) : volume.real (block (x i) R ∩ E) ≤ τ := by
  classical
  by_contra! h'
  exact (Finset.mem_sdiff.mp h).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp h).1,h'⟩)

/-- Disjoint equal-length blocks with too much bad mass have total length at most R |E|/τ. -/
theorem discard {s : Finset ℕ} {x : ℕ → ℝ} {R τ : ℝ} {E : Set ℝ} (hR : 0≤R) (hτ : 0<τ)
    (hd : (s:Set ℕ).PairwiseDisjoint (fun i => block (x i) R))
    (hE : MeasurableSet E) (hEf : volume E ≠ ⊤) :
    R * ((high s x R τ E).card:ℝ) ≤ R*volume.real E/τ := by
  classical
  let b := high s x R τ E
  let F := fun i => block (x i) R ∩ E
  have sub : b ⊆ s := Finset.filter_subset _ _
  have hdis : (b:Set ℕ).PairwiseDisjoint F := fun i hi j hj hne =>
    (hd (sub hi) (sub hj) hne).mono inter_subset_left inter_subset_left
  have hf (i : ℕ) : volume (F i) ≠ ⊤ := measure_ne_top_of_subset inter_subset_right hEf
  have hle : ((b.card:ℝ)*τ) ≤ volume.real E := by
    calc _ = ∑ _ ∈ b, τ := by simp
         _ ≤ ∑ i ∈ b, volume.real (F i) := Finset.sum_le_sum fun i hi => (Finset.mem_filter.mp hi).2.le
         _ = volume.real (⋃ i ∈ b, F i) := (measureReal_biUnion_finset hdis
           (fun _ _ => measurableSet_Ioc.inter hE) (fun i _ => hf i)).symm
         _ ≤ _ := measureReal_mono (by simp [F,inter_subset_right]) hEf
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left ((le_div_iff₀ hτ).mpr hle) hR

theorem discarded_rate {q J : ℕ} [NeZero q] (d : Family q J) {T R C : ℝ} (ht : 1<T) (hw : 0<W T)
    (hR : 0≤R) (s : Finset ℕ) (x : ℕ → ℝ) (hd : (s:Set ℕ).PairwiseDisjoint (fun i => block (x i) R))
    (hi : ∀ j, IntegrableOn (logError (d.χ j) T) (omega T))
    (hA1 : ∀ j, (∫ v in omega T, logError (d.χ j) T v) ≤ V T*C*W T^(-(3/8:ℝ))) :
    R*((high s x R (W2Blocks.tau T) (bad d T)).card:ℝ) / V T ≤
      R*(J:ℝ)*C*W T^(-(1/16:ℝ)) := by
  have hsub : bad d T ⊆ omega T := by
    intro v hv
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hv
    rcases hj with h|h
    · exact h.2
    · exact h.1
  have hf : volume (bad d T) ≠ ⊤ := measure_ne_top_of_subset hsub (by simp [omega])
  have hV : 0<V T := mul_pos (div_pos (Real.log_pos ht) (mul_pos (by norm_num) Real.pi_pos)) (by linarith)
  have hτ : 0<W2Blocks.tau T := Real.rpow_pos_of_pos hw _
  have hd' := discard hR hτ hd (bad_meas d ht) hf
  apply (div_le_div_of_nonneg_right hd' hV.le).trans
  have e := bad_length d ht hw hi hA1
  apply (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left e hR) hτ.le) hV.le).trans_eq
  change R * (_ * W T ^ _) / W T ^ (-(1/4:ℝ)) / V T = _
  rw [show -(1/16:ℝ) = -(5/16:ℝ) - (-(1/4:ℝ)) by norm_num,Real.rpow_sub hw]
  field_simp
  <;> ring

theorem discarded_vanish {q J : ℕ} [NeZero q] (d : Family q J) {R C : ℝ}
    (hR : 0≤R) (s : ℝ → Finset ℕ) (x : ℝ → ℕ → ℝ)
    (hd : ∀ᶠ T : ℝ in atTop, (s T:Set ℕ).PairwiseDisjoint (fun i => block (x T i) R))
    (hA1 : ∀ᶠ T : ℝ in atTop, ∀ j, IntegrableOn (logError (d.χ j) T) (omega T) ∧
      (∫ v in omega T, logError (d.χ j) T v) ≤ V T*C*W T^(-(3/8:ℝ))) :
    Tendsto (fun T : ℝ => R*((high (s T) (x T) R (W2Blocks.tau T) (bad d T)).card:ℝ) / V T)
      atTop (𝓝 0) := by
  have hw : Tendsto W atTop atTop := W2Scales.W_atTop
  have h := (tendsto_rpow_neg_atTop (by norm_num : 0<(1/16:ℝ))).comp hw
  apply squeeze_zero' _ _ (by simpa using h.const_mul (R*(J:ℝ)*C))
  · filter_upwards [eventually_gt_atTop (1:ℝ)] with T ht
    have hV : 0<V T := mul_pos (div_pos (Real.log_pos ht) (mul_pos (by norm_num) Real.pi_pos)) (by linarith)
    positivity
  · filter_upwards [hd,hA1,eventually_gt_atTop (1:ℝ),hw.eventually_gt_atTop 0] with T hdis err ht hwt
    simpa only [one_div] using discarded_rate d ht hwt hR _ _ hdis (fun j => (err j).1) (fun j => (err j).2)

/-- Every open normalized gap longer than the retained bad-length allowance has a good point. -/
theorem gap_has_good_point {l R τ a b : ℝ} {E : Set ℝ} (hτ : 0≤τ) (ha : l≤a) (hb : b≤l+R)
    (hlt : τ < b-a) (hbudget : volume.real (block l R ∩ E) ≤ τ) :
    ∃ v ∈ Ioo a b, v ∉ E := by
  by_contra! h
  have sub : Ioo a b ⊆ block l R ∩ E := fun v hv => ⟨⟨lt_of_le_of_lt ha hv.1,hv.2.le.trans hb⟩,h v hv⟩
  have hf : volume (block l R ∩ E) ≠ ⊤ := measure_ne_top_of_subset inter_subset_left (by simp [block])
  have hm := (measureReal_mono sub hf).trans hbudget
  rw [Real.volume_real_Ioo_of_le (by linarith)] at hm
  linarith

theorem good_log {q J : ℕ} [NeZero q] (d : Family q J) {T v : ℝ}
    (hv : v ∈ omega T) (hn : v ∉ bad d T) (j : Fin J) :
    (d.χ j).LFunction (point T v) ≠ 0 ∧ logError (d.χ j) T v ≤ eps T := by
  constructor
  · intro hz
    exact hn (Set.mem_iUnion.mpr ⟨j, Or.inr ⟨hv,hz⟩⟩)
  · by_contra! h
    exact hn (Set.mem_iUnion.mpr ⟨j,Or.inl ⟨h,hv⟩⟩)

end W2Selection
