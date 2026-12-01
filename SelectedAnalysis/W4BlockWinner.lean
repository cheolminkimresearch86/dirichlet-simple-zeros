module

public import SelectedAnalysis.W4Blocks

@[expose] public section

noncomputable section
open Set Filter MeasureTheory SelectedEnergy.Analytic W2Coeff W2Selection W3Log W2Window SelectedAnalysis.V3Finite
open scoped Topology symmDiff
namespace W4Blocks
variable {q J : ℕ} [NeZero q]

private theorem component_norm {q J : ℕ} [NeZero q] (d : Family q J) (j : Fin J) (z : ℂ) :
    ‖component d j z‖ = |d.b j| * ‖(d.χ j).LFunction z‖ := by
  simp [component,Complex.norm_real,Real.norm_eq_abs,Complex.norm_exp_ofReal_mul_I]

/-- At good points the fixed exponential margin absorbs all coefficients, uniformly
over all choices of the block carrier. -/
theorem sum_major {q J : ℕ} [NeZero q] (d : Family q J) :
    ∀ᶠ T : ℝ in atTop, ∀ (v : ℝ) (w : Fin J), v ∈ omega T → v ∉ bad d T →
      (∀ k, k ≠ w → 4*eps T < normalizedLog (d.χ w) T v - normalizedLog (d.χ k) T v) →
      (∑ k ∈ Finset.univ.erase w, ‖component d k (point T v)‖) < ‖component d w (point T v)‖ := by
  classical
  let B := ∑ k, |d.b k|
  have lim : Tendsto (fun T : ℝ => B*attenuation T) atTop (𝓝 0) := by simpa using attenuation_zero.const_mul B
  have allw : ∀ᶠ T : ℝ in atTop, ∀ w : Fin J, B*attenuation T < |d.b w| :=
    eventually_all.mpr fun w => lim.eventually_lt_const (abs_pos.mpr (d.coeff_ne_zero w))
  filter_upwards [allw,W2Scales.W_atTop.eventually_gt_atTop 0] with T hsmall hw
  intro v w hv hn hmargin
  let z := point T v
  let m := fun k => ‖(d.χ k).LFunction z‖
  have hp (k : Fin J) : 0<m k := norm_pos_iff.mpr (good_log d hv hn k).1
  have s0 : 0<Real.sqrt (2/W T) := Real.sqrt_pos.mpr (div_pos (by norm_num) hw)
  have ratio (k : Fin J) (hk : k ≠ w) : m k ≤ m w * attenuation T := by
    have h := hmargin k hk
    change 4*eps T < Real.sqrt (2/W T)*Real.log (m w) - Real.sqrt (2/W T)*Real.log (m k) at h
    rw [←mul_sub] at h
    have h' : 4*eps T/Real.sqrt (2/W T) < Real.log (m w) - Real.log (m k) :=
      (div_lt_iff₀ s0).mpr (by rwa [mul_comm (Real.log (m w) - Real.log (m k))])
    have he : Real.exp (Real.log (m k)) ≤ Real.exp (Real.log (m w) + -(4*eps T/Real.sqrt (2/W T))) :=
      Real.exp_le_exp.mpr (by linarith)
    simpa only [Real.exp_log (hp _),Real.exp_add,attenuation] using he
  change (∑ k ∈ Finset.univ.erase w, ‖component d k z‖) < ‖component d w z‖
  rw [component_norm]
  calc _ ≤ ∑ k ∈ Finset.univ.erase w, |d.b k| * (m w * attenuation T) := by
          apply Finset.sum_le_sum
          intro k hk
          rw [component_norm]
          exact mul_le_mul_of_nonneg_left (ratio k (Finset.mem_erase.mp hk).1) (abs_nonneg _)
       _ ≤ ∑ k, |d.b k| * (m w * attenuation T) := Finset.sum_le_sum_of_subset_of_nonneg
         (Finset.erase_subset _ _) (fun k _ _ => mul_nonneg (abs_nonneg _) (mul_nonneg (hp w).le (Real.exp_pos _).le))
       _ = (B*attenuation T)*m w := by rw [←Finset.sum_mul]; ring
       _ < _ := mul_lt_mul_of_pos_right (hsmall w) (hp w)

def winner (d : Family q J) (j₀ : Fin J) (T R : ℝ) (i : ℕ) :=
  if hi : i ∈ keptIndices d T R then (kept_winner d j₀ hi).choose else j₀

def region (d : Family q J) (j₀ : Fin J) (T R : ℝ) (j : Fin J) : Set ℝ :=
  ⋃ i ∈ (keptIndices d T R).filter (fun i => winner d j₀ T R i = j), block (left d T R i) R

def covered (d : Family q J) (T R : ℝ) : Set ℝ :=
  ⋃ i ∈ keptIndices d T R, block (left d T R i) R

theorem measurable_region (d : Family q J) (j₀ : Fin J) (T R : ℝ) (j : Fin J) :
    MeasurableSet (region d j₀ T R j) :=
  Finset.measurableSet_biUnion _ (fun _ _ => measurableSet_Ioc)

theorem measurable_covered (d : Family q J) (T R : ℝ) : MeasurableSet (covered d T R) :=
  Finset.measurableSet_biUnion _ (fun _ _ => measurableSet_Ioc)

theorem kept_inside (d : Family q J) {T R : ℝ} (ht : 1<T) (hr : 0<R) (hv : R≤V T)
    {i : ℕ} (hi : i∈keptIndices d T R) : block (left d T R i) R ⊆ omega T :=
  grid_inside d ht hr hv (Finset.mem_sdiff.mp hi).1

theorem winner_gap_witness (d : Family q J) (j₀ : Fin J) {R : ℝ} (hr : 0<R) :
    ∀ᶠ T : ℝ in atTop, ∀ i∈keptIndices d T R, ∀ l r : ℝ,
      left d T R i ≤ l → r ≤ left d T R i+R → W2Blocks.tau T < r-l →
      ∃ v ∈ Ioo l r, v ∉ bad d T ∧
        (∑ k ∈ Finset.univ.erase (winner d j₀ T R i), ‖component d k (point T v)‖)
        < ‖component d (winner d j₀ T R i) (point T v)‖ := by
  classical
  filter_upwards [sum_major d,W2Blocks.tau_nonneg_eventually,eventually_gt_atTop (1:ℝ),V_infty.eventually_ge_atTop R]
    with T hmajor htau ht hv i hi l r hl hr' hg
  obtain ⟨hs,hex⟩ := Finset.mem_sdiff.mp hi
  have hk : i ∈ indices T R \ high (indices T R) (left d T R) R (W2Blocks.tau T) (bad d T) :=
    Finset.mem_sdiff.mpr ⟨hs, fun h => hex (Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr h))))⟩
  obtain ⟨v,hv',hgood⟩ := gap_has_good_point htau hl hr' hg (retained hk)
  have hcell : v∈block (left d T R i) R := ⟨hl.trans_lt hv'.1,hv'.2.le.trans hr'⟩
  have home := kept_inside d ht hr hv hi hcell
  refine ⟨v,hv',hgood,hmajor v _ home hgood ?_⟩
  simp only [winner,dif_pos hi]
  exact fun k hk => ((kept_winner d j₀ hi).choose_spec v hcell k hk).2 home hgood

theorem card_bound (d : Family q J) {T R : ℝ} (hr : 0<R) (hv : R≤V T) :
    ((keptIndices d T R).card:ℝ) ≤ V T / R := by
  apply (le_div_iff₀ hr).mpr
  have hh : (keptIndices d T R).card ≤ (indices T R).card := Finset.card_le_card Finset.sdiff_subset
  have h := mul_le_mul_of_nonneg_left (Nat.cast_le (α:=ℝ).mpr hh) hr.le
  linarith [(length_bounds hr hv).2]

theorem covered_volume (d : Family q J) (T : ℝ) {R : ℝ} (hr : 0<R) :
    volume.real (covered d T R) = R*((keptIndices d T R).card:ℝ) := by
  classical
  unfold covered
  rw [measureReal_biUnion_finset (s:=keptIndices d T R)
    (fun i hi k hk h => grid_disjoint d T hr (Finset.mem_sdiff.mp hi).1 (Finset.mem_sdiff.mp hk).1 h)
    (fun _ _ => measurableSet_Ioc) (fun i _ => by simp [block])]
  simp [block,Real.volume_real_Ioc,hr.le,mul_comm]

theorem cover_subset (d : Family q J) {T R : ℝ} (ht : 1<T) (hr : 0<R) (hv : R≤V T) :
    covered d T R ⊆ omega T := by
  intro v hm
  obtain ⟨i,hi,hv'⟩ := Set.mem_iUnion₂.mp hm
  exact kept_inside d ht hr hv hi hv'

theorem mu_real_inter (T : ℝ) (s : Set ℝ) (hp : 0<V T) :
    (mu T).real s = volume.real (s ∩ omega T) / V T := by
  change (window (V T) s).toReal = _
  rw [window,if_pos hp,Measure.smul_apply,smul_eq_mul,ENNReal.toReal_mul,ENNReal.toReal_inv,
    ENNReal.toReal_ofReal hp.le,Measure.restrict_apply' measurableSet_Ioc]
  simp only [omega,measureReal_def,two_mul]; ring

theorem uncovered_small (d : Family q J) (j₀ : Fin J) {R A B : ℝ} (hr : 0<R)
    (ha : ShiftBound d A) (hb : SelbergBound d B) :
    Tendsto (fun T => (mu T).real ((covered d T R)ᶜ)) atTop (𝓝 0) := by
  have h := (tendsto_const_nhds (x:=(1:ℝ))).sub (kept_cover d j₀ hr ha hb)
  simp only [sub_self] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (1:ℝ),V_infty.eventually_ge_atTop R] with T ht hv
  have hp := hr.trans_le hv
  rw [probReal_compl_eq_one_sub (measurable_covered d T R),mu_real_inter _ _ hp,
    Set.inter_eq_left.mpr (cover_subset d ht hr hv),covered_volume d T hr]

theorem on_covered_proxy (d : Family q J) (j₀ : Fin J) (T R : ℝ) {v : ℝ}
    (hc : v∈covered d T R) (hw : 0<W T) (j : Fin J) :
    v∈region d j₀ T R j ↔ v∈proxyWinner d T j := by
  have hep : 0<eps T := Real.rpow_pos_of_pos hw _
  have hwin {i : ℕ} (hi : i ∈ keptIndices d T R) (hz : v∈block (left d T R i) R) :
      v∈proxyWinner d T (winner d j₀ T R i) := by
    simp only [winner,dif_pos hi]
    intro k hk
    have h := ((kept_winner d j₀ hi).choose_spec v hz k hk).1
    linarith
  constructor
  · intro h
    obtain ⟨i,hi,hz⟩ := mem_iUnion₂.mp h
    obtain ⟨hi,he⟩ := Finset.mem_filter.mp hi
    exact he ▸ hwin hi hz
  · intro h
    obtain ⟨i,hi,hz⟩ := mem_iUnion₂.mp hc
    have hw := hwin hi hz
    have he : winner d j₀ T R i = j := by
      by_contra hn
      exact (h _ hn).not_gt (hw _ (Ne.symm hn))
    exact mem_iUnion₂.mpr ⟨i,Finset.mem_filter.mpr ⟨hi,he⟩,hz⟩

theorem selector_mismatch (d : Family q J) (j₀ j : Fin J) {R A B : ℝ} (hr : 0<R)
    (ha : ShiftBound d A) (hb : SelbergBound d B) :
    Tendsto (fun T => (mu T).real (region d j₀ T R j ∆ trueWinner d T j)) atTop (𝓝 0) := by
  have h := (uncovered_small d j₀ hr ha hb).add (selector_from_two_estimates d j ha hb)
  simp only [add_zero] at h
  apply squeeze_zero' (Eventually.of_forall fun _ => ENNReal.toReal_nonneg) _ h
  filter_upwards [W2Scales.W_atTop.eventually_gt_atTop 0] with T hw
  apply (measureReal_mono (s₂ := (covered d T R)ᶜ ∪ (trueWinner d T j ∆ proxyWinner d T j)) _ (measure_ne_top _ _)).trans
    (measureReal_union_le _ _)
  intro v hv
  by_cases hc : v ∈ covered d T R
  · have e := on_covered_proxy d j₀ T R hc hw j
    simp only [Set.mem_symmDiff] at hv ⊢
    exact Or.inr (by tauto)
  · exact Or.inl hc

end W4Blocks
