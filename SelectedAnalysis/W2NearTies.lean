module

public import SelectedAnalysis.W2BlockOscillation
public import SelectedAnalysis.W2GaussianProjection
public import SelectedAnalysis.W2WindowMeasure
public import SelectedAnalysis.Weights
public import SelectedAnalysis.WinnerMass
public import Mathlib.MeasureTheory.Measure.Portmanteau

@[expose] public section

noncomputable section
open scoped BigOperators Topology ENNReal
open Filter Set MeasureTheory SelectedEnergy.Analytic W2Coeff
namespace W2Selection

def band {J : ℕ} (j k : Fin J) (r : ℝ) := {x : Fin J → ℝ | |x j - x k| ≤ r}

theorem closed_band {J : ℕ} (j k : Fin J) (r : ℝ) : IsClosed (band j k r) :=
  isClosed_le ((continuous_apply j).sub (continuous_apply k)).abs continuous_const

theorem gaussian_no_tie {J : ℕ} (j k : Fin J) (hne : j≠k) :
    W2GaussianProjection.std J (band j k 0) = 0 := by
  cases J with
  | zero => exact Fin.elim0 j
  | succ n =>
    have h := SelectedEnergy.WinnerMass.ae_distinct_coordinates (ProbabilityTheory.gaussianReal 0 1)
      (fun x => ProbabilityTheory.gaussianReal_absolutelyContinuous 0 one_ne_zero (measure_singleton x)) hne
    simpa [ae_iff,band,abs_nonpos_iff,sub_eq_zero,W2GaussianProjection.std] using h

def law {q J : ℕ} (χ : Fin J → DirichletCharacter ℂ q) (T : ℝ) : FiniteMeasure (Fin J → ℝ) :=
  ⟨(W2Window.mu T).map (fun v j => proxy (χ j) T v),inferInstance⟩
def gaussian (J : ℕ) : FiniteMeasure (Fin J → ℝ) := ⟨W2GaussianProjection.std J,inferInstance⟩

private theorem single_pair {J : ℕ} (j k : Fin J) (hne : j≠k)
    (M : ℝ → FiniteMeasure (Fin J → ℝ)) (hweak : Tendsto M atTop (𝓝 (gaussian J)))
    (e : ℝ → ℝ) (he : Tendsto e atTop (𝓝 0)) :
    Tendsto (fun T : ℝ => (M T : Measure _).real (band j k (e T))) atTop (𝓝 0) := by
  let δ := fun n : ℕ => 1 / ((n:ℝ)+1)
  have hδ : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hmono : Antitone (fun n => band j k (δ n)) := by
    intro m n h x hx
    change |x j - x k| ≤ 1 / ((n:ℝ)+1) at hx
    change |x j - x k| ≤ 1 / ((m:ℝ)+1)
    exact hx.trans (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right h 1))
  have hinter : (⋂ n : ℕ, band j k (δ n)) ⊆ band j k 0 := by
    intro x hx
    exact ge_of_tendsto' hδ (fun n => Set.mem_iInter.mp hx n)
  have hzero : W2GaussianProjection.std J (⋂ n : ℕ, band j k (δ n)) = 0 :=
    measure_mono_null hinter (gaussian_no_tie _ _ hne)
  have hsmall := tendsto_measure_iInter_atTop (μ:=W2GaussianProjection.std J)
    (fun n => (closed_band j k (δ n)).measurableSet.nullMeasurableSet) hmono ⟨0, measure_ne_top _ _⟩
  rw [hzero] at hsmall
  have hmass : Tendsto (fun T : ℝ => (M T : Measure _) (band j k (e T))) atTop (𝓝 0) := by
    apply tendsto_order.mpr
    constructor
    · intro y hy; exact (not_lt_of_ge (zero_le : 0 ≤ y) hy).elim
    · intro y hy
      obtain ⟨n,hn⟩ := (hsmall.eventually_lt_const hy).exists
      have hp : 0<δ n := by dsimp [δ]; positivity
      have hlim := FiniteMeasure.limsup_measure_closed_le_of_tendsto hweak (closed_band j k (δ n))
      filter_upwards [eventually_lt_of_limsup_lt (hlim.trans_lt hn), he.eventually_lt_const hp] with T hμ hrad
      have sub : band j k (e T) ⊆ band j k (δ n) := by
        intro x hx
        exact (show |x j - x k| ≤ e T from hx).trans hrad.le
      exact (measure_mono (μ := (M T : Measure _)) sub).trans_lt hμ
  simpa only [Measure.real,Function.comp_def,ENNReal.toReal_zero] using (ENNReal.continuousAt_toReal (by simp : (0:ℝ≥0∞)≠⊤)).tendsto.comp hmass

abbrev pairs (J : ℕ) := {p : Fin J × Fin J // p.1 ≠ p.2}
def near (J : ℕ) (e : ℝ) := ⋃ p : pairs J, band p.1.1 p.1.2 e

theorem near_ties_vanish {J : ℕ} (M : ℝ → FiniteMeasure (Fin J → ℝ))
    (hweak : Tendsto M atTop (𝓝 (gaussian J))) (e : ℝ → ℝ) (he : Tendsto e atTop (𝓝 0)) :
    Tendsto (fun T : ℝ => (M T : Measure _).real (near J (e T))) atTop (𝓝 0) := by
  classical
  letI : Fintype (pairs J) := Fintype.ofFinite _
  have h := tendsto_finsetSum (Finset.univ : Finset (pairs J))
    (fun p _ => single_pair p.1.1 p.1.2 p.2 M hweak e he)
  apply squeeze_zero (fun _ => ENNReal.toReal_nonneg)
    (fun t => measureReal_iUnion_fintype_le (fun p : pairs J => band p.1.1 p.1.2 (e t))) (by simpa using h)

def nearTime {q J : ℕ} (χ : Fin J → DirichletCharacter ℂ q) (T : ℝ) :=
  (fun v j => proxy (χ j) T v) ⁻¹' near J (8 * eps T)

theorem near_time_vanish {q J : ℕ} (χ : Fin J → DirichletCharacter ℂ q)
    (hweak : Tendsto (law χ) atTop (𝓝 (gaussian J))) :
    Tendsto (fun T : ℝ => volume.real (nearTime χ T ∩ omega T) / V T) atTop (𝓝 0) := by
  have he : Tendsto eps atTop (𝓝 0) := (tendsto_rpow_neg_atTop (by norm_num : 0<(1/16:ℝ))).comp W2Scales.W_atTop
  have h := near_ties_vanish _ hweak _ (by simpa using he.const_mul 8)
  apply h.congr'
  filter_upwards [eventually_gt_atTop (1:ℝ)] with T ht
  have hV : 0<V T := mul_pos (div_pos (Real.log_pos ht) (mul_pos (by norm_num) Real.pi_pos)) (by linarith)
  have hC : Continuous (fun (v : ℝ) j => proxy (χ j) T v) := continuous_pi fun j =>
    continuous_iff_continuousAt.mpr (fun v => (short_hasDerivAt _ _ _ _ _).continuousAt)
  have hm : MeasurableSet (near J (8*eps T)) := MeasurableSet.iUnion fun _ => (closed_band _ _ _).measurableSet
  change (((W2Window.mu T).map (fun v j => proxy (χ j) T v)) (near J (8*eps T))).toReal = _
  rw [Measure.map_apply hC.measurable hm]
  change (W2Window.window (V T) (nearTime χ T)).toReal = _
  rw [W2Window.window,if_pos hV,Measure.smul_apply,smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal hV.le,Measure.restrict_apply' measurableSet_Ioc]
  simp only [omega,measureReal_def,two_mul]
  ring

private theorem bad_vanish {q J : ℕ} [NeZero q] (d : Family q J) {C : ℝ}
    (hA1 : ∀ᶠ T : ℝ in atTop, ∀ j, IntegrableOn (logError (d.χ j) T) (omega T) ∧
      (∫ v in omega T, logError (d.χ j) T v) ≤ V T*C*W T^(-(3/8:ℝ))) :
    Tendsto (fun T : ℝ => volume.real (bad d T)/V T) atTop (𝓝 0) := by
  have hw : Tendsto W atTop atTop := W2Scales.W_atTop
  have l : Tendsto (fun T : ℝ => (J:ℝ)*C*W T^(-(5/16:ℝ))) atTop (𝓝 0) := by
    simpa only [Function.comp_def,mul_zero] using
      ((tendsto_rpow_neg_atTop (by norm_num : 0<(5/16:ℝ))).comp hw).const_mul ((J:ℝ)*C)
  apply squeeze_zero' _ _ l
  · filter_upwards [eventually_gt_atTop (1:ℝ)] with T ht
    exact div_nonneg ENNReal.toReal_nonneg (mul_pos (div_pos (Real.log_pos ht) (mul_pos (by norm_num) Real.pi_pos)) (by linarith)).le
  · filter_upwards [hA1,eventually_gt_atTop (1:ℝ),hw.eventually_gt_atTop 0] with T herr ht hwt
    have hV : 0<V T := mul_pos (div_pos (Real.log_pos ht) (mul_pos (by norm_num) Real.pi_pos)) (by linarith)
    apply (div_le_iff₀ hV).mpr
    exact (bad_length d ht hwt (fun j => (herr j).1) (fun j => (herr j).2)).trans_eq (by ring)

open scoped symmDiff
def proxyWinner {q J : ℕ} [NeZero q] (d : Family q J) (T : ℝ) (j : Fin J) :=
  (fun v k => proxy (d.χ k) T v) ⁻¹' SelectedEnergy.Weights.winnerCone j
def trueWinner {q J : ℕ} [NeZero q] (d : Family q J) (T : ℝ) (j : Fin J) :=
  (fun v k => normalizedLog (d.χ k) T v) ⁻¹' SelectedEnergy.Weights.winnerCone j

theorem measurable_proxyWinner {q J : ℕ} [NeZero q] (d : Family q J) (T : ℝ) (j : Fin J) :
    MeasurableSet (proxyWinner d T j) := by
  apply (SelectedEnergy.Weights.isOpen_winnerCone j).measurableSet.preimage
  apply measurable_pi_lambda
  intro k
  exact (continuous_iff_continuousAt.mpr (fun v =>
    (short_hasDerivAt (d.χ k) T (X T) (W2A6.N T) v).continuousAt)).measurable

theorem measurable_trueWinner {q J : ℕ} [NeZero q] (d : Family q J) (T : ℝ) (j : Fin J) :
    MeasurableSet (trueWinner d T j) := by
  apply (SelectedEnergy.Weights.isOpen_winnerCone j).measurableSet.preimage
  apply measurable_pi_lambda
  intro k
  exact measurable_const.mul (Real.measurable_log.comp
    (((DirichletCharacter.differentiable_LFunction (d.nonprincipal k)).continuous.comp (show Continuous (point T) by unfold point SelectedAnalysis.crit; fun_prop)).norm.measurable))

theorem disagreement_subset {q J : ℕ} [NeZero q] (d : Family q J) (T : ℝ) (j : Fin J) :
    ((trueWinner d T j ∆ proxyWinner d T j) ∩ omega T) ⊆
      (nearTime d.χ T ∩ omega T) ∪ bad d T := by
  intro v hv
  by_contra! badmem
  have hn : v ∉ bad d T := fun h => badmem (Or.inr h)
  have hsep (k : Fin J) (hne : j≠k) : 8*eps T < |proxy (d.χ j) T v - proxy (d.χ k) T v| := by
    by_contra! hh
    exact badmem (Or.inl ⟨Set.mem_iUnion.mpr ⟨⟨(j,k),hne⟩,hh⟩,hv.2⟩)
  have err (k : Fin J) : |normalizedLog (d.χ k) T v - proxy (d.χ k) T v| ≤ eps T := (good_log d hv.2 hn k).2
  have ord (k : Fin J) (hk : k≠j) : normalizedLog (d.χ k) T v < normalizedLog (d.χ j) T v ↔
      proxy (d.χ k) T v < proxy (d.χ j) T v := by
    have sep := hsep k hk.symm
    have e0 := (abs_nonneg _).trans (err k)
    rcases lt_or_ge (proxy (d.χ k) T v) (proxy (d.χ j) T v) with h|h
    · rw [abs_of_pos (sub_pos.mpr h)] at sep
      exact iff_of_true (by linarith [(abs_le.mp (err k)).2,(abs_le.mp (err j)).1]) h
    · rw [abs_of_nonpos (sub_nonpos.mpr h)] at sep
      exact iff_of_false (by linarith [(abs_le.mp (err k)).1,(abs_le.mp (err j)).2]) (not_lt_of_ge h)
  have heq : v ∈ trueWinner d T j ↔ v ∈ proxyWinner d T j := forall_congr' fun k => forall_congr' (ord k)
  rcases hv.1 with ⟨ht,hp⟩|⟨hp,ht⟩
  · exact hp (heq.mp ht)
  · exact ht (heq.mpr hp)

theorem selector_vanish {q J : ℕ} [NeZero q] (d : Family q J) (j : Fin J) {C : ℝ}
    (hweak : Tendsto (law d.χ) atTop (𝓝 (gaussian J)))
    (hA1 : ∀ᶠ T : ℝ in atTop, ∀ j, IntegrableOn (logError (d.χ j) T) (omega T) ∧
      (∫ v in omega T, logError (d.χ j) T v) ≤ V T*C*W T^(-(3/8:ℝ))) :
    Tendsto (fun T : ℝ => (W2Window.mu T).real (trueWinner d T j ∆ proxyWinner d T j)) atTop (𝓝 0) := by
  have hb := (near_time_vanish d.χ hweak).add (bad_vanish d hA1)
  simp only [add_zero] at hb
  apply squeeze_zero' (Eventually.of_forall fun _ => ENNReal.toReal_nonneg) _ hb
  filter_upwards [eventually_gt_atTop (1:ℝ)] with T ht
  have hV : 0<V T := mul_pos (div_pos (Real.log_pos ht) (mul_pos (by norm_num) Real.pi_pos)) (by linarith)
  have sm : (nearTime d.χ T ∩ omega T) ∪ bad d T ⊆ omega T := by
    rintro v (h|h)
    · exact h.2
    · obtain ⟨i,h'|h'⟩ := Set.mem_iUnion.mp h
      · exact h'.2
      · exact h'.1
  have e := (measureReal_mono (disagreement_subset d T j)
    (measure_ne_top_of_subset (μ:=volume) sm (by simp [omega]))).trans (measureReal_union_le _ _)
  change (W2Window.window (V T)).real _ ≤ _
  rw [W2Window.window,if_pos hV,measureReal_def,Measure.smul_apply,smul_eq_mul,ENNReal.toReal_mul,
    ENNReal.toReal_inv,ENNReal.toReal_ofReal hV.le,Measure.restrict_apply' measurableSet_Ioc]
  rw [←add_div]
  convert div_le_div_of_nonneg_right e hV.le using 1
  simp only [measureReal_def,omega,two_mul,div_eq_inv_mul]

end W2Selection
