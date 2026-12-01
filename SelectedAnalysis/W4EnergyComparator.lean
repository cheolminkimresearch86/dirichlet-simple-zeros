module

public import SelectedAnalysis.W4Local
public import SelectedAnalysis.W4Won
public import SelectedAnalysis.W4UniformEnvelope

public section
noncomputable section
open Set MeasureTheory W2Boundary W2ComponentCount W2Window W2Selection W4Blocks W4Won
open SelectedEnergy.Analytic
open scoped ENNReal Function
namespace W4EnergyComparator
variable {q J : ℕ} [NeZero q]

/-- A disjoint won family assigns the one active coordinate unit norm. -/
theorem tag_norm {m : ℕ} (a : Fin m → ℝ) (R v : ℝ)
    (hd : Pairwise (Disjoint on W2Boundary.block a R)) :
    ‖tag a R v‖ = mask a R v := by
  classical
  by_cases h : ∃ i, v ∈ W2Boundary.block a R i
  · obtain ⟨i,hi⟩ := h
    have e : tag a R v = EuclideanSpace.single i 1 := by
      unfold tag
      rw [Finset.sum_eq_single i,if_pos hi]
      · intro j _ hji
        exact if_neg (fun hj => Set.disjoint_left.mp (hd hji) hj hi)
      · simp
    simp [mask,show ∃ i, v∈W2Boundary.block a R i from ⟨i,hi⟩,e,PiLp.norm_single]
  · have hh := not_exists.mp h
    simp [mask,tag,h,hh]

/-- The reference vector on the whole real axis has exactly the energy of the
same won region measured in the original Work 3 probability window. -/
theorem comparison_norm (d : Family q J) (j₀ j : Fin J) {T R : ℝ}
    (ht : 1<T) (hr : 0<R) (hv : R≤V T) (K : ℝ → ℝ) (hK : Continuous K) :
    eLpNorm (fun v => actualD d j K T v • tag (edges d j₀ T R j) R v) 2 (normVolume (V T)) =
      ENNReal.ofReal (Real.sqrt (∫ v in region d j₀ T R j, (actualD d j K T v)^2 ∂mu T)) := by
  let U := region d j₀ T R j
  let a := edges d j₀ T R j
  let D := actualD d j K T
  have hp := hr.trans_le hv
  have hm : MeasurableSet U := measurable_region .. 
  have hh : (mu T).restrict U = (normVolume (V T)).restrict U := by
    change (window (V T)).restrict U = ((ENNReal.ofReal (V T))⁻¹ • volume).restrict U
    rw [window,if_pos hp,Measure.restrict_smul,Measure.restrict_smul,
      Measure.restrict_restrict_of_subset (show U ⊆ Ioc (V T) (V T + V T) by
        simpa [omega,two_mul] using region_inside d j₀ j ht hr hv)]
  have hc : Continuous D := actual_cont d j hK T
  have md : MemLp D 2 (mu T) := (memLp_two_iff_integrable_sq hc.aestronglyMeasurable).mpr
    (continuous_integrable (hc.pow 2) _)
  have hL : eLpNorm (fun v => D v • tag a R v) 2 (normVolume (V T)) =
      eLpNorm (U.indicator D) 2 (normVolume (V T)) := by
    apply eLpNorm_congr_norm_ae (hc.measurable.smul (W4Local.tag_measurable a R)).aestronglyMeasurable (hc.measurable.indicator hm).aestronglyMeasurable
    filter_upwards with v
    change ‖D v • tag a R v‖ = ‖U.indicator D v‖
    rw [norm_smul,tag_norm a R v (edges_disjoint d j₀ j T hr),mask_region]
    by_cases h : v ∈ U
    · simp [U] at h
      simp [U,h]
    · simp [U] at h
      simp [U,h]
  rw [hL,eLpNorm_indicator_eq_eLpNorm_restrict hm.nullMeasurableSet,←hh,
    (md.restrict U).eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
  norm_num [D,U,Real.sqrt_eq_rpow,Real.norm_eq_abs,sq_abs,one_div]
end W4EnergyComparator
