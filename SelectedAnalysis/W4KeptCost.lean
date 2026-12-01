module

public import SelectedAnalysis.W4Won
public import SelectedAnalysis.W4Local

public section

noncomputable section
open Set Filter MeasureTheory W2Window W2ComponentCount W2Coeff W2Selection W4Blocks W4Won
open SelectedEnergy.Analytic W4Local
open scoped Topology ENNReal Classical Function
namespace W4KeptCost
variable {q J : ℕ} [NeZero q]

private theorem all_int (d : Family q J) (j : Fin J) (T : ℝ) {H : ℝ → ℝ} (hi : Integrable H) :
    Integrable (actualD d j H T) :=
  integrable_finsetSum _ fun z _ => (hi.comp_sub_right _).const_mul _

private theorem weighted_int (d : Family q J) (j : Fin J) (T : ℝ) {H : ℝ → ℝ} (hi : Integrable H)
    (f : ℝ → ℝ) : Integrable (fun v => zerosSum d j T (fun x => H (v-x) • f x)) := by
  unfold zerosSum
  exact integrable_finsetSum _ fun z _ => ((hi.comp_sub_right _).mul_const _).const_mul _

/-- Normalized full-line integral of the scalar commutator is exactly the
difference between multiplicity-counted actual slots and the retained-region
density. The second term uses Work 3's probability window. -/
theorem count_difference (d : Family q J) (j₀ j : Fin J) {T R : ℝ}
    (ht : 1<T) (hr : 0<R) (hv : R≤V T) {H : ℝ → ℝ} (hi : Integrable H) (hm : (∫u,H u)=1) :
    (∫ v, commutator d j T H (W2Boundary.mask (edges d j₀ T R j) R) v
       ∂W2Boundary.normVolume (V T)) =
      ((slots d j₀ j T R).length:ℝ) / V T - ∫v in region d j₀ T R j, actualD d j H T v ∂mu T := by
  classical
  let U := region d j₀ T R j
  let a := edges d j₀ T R j
  let f := W2Boundary.mask a R
  let m := W2Boundary.normVolume (V T)
  have hU : MeasurableSet U := measurable_region ..
  have hp := hr.trans_le hv
  have hrestrict : (mu T).restrict U = m.restrict U := by
    change (window (V T)).restrict U = ((ENNReal.ofReal (V T))⁻¹ • volume).restrict U
    rw [window,if_pos hp,Measure.restrict_smul,Measure.restrict_smul,
      Measure.restrict_restrict_of_subset (show U ⊆ Ioc (V T) (V T + V T) by
        simpa [omega,two_mul] using region_inside d j₀ j ht hr hv)]
  have hfi : (fun v => actualD d j H T v • f v) = U.indicator (actualD d j H T) := by
    funext v
    rw [show f v = U.indicator (fun _ => (1:ℝ)) v from mask_region ..]
    by_cases h : v ∈ U <;> simp [h]
  have hF : Integrable (fun v => actualD d j H T v • f v) m := by
    rw [hfi]
    exact ((all_int d j T hi).indicator hU).smul_measure (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hp).ne')
  change (∫ v, zerosSum d j T (fun x => H (v-x) • f x) - actualD d j H T v • f v ∂m) = _
  have hX : Integrable (fun v => zerosSum d j T (fun x => H (v-x) • f x)) m :=
    (weighted_int d j T hi f).smul_measure (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hp).ne')
  rw [integral_sub hX hF]
  congr 1
  · change (∫ v, zerosSum d j T (fun x => H (v-x) • f x) ∂(ENNReal.ofReal (V T))⁻¹ • volume) = _
    rw [integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofReal hp.le,smul_eq_mul,div_eq_inv_mul]
    congr 1
    unfold zerosSum
    rw [integral_finsetSum,slot_count]
    · refine Finset.sum_congr rfl fun z _ => ?_
      simp only [smul_eq_mul,integral_const_mul,integral_mul_const,integral_sub_right_eq_self,hm,one_mul,f,a]
    · intro z _
      exact ((hi.comp_sub_right _).mul_const _).const_mul _
  · change (∫ v, (fun z => actualD d j H T z • f z) v ∂m) = ∫ v in U, actualD d j H T v ∂mu T
    rw [hfi,integral_indicator hU,hrestrict]

/-- A7 before choosing the two auxiliary scales. -/
theorem count_bound (d : Family q J) (j₀ j : Fin J) {T R L : ℝ}
    (ht : 1<T) (hr : 0<R) (hv : R≤V T) (hl : 0≤L)
    {H : ℝ → ℝ} (hi : Integrable H) (hH : Measurable H) (hm : (∫u,H u)=1) :
    ‖((slots d j₀ j T R).length:ℝ) / V T - ∫v in region d j₀ T R j, actualD d j H T v ∂mu T‖ₑ ≤
      eLpNorm (actualD d j (fun u => |H u|) T) 2 (W2Boundary.normVolume (V T)) *
      (ENNReal.ofReal (4*L/R))^(1/2:ℝ) +
      eLpNorm (actualD d j (truncated H L) T) 1 (W2Boundary.normVolume (V T)) := by
  rw [←count_difference d j₀ j ht hr hv hi hm]
  apply (eNorm_integral_le_lintegral_eNorm _).trans
  rw [←eLpNorm_one_eq_lintegral_eNorm
    ((commutator_measurable d j T hH (mask_measurable (edges d j₀ T R j) R)).aestronglyMeasurable)]
  exact count_localization d j T H hH _ hl (hr.trans_le hv) (card_le d j₀ j T hr hv)

/-- A8 vector cost on precisely the blocks used in count_bound for this component. -/
theorem energy_bound (d : Family q J) (j₀ j : Fin J) {T R L : ℝ}
    (hr : 0<R) (hv : R≤V T) (hl : 0≤L) (K : ℝ → ℝ) (hK : Measurable K) :
    eLpNorm (commutator d j T K (W2Boundary.tag (edges d j₀ T R j) R)) 2
      (W2Boundary.normVolume (V T)) ≤ ENNReal.ofReal (Real.sqrt 2) * (
      eLpNorm (actualD d j (fun u => |K u|) T) 4 (W2Boundary.normVolume (V T)) *
        (ENNReal.ofReal (4*L/R))^(1/4:ℝ) +
      eLpNorm (actualD d j (truncated K L) T) 2 (W2Boundary.normVolume (V T))) :=
  energy_localization d j T K hK _ (edges_disjoint d j₀ j T hr) hl (hr.trans_le hv) (card_le d j₀ j T hr hv)

end W4KeptCost
