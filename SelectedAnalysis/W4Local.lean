module

public import SelectedAnalysis.W2Boundary
public import SelectedAnalysis.W2ComponentCount

@[expose] public section

noncomputable section
open Set Filter MeasureTheory W2Boundary W2ComponentCount SelectedEnergy.Analytic W2Coeff
open scoped ENNReal Classical Function
namespace W4Local
set_option maxHeartbeats 400000
variable {q J : ℕ} [NeZero q] {B : ℕ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E]

/-- All component roots in the Work 3 window, each with its analytic multiplicity.
The coordinate t is normalized to the microscopic scale. -/
def zerosSum (d : Family q J) (j : Fin J) (T : ℝ) (f : ℝ → E) : E :=
  ∑ z ∈ (zeros_finite d j T).toFinset,
    ((analyticOrderAt (d.χ j).LFunction z).toNat : ℝ) • f (cT T * z.im)

def truncated (K : ℝ → ℝ) (L u : ℝ) : ℝ := if L < |u| then |K u| else 0

theorem actualD_eq (d : Family q J) (j : Fin J) (T v : ℝ) (K : ℝ → ℝ) :
    actualD d j K T v = zerosSum d j T (fun x => K (v-x)) := rfl

theorem actual_measurable (d : Family q J) (j : Fin J) {K : ℝ → ℝ} (hK : Measurable K)
    (T : ℝ) : Measurable (actualD d j K T) := by
  unfold actualD
  exact Finset.measurable_fun_sum _ fun _ _ => (hK.comp (measurable_id.sub measurable_const)).const_mul _

theorem truncated_measurable {K : ℝ → ℝ} (hK : Measurable K) (L : ℝ) :
    Measurable (truncated K L) :=
  Measurable.ite (measurableSet_lt measurable_const continuous_abs.measurable) (continuous_abs.measurable.comp hK) measurable_const

/-- Discrepancy between tagging at the zero and tagging at the integration point. -/
def commutator (d : Family q J) (j : Fin J) (T : ℝ) (K : ℝ → ℝ) (f : ℝ → E) (v : ℝ) : E :=
  zerosSum d j T (fun x => K (v-x) • f x) - actualD d j K T v • f v

theorem difference_sum (d : Family q J) (j : Fin J) (T v : ℝ) (K : ℝ → ℝ) (f : ℝ → E) :
    commutator d j T K f v = zerosSum d j T (fun x => K (v-x) • (f x - f v)) := by
  unfold commutator zerosSum actualD
  rw [Finset.sum_smul, ←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro z hz
  simp only [smul_sub, mul_smul]

theorem commutator_measurable (d : Family q J) (j : Fin J) (T : ℝ)
    {K : ℝ → ℝ} (hK : Measurable K) {f : ℝ → E} (hf : Measurable f) :
    Measurable (commutator d j T K f) := by
  unfold commutator zerosSum
  apply Measurable.sub _ ((actual_measurable d j hK T).smul hf)
  apply Finset.measurable_fun_sum
  intro z _
  exact measurable_const.smul ((hK.comp (measurable_id.sub measurable_const)).smul measurable_const)

theorem pointwise (d : Family q J) (j : Fin J) (T v : ℝ)
    (K : ℝ → ℝ) (f : ℝ → E) (a : Fin B → ℝ) {R L C : ℝ} (hC : 0 ≤ C)
    (osc : ∀ x y, ‖f x - f y‖ ≤ C)
    (stable : ∀ x y, |y-x| ≤ L → y ∉ boundary a R L → f x = f y) :
    ‖commutator d j T K f v‖ ≤ C *
       ((boundary a R L).indicator (actualD d j (fun u => |K u|) T) v +
        actualD d j (truncated K L) T v) := by
  classical
  rw [difference_sum]
  let Z := (zeros_finite d j T).toFinset
  let m := fun z : ℂ => ((analyticOrderAt (d.χ j).LFunction z).toNat : ℝ)
  let x := fun z : ℂ => cT T*z.im
  have onez (z : ℂ) :
      ‖m z • K (v-x z) • (f (x z)-f v)‖ ≤
        C * ((if v ∈ boundary a R L then m z * |K (v-x z)| else 0) +
             m z * truncated K L (v-x z)) := by
    have hm : 0 ≤ m z := Nat.cast_nonneg _
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hm]
    have base := mul_le_mul_of_nonneg_left (osc (x z) v) (abs_nonneg (K (v-x z)))
    have b := mul_le_mul_of_nonneg_left base hm
    by_cases hv : v ∈ boundary a R L <;> by_cases hnear : |v-x z| ≤ L
    · simpa [hv,truncated,not_lt.mpr hnear,mul_assoc,mul_comm,mul_left_comm] using b
    · simp only [if_pos hv,truncated,if_pos (lt_of_not_ge hnear)]
      nlinarith [mul_nonneg hC (mul_nonneg hm (abs_nonneg (K (v-x z))))]
    · rw [stable (x z) v hnear hv,sub_self,norm_zero]
      simp [hv,truncated,not_lt.mpr hnear]
    · simpa [hv,truncated,lt_of_not_ge hnear,mul_assoc,mul_comm,mul_left_comm] using b
  calc
    _ ≤ ∑ z ∈ Z, ‖m z • K (v-x z) • (f (x z)-f v)‖ := norm_sum_le _ _
    _ ≤ ∑ z ∈ Z, C * ((if v ∈ boundary a R L then m z * |K (v-x z)| else 0) +
                         m z * truncated K L (v-x z)) :=
        Finset.sum_le_sum (fun z _ => onez z)
    _ = _ := by
      rw [←Finset.mul_sum, Finset.sum_add_distrib]
      by_cases hv : v ∈ boundary a R L <;> simp [hv,Z,m,x,actualD]

private theorem tag_cases (a : Fin B → ℝ) (R v : ℝ) (hd : Pairwise (Disjoint on block a R)) :
    tag a R v = 0 ∨ ∃ i, tag a R v = EuclideanSpace.single i 1 := by
  by_cases hv : ∃ i, v ∈ block a R i
  · obtain ⟨i, hi⟩ := hv
    right; refine ⟨i, ?_⟩
    unfold tag
    rw [Finset.sum_eq_single i, if_pos hi]
    · intro j _ hji
      exact if_neg (fun hvj => (Set.disjoint_left.mp (hd hji)) hvj hi)
    · simp
  · push_neg at hv
    simp [tag,hv]

theorem tag_difference (a : Fin B → ℝ) (R x v : ℝ) (hd : Pairwise (Disjoint on block a R)) :
    ‖tag a R x - tag a R v‖ ≤ Real.sqrt 2 := by
  have h1 : (1:ℝ) ≤ Real.sqrt 2 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),Real.sqrt_nonneg 2]
  rcases tag_cases a R x hd with hx | ⟨i,hx⟩ <;> rcases tag_cases a R v hd with hv | ⟨j,hv⟩
  · simp [hx,hv]
  · simpa [hx,hv,PiLp.norm_single] using h1
  · simpa [hx,hv,PiLp.norm_single] using h1
  · rw [hx,hv]
    by_cases hij : i = j
    · simp [hij]
    · have hsq := norm_sub_sq_real (EuclideanSpace.single (𝕜:=ℝ) i 1) (EuclideanSpace.single j 1)
      simp [PiLp.norm_single,EuclideanSpace.inner_single_left,PiLp.single_apply,hij,Ne.symm hij] at hsq
      exact (Real.le_sqrt (norm_nonneg _) (by norm_num)).mpr (by linarith)

theorem tag_measurable (a : Fin B → ℝ) (R : ℝ) : Measurable (tag a R) := by
  apply Finset.measurable_fun_sum
  intro i _
  exact Measurable.ite (show MeasurableSet (block a R i) from measurableSet_Ioc)
    measurable_const measurable_const

theorem mask_measurable (a : Fin B → ℝ) (R : ℝ) : Measurable (mask a R) := by
  apply Measurable.ite _ measurable_const measurable_const
  have heq : {v | ∃ i, v ∈ block a R i} = ⋃ i, block a R i := by ext; simp
  rw [heq]
  exact MeasurableSet.iUnion fun i => measurableSet_Ioc

theorem norm_localization (d : Family q J) (j : Fin J) (T : ℝ)
    (K : ℝ → ℝ) (hK : Measurable K) (f : ℝ → E) (hf : Measurable f) (a : Fin B → ℝ)
    {R L C V : ℝ} (hC : 0 ≤ C) (p : ℝ≥0∞) (hp : 1 ≤ p)
    (osc : ∀ x y, ‖f x - f y‖ ≤ C)
    (stable : ∀ x y, |y-x| ≤ L → y ∉ boundary a R L → f x = f y) :
    eLpNorm (commutator d j T K f) p (normVolume V) ≤ ENNReal.ofReal C * (
      eLpNorm (actualD d j (fun u => |K u|) T) p ((normVolume V).restrict (boundary a R L))
      + eLpNorm (actualD d j (truncated K L) T) p (normVolume V)) := by
  let nearF := (boundary a R L).indicator (actualD d j (fun u => |K u|) T)
  let farF := actualD d j (truncated K L) T
  have hb := (measurable_boundary a R L).nullMeasurableSet (μ := normVolume V)
  have hm := (commutator_measurable d j T hK hf).aestronglyMeasurable (μ := normVolume V)
  have h := eLpNorm_mono_real (p:=p) (g:=C • (nearF + farF)) hm
    (fun v => pointwise d j T v K f a hC osc stable)
  rw [eLpNorm_const_smul,Real.eNorm_eq_ofReal hC] at h
  apply h.trans
  apply mul_le_mul_right
  apply (eLpNorm_add_le hp).trans_eq
  rw [show eLpNorm nearF p (normVolume V) = _ from eLpNorm_indicator_eq_eLpNorm_restrict hb]

/-- Vector discrepancy for the actual roots of a single component on its disjoint won blocks.
The absolute-value envelope counts the same roots as the vector and includes all multiplicities. -/
theorem energy_localization (d : Family q J) (j : Fin J) (T : ℝ) (K : ℝ → ℝ) (hK : Measurable K)
    (a : Fin B → ℝ) {R L V : ℝ} (hd : Pairwise (Disjoint on block a R))
    (hL : 0 ≤ L) (hV : 0 < V) (hB : (B:ℝ) ≤ V/R) :
    eLpNorm (commutator d j T K (tag a R)) 2 (normVolume V) ≤ ENNReal.ofReal (Real.sqrt 2) * (
      eLpNorm (actualD d j (fun u => |K u|) T) 4 (normVolume V) *
        (ENNReal.ofReal (4*L/R))^(1/4:ℝ) +
      eLpNorm (actualD d j (truncated K L) T) 2 (normVolume V)) := by
  apply (norm_localization d j T K hK _ (tag_measurable a R) a (Real.sqrt_nonneg 2) 2 (by norm_num)
    (R:=R) (L:=L) (V:=V) (fun x y => tag_difference a R x y hd) (fun x y hxy hy => ?_)).trans
  · apply mul_le_mul_right
    exact add_le_add (energy_boundary a hL hV hB (actualD d j (fun u => |K u|) T)
      (actual_measurable d j (continuous_abs.measurable.comp hK) T).aestronglyMeasurable) le_rfl
  · unfold tag
    exact Finset.sum_congr rfl fun i _ => by rw [propext (same_near a i hxy hy)]

theorem count_localization (d : Family q J) (j : Fin J) (T : ℝ) (H : ℝ → ℝ) (hH : Measurable H)
    (a : Fin B → ℝ) {R L V : ℝ}
    (hL : 0 ≤ L) (hV : 0 < V) (hB : (B:ℝ) ≤ V/R) :
    eLpNorm (commutator d j T H (mask a R)) 1 (normVolume V) ≤
      eLpNorm (actualD d j (fun u => |H u|) T) 2 (normVolume V) *
        (ENNReal.ofReal (4*L/R))^(1/2:ℝ) +
      eLpNorm (actualD d j (truncated H L) T) 1 (normVolume V) := by
  have osc (x y : ℝ) : ‖mask a R x - mask a R y‖ ≤ 1 := by
    unfold mask; split_ifs <;> norm_num
  have stable (x y : ℝ) (hxy : |y-x| ≤ L) (hy : y ∉ boundary a R L) : mask a R x = mask a R y := by
    unfold mask; simp only [same_near a _ hxy hy]
  have h := norm_localization (E:=ℝ) d j T H hH (mask a R) (mask_measurable a R) a (zero_le_one : (0:ℝ) ≤ 1) 1 le_rfl
    (R:=R) (L:=L) (V:=V)
    osc stable
  rw [ENNReal.ofReal_one,one_mul] at h
  exact h.trans (add_le_add (count_boundary a hL hV hB (actualD d j (fun u => |H u|) T)
    (actual_measurable d j (continuous_abs.measurable.comp hH) T).aestronglyMeasurable) le_rfl)

end W4Local
