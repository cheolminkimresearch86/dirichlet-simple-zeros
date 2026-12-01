module

public import SelectedAnalysis.Weights
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section
open Filter Finset Set MeasureTheory
open scoped ENNReal Classical Function
namespace W2Boundary

def block {B : ℕ} (a : Fin B → ℝ) (R : ℝ) (i : Fin B) := Ioc (a i) (a i+R)

def boundary {B : ℕ} (a : Fin B → ℝ) (R L : ℝ) : Set ℝ :=
  ⋃ i, Icc (a i-L) (a i+L) ∪ Icc (a i+R-L) (a i+R+L)

theorem measurable_boundary {B : ℕ} (a : Fin B → ℝ) (R L : ℝ) :
    MeasurableSet (boundary a R L) :=
  MeasurableSet.iUnion fun _ => measurableSet_Icc.union measurableSet_Icc

theorem volume_boundary {B : ℕ} (a : Fin B → ℝ) {R L : ℝ} (hL : 0 ≤ L) :
    volume (boundary a R L) ≤ ENNReal.ofReal (B * (4*L)) := by
  apply (measure_iUnion_fintype_le volume _).trans
  calc _ ≤ ∑ _ : Fin B, ENNReal.ofReal (4*L) := by
          apply Finset.sum_le_sum
          intro i _
          refine (measure_union_le _ _).trans ?_
          simp only [Real.volume_Icc]
          rw [← ENNReal.ofReal_add (by linarith) (by linarith)]
          apply ENNReal.ofReal_le_ofReal
          linarith
       _ = _ := by simp [←nsmul_eq_mul,ENNReal.ofReal_nsmul]

theorem same_near {B : ℕ} (a : Fin B → ℝ) {R L v x : ℝ} (i : Fin B)
    (distance : |v-x|≤L) (outside : v∉boundary a R L) :
    x∈block a R i ↔ v∈block a R i := by
  have h := abs_le.mp distance
  have no : v ∉ Icc (a i-L) (a i+L) ∪ Icc (a i+R-L) (a i+R+L) :=
    fun hv => outside (mem_iUnion.mpr ⟨i,hv⟩)
  simp only [mem_union,Set.mem_Icc,not_or,not_and_or,not_le] at no
  change a i < x ∧ x≤a i+R ↔ a i<v ∧ v≤a i+R
  rcases no with ⟨h₁,h₂⟩
  constructor <;> rintro ⟨h₃,h₄⟩ <;> constructor <;>
    rcases h₁ with h₁|h₁ <;> rcases h₂ with h₂|h₂ <;> linarith

/-- Normalization keeps the shoulder neighborhoods outside the height window. -/
def normVolume (V : ℝ) : Measure ℝ := (ENNReal.ofReal V)⁻¹ • volume

theorem boundary_budget {B : ℕ} (a : Fin B → ℝ) {R L V : ℝ}
    (hL : 0≤L) (hV : 0<V) (nB : (B:ℝ)≤V/R) :
    normVolume V (boundary a R L) ≤ ENNReal.ofReal (4*L/R) := by
  rw [normVolume,Measure.smul_apply,smul_eq_mul]
  have h := volume_boundary (R:=R) a hL
  apply (mul_le_mul_right h _).trans
  rw [←ENNReal.ofReal_inv_of_pos hV,← ENNReal.ofReal_mul (inv_nonneg.mpr hV.le)]
  apply ENNReal.ofReal_le_ofReal
  calc _ ≤ V⁻¹ * ((V/R)*(4*L)) := by gcongr
       _ = _ := by field_simp

private theorem local_lp {E : Set ℝ} {F : ℝ → ℝ} {V : ℝ}
    (hf : AEStronglyMeasurable F (normVolume V)) (p q : ℝ≥0∞) (hpq : p ≤ q) :
    eLpNorm F p ((normVolume V).restrict E) ≤
      eLpNorm F q (normVolume V) * (normVolume V E)^(1/p.toReal - 1/q.toReal) := by
  have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := (normVolume V).restrict E) hpq hf.restrict
  rw [Measure.restrict_apply_univ] at h
  exact h.trans (mul_le_mul_left (eLpNorm_mono_measure F Measure.restrict_le_self) _)

theorem count_boundary {B : ℕ} (a : Fin B → ℝ) {R L V : ℝ}
    (hL : 0≤L) (hV : 0<V) (nB : (B:ℝ)≤V/R) (F : ℝ → ℝ)
    (hf : AEStronglyMeasurable F (normVolume V)) :
    eLpNorm F 1 ((normVolume V).restrict (boundary a R L)) ≤
      eLpNorm F 2 (normVolume V) * (ENNReal.ofReal (4*L/R))^(1/2:ℝ) := by
  have h := local_lp (E:=boundary a R L) hf 1 2 (by norm_num)
  norm_num at h
  exact h.trans (mul_le_mul_right (ENNReal.rpow_le_rpow (boundary_budget a hL hV nB) (by norm_num : (0:ℝ)≤1/2)) _)

theorem energy_boundary {B : ℕ} (a : Fin B → ℝ) {R L V : ℝ}
    (hL : 0≤L) (hV : 0<V) (nB : (B:ℝ)≤V/R) (F : ℝ → ℝ)
    (hf : AEStronglyMeasurable F (normVolume V)) :
    eLpNorm F 2 ((normVolume V).restrict (boundary a R L)) ≤
      eLpNorm F 4 (normVolume V) * (ENNReal.ofReal (4*L/R))^(1/4:ℝ) := by
  have h := local_lp (E:=boundary a R L) hf 2 4 (by norm_num)
  norm_num at h
  exact h.trans (mul_le_mul_right (ENNReal.rpow_le_rpow (boundary_budget a hL hV nB) (by norm_num : (0:ℝ)≤1/4)) _)

/-- For one selected component use the blocks won by that component, indexed afresh.
The endpoint vector has at most one active coordinate. -/
def tag {B : ℕ} (a : Fin B → ℝ) (R v : ℝ) : EuclideanSpace ℝ (Fin B) :=
  ∑ i, if v∈block a R i then EuclideanSpace.single i 1 else 0

theorem tag_coordinate {B : ℕ} (a : Fin B → ℝ) (R v : ℝ) (j : Fin B) :
    tag a R v j = if v∈block a R j then 1 else 0 := by
  let g := fun i : Fin B => if v∈block a R i then EuclideanSpace.single (𝕜:=ℝ) i 1 else 0
  let P := PiLp.projₗ (𝕜:=ℝ) (p:=2) (β:=fun _ : Fin B => ℝ) j
  change P (∑ i : Fin B, g i) = _
  rw [map_sum]
  dsimp only [g,P]
  rw [Finset.sum_eq_single j]
  · split <;> simp [PiLp.projₗ,PiLp.single_apply]
  · intro i _ h
    split <;> simp [PiLp.projₗ,PiLp.single_apply,h,Ne.symm h]
  · simp

private theorem tag_le {B : ℕ} (a : Fin B → ℝ) (R v : ℝ)
    (hd : Pairwise (Disjoint on block a R)) : ‖tag a R v‖ ≤ 1 := by
  by_cases hex : ∃ i, v∈block a R i
  · obtain ⟨i,hi⟩ := hex
    have he : tag a R v = EuclideanSpace.single i 1 := by
      unfold tag
      rw [Finset.sum_eq_single i,if_pos hi]
      · intro j _ hj
        exact if_neg (fun hjm => (Set.disjoint_left.mp (hd hj)) hjm hi)
      · simp
    simp [he,PiLp.norm_single]
  · push_neg at hex
    simp [tag,hex]

def near {B M : ℕ} (a : Fin B → ℝ) (R L : ℝ) (x : Fin M → ℝ) (K : ℝ→ℝ) (v : ℝ) :
    EuclideanSpace ℝ (Fin B) :=
  ∑ i, if |v-x i|≤L then K (v-x i) • (tag a R (x i)-tag a R v) else 0

def envelope {M : ℕ} (x : Fin M→ℝ) (K : ℝ→ℝ) (v : ℝ) : ℝ := ∑ i, |K (v-x i)|

private theorem near_zero {B M : ℕ} (a : Fin B → ℝ) (R L : ℝ)
    (x : Fin M → ℝ) (K : ℝ→ℝ) (v : ℝ) (hv : v∉boundary a R L) :
    near a R L x K v=0 := by
  apply Finset.sum_eq_zero
  intro i _
  split_ifs with h
  · have htag : tag a R (x i) = tag a R v := by
      unfold tag
      exact Finset.sum_congr rfl fun j _ => by rw [propext (same_near a j h hv)]
    rw [htag,sub_self,smul_zero]
  · rfl

private theorem near_le {B M : ℕ} (a : Fin B → ℝ) (R L : ℝ)
    (hd : Pairwise (Disjoint on block a R)) (x : Fin M → ℝ) (K : ℝ→ℝ) (v : ℝ) :
    ‖near a R L x K v‖ ≤ 2*envelope x K v := by
  unfold near envelope
  rw [Finset.mul_sum]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro i _
  split_ifs
  · rw [norm_smul,Real.norm_eq_abs, mul_comm (2:ℝ)]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    linarith [norm_sub_le (tag a R (x i)) (tag a R v),tag_le a R (x i) hd,tag_le a R v hd]
  · simp [abs_nonneg]

/-- Actual finite occurrence vector, with a signed kernel, in the full-axis normalized L² norm.
This is the near part. The far part requires a separate kernel-tail estimate. -/
theorem occurrence_energy_near {B M : ℕ} (a : Fin B → ℝ) {R L V : ℝ}
    (hd : Pairwise (Disjoint on block a R)) (x : Fin M → ℝ) (K : ℝ→ℝ)
    (hL : 0≤L) (hV : 0<V) (nB : (B:ℝ)≤V/R)
    (hf : AEStronglyMeasurable (envelope x K) (normVolume V)) :
    eLpNorm' (near a R L x K) 2 (normVolume V) ≤
      2 * (eLpNorm' (envelope x K) 4 (normVolume V) * (ENNReal.ofReal (4*L/R))^(1/4:ℝ)) := by
  let g := (boundary a R L).indicator (envelope x K)
  have h : eLpNorm' (near a R L x K) 2 (normVolume V) ≤
      (2:ℝ≥0∞) * eLpNorm' g 2 (normVolume V) := by
    apply eLpNorm'_le_nnreal_smul_eLpNorm'_of_ae_le_mul (c:=(2:NNReal)) _ (by norm_num)
    apply Filter.Eventually.of_forall
    intro v
    by_cases hv : v∈boundary a R L
    · have hn : 0≤envelope x K v := Finset.sum_nonneg fun _ _ => abs_nonneg _
      rw [←NNReal.coe_le_coe]
      simpa [g,hv,abs_of_nonneg hn] using near_le a R L hd x K v
    · simp [g,hv,near_zero a R L x K v hv]
  have hgi : AEStronglyMeasurable g (normVolume V) := hf.indicator (measurable_boundary a R L)
  have heq : eLpNorm' g 2 (normVolume V) = eLpNorm (envelope x K) 2 ((normVolume V).restrict (boundary a R L)) := by
    rw [← eLpNorm_indicator_eq_eLpNorm_restrict (measurable_boundary a R L).nullMeasurableSet]
    symm
    simpa using eLpNorm_eq_eLpNorm' (p:=(2:ℝ≥0∞)) (by norm_num) (by norm_num) hgi
  rw [heq] at h
  have envEq : eLpNorm (envelope x K) 4 (normVolume V) = eLpNorm' (envelope x K) 4 (normVolume V) := by
    simpa using eLpNorm_eq_eLpNorm' (p:=(4:ℝ≥0∞)) (by norm_num) (by norm_num) hf
  rw [← envEq]
  exact h.trans (mul_le_mul_right (energy_boundary a hL hV nB _ hf) _)

theorem block_budget {B : ℕ} (a : Fin B→ℝ) {R V t : ℝ} (hR : 0<R) (hV : 0≤V)
    (hd : Pairwise (Disjoint on block a R))
    (inside : ∀ i, block a R i ⊆ Ioc t (t+V)) : (B:ℝ)≤V/R := by
  have h : volume (⋃ i, block a R i) ≤ volume (Ioc t (t+V)) :=
    measure_mono (Set.iUnion_subset inside)
  rw [measure_iUnion hd (fun _ => measurableSet_Ioc),tsum_fintype] at h
  simp only [block,Real.volume_Ioc,add_sub_cancel_left,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,← ENNReal.ofReal_nsmul,nsmul_eq_mul] at h
  apply (le_div_iff₀ hR).mpr
  apply (ENNReal.ofReal_le_ofReal_iff hV).mp
  simpa only [ENNReal.ofReal_mul (Nat.cast_nonneg B),ENNReal.ofReal_natCast] using h

/-- Scalar mask for the union of blocks won by a single component. -/
def mask {B : ℕ} (a : Fin B→ℝ) (R t : ℝ) : ℝ := if ∃ i, t∈block a R i then 1 else 0

def countNear {B M : ℕ} (a : Fin B→ℝ) (R L : ℝ) (x : Fin M→ℝ) (K : ℝ→ℝ) (v : ℝ) :=
  ∑ i, if |v-x i|≤L then K (v-x i) * (mask a R (x i)-mask a R v) else 0

private theorem mask_le {B : ℕ} (a : Fin B→ℝ) (R x v : ℝ) :
    |mask a R x-mask a R v|≤1 := by
  unfold mask
  split_ifs <;> norm_num

theorem occurrence_count_near {B M : ℕ} (a : Fin B → ℝ) {R L V : ℝ}
    (x : Fin M → ℝ) (K : ℝ→ℝ) (hL : 0≤L) (hV : 0<V) (nB : (B:ℝ)≤V/R)
    (hf : AEStronglyMeasurable (envelope x K) (normVolume V)) :
    eLpNorm' (countNear a R L x K) 1 (normVolume V) ≤
      eLpNorm' (envelope x K) 2 (normVolume V) * (ENNReal.ofReal (4*L/R))^(1/2:ℝ) := by
  let g := (boundary a R L).indicator (envelope x K)
  have h : eLpNorm' (countNear a R L x K) 1 (normVolume V) ≤ eLpNorm' g 1 (normVolume V) := by
    apply eLpNorm'_mono_ae (by norm_num)
    apply Filter.Eventually.of_forall
    intro v
    by_cases hv : v∈boundary a R L
    · have hn : 0≤envelope x K v := Finset.sum_nonneg fun _ _ => abs_nonneg _
      simp only [g,Set.indicator_of_mem hv,Real.norm_eq_abs,abs_of_nonneg hn]
      change ‖∑ i, (if |v-x i|≤L then K (v-x i)*(mask a R (x i)-mask a R v) else 0)‖ ≤ ∑ i, |K (v-x i)|
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      split_ifs
      · simpa [norm_mul,Real.norm_eq_abs] using
          mul_le_mul_of_nonneg_left (mask_le a R (x i) v) (abs_nonneg (K (v - x i)))
      · simp
    · have hz : countNear a R L x K v=0 := by
        apply Finset.sum_eq_zero
        intro i _
        split_ifs with h
        · have hm : mask a R (x i)=mask a R v := by
            unfold mask
            simp only [same_near a _ h hv]
          simp [hm]
        · rfl
      simp [hz,g,hv]
  have hgi : AEStronglyMeasurable g (normVolume V) := hf.indicator (measurable_boundary a R L)
  have heq : eLpNorm' g 1 (normVolume V) = eLpNorm (envelope x K) 1 ((normVolume V).restrict (boundary a R L)) := by
    rw [← eLpNorm_indicator_eq_eLpNorm_restrict (measurable_boundary a R L).nullMeasurableSet]
    symm
    simpa using eLpNorm_eq_eLpNorm' (p:=(1:ℝ≥0∞)) (by norm_num) (by norm_num) hgi
  rw [heq] at h
  have envEq : eLpNorm (envelope x K) 2 (normVolume V) = eLpNorm' (envelope x K) 2 (normVolume V) := by
    simpa using eLpNorm_eq_eLpNorm' (p:=(2:ℝ≥0∞)) (by norm_num) (by norm_num) hf
  rw [← envEq]
  exact h.trans (count_boundary a hL hV nB _ hf)

/-- Exact count for a finite occurrence list smoothed with a unit-mass kernel.
Coincident ordinates occupy different indices. -/
theorem count_identity {B M : ℕ} (a : Fin B→ℝ) (R : ℝ) (x : Fin M→ℝ)
    (K : ℝ→ℝ) (hi : Integrable K) (hK : (∫ v, K v)=1) :
    (∫ v, ∑ i, K (v-x i)*mask a R (x i)) = ∑ i, mask a R (x i) := by
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro i _
    rw [integral_mul_const,integral_sub_right_eq_self K,hK,one_mul]
  · intro i _
    exact (hi.comp_sub_right (x i)).mul_const _

/-- Exact unrestricted far envelope mass. With V⁻¹ normalization the factor is M/V. -/
theorem count_tail {M : ℕ} (x : Fin M→ℝ) (K : ℝ→ℝ) (L : ℝ)
    (hi : Integrable K) :
    (∫ v, ∑ i, if L < |v-x i| then |K (v-x i)| else 0) =
      M * ∫ v in {t : ℝ | L < |t|}, |K v| := by
  let g := {t : ℝ | L < |t|}.indicator (fun v => |K v|)
  have hm : MeasurableSet {t : ℝ | L < |t|} := measurableSet_lt measurable_const continuous_abs.measurable
  have hg : Integrable g := hi.abs.indicator hm
  change (∫ v, ∑ i, g (v-x i)) = _
  rw [integral_finsetSum _ (fun i _ => hg.comp_sub_right (x i))]
  simp_rw [integral_sub_right_eq_self g]
  simp [g,integral_indicator hm]

/-- Arbitrary L² kernels, signed and real. For an even kernel this is its self-convolution. -/
def gramKernel (K : ℝ→ℝ) (d : ℝ) := ∫ v, K v * K (v+d)

theorem finite_gram {M : ℕ} (s : Finset (Fin M)) (x : Fin M→ℝ) (K : ℝ→ℝ)
    (hK : MemLp K 2 volume) :
    (∫ v, (∑ i ∈ s, K (v-x i))^2) =
      ∑ i ∈ s, ∑ j ∈ s, gramKernel K (x i-x j) := by
  have hp (i j : Fin M) : Integrable (fun v => K (v-x i) * K (v-x j)) := by
    exact (hK.comp_measurePreserving (measurePreserving_sub_right volume (x i))).integrable_mul
      (hK.comp_measurePreserving (measurePreserving_sub_right volume (x j)))
  simp_rw [sq,Finset.sum_mul,Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum s (fun j _ => hp i j))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => hp i j)]
  apply Finset.sum_congr rfl
  intro j _
  let f := fun v => K v * K (v+(x i-x j))
  have e : (fun v => K (v-x i)*K (v-x j)) = fun v => f (v-x i) := by
    funext v
    dsimp only [f]
    ring_nf
  rw [e,integral_sub_right_eq_self f]
  rfl

def farEnvelope {M : ℕ} (x : Fin M→ℝ) (K : ℝ→ℝ) (L v : ℝ) :=
  ∑ i, if L < |v-x i| then |K (v-x i)| else 0

def far {B M : ℕ} (a : Fin B → ℝ) (R L : ℝ) (x : Fin M → ℝ) (K : ℝ→ℝ) (v : ℝ) :
    EuclideanSpace ℝ (Fin B) :=
  ∑ i, if L < |v-x i| then K (v-x i) • (tag a R (x i)-tag a R v) else 0

/-- The entire vector discrepancy, before any norm estimates. -/
theorem split_vector {B M : ℕ} (a : Fin B → ℝ) (R L : ℝ) (x : Fin M → ℝ) (K : ℝ→ℝ) (v : ℝ) :
    (∑ i, K (v-x i) • tag a R (x i)) - (∑ i, K (v-x i)) • tag a R v =
      near a R L x K v + far a R L x K v := by
  unfold near far
  rw [Finset.sum_smul,←Finset.sum_sub_distrib,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : |v-x i|≤L <;> simp [h,not_lt.mpr,lt_of_not_ge,smul_sub]

theorem occurrence_energy_far {B M : ℕ} (a : Fin B → ℝ) (R L V : ℝ)
    (hd : Pairwise (Disjoint on block a R)) (x : Fin M → ℝ) (K : ℝ→ℝ) :
    eLpNorm' (far a R L x K) 2 (normVolume V) ≤
      2 * eLpNorm' (farEnvelope x K L) 2 (normVolume V) := by
  apply eLpNorm'_le_nnreal_smul_eLpNorm'_of_ae_le_mul (c:=(2:NNReal)) _ (by norm_num)
  apply Filter.Eventually.of_forall
  intro v
  have nn : 0≤farEnvelope x K L v := by
    apply Finset.sum_nonneg
    intro i _
    split <;> positivity
  rw [← NNReal.coe_le_coe]
  simp only [NNReal.coe_mul,NNReal.coe_ofNat,coe_nnnorm,Real.norm_eq_abs,abs_of_nonneg nn]
  unfold far farEnvelope
  rw [Finset.mul_sum]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro i _
  split_ifs
  · rw [norm_smul,Real.norm_eq_abs, mul_comm (2:ℝ)]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    linarith [norm_sub_le (tag a R (x i)) (tag a R v),tag_le a R (x i) hd,tag_le a R v hd]
  · simp

end W2Boundary
