module

public import SelectedAnalysis.W3WideYoung

@[expose] public section

noncomputable section
open Filter Set MeasureTheory
open scoped Topology ENNReal
open W2ComponentCount W2Coeff W3EndMajorant W3Wide SelectedEnergy.Analytic

namespace W4Envelope

/-- A cell envelope includes both boundary points. Overlapping closed cells can only increase a positive majorant. -/
def Covers (K : ℝ → ℝ) (w : ℤ → ℝ) : Prop :=
  ∀ n : ℤ, ∀ u : ℝ, |u - n| ≤ 1/2 → |K u| ≤ w n

/-- A finite array indexed by occurrences, or by positions with positive multiplicity. -/
def array {ι : Type*} (s : Finset ι) (m x : ι → ℝ) (K : ℝ → ℝ) (v : ℝ) : ℝ :=
  ∑ i ∈ s, m i * K (v - x i)

theorem array_measurable {ι : Type*} (s : Finset ι) (m x : ι → ℝ) {K : ℝ → ℝ}
    (hk : Measurable K) : Measurable (array s m x K) :=
  Finset.measurable_fun_sum _ fun i _ => (hk.comp (measurable_id.sub measurable_const)).const_mul _

private theorem meas_cell : Measurable cell := by
  unfold cell
  exact Measurable.ite (measurableSet_le continuous_abs.measurable measurable_const)
    measurable_const measurable_const

private theorem summable_shift {w C : ℤ → ℝ} (hw : ∀ n, 0 ≤ w n) (hs : Summable w)
    (hn : ∀ n, 0 ≤ C n) {B : ℝ} (hb : ∀ n, C n ≤ B) :
    Summable (fun n => w n * C n) :=
  Summable.of_nonneg_of_le (fun n => mul_nonneg (hw n) (hn n))
    (fun n => mul_le_mul_of_nonneg_left (hb n) (hw n)) (hs.mul_right B)

private theorem cell_le_one (v : ℝ) : cell v ≤ 1 := by
  unfold cell
  split <;> norm_num

theorem array_pointwise {ι : Type*} (s : Finset ι) (m x : ι → ℝ) (hm : ∀ i ∈ s, 0 ≤ m i)
    {K : ℝ → ℝ} {w : ℤ → ℝ} (hw : ∀ n, 0 ≤ w n) (hs : Summable w)
    (hk : Covers K w) (v : ℝ) :
    array s m x (fun u => |K u|) v ≤ ∑' n : ℤ, w n * array s m x cell (v - n) := by
  classical
  let f (i : ι) (n : ℤ) := w n * cell ((v - n) - x i)
  have sumf (i : ι) : Summable (f i) :=
    summable_shift hw hs (fun _ => cell_nonneg _) (fun _ => cell_le_one _)
  have one (i : ι) : |K (v - x i)| ≤ ∑' n, f i n := by
    let n := round (v - x i)
    have h := abs_sub_round (v - x i)
    have he : cell ((v - n) - x i) = 1 := by
      unfold cell
      apply if_pos
      convert h using 2 <;> push_cast <;> ring
    calc _ ≤ w n := hk n _ h
         _ = f i n := by simp [f,he]
         _ ≤ _ := (sumf i).le_tsum n (fun _ _ => mul_nonneg (hw _) (cell_nonneg _))
  calc _ ≤ ∑ i ∈ s, m i * ∑' n, f i n :=
          Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (one i) (hm i hi)
       _ = ∑' n : ℤ, ∑ i ∈ s, m i * f i n := by
          rw [Summable.tsum_finsetSum (fun i _ => (sumf i).mul_left (m i))]
          simp_rw [(sumf _).tsum_mul_left]
       _ = _ := by
          apply tsum_congr
          intro n
          simp only [array, Finset.mul_sum, f]
          exact Finset.sum_congr rfl (fun _ _ => by ring)

theorem abs_array_le {ι : Type*} (s : Finset ι) (m x : ι → ℝ) (hm : ∀ i ∈ s, 0 ≤ m i)
    (K : ℝ → ℝ) (v : ℝ) : |array s m x K v| ≤ array s m x (fun u => |K u|) v := by
  apply (Finset.abs_sum_le_sum_abs ..).trans_eq
  apply Finset.sum_congr rfl
  intro i hi
  simp [abs_mul,abs_of_nonneg (hm i hi)]

/-- Discrete Young inequality on the whole real line. All finite partial sums have the
same norm bound, and their pointwise limit is the weighted translate series. -/
theorem translate_eLpNorm {C : ℝ → ℝ} (hm : Measurable C) (hn : ∀ x, 0 ≤ C x)
    {B : ℝ} (hb : ∀ x, C x ≤ B) {w : ℤ → ℝ} (hw : ∀ n, 0 ≤ w n) (hs : Summable w)
    {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (fun v : ℝ => ∑' n : ℤ, w n * C (v - n)) p volume ≤
      ENNReal.ofReal (∑' n, w n) * eLpNorm C p volume := by
  let F (n : ℤ) (v : ℝ) := w n * C (v-n)
  have hf (n : ℤ) : Measurable (F n) :=
    (hm.comp (measurable_id.sub measurable_const)).const_mul _
  have hsu v : Summable (fun n => F n v) :=
    summable_shift hw hs (fun _ => hn _) (fun _ => hb _)
  have hnorm (n : ℤ) : eLpNorm (F n) p volume = ENNReal.ofReal (w n) * eLpNorm C p volume := by
    change eLpNorm ((w n) • (C ∘ fun v : ℝ => v - n)) p volume = _
    rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hw n)]
    congr 1
    exact eLpNorm_comp_measurePreserving hm.aestronglyMeasurable
      (by simpa only [sub_eq_add_neg] using measurePreserving_add_right (volume : Measure ℝ) (-(n:ℝ)))
  apply Lp.eLpNorm_le_of_ae_tendsto (u := (atTop : Filter (Finset ℤ)))
    (f := fun S => ∑ n ∈ S, F n)
  · apply Eventually.of_forall
    intro S
    apply (eLpNorm_sum_le hp).trans
    simp_rw [hnorm]
    rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg (fun i _ => hw i)]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (hs.sum_le_tsum _ (fun n _ => hw n))) _
  · intro S
    simpa only [← Finset.sum_apply] using (Finset.measurable_sum S (fun i _ => hf i)).aestronglyMeasurable (μ := volume)
  · exact (Measurable.tsum (fun n => hf n)).aestronglyMeasurable
  · apply Eventually.of_forall
    intro v
    simp only [Finset.sum_apply]
    exact (hsu v).hasSum

theorem array_eLpNorm {ι : Type*} (s : Finset ι) (m x : ι → ℝ) (hm : ∀ i ∈ s, 0 ≤ m i)
    {K : ℝ → ℝ} (hK : Measurable K) {w : ℤ → ℝ} (hw : ∀ n, 0 ≤ w n)
    (hs : Summable w) (hk : Covers K w) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (array s m x K) p volume ≤ eLpNorm (array s m x (fun u => |K u|)) p volume ∧
    eLpNorm (array s m x (fun u => |K u|)) p volume ≤
      ENNReal.ofReal (∑' n, w n) * eLpNorm (array s m x cell) p volume := by
  have pos (v : ℝ) : 0 ≤ array s m x (fun u => |K u|) v :=
    Finset.sum_nonneg (fun i hi => mul_nonneg (hm i hi) (abs_nonneg _))
  refine ⟨eLpNorm_mono_real (array_measurable s m x hK).aestronglyMeasurable
    (fun v => by simpa using abs_array_le s m x hm K v), ?_⟩
  apply le_trans _ (translate_eLpNorm (array_measurable _ _ _ meas_cell)
    (fun v => Finset.sum_nonneg (fun i hi => mul_nonneg (hm i hi) (cell_nonneg _)))
    (B := ∑ i ∈ s, m i) (fun v => Finset.sum_le_sum (fun i hi =>
      mul_le_of_le_one_right (hm i hi) (cell_le_one _))) hw hs hp)
  apply eLpNorm_mono_real (array_measurable _ _ _ (continuous_abs.measurable.comp hK)).aestronglyMeasurable
  intro v
  change |array s m x (fun u => |K u|) v| ≤ _
  rw [abs_of_nonneg (pos v)]
  exact array_pointwise s m x hm hw hs hk v

theorem actual_eLpNorm {q J : ℕ} [NeZero q] (d : Family q J) (j : Fin J) (T : ℝ)
    {K : ℝ → ℝ} (hK : Measurable K) {w : ℤ → ℝ} (hw : ∀ n, 0 ≤ w n)
    (hs : Summable w) (hk : Covers K w) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (actualD d j K T) p volume ≤
      ENNReal.ofReal (∑' n, w n) * eLpNorm (actualD d j cell T) p volume := by
  have h := array_eLpNorm (zeros_finite d j T).toFinset
    (fun z => ((analyticOrderAt (d.χ j).LFunction z).toNat:ℝ)) (fun z => cT T*z.im)
    (fun _ _ => Nat.cast_nonneg _) hK hw hs hk hp
  exact h.1.trans h.2

end W4Envelope
