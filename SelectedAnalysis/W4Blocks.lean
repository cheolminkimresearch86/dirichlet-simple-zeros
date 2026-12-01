module

public import SelectedAnalysis.W2RetainedCells
public import SelectedAnalysis.W3LogSelberg

@[expose] public section

noncomputable section
open Set Filter MeasureTheory SelectedEnergy.Analytic W2Coeff W2Selection W3Log W2Window
open scoped Topology symmDiff
namespace W4Blocks
variable {q J : ℕ} [NeZero q]

/-- The grid shift depends only on the component zero sets and the height. -/
theorem shift_exists (d : Family q J) {T R : ℝ} (ht : 1<T) (hr : 0<R) :
    ∃ u ∈ Ioo 0 R, ∀ (i : ℕ) (j : Fin J), V T + u + i*R ∉ zeros (d.χ j) T := by
  let S := ⋃ (i : ℕ) (j : Fin J), (fun z : ℝ => z - V T - i*R) '' zeros (d.χ j) T
  have hc : S.Countable := Set.countable_iUnion fun i => Set.countable_iUnion fun j =>
    ((zeros_finite _ (d.nonprincipal j) ht).image _).countable
  have hn : ¬ Ioo 0 R ⊆ S := by
    intro h
    have hh := measure_mono_null h (hc.measure_zero volume)
    simp [Real.volume_Ioo] at hh
    exact hr.not_ge hh
  obtain ⟨u,hu,hn⟩ := Set.not_subset.mp hn
  refine ⟨u,hu,fun i j hz => hn ?_⟩
  exact mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨j,_,hz,by ring⟩⟩

def shift (d : Family q J) (T R : ℝ) : ℝ :=
  if h : 1<T ∧ 0<R then (shift_exists d h.1 h.2).choose else 0

theorem shift_spec (d : Family q J) {T R : ℝ} (ht : 1<T) (hr : 0<R) :
    shift d T R ∈ Ioo 0 R ∧ ∀ (i : ℕ) (j : Fin J), V T + shift d T R + i*R ∉ zeros (d.χ j) T := by
  simpa only [shift,dif_pos (And.intro ht hr)] using (shift_exists d ht hr).choose_spec

def left (d : Family q J) (T R : ℝ) (i : ℕ) := V T + shift d T R + i*R
def indices (T R : ℝ) := Finset.range ⌊(V T-R)/R⌋₊
def keptIndices (d : Family q J) (T R : ℝ) := kept d T (indices T R) (left d T R) R

theorem left_succ (d : Family q J) (T R : ℝ) (i : ℕ) :
    left d T R (i+1) = left d T R i + R := by simp [left]; ring

theorem grid_disjoint (d : Family q J) (T : ℝ) {R : ℝ} (hr : 0<R) :
    ((indices T R):Set ℕ).PairwiseDisjoint (fun i => block (left d T R i) R) := by
  intro i _ k _ hk
  suffices H : ∀ n m : ℕ, n<m → Disjoint (block (left d T R n) R) (block (left d T R m) R) by
    rcases lt_or_gt_of_ne hk with h|h
    · exact H i k h
    · exact (H k i h).symm
  intro n m h
  have hnm : (n:ℝ)+1 ≤ m := by exact_mod_cast h
  have h' := mul_le_mul_of_nonneg_right hnm hr.le
  apply Set.disjoint_left.mpr
  intro v hv hw
  change _ < v ∧ v ≤ V T + shift d T R + n*R + R at hv
  change V T + shift d T R + m*R < v ∧ _ at hw
  linarith [hv.2,hw.1]

theorem grid_inside (d : Family q J) {T R : ℝ} (ht : 1<T) (hr : 0<R) (hvr : R≤V T)
    {i : ℕ} (hi : i∈indices T R) : block (left d T R i) R ⊆ omega T := by
  have hn := Nat.floor_le (div_nonneg (sub_nonneg.mpr hvr) hr.le)
  have hi' : (i:ℝ)+1 ≤ (⌊(V T-R)/R⌋₊:ℝ) := by
    exact_mod_cast (Finset.mem_range.mp hi)
  have hu := ((le_div_iff₀ hr).mp (hi'.trans hn))
  obtain ⟨hs,_⟩ := shift_spec d ht hr
  intro v hv
  change V T+shift d T R+i*R < v ∧ v ≤ V T+shift d T R+i*R+R at hv
  change V T < v ∧ v ≤ 2*V T
  constructor
  · linarith [hv.1,hs.1,mul_nonneg (Nat.cast_nonneg (α:=ℝ) i) hr.le]
  · linarith [hv.2,hs.2]

theorem V_infty : Tendsto V atTop atTop := by
  exact ((Real.tendsto_log_atTop.atTop_div_const (by positivity : 0<2*Real.pi)).atTop_mul_atTop₀ tendsto_id)

theorem length_bounds {T R : ℝ} (hr : 0<R) (hvr : R≤V T) :
    V T-2*R ≤ R*((indices T R).card:ℝ) ∧ R*((indices T R).card:ℝ) ≤ V T-R := by
  have hi := (le_div_iff₀ hr).mp (Nat.floor_le (div_nonneg (sub_nonneg.mpr hvr) hr.le))
  have hlo := (div_lt_iff₀ hr).mp (Nat.lt_floor_add_one ((V T-R)/R))
  simp only [indices,Finset.card_range]
  constructor <;> linarith

theorem grid_cover {R : ℝ} (hr : 0<R) :
    Tendsto (fun T : ℝ => R*((indices T R).card:ℝ)/V T) atTop (𝓝 1) := by
  have h := (tendsto_const_nhds (x:=(1:ℝ))).sub ((tendsto_const_nhds (x:=2*R)).div_atTop V_infty)
  simp only [sub_zero] at h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' h tendsto_const_nhds
  · filter_upwards [V_infty.eventually_ge_atTop R] with T hvr
    have h := (div_le_div_of_nonneg_right (length_bounds hr hvr).1 (hr.le.trans hvr))
    rwa [sub_div,div_self (hr.trans_le hvr).ne'] at h
  · filter_upwards [V_infty.eventually_ge_atTop R] with T hvr
    exact (div_le_one (hr.trans_le hvr)).mpr ((length_bounds hr hvr).2.trans (by linarith))

def ShiftBound (d : Family q J) (A : ℝ) : Prop := ∀ k, ∀ᶠ T : ℝ in atTop,
    (∫ v, |lineLog (d.χ k) (1/2) T v-lineLog (d.χ k) (1/2+1/Real.log (X T)) T v| ∂mu T)
        ≤ A*(Real.log T / Real.log (X T))
def SelbergBound (d : Family q J) (B : ℝ) : Prop := ∀ k, ∀ᶠ T : ℝ in atTop,
    (∫ v, |lineLog (d.χ k) (1/2+1/Real.log (X T)) T v-selbergPoly (d.χ k) T v| ∂mu T)
        ≤ B*(Real.log T / Real.log (X T))

theorem kept_cover (d : Family q J) (j₀ : Fin J) {R A B : ℝ} (hr : 0<R)
    (ha : ShiftBound d A) (hb : SelbergBound d B) :
    Tendsto (fun T : ℝ => R*((keptIndices d T R).card:ℝ)/V T) atTop (𝓝 1) := by
  apply kept_full_length d j₀ (C:=(A+B+powerAllowance)*Real.sqrt 2) hr.le
    (fun T => indices T R) (fun T => left d T R)
    (.of_forall (fun T => grid_disjoint d T hr)) _ (grid_cover hr)
  · exact eventually_all.mpr fun j =>
      (rate_from_two_log_estimates _ (d.nonprincipal j) (ha j) (hb j)).mono fun T h =>
        ⟨logError_integrable _ (d.nonprincipal j) T,h⟩
  · filter_upwards [eventually_gt_atTop (1:ℝ),V_infty.eventually_ge_atTop R] with T ht hv i hi
    exact grid_inside d ht hr hv hi

end W4Blocks
