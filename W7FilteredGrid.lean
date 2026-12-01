module

public import W7Filter

@[expose] public section

noncomputable section
open scoped BigOperators Topology
open Set MeasureTheory Filter SelectedEnergy.Analytic W2Selection W2Coeff
namespace W7Filter
variable {q J : ℕ} [NeZero q]

/-- Both tests refer to the original grid and all components; a derivative integral
is measured on the entire original half-open cell. -/
def survives (d : Family q J) (Y : Fin J → ℝ → ℝ) (T R : ℝ) (b : ℕ) : Prop :=
  let I := block (W4Blocks.left d T R b) R
  (∃ z ∈ I, ∀ j, |Y j z - proxy (d.χ j) T z| ≤ eps T/4) ∧
    ∀ j, (∫ v in I, |deriv (Y j) v|) ≤ eps T/4

def remaining (d : Family q J) (Y : Fin J → ℝ → ℝ) (T R : ℝ) : Finset ℕ := by
  classical exact (W4Blocks.keptIndices d T R).filter (survives d Y T R)

def discarded (d : Family q J) (Y : Fin J → ℝ → ℝ) (T R : ℝ) : Finset ℕ := 
  W4Blocks.keptIndices d T R \ remaining d Y T R

private theorem sum_integral_cells {T R : ℝ} (d : Family q J) (s : Finset ℕ)
    (hsub : s ⊆ W4Blocks.indices T R) (hR : 0<R) (ht : 1<T) (hv : R≤V T)
    (f : ℝ → ℝ) (hi : IntegrableOn f (omega T)) (hf : ∀ v, 0 ≤ f v) :
    (∑ b ∈ s, ∫ v in block (W4Blocks.left d T R b) R, f v) ≤ ∫ v in omega T, f v := by
  have inside := fun b hb => W4Blocks.grid_inside d ht hR hv (hsub (x:=b) hb)
  rw [←integral_biUnion_finset (μ:=volume) (s:=fun i => block (W4Blocks.left d T R i) R)
    (f:=f) s (fun _ _ => measurableSet_Ioc) (fun i hi j hj hh => W4Blocks.grid_disjoint d T hR (hsub hi) (hsub hj) hh)
    (fun i hi' => hi.mono_set (inside i hi'))]
  apply setIntegral_mono_set hi (ae_of_all _ hf)
  apply ae_of_all
  intro x hx
  obtain ⟨i,hi',hx⟩ := mem_iUnion₂.mp hx
  exact inside i hi' hx

/-- Finite-height Markov bounds for the exact extra tests, with no zero outcomes
in their predicates. Divide by V and insert R1 and R3 to obtain the rates. -/
theorem discarded_count (d : Family q J) (Y : Fin J → ℝ → ℝ) {T R : ℝ}
    (ht : 1<T) (hr : 0<R) (hv : R≤V T) (err : ℝ → ℝ)
    (herr : ∀ v, err v = ∑ j, |Y j v - proxy (d.χ j) T v|)
    (var : ℝ → ℝ) (hvar : ∀ v, var v = ∑ j, |deriv (Y j) v|)
    (he : IntegrableOn err (omega T)) (hi : IntegrableOn var (omega T))
    (hd : ∀ j, IntegrableOn (fun v => |deriv (Y j) v|) (omega T)) :
    (discarded d Y T R).card * (eps T/4) ≤
      (∫ v in omega T, err v)/R + ∫ v in omega T, var v := by
  classical
  let S := discarded d Y T R
  let I b := block (W4Blocks.left d T R b) R
  have sub : S ⊆ W4Blocks.indices T R := fun i h =>
    (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h).1).1
  have h0e v : 0 ≤ err v := (herr v) ▸ Finset.sum_nonneg fun _ _ => abs_nonneg _
  have h0v v : 0 ≤ var v := (hvar v) ▸ Finset.sum_nonneg fun _ _ => abs_nonneg _
  have each b (hb : b ∈ S) : eps T/4 ≤ (∫ v in I b, err v)/R + ∫ v in I b, var v := by
    have hinside : I b ⊆ omega T := W4Blocks.grid_inside d ht hr hv (sub hb)
    have no : ¬survives d Y T R b := fun h => (Finset.mem_sdiff.mp hb).2
      (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hb).1,h⟩)
    by_cases ha : ∃ z ∈ I b, ∀ j, |Y j z - proxy (d.χ j) T z| ≤ eps T/4
    · have hh : ¬∀ j, (∫ v in I b, |deriv (Y j) v|) ≤ eps T/4 := fun h => no ⟨ha,h⟩
      push Not at hh
      obtain ⟨j,hj⟩ := hh
      have mono := setIntegral_mono_on ((hd j).mono_set hinside) (hi.mono_set hinside)
          measurableSet_Ioc (fun x _ => (Finset.single_le_sum
            (s:=Finset.univ) (f:=fun i => |deriv (Y i) x|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)).trans_eq (hvar x).symm)
      exact le_add_of_nonneg_of_le (div_nonneg (integral_nonneg h0e) hr.le) (hj.le.trans mono)
    · push Not at ha
      have hpt (x : ℝ) (hx : x ∈ I b) : eps T/4 ≤ err x := by
        obtain ⟨j,hj⟩ := ha x hx
        exact hj.le.trans ((Finset.single_le_sum (s:=Finset.univ)
          (f:=fun i => |Y i x - proxy (d.χ i) T x|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)).trans_eq (herr x).symm)
      have constInt : IntegrableOn (fun _ : ℝ => eps T/4) (I b) := by
        exact continuous_const.integrableOn_Ioc
      have hbnd := setIntegral_mono_on constInt (he.mono_set hinside) measurableSet_Ioc hpt
      rw [setIntegral_const] at hbnd
      have meas : volume.real (I b) = R := by simp [I,block,Real.volume_real_Ioc,hr.le]
      rw [meas,smul_eq_mul,mul_comm] at hbnd
      exact le_add_of_le_of_nonneg ((le_div_iff₀ hr).mpr hbnd) (integral_nonneg h0v)
  calc _ = ∑ _ ∈ S, eps T/4 := by simp [S]
       _ ≤ _ := Finset.sum_le_sum each
       _ = (∑ b ∈ S, ∫ v in I b, err v)/R + ∑ b ∈ S, ∫ v in I b, var v := by
          rw [Finset.sum_add_distrib,Finset.sum_div]
       _ ≤ _ := add_le_add (div_le_div_of_nonneg_right (sum_integral_cells d S sub hr ht hv err he h0e) hr.le)
          (sum_integral_cells d S sub hr ht hv var hi h0v)


/-- FTC from an anchored surviving half-open block reaches both closed endpoints. -/
theorem remaining_error (d : Family q J) (Y : Fin J → ℝ → ℝ) {T R : ℝ} {b : ℕ}
    (hb : b ∈ remaining d Y T R)
    (hD : ∀ j x, x ∈ Icc (W4Blocks.left d T R b) (W4Blocks.left d T R b+R) →
      DifferentiableAt ℝ (Y j) x)
    (hI : ∀ j, IntegrableOn (deriv (Y j)) (block (W4Blocks.left d T R b) R)) :
    ∀ v ∈ Icc (W4Blocks.left d T R b) (W4Blocks.left d T R b+R), ∀ j,
      |Y j v-proxy (d.χ j) T v| ≤ 3*eps T/2 := by
  classical
  obtain ⟨hb',hg⟩ := Finset.mem_filter.mp hb
  have hh : survives d Y T R b := hg
  apply retained_error hb' Y hh.1
  intro j x y hx hy
  wlog hxy : y≤x generalizing x y
  · rw [abs_sub_comm]; exact this y x hy hx (le_of_not_ge hxy)
  have sub := Ioc_subset_Ioc hy.1 hx.2
  have ixy : IntervalIntegrable (deriv (Y j)) volume y x :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hxy).mpr ((hI j).mono_set sub)
  have eqn := intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=Y j)
    (fun z hz => (hD j z ((Icc_subset_Icc hy.1 hx.2) ((uIcc_of_le hxy) ▸ hz))).hasDerivAt) ixy
  rw [intervalIntegral.integral_of_le hxy] at eqn
  rw [←eqn]
  apply abs_integral_le_integral_abs.trans
  exact (setIntegral_mono_set (hI j).abs (ae_of_all _ (fun _ => abs_nonneg _)) (ae_of_all _ sub)).trans (hh.2 j)

/-- Fixed-height rates after applying first-moment and derivative estimates on the window. -/
theorem rate_algebra {T R D E H : ℝ} (hw : 0<W T) (hv : 0<V T) (_hr : 0<R)
    (h : D*(eps T/4) ≤ V T*E*W T^(-(3/8:ℝ))/R + V T*H*W T^(-(1/2:ℝ))) :
    D/V T ≤ (4*E/R)*W T^(-(5/16:ℝ)) + (4*H)*W T^(-(7/16:ℝ)) := by
  have he : 0<eps T := Real.rpow_pos_of_pos hw _
  apply (div_le_iff₀ hv).mpr
  apply (le_of_mul_le_mul_right · (div_pos he (by norm_num : (0:ℝ)<4)))
  apply h.trans_eq
  rw [show -(3/8:ℝ)=-(5/16:ℝ)+(-(1/16:ℝ)) by norm_num,
      show -(1/2:ℝ)=-(7/16:ℝ)+(-(1/16:ℝ)) by norm_num,
      Real.rpow_add hw,Real.rpow_add hw]
  unfold eps
  ring

/-- The square-root estimate improves o(V) lost cells to o(V) lost occurrences
once the total cost on the unchanged lists is O(V). -/
theorem loss_vanish (d : Family q J) (j₀ : Fin J) (k : ℝ → ℝ)
    (hk : ContinuousAt k 0) (hk0 : k 0=1) (hn : ∀ x, 0≤k x)
    (R : ℝ) (S K : ℝ → Finset ℕ) (hsub : ∀ᶠ T in atTop, S T ⊆ K T)
    {C : ℝ} (hC : 0≤C)
    (hcost : ∀ᶠ T in atTop, 
      (∑ b ∈ K T, W4Row.pairCost (W4Clusters.slots d j₀ T R b) k (cT T)) ≤ C*V T)
    (hc : Tendsto (fun T => ((S T).card:ℝ)/V T) atTop (𝓝 0)) :
    Tendsto (fun T => (∑ b ∈ S T, ((W4Clusters.slots d j₀ T R b).length:ℝ))/V T)
      atTop (𝓝 0) := by
  obtain ⟨M,_,h⟩ := actual_lost_slots d j₀ k hk hk0 hn R
  have lim := Real.continuous_sqrt.continuousAt.tendsto.comp (hc.const_mul (2*(M:ℝ)*C))
  simp only [mul_zero,Real.sqrt_zero] at lim
  apply squeeze_zero' _ _ lim
  · filter_upwards [W4Blocks.V_infty.eventually_gt_atTop 0] with T hv
    change 0 < V T at hv
    positivity
  · filter_upwards [hsub,hcost,W4Blocks.V_infty.eventually_gt_atTop 0] with T hs he hv
    change 0 < V T at hv
    change _ ≤ Real.sqrt (2*(M:ℝ)*C*(((S T).card:ℝ)/V T))
    apply (div_le_iff₀ hv).mpr
    apply (h T (S T) (K T) hs).trans
    nth_rw 2 [←Real.sqrt_sq hv.le]
    rw [←Real.sqrt_mul (by positivity : 0 ≤ 2*(M:ℝ)*C*(((S T).card:ℝ)/V T))]
    apply Real.sqrt_le_sqrt
    apply (mul_le_mul_of_nonneg_left he (by positivity : 0≤2*(M:ℝ)*(S T).card)).trans_eq
    field_simp

/-- Exact conservation on original slots after deleting whole grid rows. -/
theorem remaining_budgets (d : Family q J) (j₀ : Fin J) (Y : Fin J → ℝ → ℝ)
    (T R : ℝ) (k : ℝ → ℝ) (hn : ∀ x, 0≤k x) :
    let n b := ((W4Clusters.slots d j₀ T R b).length:ℝ)
    let e b := W4Row.pairCost (W4Clusters.slots d j₀ T R b) k (cT T)
    (∑ b ∈ remaining d Y T R, n b) + (∑ b ∈ discarded d Y T R, n b) =
       ∑ b ∈ W4Blocks.keptIndices d T R, n b ∧
    (∑ b ∈ remaining d Y T R, e b) ≤ (∑ b ∈ W4Blocks.keptIndices d T R, e b) ∧
      (remaining d Y T R).card ≤ (W4Blocks.keptIndices d T R).card := by
  classical
  dsimp only
  have sub : remaining d Y T R ⊆ W4Blocks.keptIndices d T R := Finset.filter_subset _ _
  refine ⟨?_,Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ =>
        Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ => hn _)),Finset.card_le_card sub⟩
  rw [add_comm]
  exact Finset.sum_sdiff sub

end W7Filter
