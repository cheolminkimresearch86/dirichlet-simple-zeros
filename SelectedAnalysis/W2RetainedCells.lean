module

public import SelectedAnalysis.W2UnweightedLaw

@[expose] public section

noncomputable section
open scoped BigOperators Topology
open Filter Set MeasureTheory SelectedEnergy.Analytic W2Coeff SelectedAnalysis.V3Finite
namespace W2Selection

def tieOnly {q J : ℕ} [NeZero q] (d : Family q J) (T : ℝ) (s : Finset ℕ) (a : ℕ → ℝ) (R : ℝ) :
    Finset ℕ := by
  classical
  exact s.filter fun i => block (a i) R ⊆ nearTime d.χ T

def rejected {q J : ℕ} [NeZero q] (d : Family q J) (T : ℝ) (s : Finset ℕ) (a : ℕ → ℝ) (R : ℝ) : Finset ℕ :=
  (rough d T s a R ∪ high s a R (W2Blocks.tau T) (bad d T)) ∪ tieOnly d T s a R

def kept {q J : ℕ} [NeZero q] (d : Family q J) (T : ℝ) (s : Finset ℕ) (a : ℕ → ℝ) (R : ℝ) : Finset ℕ :=
  s \ rejected d T s a R

private theorem tieOnly_bound {q J : ℕ} [NeZero q] (d : Family q J) {T R : ℝ} (hR : 0≤R)
    (s : Finset ℕ) (a : ℕ → ℝ) (hd : (s:Set ℕ).PairwiseDisjoint (fun i => block (a i) R))
    (hin : ∀ i ∈ s, block (a i) R ⊆ omega T) :
    R*((tieOnly d T s a R).card:ℝ) ≤ volume.real (nearTime d.χ T ∩ omega T) := by
  classical
  let b := tieOnly d T s a R
  have sub : b ⊆ s := Finset.filter_subset _ _
  calc _ = ∑ i ∈ b, volume.real (block (a i) R) := by
          simp [block,Real.volume_real_Ioc,hR,b,mul_comm]
       _ = volume.real (⋃ i ∈ b, block (a i) R) := (measureReal_biUnion_finset
         (fun i hi j hj hne => hd (sub hi) (sub hj) hne)
         (fun _ _ => measurableSet_Ioc) (fun _ _ => by simp [block])).symm
       _ ≤ _ := by
          apply measureReal_mono _ (measure_ne_top_of_subset inter_subset_right (by simp [omega]))
          intro v hv
          obtain ⟨i,hi,hv⟩ := Set.mem_iUnion₂.mp hv
          exact ⟨(Finset.mem_filter.mp hi).2 hv,hin i (sub hi) hv⟩

/-- For any disjoint grid of fixed-length cells inside the height window, rejected length is
o(V). The grid may depend on T. A1 is the only unproved arithmetic input. -/
theorem rejected_vanish {q J : ℕ} [NeZero q] (d : Family q J) (j : Fin J) {R C : ℝ} (hR : 0≤R)
    (s : ℝ → Finset ℕ) (a : ℝ → ℕ → ℝ)
    (hd : ∀ᶠ T : ℝ in atTop, (s T:Set ℕ).PairwiseDisjoint (fun i => block (a T i) R))
    (hin : ∀ᶠ T : ℝ in atTop, ∀ i ∈ s T, block (a T i) R ⊆ omega T)
    (hA1 : ∀ᶠ T : ℝ in atTop, ∀ j, IntegrableOn (logError (d.χ j) T) (omega T) ∧
      (∫ v in omega T, logError (d.χ j) T v) ≤ V T*C*W T^(-(3/8:ℝ))) :
    Tendsto (fun T : ℝ => R*((rejected d T (s T) (a T) R).card:ℝ)/V T) atTop (𝓝 0) := by
  have h := ((rough_vanish d hR s a hd hin).add (discarded_vanish d hR s a hd hA1)).add (actual_near_time_vanish d j)
  simp only [add_zero] at h
  apply squeeze_zero' _ _ h
  · filter_upwards [eventually_gt_atTop (1:ℝ)] with T ht
    have hV : 0<V T := mul_pos (div_pos (Real.log_pos ht) (mul_pos (by norm_num) Real.pi_pos)) (by linarith)
    positivity
  · filter_upwards [hd,hin,eventually_gt_atTop (1:ℝ)] with T hdis hb ht
    have hV : 0<V T := mul_pos (div_pos (Real.log_pos ht) (mul_pos (by norm_num) Real.pi_pos)) (by linarith)
    let e := rough d T (s T) (a T) R
    let f := high (s T) (a T) R (W2Blocks.tau T) (bad d T)
    let g := tieOnly d T (s T) (a T) R
    have hc : ((e ∪ f ∪ g).card:ℝ) ≤ (e.card:ℝ)+f.card+g.card := by
      exact_mod_cast (Finset.card_union_le (e ∪ f) g).trans (Nat.add_le_add_right (Finset.card_union_le e f) _)
    rw [←add_div,←add_div]
    apply div_le_div_of_nonneg_right _ hV.le
    have h1 := mul_le_mul_of_nonneg_left hc hR
    have h2 := tieOnly_bound d hR (s T) (a T) hdis hb
    change R*((e ∪ f ∪ g).card:ℝ) ≤ R*(e.card:ℝ)+R*(f.card:ℝ)+_
    change R*(g.card:ℝ) ≤ _ at h2
    linarith

/-- The carrier chosen by the proxies is common to the whole cell; it is independent of
any zero of the linear combination. -/
theorem kept_winner {q J : ℕ} [NeZero q] (d : Family q J) (j₀ : Fin J)
    {T R : ℝ} {s : Finset ℕ} {a : ℕ → ℝ} {i : ℕ} (hi : i ∈ kept d T s a R) :
    ∃ w : Fin J, ∀ v ∈ block (a i) R, ∀ k, k ≠ w →
      (6*eps T < proxy (d.χ w) T v - proxy (d.χ k) T v) ∧
      (v ∈ omega T → v ∉ bad d T →
        4*eps T < normalizedLog (d.χ w) T v - normalizedLog (d.χ k) T v) := by
  classical
  obtain ⟨his,hnot⟩ := Finset.mem_sdiff.mp hi
  have hn : i ∉ tieOnly d T s a R := fun h => hnot (Finset.mem_union.mpr (Or.inr h))
  have hnotall : ¬ block (a i) R ⊆ nearTime d.χ T := fun h => hn (Finset.mem_filter.mpr ⟨his,h⟩)
  obtain ⟨z,hz,hout⟩ := Set.not_subset.mp hnotall
  obtain ⟨w,_,hm⟩ := Finset.exists_max_image Finset.univ (fun k => proxy (d.χ k) T z) ⟨j₀,Finset.mem_univ _⟩
  have ok : i ∈ s \ rough d T s a R := Finset.mem_sdiff.mpr ⟨his,
    fun h => hnot (Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl h))))⟩
  refine ⟨w,?_⟩
  intro v hv k hk
  have hsep : 8*eps T < |proxy (d.χ w) T z - proxy (d.χ k) T z| := by
    by_contra! h
    exact hout (Set.mem_iUnion.mpr ⟨⟨(w,k),hk.symm⟩,h⟩)
  rw [abs_of_nonneg (sub_nonneg.mpr (hm k (Finset.mem_univ k)))] at hsep
  have hz' := (Ioc_subset_Icc_self hz : z ∈ Icc (a i) (a i+R))
  have hv' := (Ioc_subset_Icc_self hv : v ∈ Icc (a i) (a i+R))
  have dw := smooth_retained ok w hv' hz'
  have dk := smooth_retained ok k hv' hz'
  exact ⟨by linarith [(abs_le.mp dw).1,(abs_le.mp dk).2],fun hwin hgood => actual_margin d ok hz' hv' hwin hgood hsep⟩

def attenuation (T : ℝ) := Real.exp (-(4*eps T / Real.sqrt (2/W T)))

theorem attenuation_zero : Tendsto attenuation atTop (𝓝 0) := by
  have hh := (tendsto_rpow_atTop (by norm_num : 0<(7/16:ℝ))).comp (show Tendsto W atTop atTop from W2Scales.W_atTop)
  have h := (hh.const_mul_atTop (by positivity : 0<4/Real.sqrt 2))
  apply (Real.tendsto_exp_neg_atTop_nhds_zero.comp h).congr'
  filter_upwards [W2Scales.W_atTop.eventually_gt_atTop 0] with T hw
  have hwt : 0<W T := hw
  change Real.exp (-(_ * W T^_)) = attenuation T
  unfold attenuation eps
  congr 2
  rw [Real.sqrt_div (by norm_num),Real.sqrt_eq_rpow,show (7/16:ℝ) = -(1/16:ℝ) + 1/2 by norm_num,
    Real.rpow_add hwt]
  simp only [Real.sqrt_eq_rpow,inv_inv,one_div,div_eq_mul_inv,mul_inv_rev]
  ring

private theorem component_norm {q J : ℕ} [NeZero q] (d : Family q J) (j : Fin J) (z : ℂ) :
    ‖component d j z‖ = |d.b j| * ‖(d.χ j).LFunction z‖ := by
  simp [component,Complex.norm_real,Real.norm_eq_abs,Complex.norm_exp_ofReal_mul_I]

/-- At good points the fixed exponential margin absorbs all coefficients, uniformly
over all choices of the block carrier. -/
theorem carrier_dominance {q J : ℕ} [NeZero q] (d : Family q J) :
    ∀ᶠ T : ℝ in atTop, ∀ (v : ℝ) (w : Fin J), v ∈ omega T → v ∉ bad d T →
      (∀ k, k ≠ w → 4*eps T < normalizedLog (d.χ w) T v - normalizedLog (d.χ k) T v) →
      ‖familySum d (point T v) - component d w (point T v)‖ < ‖component d w (point T v)‖ := by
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
  have hsum : familySum d z - component d w z = ∑ k ∈ Finset.univ.erase w, component d k z := by
    change (∑ k, component d k z) - _ = _
    rw [sub_eq_iff_eq_add]
    exact (Finset.sum_erase_add _ _ (Finset.mem_univ w)).symm
  change ‖familySum d z - component d w z‖ < ‖component d w z‖
  rw [hsum,component_norm]
  calc _ ≤ ∑ k ∈ Finset.univ.erase w, ‖component d k z‖ := norm_sum_le _ _
       _ ≤ ∑ k ∈ Finset.univ.erase w, |d.b k| * (m w * attenuation T) := by
          apply Finset.sum_le_sum
          intro k hk
          rw [component_norm]
          exact mul_le_mul_of_nonneg_left (ratio k (Finset.mem_erase.mp hk).1) (abs_nonneg _)
       _ ≤ ∑ k, |d.b k| * (m w * attenuation T) := Finset.sum_le_sum_of_subset_of_nonneg
         (Finset.erase_subset _ _) (fun k _ _ => mul_nonneg (abs_nonneg _) (mul_nonneg (hp w).le (Real.exp_pos _).le))
       _ = (B*attenuation T)*m w := by rw [←Finset.sum_mul]; ring
       _ < _ := mul_lt_mul_of_pos_right (hsmall w) (hp w)

/-- On every kept cell there is one carrier working for every open gap wider
than τ, including gaps between successive distinct component ordinates. -/
theorem kept_gap_dominance {q J : ℕ} [NeZero q] (d : Family q J) (j₀ : Fin J) :
    ∀ᶠ T : ℝ in atTop, ∀ (R : ℝ) (s : Finset ℕ) (a : ℕ → ℝ) (i : ℕ),
      i ∈ kept d T s a R → block (a i) R ⊆ omega T →
      ∃ w : Fin J, ∀ l r : ℝ, a i≤l → r≤a i+R → W2Blocks.tau T < r-l →
        ∃ v ∈ Ioo l r, ‖familySum d (point T v) - component d w (point T v)‖ < ‖component d w (point T v)‖ := by
  classical
  filter_upwards [carrier_dominance d,W2Blocks.tau_nonneg_eventually] with T hdom htau
  intro R s a i hi hsub
  obtain ⟨w,hw⟩ := kept_winner d j₀ hi
  refine ⟨w,?_⟩
  intro l r hl hr hgap
  obtain ⟨hs,hnot⟩ := Finset.mem_sdiff.mp hi
  have hkeep : i ∈ s \ high s a R (W2Blocks.tau T) (bad d T) := Finset.mem_sdiff.mpr ⟨hs,
    fun h => hnot (Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr h))))⟩
  obtain ⟨v,hv,hgood⟩ := gap_has_good_point htau hl hr hgap (retained hkeep)
  have hb : v ∈ block (a i) R := ⟨hl.trans_lt hv.1,hv.2.le.trans hr⟩
  exact ⟨v,hv,hdom v w (hsub hb) hgood (fun k hk => (hw v hb k hk).2 (hsub hb) hgood)⟩

/-- This is the scalar dominance inequality consumed by the finite parity transfer,
at physical ordinate t, for any nonvanishing phase producing a real carrier. -/
theorem real_carrier_dominance {q J : ℕ} [NeZero q] (d : Family q J) (w : Fin J)
    (A : ℝ→ℂ) (t : ℝ) (hn : A t ≠ 0)
    (hr : (realForm A (component d w) t:ℂ) = A t*component d w (SelectedAnalysis.crit t))
    (hd : ‖familySum d (SelectedAnalysis.crit t) - component d w (SelectedAnalysis.crit t)‖ <
      ‖component d w (SelectedAnalysis.crit t)‖) :
    |realForm A (familySum d) t - realForm A (component d w) t| < |realForm A (component d w) t| := by
  have hs := mul_lt_mul_of_pos_left hd (norm_pos_iff.mpr hn)
  calc _ = |(A t * (familySum d (SelectedAnalysis.crit t)-component d w (SelectedAnalysis.crit t))).re| := by
          simp [realForm,mul_sub]
       _ ≤ _ := Complex.abs_re_le_norm _
       _ < ‖A t*component d w (SelectedAnalysis.crit t)‖ := by simpa only [norm_mul] using hs
       _ = _ := by rw [←hr,Complex.norm_real,Real.norm_eq_abs]

/-- The rejected cells form a subset of the initial grid, so a grid covering
(1-o(1))V has retained length (1-o(1))V. -/
theorem kept_full_length {q J : ℕ} [NeZero q] (d : Family q J) (j : Fin J) {R C : ℝ} (hR : 0≤R)
    (s : ℝ → Finset ℕ) (a : ℝ → ℕ → ℝ)
    (hd : ∀ᶠ T : ℝ in atTop, (s T:Set ℕ).PairwiseDisjoint (fun i => block (a T i) R))
    (hin : ∀ᶠ T : ℝ in atTop, ∀ i ∈ s T, block (a T i) R ⊆ omega T)
    (hcover : Tendsto (fun T : ℝ => R*((s T).card:ℝ)/V T) atTop (𝓝 1))
    (hA1 : ∀ᶠ T : ℝ in atTop, ∀ j, IntegrableOn (logError (d.χ j) T) (omega T) ∧
      (∫ v in omega T, logError (d.χ j) T v) ≤ V T*C*W T^(-(3/8:ℝ))) :
    Tendsto (fun T : ℝ => R*((kept d T (s T) (a T) R).card:ℝ)/V T) atTop (𝓝 1) := by
  classical
  have h := hcover.sub (rejected_vanish d j hR s a hd hin hA1)
  rw [sub_zero] at h
  apply h.congr
  intro T
  have sub : rejected d T (s T) (a T) R ⊆ s T :=
    Finset.union_subset (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)) (Finset.filter_subset _ _)
  have e : ((kept d T (s T) (a T) R).card:ℝ) + ((rejected d T (s T) (a T) R).card:ℝ) = ((s T).card:ℝ) := by
    exact_mod_cast Finset.card_sdiff_add_card_eq_card sub
  rw [←e]
  ring

end W2Selection
