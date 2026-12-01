module

public import SelectedAnalysis.W5ResidueGeometry
public import SelectedAnalysis.W5ShiftDomination
public import SelectedAnalysis.W5DenVertical
public import SelectedAnalysis.W4BlockWinner

@[expose] public section

noncomputable section
open Real Complex Complex.Hadamard Set Filter SelectedEnergy.Analytic W5Shift
open scoped ComplexConjugate Classical Topology
namespace W7Boundary
variable {q J : ℕ} [NeZero q]

/-- The Work 6 normalization of the common completion. -/
def term (d : Family q J) (j : Fin J) (s : ℂ) :=
  W5Den.factor d s * (W2FixedStrip.weight d j * (d.χ j).LFunction s)

theorem sum_term (d : Family q J) (s : ℂ) :
    (∑ j, term d j s) = W5Den.completed d s := by
  simp only [term,← Finset.mul_sum]
  rfl

def single (d : Family q J) (j : Fin J) : Family q 1 where
  conductor_gt_one := d.conductor_gt_one
  allowed_size := by decide
  χ := fun _ => d.χ j
  distinct := fun _ _ _ => Subsingleton.elim _ _
  primitive := fun _ => d.primitive j
  nonprincipal := fun _ => d.nonprincipal j
  sameParity := d.sameParity.imp (fun h _ => h j) (fun h _ => h j)
  b := fun _ => d.b j
  coeff_ne_zero := fun _ => d.coeff_ne_zero j
  θ := fun _ => d.θ j
  phase_compatible := fun _ => d.phase_compatible j

theorem single_completed (d : Family q J) (j : Fin J) (s : ℂ) :
    W5Den.completed (single d j) s = term d j s := by
  simp [W5Den.completed,W5Den.factor,term,familySum,single,W2FixedStrip.weight,
    W2Completion.unit,W2Completion.common_gamma d j]

theorem term_reflected (d : Family q J) (j : Fin J) {s : ℂ} (h : s.im ≠ 0) :
    term d j (1-conj s) = conj (term d j s) := by
  simpa only [single_completed] using W5Den.reflected (single d j) h

def radialLog (d : Family q J) (j : Fin J) (t u : ℝ) :=
  Real.log ‖(d.χ j).completedLFunction (atHeight (1/2+u) t)‖ +
    ((1/2+u)/2)*Real.log (q:ℝ)

theorem radial_log_increment (d : Family q J) (j : Fin J) (hg : ComponentGRH d)
    {t u : ℝ} (hu : 0 ≤ u)
    (hz : ∀ p : zeroOccurrence d j, t ≠ (divisorZeroIndex₀_val p).im) :
    HasSum (fun p : zeroOccurrence d j => loss u (t-(divisorZeroIndex₀_val p).im))
      (radialLog d j t u - radialLog d j t 0) := by
  rcases hu.eq_or_lt with rfl|hu
  · simp [loss]
  have h := true_log_hasSum d j hg t u hu hz
  have eqn : atHeight (1/2) t + (u:ℂ) = atHeight (1/2+u) t := by
    unfold atHeight; push_cast; ring
  dsimp only at h
  rw [eqn] at h
  convert h using 1
  simp [radialLog]
  ring

theorem radial_log_mono (d : Family q J) (j : Fin J) (hg : ComponentGRH d) {t : ℝ}
    (hz : ∀ p : zeroOccurrence d j, t ≠ (divisorZeroIndex₀_val p).im)
    {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    radialLog d j t u ≤ radialLog d j t v := by
  have a := radial_log_increment d j hg hu hz
  have b := radial_log_increment d j hg (hu.trans huv) hz
  have dom (p : zeroOccurrence d j) :
      loss u (t - (divisorZeroIndex₀_val p).im) ≤ loss v (t - (divisorZeroIndex₀_val p).im) := by
    unfold loss
    apply div_le_div_of_nonneg_right _ (by norm_num)
    apply Real.log_le_log (by positivity)
    simp only [div_pow,add_le_add_iff_left]
    exact div_le_div_of_nonneg_right (by nlinarith) (sq_nonneg _)
  linarith [hasSum_le dom a b]

theorem norm_term (d : Family q J) (j : Fin J) {s : ℂ} (hs : 0<s.re) :
    ‖term d j s‖ = |d.b j| * (Real.exp ((s.re/2)*Real.log (q:ℝ)) *
      ‖(d.χ j).completedLFunction s‖) := by
  have e : ‖W5Den.conductorFactor q s‖ = Real.exp ((s.re/2)*Real.log (q:ℝ)) := by
    unfold W5Den.conductorFactor
    rw [Complex.norm_exp]
    congr 1
    simp only [Complex.div_ofNat_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,sub_zero]
    ring
  rw [completed_right d j hs]
  simp only [term,W5Den.factor,W2FixedStrip.weight,W2Completion.unit,norm_mul,e,
    W2Completion.common_gamma d j,Complex.norm_exp_ofReal_mul_I,
    Complex.norm_real, Real.norm_eq_abs,mul_one]
  ring

theorem term_eq_exp (d : Family q J) (j : Fin J) (hg : ComponentGRH d) {t u : ℝ}
    (hz : ∀ p : zeroOccurrence d j, t ≠ (divisorZeroIndex₀_val p).im) (hu : 0≤u) :
    ‖term d j (atHeight (1/2+u) t)‖ = |d.b j| * Real.exp (radialLog d j t u) := by
  have z : (d.χ j).completedLFunction (atHeight (1/2+u) t) ≠ 0 := by
    rcases hu.eq_or_lt with rfl|hh
    · simpa using completed_offzero d j hg hz
    · apply completed_nonzero_right d hg j
      simp [atHeight]; linarith
  have sr : (atHeight (1/2+u) t).re = 1/2+u := by simp [atHeight]
  rw [norm_term d j (by rw [sr]; linarith),sr,radialLog,Real.exp_add,
    Real.exp_log (norm_pos_iff.mpr z),mul_comm (Real.exp _) _]

theorem horizontal_mono (d : Family q J) (j : Fin J) (hg : ComponentGRH d) {t : ℝ}
    (hz : ∀ p : zeroOccurrence d j, t ≠ (divisorZeroIndex₀_val p).im)
    {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    ‖term d j (atHeight (1/2+u) t)‖ ≤ ‖term d j (atHeight (1/2+v) t)‖ := by
  rw [term_eq_exp d j hg hz hu,term_eq_exp d j hg hz (hu.trans huv)]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (radial_log_mono d j hg hz hu huv)) (abs_nonneg _)


open SelectedAnalysis W2Coeff W2Window W2Selection W3Log W4Blocks

def width (T : ℝ) := 1 / Real.log (X T)
def sc (T : ℝ) := Real.sqrt (2/W T)
def margin (T : ℝ) := eps T / sc T
def loc (T v u : ℝ) := atHeight (1/2+u) (v/cT T)
def outerLog (d : Family q J) (j : Fin J) (T v : ℝ) :=
  sc T * Real.log ‖(d.χ j).LFunction (loc T v (width T))‖

theorem sc_pos {T : ℝ} (h : 0<W T) : 0<sc T :=
  Real.sqrt_pos.mpr (div_pos (by norm_num) h)

theorem margin_eq {T : ℝ} (h : 0<W T) :
    margin T = (Real.sqrt 2)⁻¹ * (W T)^(7/16:ℝ) := by
  unfold margin eps sc
  rw [Real.sqrt_div (by norm_num),Real.sqrt_eq_rpow (W T),
    show (7/16:ℝ) = -(1/16:ℝ) + 1/2 by norm_num,Real.rpow_add h]
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
  ring

theorem margin_infty : Tendsto margin atTop atTop := by
  have h := ((tendsto_rpow_atTop (by norm_num : 0<(7/16:ℝ))).comp
    (show Tendsto W atTop atTop from W2Scales.W_atTop)).const_mul_atTop
    (by positivity : 0<(Real.sqrt 2)⁻¹)
  apply h.congr'
  filter_upwards [W2Scales.W_atTop.eventually_gt_atTop 0] with T ht using (margin_eq ht).symm

theorem scale_absorb (C : ℝ) :
    ∀ᶠ T : ℝ in atTop, C*width T*Real.log T ≤ margin T := by
  have h := ((tendsto_rpow_atTop (by norm_num : 0<(5/16:ℝ))).comp
    (show Tendsto W atTop atTop from W2Scales.W_atTop)).eventually_ge_atTop (C*Real.sqrt 2)
  filter_upwards [h,W2Scales.W_atTop.eventually_gt_atTop 0,eventually_gt_atTop (1:ℝ)]
    with T hc hw ht
  have hp : 0<W T := hw
  have hl := Real.log_pos ht
  have sq : 0<Real.sqrt 2 := by positivity
  have ex : 0 < W T^(1/8:ℝ) := Real.rpow_pos_of_pos hp _
  have e : width T*Real.log T = W T^(1/8:ℝ) := by
    unfold width X
    rw [Real.log_rpow (by linarith : 0<T),Real.rpow_neg hp.le]
    field_simp
  rw [mul_assoc,e,margin_eq hp,show (7/16:ℝ) = 5/16 + 1/8 by norm_num,Real.rpow_add hp,←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ ex.le
  change C*Real.sqrt 2 ≤ W T^(5/16:ℝ) at hc
  simpa [div_eq_inv_mul] using ((le_div_iff₀ sq).mpr hc)

theorem factor_arch (d : Family q J) (s : ℂ) :
    W5Den.factor d s = W5Formula.archChi q (W3Gamma.parity (d.χ (W2Completion.anchor d))) s := by
  unfold W5Den.factor W5Den.conductorFactor W5Formula.archChi
  rw [← W5Formula.gammaFactor_parity, Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne q)),
      ←Complex.natCast_log]
  congr 2
  ring

theorem arch_margin (d : Family q J) : ∀ᶠ T : ℝ in atTop, ∀ t ∈ Icc T (2*T),
    Real.log ‖W5Den.factor d (atHeight (1/2+width T) t)‖ -
      Real.log ‖W5Den.factor d (atHeight (1/2) t)‖ ≤ margin T := by
  obtain ⟨C,_,h⟩ := arch_horizontal (d.χ (W2Completion.anchor d))
  have xlim : Tendsto (fun T : ℝ => Real.log (X T)) atTop atTop :=
    Real.tendsto_log_atTop.comp W2Scales.X_atTop
  filter_upwards [scale_absorb C,eventually_ge_atTop (3:ℝ),xlim.eventually_ge_atTop 1] with T hb ht hx t ht'
  have hx' : 0<Real.log (X T) := by linarith
  have ho := h ht (one_div_pos.mpr hx') ((div_le_one hx').mpr hx) ht'
  simpa only [factor_arch,width] using (le_abs_self _).trans (ho.trans hb)

theorem coeff_budget (d : Family q J) : ∀ᶠ T : ℝ in atTop, ∀ w : Fin J,
    (∑ k, |d.b k|)*Real.exp (-(2*margin T)) < |d.b w| := by
  have hl := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (margin_infty.const_mul_atTop (by norm_num : (0:ℝ)<2))).const_mul (∑ k, |d.b k|)
  exact eventually_all.mpr (fun w => by
    simpa only [mul_zero,Function.comp_def] using hl.eventually_lt_const
      (by simpa using abs_pos.mpr (d.coeff_ne_zero w) : (∑ k, |d.b k|)*(0:ℝ) < |d.b w|))

def raw (d : Family q J) (j : Fin J) (s : ℂ) := ‖W5Den.factor d s‖ * ‖(d.χ j).LFunction s‖

theorem term_raw (d : Family q J) (j : Fin J) (s : ℂ) :
    ‖term d j s‖ = |d.b j| *raw d j s := by
  simp [term,W2FixedStrip.weight,W2Completion.unit,raw,Complex.norm_exp_ofReal_mul_I,
    Complex.norm_real,Real.norm_eq_abs,mul_left_comm]

theorem strict_sum (d : Family q J) (w : Fin J) (z : ℂ) {a m : ℝ}
    (hm : 0<m) (ha : 0≤a) (hw : |d.b w| *m ≤ ‖term d w z‖)
    (hsmall : (∑ k, |d.b k|)*a < |d.b w|)
    (hk : ∀ k ≠ w, ‖term d k z‖ ≤ |d.b k| *(a*m)) :
    ‖W5Den.completed d z - term d w z‖ < ‖term d w z‖ := by
  rw [←sum_term,← Finset.sum_erase_add _ _ (Finset.mem_univ w),add_sub_cancel_right]
  refine (norm_sum_le _ _).trans_lt (lt_of_lt_of_le ?_ hw)
  calc
    _ ≤ ∑ k ∈ Finset.univ.erase w, |d.b k| *(a*m) := Finset.sum_le_sum
          fun k h => hk k (Finset.mem_erase.mp h).1
    _ ≤ ∑ k, |d.b k| *(a*m) := Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.erase_subset _ _) fun k _ _ => mul_nonneg (abs_nonneg _) (mul_nonneg ha hm.le)
    _ = ((∑ k, |d.b k|)*a)*m := by rw [← Finset.sum_mul]; ring
    _ < _ := mul_lt_mul_of_pos_right hsmall hm

theorem gap_ratio {x y M : ℝ} (hx : 0<x) (hy : 0<y)
    (h : 2*M ≤ Real.log y - Real.log x) : x ≤ Real.exp (-(2*M))*y := by
  rw [←Real.exp_log hy,←Real.exp_add,←Real.exp_log hx]
  apply Real.exp_le_exp.mpr
  linarith

theorem off_occurrence (d : Family q J) (j : Fin J) (hg : ComponentGRH d) {T v : ℝ}
    (hv : v ∈ omega T) (hvn : v ∉ bad d T) (p : zeroOccurrence d j) :
    v/cT T ≠ (divisorZeroIndex₀_val p).im := by
  intro e
  have eqn : point T v = divisorZeroIndex₀_val p := by
    apply Complex.ext <;> simp [point,crit,occurrence_on_line d j hg p,e]
  exact (good_log d hv hvn j).1 (eqn ▸ (occurrence_carrier d j hg p).1)

theorem loc_zero (T v : ℝ) : loc T v 0 = point T v := by
  simp [loc,atHeight,point,crit]

theorem mixed_normalized (d : Family q J) {T v : ℝ} {w k : Fin J}
    (hv : v ∈ omega T) (hn : v ∉ bad d T)
    (lead : 6*eps T < proxy (d.χ w) T v - proxy (d.χ k) T v)
    (r4 : |outerLog d k T v - proxy (d.χ k) T v| ≤ 3*eps T/2) :
    (7/2)*eps T < normalizedLog (d.χ w) T v - outerLog d k T v := by
  have hw := (good_log d hv hn w).2
  change |normalizedLog (d.χ w) T v - proxy (d.χ w) T v| ≤ eps T at hw
  linarith [(abs_le.mp hw).1,(abs_le.mp r4).2]


theorem normalized_to_raw (d : Family q J) {T : ℝ} (hw : 0<W T)
    {a b : ℂ} (i j : Fin J) (ha : W5Den.factor d a ≠ 0) (hb : W5Den.factor d b ≠ 0)
    (hi : (d.χ i).LFunction a ≠ 0) (hj : (d.χ j).LFunction b ≠ 0)
    (gap : 3*eps T ≤ sc T*Real.log ‖(d.χ j).LFunction b‖ - sc T*Real.log ‖(d.χ i).LFunction a‖)
    (arch : Real.log ‖W5Den.factor d a‖ - Real.log ‖W5Den.factor d b‖ ≤ margin T) :
    raw d i a ≤ Real.exp (-(2*margin T))*raw d j b := by
  have hx := norm_pos_iff.mpr hi
  have hy := norm_pos_iff.mpr hj
  have bnd : 3*margin T ≤ Real.log ‖(d.χ j).LFunction b‖ - Real.log ‖(d.χ i).LFunction a‖ := by
    unfold margin
    rw [mul_div_assoc',div_le_iff₀ (sc_pos hw)]
    linarith only [gap]
  unfold raw
  apply gap_ratio (mul_pos (norm_pos_iff.mpr ha) hx) (mul_pos (norm_pos_iff.mpr hb) hy)
  rw [Real.log_mul (norm_ne_zero_iff.mpr ha) hx.ne',Real.log_mul (norm_ne_zero_iff.mpr hb) hy.ne']
  linarith

def dominates (d : Family q J) (w : Fin J) (s : ℂ) :=
  ‖W5Den.completed d s - term d w s‖ < ‖term d w s‖

theorem window_physical {T v : ℝ} (ht : 1<T) (hv : v ∈ omega T) :
    v/cT T ∈ Icc T (2*T) := by
  have c : 0<cT T := div_pos (Real.log_pos ht) (by positivity)
  rcases hv with ⟨h1,h2⟩
  change cT T * T < v at h1
  change v ≤ 2*(cT T * T) at h2
  exact ⟨(le_div_iff₀ c).mpr (by linarith only [h1]),(div_le_iff₀ c).mpr (by linarith only [h2])⟩

/-- Finite-height four-side estimate from R4 on a kept cell. The alternatives
say the point is on a vertical side, or is on a good horizontal through the cell. -/
theorem four_sides (d : Family q J) (hg : ComponentGRH d) (j₀ : Fin J) {R : ℝ} (hR : 0<R) :
    ∀ᶠ T : ℝ in atTop, ∀ i ∈ keptIndices d T R, ∀ v ∈ block (left d T R i) R,
    (∀ j, |outerLog d j T v - proxy (d.χ j) T v| ≤ 3*eps T/2) →
    ∀ u : ℝ, |u| ≤ width T → (|u| = width T ∨ v ∉ bad d T) →
      dominates d (winner d j₀ T R i) (loc T v u) := by
  classical
  have xlim : Tendsto (fun T : ℝ => Real.log (X T)) atTop atTop :=
    Real.tendsto_log_atTop.comp W2Scales.X_atTop
  filter_upwards [coeff_budget d,arch_margin d,W2Scales.W_atTop.eventually_gt_atTop 0,
    eventually_gt_atTop (1:ℝ),xlim.eventually_gt_atTop 0,V_infty.eventually_ge_atTop R]
    with T hcoeff harch hw ht hx hV i hi v hv r4 u hu side
  let w := winner d j₀ T R i
  have lead (k : Fin J) (hk : k≠w) : 6*eps T < proxy (d.χ w) T v - proxy (d.χ k) T v := by
    dsimp [w,winner]
    simp only [dite_eq_left hi]
    exact ((kept_winner d j₀ hi).choose_spec v hv k (by simpa [w,winner,hi] using hk)).1
  have he : 0<eps T := Real.rpow_pos_of_pos hw _
  have hm : 0≤margin T := div_nonneg he.le (sc_pos hw).le
  have ω := kept_inside d ht hR hV hi hv
  have phys := window_physical ht ω
  have tp : 0<v/cT T := by linarith [phys.1]
  have hn (t : ℝ) : W5Den.factor d (loc T v t) ≠ 0 :=
    W5Den.factor_nonreal (by simpa [loc,atHeight] using tp.ne')
  have wd : 0<width T := one_div_pos.mpr hx
  have out (j : Fin J) : (d.χ j).LFunction (loc T v (width T)) ≠ 0 :=
    W3Log.component_ne_zero_right d hg j (by simp [loc,atHeight]; linarith)
  have rawpos (j : Fin J) (z : ℝ) (hj : (d.χ j).LFunction (loc T v z) ≠ 0) :
      0<raw d j (loc T v z) := mul_pos (norm_pos_iff.mpr (hn _)) (norm_pos_iff.mpr hj)
  have positive : dominates d w (loc T v |u|) := by
    rcases side with equ|good
    · rw [equ]
      apply strict_sum d w _ (rawpos _ _ (out w)) (Real.exp_pos _).le (term_raw d w _).ge (hcoeff w)
      intro k hk
      rw [term_raw]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      apply normalized_to_raw d hw k w (hn _) (hn _) (out k) (out w) _ (by linarith)
      change 3*eps T ≤ outerLog d w T v - outerLog d k T v
      linarith [(abs_le.mp (r4 w)).1,(abs_le.mp (r4 k)).2,lead k hk]
    · have nz (j : Fin J) : (d.χ j).LFunction (loc T v 0) ≠ 0 := by
        rw [loc_zero]; exact (good_log d ω good j).1
      have mono (j : Fin J) {a b : ℝ} (ha : 0≤a) (hab : a≤b) :
          ‖term d j (loc T v a)‖ ≤ ‖term d j (loc T v b)‖ :=
        horizontal_mono d j hg (off_occurrence d j hg ω good) ha hab
      apply strict_sum d w _ (rawpos _ _ (nz w)) (Real.exp_pos _).le
        ((term_raw d w _).ge.trans (mono w le_rfl (abs_nonneg u))) (hcoeff w)
      intro k hk
      refine (mono k (abs_nonneg u) hu).trans ?_
      rw [term_raw]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      apply normalized_to_raw d hw k w (hn _) (hn _) (out k) (nz w)
      · rw [loc_zero]; change 3*eps T ≤ normalizedLog (d.χ w) T v - outerLog d k T v
        linarith [mixed_normalized d ω good (lead k hk) (r4 k)]
      · simpa [loc,add_zero] using harch _ phys
  by_cases hu' : 0≤u
  · simpa only [abs_of_nonneg hu'] using positive
  · have re : loc T v u = 1-conj (loc T v |u|) := by
      rw [abs_of_neg (lt_of_not_ge hu')]
      apply Complex.ext <;> simp [loc,atHeight]; ring
    have im : (loc T v |u|).im ≠ 0 := by simpa [loc,atHeight] using tp.ne'
    change dominates d w _
    unfold dominates at positive ⊢
    rw [re,W5Den.reflected d im,term_reflected d w im,←map_sub]
    simpa only [norm_conj] using positive


abbrev lower (T l : ℝ) := atHeight (1/2-width T) l
abbrev upper (T r : ℝ) := atHeight (1/2+width T) r

/-- Physical endpoints l,r share a retained row; the left/right/bottom/top
sets below are the exact closed rectangle border used by the residue theorem. -/
theorem rectangle_border (d : Family q J) (hg : ComponentGRH d) (j₀ : Fin J)
    {R : ℝ} (hR : 0<R) :
    ∀ᶠ T : ℝ in atTop, ∀ i ∈ keptIndices d T R,
    (∀ v ∈ block (left d T R i) R, ∀ j,
      |outerLog d j T v - proxy (d.χ j) T v| ≤ 3*eps T/2) →
    ∀ l r : ℝ, l ≤ r → cT T*l ∈ block (left d T R i) R →
      cT T*r ∈ block (left d T R i) R → cT T*l ∉ bad d T → cT T*r ∉ bad d T →
      ∀ s ∈ W5Residue.RectangleBorder (lower T l) (upper T r),
        ‖W5Den.completed d s - term d (winner d j₀ T R i) s‖ < ‖term d (winner d j₀ T R i) s‖ := by
  have xlim : Tendsto (fun T : ℝ => Real.log (X T)) atTop atTop :=
    Real.tendsto_log_atTop.comp W2Scales.X_atTop
  filter_upwards [four_sides d hg j₀ hR,eventually_gt_atTop (1:ℝ),xlim.eventually_gt_atTop 0]
    with T hh ht hx i hi r4 l r hlr hl hr hlA hrA s hs
  have wd : 0≤width T := (one_div_pos.mpr hx).le
  have hct : 0<cT T := div_pos (Real.log_pos ht) (by positivity)
  have X0 : (lower T l).re=1/2-width T := by simp [lower,atHeight]
  have X1 : (upper T r).re=1/2+width T := by simp [upper,atHeight]
  have Y0 : (lower T l).im=l := by simp [lower,atHeight]
  have Y1 : (upper T r).im=r := by simp [upper,atHeight]
  have X01 : (1/2:ℝ)-width T ≤ 1/2+width T := by linarith
  have ins := W5Residue.rectangleBorder_subset_rectangle _ _ hs
  simp only [Rectangle,mem_reProdIm,X0,X1,Y0,Y1,uIcc_of_le X01,uIcc_of_le hlr] at ins
  have hv : cT T*s.im ∈ block (left d T R i) R :=
    ⟨hl.1.trans_le (mul_le_mul_of_nonneg_left ins.2.1 hct.le),
      (mul_le_mul_of_nonneg_left ins.2.2 hct.le).trans hr.2⟩
  have eqs : loc T (cT T*s.im) (s.re-1/2) = s := by
    apply Complex.ext <;> simp [loc,atHeight,hct.ne']
  have s1 : |s.re-1/2| ≤ width T := abs_le.mpr ⟨by linarith [ins.1.1],by linarith [ins.1.2]⟩
  have vert0 (e : s.re=(lower T l).re) : |s.re-1/2|=width T := by
    rw [e,X0,show (1/2:ℝ)-width T-1/2 = -width T by ring,abs_neg,abs_of_nonneg wd]
  have vert1 (e : s.re=(upper T r).re) : |s.re-1/2|=width T := by
    rw [e,X1,add_sub_cancel_left,abs_of_nonneg wd]
  have hside : |s.re-1/2| = width T ∨ cT T*s.im ∉ bad d T := by
    rcases hs with ((hb|he)|hb)|he
    · right; rwa [show s.im=l from hb.2.trans Y0]
    · exact Or.inl (vert0 he.1)
    · right; rwa [show s.im=r from hb.2.trans Y1]
    · exact Or.inl (vert1 he.1)
  simpa only [eqs,dominates] using hh i hi _ hv (r4 _ hv) _ s1 hside

end W7Boundary
