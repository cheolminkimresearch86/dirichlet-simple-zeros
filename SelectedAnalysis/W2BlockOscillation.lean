module

public import SelectedAnalysis.W2SelectionBudget

@[expose] public section
set_option maxHeartbeats 800000

noncomputable section
open scoped BigOperators Topology
open Filter Set MeasureTheory SelectedEnergy.Analytic W2Coeff
namespace W2Selection

private theorem cs_algebra (D B A c : ℝ) (hD : 0 ≤ D) (he : D*c=A)
    (hn : 0 ≤ B - (2*c)*A + D*c^2) : A^2 ≤ D*B := by
  subst A
  nlinarith only [mul_nonneg hD hn]

private theorem integral_sq_est {x y : ℝ} (h : x ≤ y) {f : ℝ → ℝ} (hc : Continuous f) :
    (∫ t in x..y, f t)^2 ≤ (y-x)*∫ t in x..y, f t^2 := by
  rcases h.eq_or_lt with rfl|lt
  · simp
  let A := ∫ t in x..y, f t
  let c := A/(y-x)
  have hnn := intervalIntegral.integral_nonneg (μ:=volume) lt.le (f:=fun t => (f t - c)^2) (fun _ _ => sq_nonneg _)
  have pt (t : ℝ) : (f t-c)^2 = f t^2 - (2*c)*f t+c^2 := by ring
  simp_rw [pt] at hnn
  erw [intervalIntegral.integral_add (((hc.pow 2).sub (continuous_const.mul hc)).intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _),
      intervalIntegral.integral_sub ((hc.pow 2).intervalIntegrable _ _) ((continuous_const.mul hc).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const,smul_eq_mul] at hnn
  change 0 ≤ _ - (2*c)*A+(y-x)*c^2 at hnn
  have he : (y-x)*c=A := by dsimp [c]; field_simp [sub_ne_zero.mpr lt.ne']
  exact cs_algebra (y-x) (∫ t in x..y, f t^2) A c (sub_nonneg.mpr lt.le) he hnn

theorem derivative_cont {q : ℕ} (χ : DirichletCharacter ℂ q) (T : ℝ) :
    Continuous (deriv (proxy χ T)) := by
  have h (v : ℝ) := short_derivative χ T (X T) (W2A6.N T) v
  change Continuous (fun v => deriv (shortU χ T (X T) (W2A6.N T)) v)
  simp_rw [h]
  exact Complex.continuous_re.comp ((W2Calls.dp_continuous _).comp (continuous_id.div_const _))

def cost {q : ℕ} (χ : DirichletCharacter ℂ q) (T : ℝ) (B : Set ℝ) :=
  ∫ v in B, (deriv (proxy χ T) v)^2

theorem oscillation_sq {q : ℕ} (χ : DirichletCharacter ℂ q) (T : ℝ) {l R x y : ℝ}
    (hx : x ∈ Icc l (l+R)) (hy : y ∈ Icc l (l+R)) :
    |proxy χ T x - proxy χ T y|^2 ≤ R*cost χ T (block l R) := by
  wlog hxy : x≤y generalizing x y
  · rw [abs_sub_comm]
    exact this hy hx (le_of_not_ge hxy)
  let f := deriv (proxy χ T)
  have hc : Continuous f := derivative_cont χ T
  have hder (v : ℝ) : HasDerivAt (proxy χ T) (f v) v := by
    exact (short_hasDerivAt _ _ _ _ _).differentiableAt.hasDerivAt
  have eqi := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ => hder v) (hc.intervalIntegrable x y)
  have h := integral_sq_est hxy hc
  rw [eqi,intervalIntegral.integral_of_le hxy] at h
  have hs : Ioc x y ⊆ block l R := Ioc_subset_Ioc hx.1 hy.2
  have ho : 0≤ ∫ z in Ioc x y, f z^2 := integral_nonneg (fun _ => sq_nonneg _)
  have hi : IntegrableOn (fun z => f z^2) (block l R) :=
    (hc.pow 2).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hm := setIntegral_mono_set hi (ae_of_all _ (fun _ => sq_nonneg _)) (ae_of_all _ hs)
  rw [sq_abs,sub_sq_comm]
  apply h.trans
  exact mul_le_mul (by linarith [hx.1,hy.2]) hm ho (by linarith [hx.1,hx.2])

def rough {q J : ℕ} [NeZero q] (d : Family q J) (T : ℝ) (s : Finset ℕ) (a : ℕ → ℝ) (R : ℝ) : Finset ℕ := by
  classical
  exact s.filter fun i => ∃ j x y, x ∈ Icc (a i) (a i+R) ∧ y ∈ Icc (a i) (a i+R) ∧
    eps T < |proxy (d.χ j) T x - proxy (d.χ j) T y|

theorem smooth_retained {q J : ℕ} [NeZero q] {d : Family q J} {T : ℝ} {s : Finset ℕ}
    {a : ℕ → ℝ} {R : ℝ} {i : ℕ} (h : i ∈ s \ rough d T s a R) (j : Fin J) {x y : ℝ}
    (hx : x ∈ Icc (a i) (a i+R)) (hy : y ∈ Icc (a i) (a i+R)) :
    |proxy (d.χ j) T x - proxy (d.χ j) T y| ≤ eps T := by
  classical
  by_contra! h'
  exact (Finset.mem_sdiff.mp h).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp h).1,j,x,y,hx,hy,h'⟩)

theorem rough_cost {q J : ℕ} [NeZero q] (d : Family q J) {T R : ℝ} (hR : 0≤R) (hw : 0<W T)
    (s : Finset ℕ) (a : ℕ → ℝ) (hd : (s:Set ℕ).PairwiseDisjoint (fun i => block (a i) R))
    (hin : ∀ i ∈ s, block (a i) R ⊆ omega T) :
    ((rough d T s a R).card:ℝ) * (eps T)^2 ≤ R * ∑ j, cost (d.χ j) T (omega T) := by
  classical
  let b := rough d T s a R
  have sub : b ⊆ s := Finset.filter_subset _ _
  have h0 (j : Fin J) (E : Set ℝ) : 0≤cost (d.χ j) T E := integral_nonneg fun _ => sq_nonneg _
  have hs (i : ℕ) (hi : i∈b) : (eps T)^2 ≤ R*∑ j,cost (d.χ j) T (block (a i) R) := by
    obtain ⟨j,x,y,hx,hy,h⟩ := (Finset.mem_filter.mp hi).2
    apply (pow_le_pow_left₀ ((Real.rpow_pos_of_pos hw _).le : 0≤eps T) h.le 2).trans
    exact (oscillation_sq (d.χ j) T hx hy).trans (mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (fun j _ => h0 j _) (Finset.mem_univ j)) hR)
  have hsum (j : Fin J) : ∑ i ∈ b,cost (d.χ j) T (block (a i) R) ≤ cost (d.χ j) T (omega T) := by
    unfold cost
    rw [←integral_biUnion_finset (μ:=volume) (s:=fun i => block (a i) R) (f:=fun z => (deriv (proxy (d.χ j) T) z)^2) b (fun _ _ => measurableSet_Ioc)
      (fun i hi k hk hik => hd (sub hi) (sub hk) hik)
      (fun i _ => ((derivative_cont _ _).pow 2).integrableOn_Icc.mono_set Ioc_subset_Icc_self)]
    apply setIntegral_mono_set (((derivative_cont _ _).pow 2).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      (ae_of_all _ (fun _ => sq_nonneg _))
    apply ae_of_all
    intro v hv
    obtain ⟨i,hi,h⟩ := mem_iUnion₂.mp hv
    exact hin i (sub hi) h
  calc _ = ∑ _ ∈ b, (eps T)^2 := by simp [b]
       _ ≤ ∑ i ∈ b, R * ∑ j,cost (d.χ j) T (block (a i) R) := Finset.sum_le_sum hs
       _ = R * ∑ j, ∑ i ∈ b,cost (d.χ j) T (block (a i) R) := by rw [←Finset.mul_sum,Finset.sum_comm]
       _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hsum j) hR

private theorem avg_eq_cost {q : ℕ} (χ : DirichletCharacter ℂ q) {T : ℝ} (hT : 1<T) :
    W2A6.avg χ T = cost χ T (omega T) / V T := by
  have hV : 0<V T := mul_pos (div_pos (Real.log_pos hT) (mul_pos (by norm_num) Real.pi_pos)) (by linarith)
  unfold W2A6.avg
  rw [show cT T*(T+T) = 2*V T by unfold V; ring, intervalIntegral.integral_of_le (show cT T*T≤2*V T by change V T≤_; linarith)]
  unfold cost omega V proxy
  ring

theorem rough_rate {q J : ℕ} [NeZero q] (d : Family q J) {R : ℝ} (hR : 0≤R)
    (s : ℝ → Finset ℕ) (a : ℝ → ℕ → ℝ)
    (hd : ∀ᶠ T : ℝ in atTop, (s T:Set ℕ).PairwiseDisjoint (fun i => block (a T i) R))
    (hin : ∀ᶠ T : ℝ in atTop, ∀ i ∈ s T, block (a T i) R ⊆ omega T) :
    ∀ᶠ T : ℝ in atTop, R*((rough d T (s T) (a T) R).card:ℝ)/V T ≤
      R^2*(J:ℝ)*(96*Real.pi^2)*W T^(-(9/8:ℝ)) := by
  have hA : ∀ᶠ T : ℝ in atTop, ∀ j, W2A6.avg (d.χ j) T ≤ (96*Real.pi^2) * W T ^ (-(5/4:ℝ)) :=
    eventually_all.mpr fun j => W2A6.normalized_derivative_A6 (d.χ j)
  filter_upwards [hd,hin,hA,eventually_gt_atTop (1:ℝ), W2Scales.W_atTop.eventually_gt_atTop 0]
    with T hdis hb hA hT hw
  have hwt : 0<W T := hw
  have hV : 0<V T := mul_pos (div_pos (Real.log_pos hT) (mul_pos (by norm_num) Real.pi_pos)) (by linarith)
  have he : 0<(eps T)^2 := sq_pos_of_pos (Real.rpow_pos_of_pos hwt _)
  let n := ((rough d T (s T) (a T) R).card:ℝ)
  have hc := rough_cost d hR hwt (s T) (a T) hdis hb
  have hv : n*eps T^2 ≤ R*((J:ℝ)*((96*Real.pi^2)*W T^(-(5/4:ℝ))*V T)) := by
    apply hc.trans (mul_le_mul_of_nonneg_left _ hR)
    calc _ ≤ ∑ _ : Fin J, (96*Real.pi^2)*W T^(-(5/4:ℝ))*V T := by
            apply Finset.sum_le_sum
            intro j _
            apply (div_le_iff₀ hV).mp
            simpa only [←avg_eq_cost _ hT] using hA j
         _ = _ := by simp
  have hn := (le_div_iff₀ he).mpr hv
  apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hn hR) hV.le).trans_eq
  have ee : eps T ^ 2 = W T ^ (-(1/8:ℝ)) := by
    unfold eps
    rw [←Real.rpow_mul_natCast hwt.le]
    norm_num
  rw [ee,show -(9/8:ℝ) = -(5/4:ℝ)-(-(1/8:ℝ)) by norm_num,Real.rpow_sub hwt]
  field_simp
  <;> ring

theorem rough_vanish {q J : ℕ} [NeZero q] (d : Family q J) {R : ℝ} (hR : 0≤R)
    (s : ℝ → Finset ℕ) (a : ℝ → ℕ → ℝ)
    (hd : ∀ᶠ T : ℝ in atTop, (s T:Set ℕ).PairwiseDisjoint (fun i => block (a T i) R))
    (hin : ∀ᶠ T : ℝ in atTop, ∀ i ∈ s T, block (a T i) R ⊆ omega T) :
    Tendsto (fun T : ℝ => R*((rough d T (s T) (a T) R).card:ℝ)/V T) atTop (𝓝 0) := by
  have h := (tendsto_rpow_neg_atTop (by norm_num : 0<(9/8:ℝ))).comp (show Tendsto W atTop atTop from W2Scales.W_atTop)
  have lim : Tendsto (fun T : ℝ => R^2*(J:ℝ)*(96*Real.pi^2)*W T^(-(9/8:ℝ))) atTop (𝓝 0) := by
    simpa only [Function.comp_def,mul_zero] using h.const_mul (R^2*(J:ℝ)*(96*Real.pi^2))
  apply squeeze_zero' _ (rough_rate d hR s a hd hin) lim
  filter_upwards [eventually_gt_atTop (1:ℝ)] with T ht
  have hV : 0<V T := mul_pos (div_pos (Real.log_pos ht) (mul_pos (by norm_num) Real.pi_pos)) (by linarith)
  positivity

def normalizedLog {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T v : ℝ) :=
  Real.sqrt (2 / W T) * Real.log ‖χ.LFunction (point T v)‖

/-- Separation at one proxy point propagates to true logarithmic gaps at every good point
of a block whose derivative oscillations passed the quantitative test. -/
theorem actual_margin {q J : ℕ} [NeZero q] (d : Family q J) {T R : ℝ} {s : Finset ℕ}
    {a : ℕ → ℝ} {i : ℕ} (hi : i ∈ s \ rough d T s a R) {z v : ℝ}
    (hz : z ∈ Icc (a i) (a i+R)) (hv : v ∈ Icc (a i) (a i+R)) (hwin : v ∈ omega T)
    (hgood : v ∉ bad d T) {w j : Fin J}
    (hmargin : 8 * eps T < proxy (d.χ w) T z - proxy (d.χ j) T z) :
    4 * eps T < normalizedLog (d.χ w) T v - normalizedLog (d.χ j) T v := by
  have hw := (good_log d hwin hgood w).2
  have hj := (good_log d hwin hgood j).2
  change |normalizedLog (d.χ w) T v - proxy (d.χ w) T v| ≤ eps T at hw
  change |normalizedLog (d.χ j) T v - proxy (d.χ j) T v| ≤ eps T at hj
  have dw := smooth_retained hi w hv hz
  have dj := smooth_retained hi j hv hz
  linarith [(abs_le.mp hw).1,(abs_le.mp hj).2,(abs_le.mp dw).1,(abs_le.mp dj).2]

end W2Selection
