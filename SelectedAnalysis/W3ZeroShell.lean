module

public import SelectedAnalysis.W3ZeroMass

@[expose] public section

noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace W3ZeroShell

private theorem log_cap {T u : ℝ} {n : ℕ} (hT : 2 ≤ T) (hlog : 1 ≤ Real.log T)
    (hu : |u|≤2*T+n+1) : Real.log (2+|u|) ≤ 5*(n+1)*Real.log T := by
  have hn : 0≤(n:ℝ) := by positivity
  have hp : 0 < T := by linarith
  have he : 2+|u| ≤ 5*T*((n:ℝ)+1) := by nlinarith [mul_nonneg (sub_nonneg.mpr hT) hn]
  calc
    _ ≤ Real.log (5*T*((n:ℝ)+1)) := Real.log_le_log (by positivity) he
    _ = Real.log 5 + Real.log T + Real.log ((n:ℝ)+1) := by
      rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by norm_num) hp.ne']
    _ ≤ _ := by nlinarith [Real.log_le_sub_one_of_pos (show 0 < (5:ℝ) by norm_num),
      Real.log_le_sub_one_of_pos (show 0 < (n:ℝ)+1 by positivity),
      mul_nonneg hn (sub_nonneg.mpr hlog)]

private theorem shell_mass {w : ℂ → ℝ} {C T t : ℝ} (hc : 0≤C) (count : UnitCount w C)
    (hT : 2≤T) (hlog : 1≤Real.log T) (ht : t ∈ Icc T (2*T))
    (F : Finset ℂ) (n : ℕ) (hf : ∀ z ∈ F, ⌊|t-z.im|⌋₊=n) :
    ∑ z ∈ F, w z ≤ 10*C*Real.log T*((n:ℝ)+1) := by
  classical
  let P := F.filter (fun z => t ≤ z.im)
  let M := F.filter (fun z => ¬t ≤ z.im)
  have hp := count (t+n) P (fun z hz => (by
    obtain ⟨hzf,hpos⟩ := Finset.mem_filter.mp hz
    have h1 := Nat.floor_le (abs_nonneg (t-z.im))
    have h2 := Nat.lt_floor_add_one |t-z.im|
    rw [hf z hzf,abs_of_nonpos (by linarith)] at h1 h2
    constructor <;> linarith : z.im ∈ Icc (t+(n:ℝ)) (t+n+1)))
  have hm := count (t-n-1) M (fun z hz => (by
    obtain ⟨hzf,hneg⟩ := Finset.mem_filter.mp hz
    have h1 := Nat.floor_le (abs_nonneg (t-z.im))
    have h2 := Nat.lt_floor_add_one |t-z.im|
    rw [hf z hzf,abs_of_nonneg (by linarith)] at h1 h2
    constructor <;> linarith : z.im ∈ Icc (t-(n:ℝ)-1) (t-n-1+1)))
  have h1 := mul_le_mul_of_nonneg_left (log_cap (n:=n) hT hlog
    (show |t+(n:ℝ)|≤2*T+n+1 from abs_le.mpr ⟨by linarith [ht.1, Nat.cast_nonneg (α:=ℝ) n], by linarith [ht.2]⟩)) hc
  have h2 := mul_le_mul_of_nonneg_left (log_cap (n:=n) hT hlog
    (show |t-(n:ℝ)-1|≤2*T+n+1 from abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2, Nat.cast_nonneg (α:=ℝ) n]⟩)) hc
  calc
    _ = (∑ z ∈ P, w z) + ∑ z ∈ M, w z :=
      (Finset.sum_filter_add_sum_filter_not F _ _).symm
    _ ≤ _ := by linarith only [hp.trans h1,hm.trans h2]

def s2 (n : ℕ) : ℝ := 1/((n:ℝ)+1)^2
private theorem s2_sum : Summable s2 := by
  have h := (summable_nat_add_iff (f:=fun n : ℕ => ((n:ℝ)^2)⁻¹) 1).2
    (Real.summable_nat_pow_inv.mpr (by norm_num : 1<2))
  change Summable (fun n : ℕ => 1/((n:ℝ)+1)^2)
  simpa [one_div] using h

theorem decay5 (K : SchwartzMap ℝ ℝ) : ∃ M : ℝ, 0≤M ∧ ∀ x : ℝ, (1+|x|)^5*|K x| ≤ M := by
  have h := fun x => SchwartzMap.one_add_le_sup_seminorm_apply (𝕜:=ℝ) (m:=(5,0)) (k:=5) (n:=0)
    (le_refl _) (le_refl _) K x
  simp only [norm_iteratedFDeriv_zero,Real.norm_eq_abs] at h
  refine ⟨_, ?_, h⟩
  exact (abs_nonneg (K 0)).trans (by simpa using h 0)

private theorem sum_bound {w : ℂ → ℝ} {C T t c M B : ℝ} {K : ℝ → ℝ}
    (wn : ∀ z, 0≤w z) (hc : 0≤C) (count : UnitCount w C)
    (hT : 2≤T) (hlog : 1≤Real.log T) (ht : t ∈ Icc T (2*T))
    (cge : 1≤c) (hn : 0≤M) (hk : ∀ x, (1+|x|)^5*|K x| ≤ M)
    (bpos : 0 < B) (F : Finset ℂ) (large : ∀ z ∈ F, B ≤ 1 + c*|t-z.im|) :
    ∑ z ∈ F, |w z * K (c*t-c*z.im)| ≤
      ((10*C*Real.log T)*M/B^2) * ∑' n, s2 n := by
  classical
  let g := fun z : ℂ => ⌊|t-z.im|⌋₊
  let D := 10*C*Real.log T*M/B^2
  have Dnn : 0≤D := by dsimp [D]; positivity [show 0≤Real.log T by linarith]
  rw [← Finset.sum_fiberwise_of_maps_to (s:=F) (t:=F.image g) (fun _ hz => Finset.mem_image_of_mem g hz)]
  calc
    _ ≤ ∑ n ∈ F.image g, D * s2 n := by
      apply Finset.sum_le_sum
      intro n _
      let G := F.filter (fun z => g z=n)
      have sm := shell_mass hc count hT hlog ht G n (fun z hz => (Finset.mem_filter.mp hz).2)
      have hn1 : 0 < (n:ℝ)+1 := by positivity
      have point (z : ℂ) (hz : z∈G) :
          |w z * K (c*t-c*z.im)| ≤ w z * (M / (((n:ℝ)+1)^3 * B^2)) := by
        obtain ⟨hzf,he⟩ := Finset.mem_filter.mp hz
        have fl := Nat.floor_le (abs_nonneg (t-z.im))
        change (g z:ℝ) ≤ _ at fl
        rw [he] at fl
        have cd : 0 ≤ c := by linarith
        have a1 : (n:ℝ)+1 ≤ 1+c*|t-z.im| := by
          nlinarith [mul_nonneg (sub_nonneg.mpr cge) (abs_nonneg (t-z.im))]
        have a2 := large z hzf
        have h5 := hk (c*t-c*z.im)
        rw [←mul_sub,abs_mul,abs_of_nonneg cd] at h5
        rw [←mul_sub,abs_mul,abs_of_nonneg (wn z)]
        apply mul_le_mul_of_nonneg_left _ (wn z)
        apply (le_div_iff₀ (by positivity)).2
        have hh : ((n:ℝ)+1)^3 * B^2 ≤ (1+c*|t-z.im|)^5 := by
          calc _ ≤ (1+c*|t-z.im|)^3 * (1+c*|t-z.im|)^2 := by gcongr
               _ = _ := by ring
        exact (mul_le_mul_of_nonneg_left hh (abs_nonneg _)).trans (by simpa [mul_comm] using h5)
      change (∑ z ∈ G, _) ≤ _
      calc _ ≤ ∑ z ∈ G, w z*(M / (((n:ℝ)+1)^3 * B^2)) := Finset.sum_le_sum point
           _ = (∑ z ∈ G, w z)*(M / (((n:ℝ)+1)^3 * B^2)) := (Finset.sum_mul ..).symm
           _ ≤ (10*C*Real.log T*((n:ℝ)+1))*(M / (((n:ℝ)+1)^3 * B^2)) :=
             mul_le_mul_of_nonneg_right sm (by positivity)
           _ = D * s2 n := by dsimp [D,s2]; field_simp <;> ring
    _ ≤ _ := by
      rw [←Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (s2_sum.sum_le_tsum _ (fun _ _ => by unfold s2; positivity)) Dnn


/-- Absolute summability and an explicit tail estimate for any predicate selecting ordinates
separated enough to make 1 + c |t−Im z| ≥ B. No interchange with a height integral is needed. -/
theorem absolute_selected {w : ℂ → ℝ} {C T t c M B : ℝ} {K : ℝ → ℝ}
    (wn : ∀ z, 0≤w z) (hc : 0≤C) (count : UnitCount w C)
    (hT : 2≤T) (hlog : 1≤Real.log T) (ht : t ∈ Icc T (2*T))
    (cge : 1≤c) (hn : 0≤M) (hk : ∀ x, (1+|x|)^5*|K x| ≤ M)
    (bpos : 0 < B) (P : Set ℂ) (large : ∀ z ∈ P, B ≤ 1+c*|t-z.im|) :
    Summable (fun z => |P.indicator (fun z : ℂ => w z*K (c*t-c*z.im)) z|) ∧
    |∑' z, P.indicator (fun z : ℂ => w z*K (c*t-c*z.im)) z| ≤
      (10*C*Real.log T*M/B^2)*(∑' n, s2 n) := by
  classical
  let f := P.indicator (fun z : ℂ => w z * K (c*t - c*z.im))
  have hh (F : Finset ℂ) : ∑ z ∈ F, |f z| ≤
      (10*C*Real.log T*M/B^2)*(∑' n, s2 n) := by
    have he : ∑ z ∈ F, |f z| = ∑ z ∈ F.filter (fun z => z∈P), |w z*K (c*t-c*z.im)| := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro z _
      by_cases hz : z∈P <;> simp [f,hz]
    rw [he]
    exact sum_bound wn hc count hT hlog ht cge hn hk bpos _ (fun z hz => large z (Finset.mem_filter.mp hz).2)
  have sm := summable_of_sum_le (f:=fun z => |f z|) (fun _ => abs_nonneg _) hh
  exact ⟨sm, (by
    rw [←Real.norm_eq_abs]
    exact (norm_tsum_le_tsum_norm (by simpa only [Real.norm_eq_abs] using sm)).trans
      (by simpa only [Real.norm_eq_abs] using Real.tsum_le_of_sum_le (f:=fun z => |f z|) (fun _ => abs_nonneg _) hh))⟩

def tailConstant (C M : ℝ) := 10*C*M*∑' n, s2 n

private theorem inWindow_sum {q J : ℕ} [NeZero q] (d : SelectedEnergy.Analytic.Family q J)
    (j : Fin J) (K : ℝ → ℝ) (T v : ℝ) :
    HasSum (fun z : ℂ => if T<z.im ∧ z.im≤2*T then mass d j z*K (v-W2Coeff.cT T*z.im) else 0)
      (W2ComponentCount.actualD d j K T v) := by
  classical
  let F := (W2ComponentCount.zeros_finite d j T).toFinset
  let f := fun z : ℂ => if T<z.im ∧ z.im≤2*T then mass d j z*K (v-W2Coeff.cT T*z.im) else 0
  have hf : ∀ z ∉ F, f z = 0 := by
    intro z hz
    change z ∉ (W2ComponentCount.zeros_finite d j T).toFinset at hz
    simp only [Set.Finite.mem_toFinset] at hz
    by_cases hi : T<z.im ∧ z.im≤2*T
    · have no : ¬(0<z.re ∧ z.re<1 ∧ (d.χ j).LFunction z=0) := by
        rintro ⟨a,b,e⟩
        exact hz ⟨a,b,hi.1,hi.2,e⟩
      simp [f,hi,mass,no]
    · simp [f,hi]
  have h : HasSum f (∑ z ∈ F, f z) := hasSum_sum_of_ne_finset_zero (f:=f) (s:=F) hf
  convert h using 1
  unfold W2ComponentCount.actualD
  apply Finset.sum_congr rfl
  intro z hz
  have he : z∈W2ComponentCount.zeros d j T := (W2ComponentCount.zeros_finite d j T).mem_toFinset.mp hz
  obtain ⟨a,b,l,r,e⟩ := he
  simp [f,mass,a,b,l,r,e,AnalyticAt.order]

/-- Uniform global bound and improved interior bound on the actual error of dropping
all zeros outside the half-open dyadic window. The global sum includes negative
ordinates and the central root. -/
theorem truncation {q J : ℕ} [NeZero q] (d : SelectedEnergy.Analytic.Family q J)
    (j : Fin J) (K : SchwartzMap ℝ ℝ) {C : ℝ} (hc : 0≤C) (count : UnitCount (mass d j) C) :
    ∃ E : ℝ, ∀ᶠ T in atTop, ∀ t ∈ Icc T (2*T),
      Summable (fun z : ℂ => |mass d j z*K (W2Coeff.cT T*t-W2Coeff.cT T*z.im)|) ∧
      |signedD d j K T (W2Coeff.cT T*t)-W2ComponentCount.actualD d j K T (W2Coeff.cT T*t)| ≤ E*Real.log T ∧
      (t ∈ Icc (T+1) (2*T-1) →
        |signedD d j K T (W2Coeff.cT T*t)-W2ComponentCount.actualD d j K T (W2Coeff.cT T*t)| ≤
        E*Real.log T/(W2Coeff.cT T)^2) := by
  classical
  obtain ⟨M,hn,hk⟩ := decay5 K
  refine ⟨tailConstant C M, ?_⟩
  filter_upwards [eventually_ge_atTop (2:ℝ), Real.tendsto_log_atTop.eventually_ge_atTop 1,
    Real.tendsto_log_atTop.eventually_ge_atTop (2*Real.pi)] with T hT hlog hpi
  intro t ht
  let c := W2Coeff.cT T
  have hcg : 1 ≤ c := (le_div_iff₀ (show 0<(2:ℝ)*Real.pi by positivity)).2 (by simpa using hpi)
  let P := {z : ℂ | ¬(T<z.im ∧ z.im≤2*T)}
  let f := fun z : ℂ => mass d j z * K (c*t - c*z.im)
  have absGlob := absolute_selected (mass_nonneg d j) hc count hT hlog ht hcg hn hk zero_lt_one
    Set.univ (fun z _ => by nlinarith [mul_nonneg (show 0≤c by linarith) (abs_nonneg (t-z.im))])
  have glob : Summable (fun z => |f z|) := by simpa [f,c] using absGlob.1
  have tay (B : ℝ) (hb : 0<B) (large : ∀ z ∈ P, B≤1+c*|t-z.im|) :
      |signedD d j K T (c*t)-W2ComponentCount.actualD d j K T (c*t)| ≤
        tailConstant C M * Real.log T/B^2 := by
    have tail := absolute_selected (mass_nonneg d j) hc count hT hlog ht hcg hn hk hb P large
    have hsum : Summable f := Summable.of_norm (by simpa only [Real.norm_eq_abs] using glob)
    have h := hsum.hasSum.sub (inWindow_sum d j K T (c*t))
    have hh : HasSum (P.indicator f) (signedD d j K T (c*t)-W2ComponentCount.actualD d j K T (c*t)) := by
      convert h using 1
      · funext z
        by_cases hi : T<z.im ∧ z.im≤2*T <;> simp [P,f,hi,c]
      · rfl
    rw [←hh.tsum_eq]
    exact tail.2.trans_eq (by unfold tailConstant; ring)
  refine ⟨glob, ?_, ?_⟩
  · simpa using tay 1 zero_lt_one (fun z _ => by nlinarith [mul_nonneg (show 0≤c by linarith) (abs_nonneg (t-z.im))])
  · intro hmid
    apply tay c (by linarith)
    intro z hz
    change ¬(T<z.im ∧ z.im≤2*T) at hz
    have gap : 1 ≤ |t-z.im| := by
      rcases not_and_or.mp hz with hl|hr
      · exact (by linarith [hmid.1] : 1≤t-z.im) |>.trans (le_abs_self _)
      · exact (by linarith [hmid.2] : 1≤-(t-z.im)) |>.trans (neg_le_abs _)
    nlinarith [mul_nonneg (show 0≤c by linarith) (sub_nonneg.mpr gap)]

end W3ZeroShell
