/-
Copyright (c) 2026 Anthropic, PBC. Portions adapted from Zeta23 at
11b6c7e3c927df2658f513b6b68ea7f8929c62c5 under Apache-2.0.
-/
module

public import SelectedAnalysis.W5ComponentCount
public import SelectedAnalysis.W5FormulaChiDisk

public section

noncomputable section
open Set Filter Complex Finset DirichletCharacter
open scoped Topology
namespace W5Formula
variable {q J : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}

lemma exists_far_point (S : Finset ℝ) (a : ℝ) :
    ∃ R : ℝ, a ≤ R ∧ R ≤ a + 1 ∧ ∀ y ∈ S, 1 / (2 * ((S.card : ℝ) + 1)) ≤ |R - y| := by
  classical
  set n : ℕ := S.card with hn
  set δ : ℝ := 1 / (2 * ((n : ℝ) + 1)) with hδ
  have hδpos : 0 < δ := by rw [hδ]; positivity
  have hδn : 2 * ((n : ℝ) + 1) * δ = 1 := by rw [hδ]; field_simp
  set cand : ℕ → ℝ := fun k => a + (2 * (k : ℝ) + 1) * δ with hcand
  by_contra hcon
  push Not at hcon
  have hbad : ∀ k ∈ Finset.range (n + 1), ∃ y ∈ S, |cand k - y| < δ := by
    intro k hk
    have hk' : (k : ℝ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have h1 : a ≤ cand k := by simp only [hcand]; nlinarith
    have h2 : cand k ≤ a + 1 := by
      simp only [hcand]
      have : (2 * (k : ℝ) + 1) * δ ≤ (2 * (n : ℝ) + 1) * δ := by gcongr
      nlinarith
    obtain ⟨y, hy, hlt⟩ := hcon (cand k) h1 h2
    exact ⟨y, hy, hlt⟩
  choose! f hf using hbad
  have hmaps : Set.MapsTo f (Finset.range (n + 1)) S := fun k hk => (hf k hk).1
  obtain ⟨x, hx, y, hy, hxy, hfxy⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to (by simp [hn]) hmaps
  have h1 := (hf x hx).2
  have h2 := (hf y hy).2
  rw [hfxy] at h1
  -- |cand x − cand y| = 2|x − y|δ ≥ 2δ, but < 2δ by the triangle inequality
  have hdist : |cand x - cand y| = 2 * |(x : ℝ) - y| * δ := by
    simp only [hcand]
    rw [show a + (2 * (x:ℝ) + 1) * δ - (a + (2 * (y:ℝ) + 1) * δ) = (2 * δ) * ((x:ℝ) - y) by ring,
      abs_mul, abs_of_pos (by positivity)]
    ring
  have hxy1 : (1 : ℝ) ≤ |(x : ℝ) - y| := by
    rcases Nat.lt_or_gt_of_ne hxy with h | h
    · have : (x : ℝ) + 1 ≤ y := by exact_mod_cast h
      rw [abs_of_nonpos (by linarith)]; linarith
    · have : (y : ℝ) + 1 ≤ x := by exact_mod_cast h
      rw [abs_of_nonneg (by linarith)]; linarith
  have htri : |cand x - cand y| < 2 * δ := by
    calc |cand x - cand y| = |(cand x - f y) - (cand y - f y)| := by ring_nf
      _ ≤ |cand x - f y| + |cand y - f y| := abs_sub _ _
      _ < δ + δ := add_lt_add h1 h2
      _ = 2 * δ := by ring
  rw [hdist] at htri
  nlinarith


lemma isNontrivialZeroL_of_mem_closedBall (hχ1 : χ ≠ 1) {t r : ℝ} (hr : r < 2) {ρ : ℂ}
    (hρ : ρ ∈ Metric.closedBall (2 + t * I) r) (hz : χ.LFunction ρ = 0) : (χ.LFunction ρ=0 ∧ 0<ρ.re ∧ ρ.re<1) := by
  rw [Metric.mem_closedBall, dist_eq_norm] at hρ
  have hre : |ρ.re - 2| ≤ r := by
    have := Complex.abs_re_le_norm (ρ - (2 + t * I))
    simp at this; linarith
  refine ⟨hz, by rw [abs_le] at hre; linarith, ?_⟩
  by_contra h
  exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ1) (not_lt.mp h) hz


private def unitZeros (d : SelectedEnergy.Analytic.Family q J) (j : Fin J) (a : ℝ) : Set ℂ :=
  {z | 0<z.re ∧ z.re<1 ∧ a≤z.im ∧ z.im≤a+1 ∧ (d.χ j).LFunction z=0}

private theorem finite_unitZeros (d : SelectedEnergy.Analytic.Family q J) (j : Fin J) (a : ℝ) :
    (unitZeros d j a).Finite := by
  by_contra h
  have hi : (unitZeros d j a).Infinite := h
  have sub : unitZeros d j a ⊆ Metric.closedBall (0:ℂ) (2+|a|) := by
    rintro z ⟨h₁,h₂,h₃,h₄,_⟩
    change dist z 0 ≤ _
    rw [dist_zero_right]
    have hh := z.norm_le_abs_re_add_abs_im
    rw [abs_of_pos h₁] at hh
    have hI : |z.im|≤ |a|+1 := abs_le.mpr ⟨by linarith [neg_abs_le a],by linarith [le_abs_self a]⟩
    linarith
  obtain ⟨x,_,hx⟩ := hi.exists_accPt_of_subset_isCompact (isCompact_closedBall (0:ℂ) (2+|a|)) sub
  have hf : ∃ᶠ y in 𝓝[≠] x,(d.χ j).LFunction y = 0 := by
    rw [frequently_nhdsWithin_iff]
    exact (accPt_iff_frequently.mp hx).mono fun y hy => ⟨hy.2.2.2.2.2,hy.1⟩
  have ha : AnalyticOnNhd ℂ (d.χ j).LFunction univ := fun w _ =>
    (DirichletCharacter.differentiable_LFunction (d.nonprincipal j)).analyticAt w
  exact ((d.χ j).LFunction_ne_zero_of_one_le_re (s:=2) (Or.inl (d.nonprincipal j)) (by norm_num))
    ((ha.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ (mem_univ x) hf) (mem_univ _))

private theorem cell_card (d : SelectedEnergy.Analytic.Family q J) (i : Fin J) {A : ℝ}
    (hc : W3ZeroShell.UnitCount (W3ZeroShell.mass d i) A) (a : ℝ) :
    (((finite_unitZeros d i a).toFinset.card : ℕ):ℝ) ≤ A*Real.log (2+|a|) := by
  classical
  let S := (finite_unitZeros d i a).toFinset
  have hm (z : ℂ) (hz : z∈S) : z ∈ unitZeros d i a := (finite_unitZeros d i a).mem_toFinset.mp hz
  have hh := hc a S (fun z hz => ⟨(hm z hz).2.2.1,(hm z hz).2.2.2.1⟩)
  apply le_trans _ hh
  change (S.card:ℝ) ≤ _
  rw [Finset.card_eq_sum_ones,Nat.cast_sum]
  apply Finset.sum_le_sum
  intro z hz
  obtain ⟨hr,hR,_,_,h0⟩ := hm z hz
  rw [W3ZeroShell.mass,if_pos ⟨hr,hR,h0⟩]
  have hfin := W2ComponentCount.order_finite d i z
  have hn : analyticOrderAt (d.χ i).LFunction z ≠ 0 := by
    intro eq
    exact (((differentiable_LFunction (d.nonprincipal i)).analyticAt z).analyticOrderAt_eq_zero.mp eq) h0
  have hpos : 0<(analyticOrderAt (d.χ i).LFunction z).toNat := by
    apply Nat.pos_of_ne_zero
    intro e
    have e' := ENat.coe_toNat hfin
    rw [e] at e'
    exact hn e'.symm
  exact_mod_cast hpos

private theorem abs_im_sub_le_norm_sub (s ρ : ℂ) : |s.im-ρ.im|≤‖s-ρ‖ :=
  by simpa only [Complex.sub_im] using Complex.abs_im_le_norm (s-ρ)

set_option maxHeartbeats 1600000 in
/-- Good heights for L(s,χ) (template: Zeta23.WeilEF.good_heights; gap-selection via
exists_far_point + localCountChi; the L'/L bound via L_logDeriv_partial_fraction's count
conjunct, both ±R as in the ζ-case). -/
theorem good_heights_chi (d : SelectedEnergy.Analytic.Family q J) (i : Fin J) :
    ∃ C : ℝ, 0 < C ∧ ∀ j : ℕ, 7 ≤ j →
    ∃ R : ℝ, (j : ℝ) ≤ R ∧ R ≤ (j : ℝ) + 1 ∧
    ∀ s : ℂ, (s.im = R ∨ s.im = -R) → 1/2 ≤ s.re → s.re ≤ 2 →
      (d.χ i).LFunction s ≠ 0 ∧
      ‖logDeriv (d.χ i).LFunction s‖ ≤ C * (Real.log ((q:ℝ) * ((j : ℝ) + 3))) ^ 2 := by
  have hχ1 := d.nonprincipal i
  have hq := d.conductor_gt_one
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq.le
  have hlogq : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg hq1
  classical
  obtain ⟨C,hC,hpf⟩ := W5Disk.L_logDeriv_partial_fraction hχ1
  obtain ⟨A,hA,hLC⟩ := W5ComponentCount.unit_count d i
  let A₀ := A+1
  have hA₀ : 0<A₀ := by dsimp [A₀]; linarith
  refine ⟨2 * C * (48 * A₀ + 3), by positivity, fun j hj => ?_⟩
  have hj7 : (7 : ℝ) ≤ j := by exact_mod_cast hj
  set Lj : ℝ := Real.log ((j : ℝ) + 3) with hLj
  set Lg : ℝ := Real.log ((q : ℝ) * ((j : ℝ) + 3)) with hLg
  have hLgq : Lg = Real.log (q : ℝ) + Lj := by
    rw [hLg, hLj, Real.log_mul (by positivity) (by positivity)]
  have hLj1 : 1 ≤ Lj := by
    rw [hLj, ← Real.log_exp 1]
    apply Real.log_le_log (Real.exp_pos 1)
    have := Real.exp_one_lt_d9; linarith
  have hLjLg : Lj ≤ Lg := by rw [hLgq]; linarith
  have hLg1 : 1 ≤ Lg := hLj1.trans hLjLg
  have hlog2j : Real.log 2 ≤ Lj := by
    rw [hLj]; exact Real.log_le_log (by norm_num) (by linarith)
  have hlog2 : Real.log 2 ≤ Lg := hlog2j.trans hLjLg

  let Fp := (finite_unitZeros d i (j:ℝ)).toFinset
  let Fm := (finite_unitZeros d i (-(j:ℝ)-1)).toFinset
  let S₀ := (Fp.image Complex.im) ∪ (Fm.image (fun z => -z.im))
  let S : Finset ℝ := insert (j:ℝ) (insert ((j:ℝ)+1) S₀)
  have hp := cell_card d i hLC (j:ℝ)
  have hm := cell_card d i hLC (-(j:ℝ)-1)
  change (Fp.card:ℝ) ≤ _ at hp
  change (Fm.card:ℝ) ≤ _ at hm
  rw [abs_of_nonneg (by positivity : 0≤(j:ℝ))] at hp
  rw [abs_of_nonpos (by linarith : -(j:ℝ)-1≤0)] at hm
  have hLp : Real.log (2+(j:ℝ))≤Lj := Real.log_le_log (by positivity) (by linarith)
  have hLm : Real.log (2+-(-(j:ℝ)-1))=Lj := by congr 1; ring
  rw [hLm] at hm
  have hcard : (S.card:ℝ)≤24*A₀*Lg := by
    have h0 : S₀.card ≤ Fp.card+Fm.card := (Finset.card_union_le _ _).trans (Nat.add_le_add Finset.card_image_le Finset.card_image_le)
    have h1 : S.card ≤ S₀.card+2 := by
      dsimp only [S]
      have b1 := Finset.card_insert_le (j:ℝ) (insert ((j:ℝ)+1) S₀)
      have b2 := Finset.card_insert_le ((j:ℝ)+1) S₀
      omega
    have h2 : (S.card:ℝ)≤(Fp.card:ℝ)+Fm.card+2 := by exact_mod_cast (show S.card≤Fp.card+Fm.card+2 by omega)
    dsimp [A₀]
    nlinarith [mul_le_mul_of_nonneg_left hLp hA,mul_le_mul_of_nonneg_left hLjLg hA,mul_nonneg hA (by linarith : 0≤Lg)]
  -- the good height
  obtain ⟨R, hR1, hR2, hfar⟩ := exists_far_point S j
  set δ : ℝ := 1 / (2 * ((S.card : ℝ) + 1)) with hδ
  have hδpos : 0 < δ := by rw [hδ]; positivity
  have hδinv : 1 / δ = 2 * ((S.card : ℝ) + 1) := by rw [hδ, one_div_one_div]
  refine ⟨R, hR1, hR2, fun s hs' hσ1 hσ2 => ?_⟩
  have hR6 : (6 : ℝ) ≤ |R| := by rw [abs_of_nonneg (by linarith)]; linarith
  have hR6' : (6 : ℝ) ≤ |-R| := by rwa [abs_neg]
  have hlogR : Real.log ((q : ℝ) * (|R| + 3)) ≤ 2 * Lg := by
    rw [abs_of_nonneg (by linarith), Real.log_mul (by positivity) (by linarith)]
    have : Real.log (R + 3) ≤ Real.log 2 + Lj := by
      calc Real.log (R + 3) ≤ Real.log (2 * ((j:ℝ) + 3)) := Real.log_le_log (by linarith) (by linarith)
        _ = Real.log 2 + Lj := by rw [Real.log_mul (by norm_num) (by linarith)]
    rw [hLgq]; linarith
  -- s in the conclusion ball of the partial fraction at t = s.im
  have hsball : s ∈ Metric.closedBall (2 + s.im * I) (3 / 2) := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    have : s - (2 + s.im * I) = ((s.re - 2 : ℝ) : ℂ) := by
      apply Complex.ext <;> simp
    rw [this, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg (by linarith)]
    linarith

  have hdlo : δ ≤ R-(j:ℝ) := by
    have hh := hfar (j:ℝ) (Finset.mem_insert_self ..)
    simpa only [abs_of_nonneg (sub_nonneg.mpr hR1)] using hh
  have hdhi : δ ≤ (j:ℝ)+1-R := by
    have hh := hfar ((j:ℝ)+1) (Finset.mem_insert_of_mem (Finset.mem_insert_self ..))
    rw [abs_of_nonpos (sub_nonpos.mpr hR2)] at hh
    linarith
  have hsep (ρ : ℂ) (hρ : 0<ρ.re ∧ ρ.re<1 ∧ (d.χ i).LFunction ρ=0) :
      δ ≤ |s.im-ρ.im| := by
    rcases hs' with he | he
    · rw [he]
      by_cases h₁ : ρ.im < (j:ℝ)
      · exact (by linarith : δ ≤ R-ρ.im).trans (le_abs_self _)
      by_cases h₂ : (j:ℝ)+1 < ρ.im
      · exact (by linarith : δ ≤ -(R-ρ.im)).trans (neg_le_abs _)
      have hf : ρ ∈ Fp := (finite_unitZeros d i _).mem_toFinset.mpr ⟨hρ.1,hρ.2.1,le_of_not_gt h₁,le_of_not_gt h₂,hρ.2.2⟩
      exact hfar ρ.im (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hf))))
    · rw [he,show |(-R)-ρ.im| = |R-(-ρ.im)| by rw [←abs_neg]; ring_nf]
      by_cases h₁ : -ρ.im < (j:ℝ)
      · exact (by linarith : δ ≤ R-(-ρ.im)).trans (le_abs_self _)
      by_cases h₂ : (j:ℝ)+1 < -ρ.im
      · exact (by linarith : δ ≤ -(R-(-ρ.im))).trans (neg_le_abs _)
      have hf : ρ ∈ Fm := (finite_unitZeros d i _).mem_toFinset.mpr ⟨hρ.1,hρ.2.1,by linarith,by linarith,hρ.2.2⟩
      exact hfar (-ρ.im) (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hf))))
  have hordS : ∀ ρ : ℂ, ρ ∈ Metric.closedBall (2 + s.im * I) (22/25 * (91/50)) →
      (d.χ i).LFunction ρ = 0 → δ ≤ ‖s - ρ‖ := by
    intro ρ hb h0
    obtain ⟨_,hr1,hr2⟩ := isNontrivialZeroL_of_mem_closedBall hχ1 (by norm_num) hb h0
    exact (hsep ρ ⟨hr1,hr2,h0⟩).trans (abs_im_sub_le_norm_sub s ρ)
  -- L(s,χ) ≠ 0: s itself would be a zero in the ball at distance 0
  have hζ : (d.χ i).LFunction s ≠ 0 := by
    intro hz
    have h0 := hordS s (Metric.closedBall_subset_closedBall (by norm_num) hsball) hz
    simp at h0; linarith
  refine ⟨hζ, ?_⟩
  -- apply the partial fraction at t := s.im
  have ht6 : (6 : ℝ) ≤ |s.im| := by rcases hs' with h | h <;> rw [h] <;> assumption
  obtain ⟨Z, hZ, hZsum, hZpf⟩ := hpf s.im ht6
  have hZpf' := hZpf s hsball hζ
  have hlogt : Real.log ((q : ℝ) * (|s.im| + 3)) ≤ 2 * Lg := by
    rcases hs' with h | h
    · rw [h]; exact hlogR
    · rw [h, abs_neg]; exact hlogR
  -- the sum over Z
  have hZmem : ∀ ρ ∈ Z, ρ ∈ Metric.closedBall (2 + s.im * I) (22/25 * (91/50)) ∧ (d.χ i).LFunction ρ = 0 := by
    intro ρ hρ
    have : ρ ∈ (↑Z : Set ℂ) := hρ
    rw [hZ] at this
    exact this
  have hsumZ : ‖∑ ρ ∈ Z, (analyticOrderNatAt (d.χ i).LFunction ρ : ℂ) / (s - ρ)‖
      ≤ (C * (2 * Lg)) * (1 / δ) := by
    calc ‖∑ ρ ∈ Z, (analyticOrderNatAt (d.χ i).LFunction ρ : ℂ) / (s - ρ)‖
        ≤ ∑ ρ ∈ Z, ‖(analyticOrderNatAt (d.χ i).LFunction ρ : ℂ) / (s - ρ)‖ := norm_sum_le _ _
      _ ≤ ∑ ρ ∈ Z, (analyticOrderNatAt (d.χ i).LFunction ρ : ℝ) * (1 / δ) := by
          refine Finset.sum_le_sum fun ρ hρ => ?_
          obtain ⟨hρb, hρz⟩ := hZmem ρ hρ
          have hd := hordS ρ hρb hρz
          have hsρ : 0 < ‖s - ρ‖ := lt_of_lt_of_le hδpos hd
          rw [norm_div, Complex.norm_natCast, div_eq_mul_one_div]
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          exact one_div_le_one_div_of_le hδpos hd
      _ = (∑ ρ ∈ Z, (analyticOrderNatAt (d.χ i).LFunction ρ : ℝ)) * (1 / δ) := by rw [Finset.sum_mul]
      _ ≤ (C * (2 * Lg)) * (1 / δ) := by
          refine mul_le_mul_of_nonneg_right (hZsum.trans ?_) (one_div_nonneg.mpr hδpos.le)
          exact mul_le_mul_of_nonneg_left hlogt hC.le
  -- assemble
  have hmain : ‖logDeriv (d.χ i).LFunction s‖ ≤ C * (2 * Lg) + (C * (2 * Lg)) * (1 / δ) := by
    have h1 : ‖logDeriv (d.χ i).LFunction s‖
        ≤ ‖logDeriv (d.χ i).LFunction s - ∑ ρ ∈ Z, (analyticOrderNatAt (d.χ i).LFunction ρ : ℂ) / (s - ρ)‖
          + ‖∑ ρ ∈ Z, (analyticOrderNatAt (d.χ i).LFunction ρ : ℂ) / (s - ρ)‖ := norm_le_norm_sub_add _ _
    have h2 := hZpf'.trans (mul_le_mul_of_nonneg_left hlogt hC.le)
    linarith [hsumZ]
  refine hmain.trans ?_
  rw [hδinv]
  have hc := hcard
  have hA1 := hA₀.le
  -- C·2Lg·(1 + 2(n+1)) ≤ 2C(48A₀+3) Lg²
  have : C * (2 * Lg) + C * (2 * Lg) * (2 * ((S.card : ℝ) + 1))
      = 2 * C * Lg * (2 * (S.card : ℝ) + 3) := by ring
  rw [this]
  have hn : 2 * (S.card : ℝ) + 3 ≤ (48 * A₀ + 3) * Lg := by nlinarith
  calc 2 * C * Lg * (2 * (S.card : ℝ) + 3) ≤ 2 * C * Lg * ((48 * A₀ + 3) * Lg) :=
        mul_le_mul_of_nonneg_left hn (by positivity)
    _ = 2 * C * (48 * A₀ + 3) * Real.log ((q : ℝ) * ((j : ℝ) + 3)) ^ 2 := by rw [hLg]; ring


end W5Formula
