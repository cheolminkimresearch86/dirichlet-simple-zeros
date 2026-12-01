module

public import SelectedAnalysis.W2FixedStrip

public section
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

noncomputable section
open Filter Topology Set Complex DirichletCharacter SelectedEnergy.Analytic W2FixedStrip
open scoped BigOperators ComplexConjugate Classical
namespace W5Den
variable {q J : ℕ} [NeZero q]

-- The following tail comparison specializes the parent W2FixedStrip proof
-- with a relative-error budget. The estimate holds simultaneously at every height.
private theorem coeff_exists (d : Family q J) : ∃ n : ℕ, coeff d (n+1) ≠ 0 := by
  by_contra! hz
  let c : Fin J → (ZMod q →* ℂ) := fun j => (d.χ j).toMonoidHom
  have hinj : Function.Injective c := by
    intro i j h
    apply d.distinct
    apply MulChar.ext'
    exact fun x => DFunLike.congr_fun h x
  have hind := (linearIndependent_monoidHom (ZMod q) ℂ).comp c hinj
  have hsum : (∑ j, weight d j • ((c j : ZMod q → ℂ))) = 0 := by
    funext x
    have hn : 0 < x.val + q := by have := d.conductor_gt_one; omega
    obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    have h := hz m
    change coeff d m.succ = 0 at h
    rw [←hm] at h
    simpa [coeff,c,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using h
  let j := W2Completion.anchor d
  have h := linearIndependent_iff'.mp hind Finset.univ (weight d) hsum j (Finset.mem_univ _)
  exact (mul_ne_zero (by exact_mod_cast d.coeff_ne_zero j) (Complex.exp_ne_zero _)) h

/-- Absolute tails are real L-series evaluated at Re(s). The omitted index is k. -/
private def tail (f : ℕ→ℂ) (k : ℕ) (m : ℕ) : ℂ := if m=k then 0 else (‖f m‖:ℝ)

private lemma major_term (f : ℕ→ℂ) (k : ℕ) (s : ℂ) (m : ℕ) :
    LSeries.term (tail f k) s.re m =
      ((‖if m=k then 0 else LSeries.term f s m‖:ℝ):ℂ) := by
  by_cases hm : m=0
  · subst m
    simp
  by_cases hk : m=k
  · subst m; simp [tail,LSeries.term]
  simp only [if_neg hk,LSeries.norm_term_eq,if_neg hm,Complex.ofReal_div]
  rw [LSeries.term_of_ne_zero hm]
  simp only [tail,if_neg hk]
  rw [ofReal_cpow (Nat.cast_nonneg _),ofReal_natCast]

private lemma normalized_right {f : ℕ → ℂ} {n : ℕ}
    (hn : f (n+1)≠0) (first : ∀ m ≤ n, m≠0 → f m=0)
    (hs : ∀ {s : ℂ}, 1 < s.re → LSeriesSummable f s) :
    ∃ R : ℝ, 1 < R ∧ ∀ s : ℂ, R ≤ s.re → ‖(n+1:ℂ)^s * LSeries f s / f (n+1) - 1‖ < 1/4 := by
  let k := n+1
  let g : ℕ→ℂ := fun m => if m=0 then 0 else tail f k m
  have terms (s : ℂ) (m : ℕ) :
      LSeries.term g s.re m = ((‖if m=k then 0 else LSeries.term f s m‖:ℝ):ℂ) := by
    rw [LSeries.term_congr (g:=tail f k) (fun h => if_neg h)]
    exact major_term f k s m
  have sh (s : ℂ) (h : 1<s.re) : Summable fun m => if m=k then 0 else LSeries.term f s m :=
    ((hs h).indicator {m : ℕ | m≠k}).congr fun m => by
      by_cases he : m=k <;> simp [he,Set.indicator]
  have hab : LSeries.abscissaOfAbsConv g < ⊤ := by
    have conv : LSeriesSummable g (2:ℂ) := by
      change Summable (LSeries.term g ((2:ℂ).re:ℂ))
      exact (Complex.summable_ofReal.mpr (sh 2 (by norm_num)).norm).congr (fun m => (terms 2 m).symm)
    exact conv.abscissaOfAbsConv_le.trans_lt (EReal.coe_lt_top _)
  have lim := LSeries.tendsto_cpow_mul_atTop (f:=g) (n:=n) (fun m hm => by
    by_cases h : m=0
    · simp [g,h]
    · simp [g,h,tail,first m hm h]) hab
  have hz : g (n+1)=0 := by simp [g,k,tail]
  rw [hz] at lim
  have ev := lim.norm.eventually_lt_const (show ‖(0:ℂ)‖<‖f (n+1)‖/4 by
    rw [norm_zero]; exact div_pos (norm_pos_iff.mpr hn) (by norm_num))
  rw [eventually_atTop] at ev
  obtain ⟨r,hr⟩ := ev
  refine ⟨max r 2, by linarith [le_max_right r 2],?_⟩
  intro s hσ
  have h1 : 1<s.re := by linarith [le_max_right r 2]
  have hr' := hr s.re ((le_max_left _ _).trans hσ)
  change ‖(n+1:ℂ)^(s.re:ℂ)*LSeries g s.re‖ < ‖f (n+1)‖/4 at hr'
  have sumG : LSeries g s.re =
      ((∑' m, ‖if m=k then 0 else LSeries.term f s m‖ : ℝ):ℂ) := by
    simp only [LSeries,terms,Complex.ofReal_tsum]
  have e := (hs h1).tsum_eq_add_tsum_ite k
  change LSeries f s = _ at e
  have re : LSeries f s - LSeries.term f s k = ∑' m, if m=k then 0 else LSeries.term f s m := by
    rw [e]; abel
  have major := norm_tsum_le_tsum_norm (sh s h1).norm
  rw [←re] at major
  have hp : ‖(n+1:ℂ)^s‖ = ‖(n+1:ℂ)^(s.re:ℂ)‖ := by
    norm_cast
    rw [Complex.norm_natCast_cpow_of_pos (Nat.succ_pos n),Complex.norm_natCast_cpow_of_pos (Nat.succ_pos n)]
    rfl
  have h := mul_le_mul_of_nonneg_left major (norm_nonneg ((n+1:ℂ)^s))
  rw [sumG,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (tsum_nonneg fun _ => norm_nonneg _),←hp] at hr'
  have e' : (n+1:ℂ)^s * LSeries f s / f (n+1) - 1 =
      (n+1:ℂ)^s * (LSeries f s - LSeries.term f s k) / f (n+1) := by
    change _ = (n+1:ℂ)^s * (LSeries f s - LSeries.term f s (n+1)) / f (n+1)
    rw [mul_sub,LSeries.pow_mul_term_eq]
    field_simp [hn]
  rw [e',norm_div,norm_mul]
  exact (div_lt_iff₀ (norm_pos_iff.mpr hn)).mpr (by linarith only [h.trans_lt hr'])


theorem right_anchor (d : Family q J) :
    ∃ k : ℕ, 0<k ∧ coeff d k ≠ 0 ∧ ∃ R : ℝ, 1<R ∧ ∀ s : ℂ, R≤s.re →
      ‖(k:ℂ)^s * familySum d s / coeff d k - 1‖ < 1/4 := by
  let h := coeff_exists d
  let n := Nat.find h
  have hn : coeff d (n+1) ≠ 0 := Nat.find_spec h
  have first (m : ℕ) (hmn : m≤n) (hm0 : m≠0) : coeff d m=0 := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm0
    by_contra! hbad
    have e := Nat.find_min' h hbad
    change n≤j at e
    omega
  obtain ⟨R,hR,hclose⟩ := normalized_right hn first (series_summable d)
  refine ⟨n+1,Nat.succ_pos _,hn,R,hR,?_⟩
  intro s hs
  rw [←series_family d (hR.trans_le hs),Nat.cast_add_one]
  exact hclose s hs

theorem disk_positive {z : ℂ} (h : ‖z-1‖ < 1/4) : (3/4:ℝ) < z.re := by
  have h' := (Complex.abs_re_le_norm (z-1)).trans_lt h
  simp only [sub_re,one_re] at h'
  linarith [(abs_lt.mp h').1]

end W5Den
#print axioms W5Den.right_anchor
