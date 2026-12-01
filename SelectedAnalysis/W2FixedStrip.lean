module

public import SelectedAnalysis.W2Completion
public import Mathlib.NumberTheory.LSeries.Injectivity
import Mathlib.NumberTheory.LSeries.Linearity

@[expose] public section
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

noncomputable section
open Filter Topology Set Complex DirichletCharacter SelectedEnergy.Analytic
open scoped BigOperators ComplexConjugate Classical
namespace W2FixedStrip
variable {q J : ℕ} [NeZero q]

def weight (d : Family q J) (j : Fin J) : ℂ := (d.b j : ℂ) * W2Completion.unit (d.θ j)
def coeff (d : Family q J) : ℕ → ℂ :=
  ∑ j, weight d j • (fun n : ℕ => d.χ j (n : ZMod q))

theorem series_summable (d : Family q J) {s : ℂ} (hs : 1 < s.re) : LSeriesSummable (coeff d) s :=
  LSeriesSummable.sum fun i _ => ((d.χ i).LSeriesSummable_of_one_lt_re hs).smul _

theorem series_family (d : Family q J) {s : ℂ} (hs : 1 < s.re) :
    LSeries (coeff d) s = familySum d s := by
  unfold coeff familySum
  rw [LSeries_sum (fun j _ => ((d.χ j).LSeriesSummable_of_one_lt_re hs).smul (weight d j))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [LSeries_smul, LFunction_eq_LSeries _ hs]
  rfl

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

private lemma uniform_right {f : ℕ → ℂ} {n : ℕ}
    (hn : f (n+1)≠0) (first : ∀ m ≤ n, m≠0 → f m=0)
    (hs : ∀ {s : ℂ}, 1 < s.re → LSeriesSummable f s) :
    ∃ R : ℝ, 1 < R ∧ ∀ s : ℂ, R ≤ s.re → LSeries f s ≠ 0 := by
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
  have ev := lim.norm.eventually_lt_const (show ‖(0:ℂ)‖<‖f (n+1)‖ by simpa only [norm_zero] using (norm_pos_iff.mpr hn))
  rw [eventually_atTop] at ev
  obtain ⟨r,hr⟩ := ev
  refine ⟨max r 2, by linarith [le_max_right r 2],?_⟩
  intro s hσ hz
  have h1 : 1<s.re := by linarith [le_max_right r 2]
  have hr' := hr s.re ((le_max_left _ _).trans hσ)
  change ‖(n+1:ℂ)^(s.re:ℂ)*LSeries g s.re‖ < ‖f (n+1)‖ at hr'
  have sumG : LSeries g s.re =
      ((∑' m, ‖if m=k then 0 else LSeries.term f s m‖ : ℝ):ℂ) := by
    simp only [LSeries,terms,Complex.ofReal_tsum]
  have e := (hs h1).tsum_eq_add_tsum_ite k
  change LSeries f s = _ at e
  rw [hz] at e
  have e' : -LSeries.term f s k = ∑' m, if m=k then 0 else LSeries.term f s m := by
    rw [eq_comm,eq_neg_iff_add_eq_zero,add_comm]
    exact e.symm
  have major := norm_tsum_le_tsum_norm (sh s h1).norm
  rw [←e',norm_neg] at major
  have hp : ‖(n+1:ℂ)^s‖ = ‖(n+1:ℂ)^(s.re:ℂ)‖ := by
    norm_cast
    rw [Complex.norm_natCast_cpow_of_pos (Nat.succ_pos n),Complex.norm_natCast_cpow_of_pos (Nat.succ_pos n)]
    rfl
  have h := mul_le_mul_of_nonneg_left major (norm_nonneg ((n+1:ℂ)^s))
  change ‖(n+1:ℂ)^s‖ * ‖LSeries.term f s (n+1)‖ ≤ _ at h
  rw [←norm_mul,LSeries.pow_mul_term_eq,hp] at h
  rw [sumG,norm_mul, Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (tsum_nonneg fun _ => norm_nonneg _)] at hr'
  exact (not_lt_of_ge h) hr'

theorem right_zero_free (d : Family q J) :
    ∃ R : ℝ, 1<R ∧ ∀ z : ℂ, R≤z.re → familySum d z≠0 := by
  let h := coeff_exists d
  let n := Nat.find h
  have hn : coeff d (n+1) ≠ 0 := Nat.find_spec h
  have hm (m : ℕ) (hmn : m≤n) (hm0 : m≠0) : coeff d m=0 := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm0
    by_contra! hbad
    have e := Nat.find_min' h hbad
    change n≤j at e
    omega
  obtain ⟨R,hR,ht⟩ := uniform_right hn hm (series_summable d)
  exact ⟨R,hR,fun z hz => series_family d (hR.trans_le hz) ▸ ht z hz⟩
private theorem gamma_nonreal (χ : DirichletCharacter ℂ q) (s : ℂ) (h : s.im ≠ 0) :
    χ.gammaFactor s ≠ 0 := by
  have hn (w : ℂ) (hw : w.im≠0) : Gammaℝ w ≠ 0 := by
    rw [Ne, Gammaℝ_eq_zero_iff]
    rintro ⟨n, rfl⟩
    simp at hw
  unfold gammaFactor
  split_ifs
  · exact hn s h
  · exact hn (s+1) (by simpa using h)

private theorem completed_nonreal (χ : DirichletCharacter ℂ q) (s : ℂ) (h : s.im≠0) :
    χ.completedLFunction s = χ.gammaFactor s * χ.LFunction s := by
  have hn : s≠0 := by intro e; simp [e] at h
  rw [LFunction_eq_completed_div_gammaFactor _ _ (Or.inl hn)]
  field_simp [gamma_nonreal χ s h]

private theorem weighted_root (d : Family q J) (j : Fin J) :
    weight d j * (d.χ j).rootNumber = conj (weight d j) := by
  have h := congrArg conj (d.phase_compatible j)
  change conj (W2Completion.unit (d.θ j)^2) = conj (conj _) at h
  simp only [map_pow,W2Completion.unit_conj,conj_conj] at h
  have hu : W2Completion.unit (d.θ j)≠0 := Complex.exp_ne_zero _
  unfold weight
  rw [←h,map_mul,conj_ofReal,W2Completion.unit_conj]
  field_simp <;> ring

/-- Reflection for the completed sum off the real axis. All summands have the same
gamma factor and the angle identity is used before factoring the finite sum. -/
theorem reflection (d : Family q J) (z : ℂ) (h : z.im ≠ 0) :
    (d.χ (W2Completion.anchor d)).gammaFactor (1-conj z) * familySum d (1-conj z) =
      (q:ℂ)^(conj z-1/2) * conj ((d.χ (W2Completion.anchor d)).gammaFactor z * familySum d z) := by
  have hc : (conj z).im≠0 := by simpa using h
  have hr : (1-conj z).im≠0 := by simpa using h
  unfold familySum
  rw [Finset.mul_sum,Finset.mul_sum,map_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  let c := d.χ j
  have e := (d.primitive j).completedLFunction_one_sub (conj z)
  change c.completedLFunction (1-conj z) =
      (q:ℂ)^(conj z-1/2) * c.rootNumber * (c⁻¹).completedLFunction (conj z) at e
  rw [completed_nonreal c _ hr, completed_nonreal (c⁻¹) _ hc,
    W2Completion.gammaFactor_reflect,W2Completion.L_conjugation c (d.nonprincipal j)] at e
  rw [W2Completion.common_gamma d j,W2Completion.common_gamma d j]
  change c.gammaFactor _ * (weight d j * c.LFunction _) =
    _ * conj (c.gammaFactor z * (weight d j * c.LFunction z))
  rw [show c.gammaFactor (1-conj z) * (weight d j*c.LFunction (1-conj z)) =
      weight d j * (c.gammaFactor (1-conj z)*c.LFunction (1-conj z)) by ring,e]
  simp only [map_mul]
  rw [←weighted_root d j]
  ring

theorem fixed_strip (d : Family q J) : ∃ l r : ℝ, FixedStrip d l r := by
  obtain ⟨R,hR,hr⟩ := right_zero_free d
  refine ⟨1-R,R,by linarith,by linarith,0,?_⟩
  intro z h hz
  have e := reflection d z h.ne'
  rw [hz,mul_zero,map_zero,mul_zero] at e
  have hi : (1-conj z).im ≠ 0 := by simpa using h.ne'
  have left := (mul_eq_zero.mp e).resolve_left (gamma_nonreal _ _ hi)
  have bound := lt_of_not_ge (fun hh => hr (1-conj z) hh left)
  simp only [sub_re,one_re,conj_re] at bound
  exact ⟨by linarith,lt_of_not_ge (fun hh => hr z hh hz)⟩

#print axioms right_zero_free
#print axioms reflection
#print axioms fixed_strip

end W2FixedStrip
