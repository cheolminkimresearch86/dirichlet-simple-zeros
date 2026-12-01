module

public import SelectedAnalysis.W5SelbergCompact
public import SelectedAnalysis.W5FormulaGammaVertical
public import SelectedAnalysis.W5FormulaZero
public import Mathlib.Analysis.Normed.Group.Tannery

public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory Filter W3Log W3Actual W2Coeff W5Formula SelectedEnergy.Analytic
open scoped Topology
namespace W5Selberg

theorem finiteDual_cont {x : ℝ} (hx : 1<x) (a : ℂ) (L : ℝ) : Continuous (finiteDual x a L) := by
  exact (dual_cont hx a).sub (continuous_const.mul ((dual_cont hx a).comp (continuous_id.sub continuous_const)))

theorem finiteDual_eventually {x : ℝ} (hx : 1<x) (a : ℂ) (v : ℝ) :
    ∀ᶠ n : ℕ in atTop, finiteDual x a n v = dual x a v := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (v-Real.log x)] with n hn
  simp [finiteDual,dual,ramp,show v-(n:ℝ)≤Real.log x by linarith]

theorem finiteDual_eq (x : ℝ) (a : ℂ) (L v : ℝ) :
    finiteDual x a L v =
      ((ramp (Real.log x) v - ramp (Real.log x) (v-L):ℝ):ℂ)*Complex.exp (a*v) := by
  have e : Complex.exp (a*(v:ℂ)) = Complex.exp (a*(L:ℂ))*Complex.exp (a*((v-L:ℝ):ℂ)) := by
    rw [←Complex.exp_add]; congr 1; push_cast; ring
  unfold finiteDual dual
  simp only [Complex.ofReal_sub] at e ⊢
  rw [e]
  ring

private theorem prime_norm {q : ℕ} (χ : DirichletCharacter ℂ q) {x : ℝ} (hx : 1<x) (s : ℂ)
    (m n : ℕ) :
    ‖W3WeilPrime.term χ (finiteDual x (1/2-s) m) n‖ ≤ 2*‖vM χ s n‖ := by
  by_cases hn : n=0
  · simp [hn,W3WeilPrime.term,vM,LSeries.term]
  have hn' := Nat.pos_of_ne_zero hn
  have hnR : (1:ℝ)≤n := by exact_mod_cast hn'
  have pos : (0:ℝ)<n := by linarith
  let l := Real.log x
  let v := Real.log n
  have hl : 0<l := Real.log_pos hx
  have hv : 0≤v := Real.log_nonneg hnR
  have neg1 : ramp l (-v)=0 := ramp_nonpos hl.le (by linarith)
  have neg2 : ramp l (-v-m)=0 := ramp_nonpos hl.le (by linarith [Nat.cast_nonneg (α:=ℝ) m])
  have ex : Complex.exp (((1/2:ℂ)-s)*(v:ℂ)) = (Real.sqrt n:ℂ)*Complex.exp (-s*(v:ℂ)) := by
    have e : Real.exp (v/2) = Real.sqrt n := by
      rw [Real.sqrt_eq_rpow,Real.rpow_def_of_pos pos]; congr 1; dsimp [v]; ring
    rw [←e,Complex.ofReal_exp,←Complex.exp_add]; congr 1; push_cast; ring
  have ident : W3WeilPrime.term χ (finiteDual x (1/2-s) m) n =
     ((ramp l v-ramp l (v-m):ℝ):ℂ)*vM χ s n := by
    rw [W3WeilPrime.term,finiteDual_eq,finiteDual_eq,vM_exp χ s hn']
    change _ * (χ n * (_*Complex.exp (((1/2:ℂ)-s)*v)) +
      _ * (((ramp l (-v)-ramp l (-v-m):ℝ):ℂ)*_)) = _
    rw [neg1,neg2,ex]
    simp only [Complex.ofReal_div,Complex.ofReal_sub,Complex.ofReal_zero,sub_self,zero_mul,mul_zero,add_zero]
    dsimp [l,v] at *
    field_simp [Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr pos).ne'] <;> ring
  rw [ident,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  have h1 := ramp_mem hl v
  have h2 := ramp_mem hl (v-m)
  exact abs_le.mpr ⟨by linarith [h1.1,h2.2],by linarith [h1.2,h2.1]⟩

theorem prime_limit {q : ℕ} (χ : DirichletCharacter ℂ q) {x : ℝ} (hx : 1<x) {s : ℂ} (hs : 1<s.re) :
    Tendsto (fun m : ℕ => ∑' n, W3WeilPrime.term χ (finiteDual x (1/2-s) m) n)
      atTop (𝓝 (∑' n, W3WeilPrime.term χ (dual x (1/2-s)) n)) := by
  have sv : Summable (vM χ s) := DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ hs
  apply tendsto_tsum_of_dominated_convergence (sv.norm.mul_left 2)
  · intro n
    apply tendsto_const_nhds.congr'
    filter_upwards [finiteDual_eventually hx (1/2-s) (Real.log n),
      finiteDual_eventually hx (1/2-s) (-Real.log n)] with m hm hm'
    simp only [W3WeilPrime.term,hm,hm']
  · exact Filter.Eventually.of_forall (prime_norm χ hx s)

private theorem transform_factor {x : ℝ} (hx : 1<x) {a : ℂ} (ha : a.re<0) (r : ℝ) (m : ℕ) :
    paperFT (finiteDual x a m) r = (1-Complex.exp ((a+Complex.I*r)*m))*paperFT (dual x a) r := by
  have hr : (a+Complex.I*r).re<0 := by simpa using ha
  rw [paperFT_finiteDual hx _ _ _ hr,paperFT_dual hx _ _ hr]
  norm_cast

theorem transform_limit {x : ℝ} (hx : 1<x) {a : ℂ} (ha : a.re<0) (r : ℝ) :
    Tendsto (fun m : ℕ => paperFT (finiteDual x a m) r) atTop (𝓝 (paperFT (dual x a) r)) := by
  have hp : Tendsto (fun m : ℕ => Complex.exp ((a+Complex.I*r)*m)) atTop (𝓝 0) := by
    rw [Complex.tendsto_exp_nhds_zero_iff]
    simpa [Complex.mul_re] using tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg ha
  simpa [transform_factor hx ha] using ((tendsto_const_nhds (x:=(1:ℂ))).sub hp).mul_const (paperFT (dual x a) r)

theorem transform_dom {x : ℝ} (hx : 1<x) {a : ℂ} (ha : a.re<0) (r : ℝ) (m : ℕ) :
    ‖paperFT (finiteDual x a m) r‖ ≤ 2*‖paperFT (dual x a) r‖ := by
  rw [transform_factor hx ha,norm_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply (norm_sub_le _ _).trans
  simp only [norm_one,Complex.norm_exp]
  have h : ((a+Complex.I*r)*(m:ℕ)).re≤0 := by
    simpa [Complex.mul_re] using mul_nonpos_of_nonpos_of_nonneg ha.le (Nat.cast_nonneg (α:=ℝ) m)
  linarith only [Real.exp_le_one_iff.mpr h]

theorem gamma_real {q J : ℕ} [NeZero q] (d : Family q J) (grh : ComponentGRH d) (j : Fin J)
    (z : carrier d j) : gammaOf z.val = (z.val.im:ℂ) := by
  apply Complex.ext <;> simp [gammaOf_re,gammaOf_im,grh j z z.property.2.1 z.property.2.2 z.property.1]

theorem zero_limit {q J : ℕ} [NeZero q] (d : Family q J) (grh : ComponentGRH d) (j : Fin J)
    {x : ℝ} (hx : 1<x) {a : ℂ} (ha : a.re<0)
    (hz : Summable (fun z : carrier d j => (ord d j z : ℝ)*‖paperFT (dual x a) (gammaOf z)‖)) :
    Tendsto (fun m : ℕ => ∑' z, zeroTerm d j (finiteDual x a m) z)
      atTop (𝓝 (∑' z, zeroTerm d j (dual x a) z)) := by
  apply tendsto_tsum_of_dominated_convergence (hz.mul_left 2)
  · intro z
    change Tendsto (fun m : ℕ => ((ord d j z:ℕ):ℂ)*paperFT (finiteDual x a m) (gammaOf z))
      _ (𝓝 (((ord d j z:ℕ):ℂ)*paperFT (dual x a) (gammaOf z)))
    rw [gamma_real d grh j z]
    exact (transform_limit hx ha z.val.im).const_mul _
  · refine Filter.Eventually.of_forall fun m z => ?_
    change ‖((ord d j z:ℕ):ℂ)*paperFT (finiteDual x a m) (gammaOf z)‖ ≤ _
    rw [norm_mul,Complex.norm_natCast,gamma_real d grh j z]
    linarith only [mul_le_mul_of_nonneg_left (transform_dom hx ha z.val.im m) (Nat.cast_nonneg (α:=ℝ) (ord d j z))]

theorem arch_limit {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {x : ℝ} (hx : 1<x)
    {a : ℂ} (ha : a.re<0)
    (hg : Integrable (fun r : ℝ => ‖paperFT (dual x a) r‖*|W3Gamma.bracket χ r|)) :
    Tendsto (fun m : ℕ => arch χ (finiteDual x a m)) atTop (𝓝 (arch χ (dual x a))) := by
  unfold arch
  apply Tendsto.const_mul
  apply tendsto_integral_of_dominated_convergence (fun r : ℝ =>
    2*(‖paperFT (dual x a) r‖*|W3Gamma.bracket χ r|))
  · intro m
    have cc := (differentiable_paperFT (finiteDual_cont hx a m) (finiteDual_compact hx a (Nat.cast_nonneg m))).continuous
    exact ((cc.comp Complex.continuous_ofReal).mul (Complex.continuous_ofReal.comp
      (W3Gamma.bracket_continuous χ))).aestronglyMeasurable
  · exact hg.const_mul 2
  · intro m
    apply Filter.Eventually.of_forall
    intro r
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    linarith only [mul_le_mul_of_nonneg_right (transform_dom hx ha r m) (abs_nonneg (W3Gamma.bracket χ r))]
  · exact .of_forall fun r => (transform_limit hx ha r).mul_const _

end W5Selberg
