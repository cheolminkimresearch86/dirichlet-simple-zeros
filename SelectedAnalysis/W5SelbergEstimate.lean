module

public import SelectedAnalysis.W5SelbergRay
public import SelectedAnalysis.W5SelbergFar

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section
open Set Filter MeasureTheory W3Log W3ZeroShell W2Coeff W3Actual SelectedEnergy.Analytic
open scoped Topology BigOperators
namespace W5Selberg

def invMass {q J : ℕ} [NeZero q] (d : Family q J) (j : Fin J) (z : ℂ) : ℝ :=
  mass d j z / (1+z.im^2)

def invTotal {q J : ℕ} [NeZero q] (d : Family q J) (j : Fin J) : ℝ := ∑' z : ℂ, invMass d j z

theorem invMass_nonneg {q J : ℕ} [NeZero q] (d : Family q J) (j : Fin J) (z : ℂ) :
    0 ≤ invMass d j z := div_nonneg (mass_nonneg d j z) (by positivity)

/-- A pointwise majorant on the entire horizontal derivative ray. The
near bank is frozen at the initial shift h, and all distant zeros use one
height-independent, unshifted inverse-square weight. -/
theorem zero_ray {q J : ℕ} [NeZero q] (d : Family q J) (grh : ComponentGRH d)
    (j : Fin J) {T t h u : ℝ} (hx : 1<X T) (hT : 1≤T) (ht : t∈Icc T (2*T))
    (hh : 0<h) (hu : h≤u) (sm : Summable (invMass d j)) :
    ‖∑' z : ℂ, nontrivTerm d j T (1/2+u) t z‖ ≤
      ((X T)^(-u)/Real.log (X T)) * (2*cauchyBank d j T h t+36*invTotal d j) := by
  classical
  let x := X T
  let F := nearZeros d j T
  let A := x^(-u)/Real.log x
  let n := fun z : ℂ => if z∈F then mass d j z*(1/(h^2+(t-z.im)^2)) else 0
  have npos (z : ℂ) : 0≤n z := by dsimp [n]; split <;> positivity [mass_nonneg d j z]
  have nsum : Summable n := summable_of_ne_finset_zero (s:=F) fun z hz => by simp [n,hz]
  have nval : ∑' z : ℂ, n z = cauchyBank d j T h t := by
    rw [tsum_eq_sum (s:=F) (fun z hz => by simp [n,hz])]
    change (∑ z∈F, n z) = ∑ z∈F, mass d j z*(1/(h^2+(t-z.im)^2))
    exact Finset.sum_congr rfl fun z hz => by simp [n,hz]
  have hA : 0≤A := div_nonneg (Real.rpow_nonneg (by linarith) _) (Real.log_pos hx).le
  have msum := ((nsum.mul_left 2).add (sm.mul_left 36)).mul_left A
  have m (z : ℂ) : ‖nontrivTerm d j T (1/2+u) t z‖ ≤ A*(2*n z+36*invMass d j z) := by
    by_cases hz : z∈carrier d j
    · by_cases hy : |z.im|≤3*T
      · have mem : z∈F := (mem_nearZeros d j T z).mpr ⟨hz,hy⟩
        have he : z-horizontal (1/2+u) t = horizontal (-u) (z.im-t) := by
          apply Complex.ext <;> simp [horizontal,grh j z hz.2.1 hz.2.2 hz.1] <;> ring
        rw [nontrivTerm,he,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (mass_nonneg d j z)]
        have c := smoothing_cauchy (y:=z.im-t) hx (hh.trans_le hu)
        have c' : ‖smoothingKernel x (horizontal (-u) (z.im-t))‖ ≤
            2*A*(1/(h^2+(t-z.im)^2)) := by
          apply c.trans
          have denom : 1/(u^2+(z.im-t)^2)≤1/(h^2+(t-z.im)^2) := by
            apply one_div_le_one_div_of_le (by positivity)
            rw [←neg_sq (z.im-t),neg_sub]
            linarith [pow_le_pow_left₀ hh.le hu 2]
          calc _ = (2*A)*(1/(u^2+(z.im-t)^2)) := by dsimp [A,x]; simp only [div_eq_mul_inv,mul_inv]; ring
               _ ≤ _ := mul_le_mul_of_nonneg_left denom (by positivity)
        apply (mul_le_mul_of_nonneg_left c' (mass_nonneg d j z)).trans
        simp only [n,if_pos mem]
        nlinarith only [mul_nonneg hA (invMass_nonneg d j z)]
      · have c := far_nontriv_kernel d grh j hx hT ht (hh.trans_le hu) z (lt_of_not_ge hy)
        apply c.trans
        calc _ = A*(36*invMass d j z) := by dsimp [A,invMass,x]; ring
             _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [npos z]) hA
    · have m0 : ¬ (0<z.re ∧ z.re<1 ∧ (d.χ j).LFunction z=0) := fun hh => hz ⟨hh.2.2,hh.1,hh.2.1⟩
      simp only [nontrivTerm,mass,if_neg m0,Complex.ofReal_zero,zero_mul,norm_zero]
      exact mul_nonneg hA (by linarith [npos z,invMass_nonneg d j z])
  have absSum := Summable.of_nonneg_of_le (fun z => norm_nonneg _) m msum
  apply (norm_tsum_le_tsum_norm absSum).trans
  apply (absSum.tsum_le_tsum m msum).trans_eq
  rw [tsum_mul_left,((nsum.mul_left 2).tsum_add (sm.mul_left 36)),tsum_mul_left,
    tsum_mul_left,nval]
  rfl

/-- The two absolutely convergent zero sums give a pointwise logarithmic
remainder on the true shifted ray. The right side contains only the genuine
near bank and a height-independent mass of all zeros. -/
theorem log_pointwise {q J : ℕ} [NeZero q] (d : Family q J) (grh : ComponentGRH d)
    (j : Fin J) (hs : ChsIdentity d j) (sm : Summable (invMass d j)) :
    ∀ᶠ T : ℝ in atTop, ∀ v : ℝ, v/cT T ∈ Ioc T (2*T) →
      |lineLog (d.χ j) (1/2+1/Real.log (X T)) T v-selbergPoly (d.χ j) T v| ≤
      (2*cauchyBank d j T (1/Real.log (X T)) (v/cT T)+36*invTotal d j+3)/(Real.log (X T))^2 := by
  filter_upwards [horizontal_integral_of_chs d grh j hs,
    W2Scales.X_atTop.eventually_ge_atTop 2,eventually_ge_atTop (3:ℝ)] with T lim hx hT
  intro v hv
  let x := X T
  let l := Real.log x
  let h := 1/l
  let t := v/cT T
  let A := 2*cauchyBank d j T h t+36*invTotal d j+3
  have hx' : 1<x := by change 2≤x at hx; linarith
  have hl : 0<l := Real.log_pos hx'
  have hh : 0<h := one_div_pos.mpr hl
  have ht : 1≤t := by change T<t ∧ _ at hv; linarith [hv.1]
  have hA : 0≤A := by
    have D : 0 ≤ invTotal d j := tsum_nonneg (invMass_nonneg d j)
    dsimp [A]
    linarith [cauchyBank_nonneg d j T h t]
  have bd (u : ℝ) (hu : h≤u) :
      abs (-((∑' z, nontrivTerm d j T (1/2+u) t z).re +
        (∑' n, trivTerm d j T (1/2+u) t n).re)) ≤ (A/l)*Real.exp (-l*u) := by
    have up : 0<u := hh.trans_le hu
    have z := zero_ray d grh j (t:=t) hx' (by linarith) ⟨hv.1.le,hv.2⟩ hh hu sm
    have σp : 0<1/2+u := by linarith
    have w := (trivial_series hx σp (Nat.cast_nonneg (W3Gamma.parity (d.χ j)))
      (show 0<t by linarith)).2
    change ‖∑' n, trivTerm d j T (1/2+u) t n‖ ≤
      (2*x^(-(1/2+u))/(l*t^2))*(1-(1/4:ℝ))⁻¹ at w
    have t2 : 1≤t^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr ht) (by linarith : 0≤t)]
    have ex : x^(-(1/2+u)) ≤ x^(-u) := Real.rpow_le_rpow_of_exponent_le hx'.le (by linarith)
    have xp : 0≤x^(-u) := Real.rpow_nonneg (by linarith) _
    have wt : (2*x^(-(1/2+u))/(l*t^2))*(1-(1/4:ℝ))⁻¹ ≤ (x^(-u)/l)*3 := by
      rw [show l*t^2 = l*(t^2) by rfl,←div_div]
      have v₁ := div_le_self (div_nonneg (show 0≤2*x^(-(1/2+u)) by positivity) hl.le) t2
      have v₂ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ex (by norm_num : (0:ℝ)≤2)) hl.le
      norm_num at *
      nlinarith only [v₁,v₂,div_nonneg xp hl.le,show 2*x^(-u)/l=2*(x^(-u)/l) by ring]
    rw [abs_neg]
    apply (abs_add_le _ _).trans
    apply (add_le_add (Complex.abs_re_le_norm _) (Complex.abs_re_le_norm _)).trans
    apply (add_le_add z (w.trans wt)).trans_eq
    change x^(-u)/l*_ + (x^(-u)/l)*3 = (A/l)*Real.exp (-l*u)
    rw [Real.rpow_def_of_pos (lt_trans zero_lt_one hx'),show Real.log x*(-u) = -l*u by dsimp [l]; ring]
    dsimp [A]
    ring
  have conclude := ray_budget hl hh.le (div_nonneg hA hl.le) (lim v hv) bd
  apply conclude.trans_eq
  change (A/l)/l = A/l^2
  ring

end W5Selberg
