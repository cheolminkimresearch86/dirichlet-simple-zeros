module

public import SelectedAnalysis.W2CosineCost
public import SelectedAnalysis.W2Dyadic
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

public section

noncomputable section
namespace W2CostTransfer
open W2CosineCost Real Set Filter Topology SelectedEnergy.Analytic

theorem bStar_pos : 0<bStar := by
  let x := 1 / Real.sqrt 2
  have hk : 0<Real.sqrt 2 := by positivity
  have hs : (Real.sqrt 2)^2=2 := Real.sq_sqrt (by norm_num)
  have hx : 0<x := by dsimp [x]; positivity
  have hxk : x*(Real.sqrt 2)=1 := by dsimp [x]; field_simp
  have hxp : x<π := by
    have t : x<1 := by dsimp [x]; apply (div_lt_iff₀ hk).mpr; nlinarith [hs,hk]
    linarith [Real.two_le_pi]
  let g : ℝ → ℝ := fun t => sin t - t*cos t
  have hd (t : ℝ) : HasDerivAt g (t*sin t) t := by
    have hh := (Real.hasDerivAt_sin t).sub ((hasDerivAt_id t).mul (Real.hasDerivAt_cos t))
    convert hh using 1 <;> first | rfl | (funext w; rfl) | (simp <;> ring)
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope g (fun t => t*sin t) hx
    (show Continuous g by dsimp [g]; fun_prop).continuousOn (fun t _ => hd t)
  have hgt : 0<t*sin t := mul_pos ht.1 (sin_pos_of_pos_of_lt_pi ht.1 (ht.2.trans hxp))
  rw [he,sub_zero,show g 0=0 by simp [g],sub_zero] at hgt
  have hcos := (div_pos_iff_of_pos_right hx).mp hgt
  change 0<sin x-x*cos x at hcos
  have h : cos x < (Real.sqrt 2)*sin x := by
    nlinarith only [mul_lt_mul_of_pos_right (sub_pos.mp hcos) hk, hxk,
      show x*cos x*Real.sqrt 2=cos x by rw [mul_right_comm,hxk,one_mul]]
  have hl : cos x / sin x / Real.sqrt 2 < 1 := by
    apply (div_lt_iff₀ hk).mpr
    rw [one_mul]
    exact (div_lt_iff₀ (sin_pos_of_pos_of_lt_pi hx hxp)).mpr h
  change 0<3/2-cos x / sin x /Real.sqrt 2
  linarith

/-- The only count inputs are a one-sided dyadic lower estimate for each fixed bandwidth and
a one-sided denominator upper estimate. The bandwidth is taken to 1 after the height limit. -/
theorem from_fixed_band_counts {q J : ℕ} [NeZero q] (d : Family q J) (l r : ℝ)
    (hl : l<1/2) (hr : 1/2<r)
    (hd : ∀ a ∈ Ioo (0:ℝ) 1, ∀ y<2-(A a+B a), ∀ᶠ T : ℝ in atTop,
        y < ((oddCount d (2*T):ℝ) - oddCount d T)/W2Denominator.scale T)
    (hn : ∀ z>1, ∀ᶠ H : ℝ in atTop, (wholeCount d l r H:ℝ)/W2Denominator.scale H < z) :
    (∀ᶠ H : ℝ in atTop, 0 < wholeCount d l r H) ∧
      bStar ≤ liminf (oddProportion d l r) atTop := by
  apply W2Dyadic.family_from_dyadic d l r bStar hl hr bStar_pos _ hn
  intro y hy
  have hleft : ∀ᶠ a : ℝ in nhdsWithin 1 (Iio 1), a<1 := self_mem_nhdsWithin
  have hright : ∀ᶠ a : ℝ in nhdsWithin 1 (Iio 1), 0<a :=
    eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds (by norm_num : (0:ℝ)<1))
  obtain ⟨a,ha,hpos,hcost⟩ := (hleft.and (hright.and (scaled_cost_limit.eventually_const_lt hy))).exists
  exact hd a ⟨hpos,ha⟩ y hcost

end W2CostTransfer
