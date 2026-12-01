module

public import SelectedAnalysis.W5ResidueWeighted
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.Complex.RealDeriv

public section

noncomputable section
open Complex Set MeasureTheory intervalIntegral W5Residue
open scoped Interval BigOperators
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace W7Rouche

/-- Boundary strict dominance forces both boundary values to be nonzero. -/
theorem boundary_nonzero {u v : ℂ} (h : ‖u-v‖ < ‖v‖) : u ≠ 0 ∧ v ≠ 0 := by
  constructor
  · rintro rfl
    simp at h
  · rintro rfl
    simp only [sub_zero,norm_zero] at h
    exact (not_lt_of_ge (norm_nonneg u)) h

/-- The actual quotient lies in the disk where a single branch of log works. -/
theorem quotient_in_slit {u v : ℂ} (h : ‖u-v‖ < ‖v‖) : u/v ∈ slitPlane := by
  have hn := (boundary_nonzero h).2
  have h1 : ‖(u-v)/v‖ < 1 := by
    rw [norm_div, div_lt_one (norm_pos_iff.mpr hn)]
    exact h
  have heq : 1 + (u-v)/v = u/v := by field_simp; ring
  exact heq ▸ mem_slitPlane_of_norm_lt_one h1

theorem log_ratio_derivative {f g : ℂ → ℂ} {s : ℂ}
    (hf : DifferentiableAt ℂ f s) (hg : DifferentiableAt ℂ g s)
    (h : ‖f s - g s‖ < ‖g s‖) :
    HasDerivAt (fun t => Complex.log (f t / g t)) (logDeriv f s - logDeriv g s) s := by
  obtain ⟨hnf,hng⟩ := boundary_nonzero h
  apply ((Complex.hasDerivAt_log (quotient_in_slit h)).comp s
    (hf.hasDerivAt.fun_div hg.hasDerivAt hng)).congr_deriv
  rw [logDeriv_apply, logDeriv_apply]
  field_simp

/-- A primitive required only on the four closed edges has zero contour integral. -/
theorem primitive_on_border {P D : ℂ → ℂ} {z w : ℂ}
    (hd : ∀ s ∈ RectangleBorder z w, HasDerivAt P (D s) s)
    (hc : ContinuousOn D (RectangleBorder z w)) :
    RectangleIntegral D z w = 0 := by
  have it := W5Residue.ContinuousOn.rectangleBorder_integrable hc
  have horiz (y : ℝ) (hy : MapsTo (fun x : ℝ => (x:ℂ) + ↑y*I) [[z.re,w.re]]
      (RectangleBorder z w)) (hi : IntervalIntegrable (fun x : ℝ => D (↑x+↑y*I)) volume z.re w.re) :
      HIntegral D z.re w.re y = P (↑w.re+↑y*I) - P (↑z.re+↑y*I) := by
    refine integral_eq_sub_of_hasDerivAt (f := fun x : ℝ => P (↑x+↑y*I)) ?_ hi
    intro x hx
    have hb : (x:ℂ) + (y:ℂ)*I ∈ RectangleBorder z w := @hy x hx
    have d0 := hd ((x:ℂ)+(y:ℂ)*I) hb
    have dd : HasDerivAt (fun u : ℂ => P (u+(y:ℂ)*I)) (D ((x:ℂ)+(y:ℂ)*I)) (x:ℂ) :=
      HasDerivAt.comp_add_const (x:ℂ) ((y:ℂ)*I) d0
    exact HasDerivAt.comp_ofReal dd
  have vert (x : ℝ) (hx : MapsTo (fun y : ℝ => (x:ℂ) + ↑y*I) [[z.im,w.im]]
      (RectangleBorder z w)) (hi : IntervalIntegrable (fun y : ℝ => D (↑x+↑y*I)) volume z.im w.im) :
      VIntegral D x z.im w.im = P (↑x+↑w.im*I) - P (↑x+↑z.im*I) := by
    unfold VIntegral
    rw [smul_eq_mul, ← intervalIntegral.integral_const_mul]
    refine integral_eq_sub_of_hasDerivAt (f := fun y : ℝ => P (↑x+↑y*I)) ?_ (hi.const_mul _)
    intro y hy
    have hb : (x:ℂ) + (y:ℂ)*I ∈ RectangleBorder z w := @hx y hy
    have hinner : HasDerivAt (fun v : ℂ => (x:ℂ)+v*I) (1*I) (y:ℂ) :=
      ((hasDerivAt_id (y:ℂ)).mul_const I).const_add (x:ℂ)
    have H := (hd ((x:ℂ)+(y:ℂ)*I) hb).comp (y:ℂ) hinner


    simpa [mul_comm] using H.comp_ofReal
  rw [RectangleIntegral, horiz _ (mapsTo_rectangleBorder_left_im z w) it.1,
    horiz _ (mapsTo_rectangleBorder_right_im z w) it.2.1,
    vert _ (mapsTo_rectangleBorder_right_re z w) it.2.2.1,
    vert _ (mapsTo_rectangleBorder_left_re z w) it.2.2.2]
  abel

theorem equal_log_integrals {f g : ℂ → ℂ} {z w : ℂ}
    (hf : AnalyticOnNhd ℂ f (Rectangle z w))
    (hg : AnalyticOnNhd ℂ g (Rectangle z w))
    (h : ∀ s ∈ RectangleBorder z w, ‖f s - g s‖ < ‖g s‖) :
    RectangleIntegral' (logDeriv f) z w = RectangleIntegral' (logDeriv g) z w := by
  let D := fun s => logDeriv f s - logDeriv g s
  have cont (F : ℂ → ℂ) (hF : AnalyticOnNhd ℂ F (Rectangle z w))
      (hn : ∀ s ∈ RectangleBorder z w, F s ≠ 0) :
      ContinuousOn (logDeriv F) (RectangleBorder z w) := by
    intro s hs
    have ha := hF s (rectangleBorder_subset_rectangle _ _ hs)
    exact (ha.deriv.continuousAt.div ha.continuousAt (hn s hs)).continuousWithinAt
  have cf := cont f hf (fun s hs => (boundary_nonzero (h s hs)).1)
  have cg := cont g hg (fun s hs => (boundary_nonzero (h s hs)).2)
  have cd : ContinuousOn D (RectangleBorder z w) := cf.sub cg
  have van : RectangleIntegral D z w = 0 := by
    refine primitive_on_border (P := fun s => Complex.log (f s / g s)) ?_ cd
    intro s hs
    have hr := rectangleBorder_subset_rectangle _ _ hs
    exact log_ratio_derivative (hf s hr).differentiableAt (hg s hr).differentiableAt (h s hs)
  have ff : logDeriv f = D + logDeriv g := by ext s; simp [D]
  unfold RectangleIntegral'
  conv_lhs => rw [ff, RectangleBorderIntegrable.add
    (W5Residue.ContinuousOn.rectangleBorder_integrable cd)
    (W5Residue.ContinuousOn.rectangleBorder_integrable cg), van, zero_add]

/-- Classical Rouché on a rectangle. The output lists every actual zero, and
counts its analytic order. The strict inequality is only needed on the border. -/
theorem rectangle_rouche {f g : ℂ → ℂ} {z w : ℂ}
    (hre : z.re ≤ w.re) (him : z.im ≤ w.im)
    (hf : AnalyticOnNhd ℂ f (Rectangle z w)) (hg : AnalyticOnNhd ℂ g (Rectangle z w))
    (h : ∀ s ∈ RectangleBorder z w, ‖f s - g s‖ < ‖g s‖) :
    ∃ Zf Zg : Finset ℂ,
      (∀ s, s ∈ Zf ↔ s ∈ Rectangle z w ∧ f s = 0) ∧
      (∀ s, s ∈ Zg ↔ s ∈ Rectangle z w ∧ g s = 0) ∧
      ∑ s ∈ Zf, analyticOrderNatAt f s = ∑ s ∈ Zg, analyticOrderNatAt g s := by
  classical
  have hz : z ∈ RectangleBorder z w := Or.inl (Or.inl (Or.inl ⟨left_mem_uIcc,rfl⟩))
  have fn := fun s (hs : s ∈ RectangleBorder z w) => (boundary_nonzero (h s hs)).1
  have gn := fun s (hs : s ∈ RectangleBorder z w) => (boundary_nonzero (h s hs)).2
  have finf := finite_zeros_rectangle hf (rectangleBorder_subset_rectangle _ _ hz) (fn z hz)
  have fing := finite_zeros_rectangle hg (rectangleBorder_subset_rectangle _ _ hz) (gn z hz)
  refine ⟨finf.toFinset,fing.toFinset,fun _ => finf.mem_toFinset,fun _ => fing.mem_toFinset,?_⟩
  have count (F : ℂ → ℂ) (ha : AnalyticOnNhd ℂ F (Rectangle z w))
      (hn : ∀ s ∈ RectangleBorder z w, F s ≠ 0)
      (fin : (Rectangle z w ∩ F ⁻¹' {0}).Finite) :
      RectangleIntegral' (logDeriv F) z w = ∑ s ∈ fin.toFinset, (analyticOrderNatAt F s : ℂ) := by
    simpa using rectangleIntegral'_mul_logDeriv' (f:=F) (g:=fun _ => 1) hre him ha
      analyticOnNhd_const hn
  have eq := equal_log_integrals hf hg h
  rw [count f hf fn finf, count g hg gn fing] at eq
  exact_mod_cast eq


end W7Rouche
