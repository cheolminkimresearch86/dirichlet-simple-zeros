module

public import SelectedAnalysis.W5SelbergNear
public import SelectedAnalysis.W5FormulaZero

public section

noncomputable section
open Filter Set MeasureTheory W2Coeff W3Log W3ZeroShell W3Actual W5Formula SelectedEnergy.Analytic
open scoped Topology BigOperators
namespace W5Selberg

theorem carrier_integer_count {q J : ℕ} [NeZero q] (d : Family q J) (j : Fin J) {C : ℝ}
    (hc : 0≤C) (h : UnitCount (mass d j) C) :
    IntegerLocalCount d j (max 1 C) := by
  classical
  intro k F hF
  let e : carrier d j ↪ ℂ := ⟨Subtype.val,Subtype.val_injective⟩
  have bd := h k (F.map e) (fun z hz => by
    obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp hz
    exact ⟨(hF v hv).1.le,(hF v hv).2⟩)
  rw [Finset.sum_map] at bd
  have hm (z : carrier d j) : mass d j (e z) = (ord d j z : ℝ) := by
    obtain ⟨h0,h1,h2⟩ := z.property
    simp [e,mass,ord,h0,h1,h2]
  simp only [hm] at bd
  apply bd.trans
  have hab := abs_nonneg (k:ℝ)
  apply mul_le_mul (le_max_right 1 C) (Real.log_le_log (by positivity) (by linarith))
    (Real.log_nonneg (by linarith)) (le_trans hc (le_max_right _ _))

/-- The total unshifted inverse-square mass is finite on the actual full
complex carrier extended by zero. It can be paid once for the entire far tail. -/
theorem summable_mass_inv_sq {q J : ℕ} [NeZero q] (d : Family q J) (grh : ComponentGRH d)
    (j : Fin J) {C : ℝ} (hc : 0≤C) (h : UnitCount (mass d j) C) :
    Summable (fun z : ℂ => mass d j z/(1+z.im^2)) := by
  classical
  have sm := zero_sum_inv_sq d j (le_max_left 1 C) (carrier_integer_count d j hc h)
  let f := fun z : ℂ => ((analyticOrderAt (d.χ j).LFunction z).toNat : ℝ)/(1+z.im^2)
  have ss : Summable (f ∘ ((↑) : carrier d j → ℂ)) := by
    apply sm.congr
    intro z
    have he := grh j z z.property.2.1 z.property.2.2 z.property.1
    simp [f,ord,Complex.normSq_apply,gammaOf_re,gammaOf_im,he,pow_two]
  rw [summable_subtype_iff_indicator] at ss
  apply ss.congr
  intro z
  by_cases hz : z∈carrier d j
  · simp [f,indicator_of_mem hz,mass,hz.1,hz.2.1,hz.2.2]
  · have hh : ¬ (0<z.re ∧ z.re<1 ∧ (d.χ j).LFunction z=0) :=
      fun hp => hz ⟨hp.2.2,hp.1,hp.2.1⟩
    simp [f,indicator_of_notMem hz,mass,hh]

/-- A far ordinate is separated from every height in the physical window.
The bound uses inverse-square weights centered at zero, so the total weight
is independent of T or the horizontal shift. -/
theorem far_cauchy {T t y u : ℝ} (hT : 1 ≤ T) (ht : t∈Icc T (2*T))
    (hy : 3*T < |y|) (hu : 0<u) :
    1/(u^2+(y-t)^2) ≤ 18/(1+y^2) := by
  have htan : |t|≤2*T := by rw [abs_of_nonneg (by linarith [ht.1])]; exact ht.2
  have tri : |y| ≤ |y-t|+|t| := by simpa only [sub_add_cancel] using abs_add_le (y-t) t
  have yy : |y|≤3*|y-t| := by linarith
  have sq := pow_le_pow_left₀ (abs_nonneg _) yy 2
  rw [sq_abs,mul_pow,sq_abs] at sq
  have big : 1 ≤ y^2 := by
    have hy1 : (1:ℝ)≤|y| := by linarith
    simpa only [one_pow,sq_abs] using pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1) hy1 2
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sq_nonneg u]

theorem far_nontriv_kernel {q J : ℕ} [NeZero q] (d : Family q J) (grh : ComponentGRH d)
    (j : Fin J) {x T t u : ℝ} (hx : 1<x) (hT : 1≤T) (ht : t∈Icc T (2*T))
    (hu : 0<u) (z : ℂ) (hy : 3*T < |z.im|) :
    ‖(mass d j z:ℂ)*smoothingKernel x (z-horizontal (1/2+u) t)‖ ≤
      (36*x^(-u)/Real.log x)*(mass d j z/(1+z.im^2)) := by
  classical
  by_cases hz : z∈carrier d j
  · have eqn : z-horizontal (1/2+u) t = horizontal (-u) (z.im-t) := by
      apply Complex.ext <;> simp [horizontal, grh j z hz.2.1 hz.2.2 hz.1] <;> ring
    rw [eqn,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (mass_nonneg d j z)]
    have hc := smoothing_cauchy (y:=z.im-t) hx hu
    have hf := far_cauchy hT ht hy hu
    let A := 2*x^(-u)/Real.log x
    have hA : 0≤A := div_nonneg (by positivity) (Real.log_pos hx).le
    calc _ ≤ mass d j z*(A*(1/(u^2+(z.im-t)^2))) := by
          apply mul_le_mul_of_nonneg_left _ (mass_nonneg d j z)
          exact hc.trans_eq (by dsimp [A]; simp only [div_eq_mul_inv,mul_inv]; ring)
         _ ≤ mass d j z*(A*(18/(1+z.im^2))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hf hA) (mass_nonneg d j z)
         _ = _ := by dsimp [A]; ring
  · have hh : ¬ (0<z.re ∧ z.re<1 ∧ (d.χ j).LFunction z=0) :=
      fun hp => hz ⟨hp.2.2,hp.1,hp.2.1⟩
    simp [mass,hh]

end W5Selberg
