module

public import SelectedAnalysis.W5SelbergEuler
public import SelectedAnalysis.W5SelbergFar
public import Mathlib.Analysis.Complex.LocallyUniformLimit

public section

noncomputable section
open Real Complex Set Filter W3Log W3Actual W3ZeroShell W5Formula SelectedEnergy.Analytic
open scoped Topology
namespace W5Selberg

private theorem point_bound {x : ℝ} (hx : 1<x) {w : ℂ} (hw : w.re<0) :
    ‖smoothingKernel x w‖ ≤ 2/(Real.log x*‖w‖^2) := by
  have hlog := Real.log_pos hx
  have exp1 (l : ℝ) (hl : 0≤l) : ‖Complex.exp (w*(l:ℂ))‖≤1 := by
    rw [Complex.norm_exp,Real.exp_le_one_iff]
    simpa [Complex.mul_re] using mul_nonpos_of_nonpos_of_nonneg hw.le hl
  have h1 := exp1 (Real.log x) hlog.le
  have h2 := exp1 (2*Real.log x) (by positivity)
  push_cast at h2
  rw [smoothingKernel,norm_div,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hlog,mul_comm (‖w‖^2)]
  exact div_le_div_of_nonneg_right ((norm_sub_le _ _).trans (by linarith only [h1,h2])) (by positivity)

private theorem kernel_diff {x : ℝ} (hx : 1<x) (ρ : ℂ) {s : ℂ} (hs : ρ≠s) :
    DifferentiableAt ℂ (fun z => smoothingKernel x (ρ-z)) s := by
  unfold smoothingKernel
  have hl : ((Real.log x : ℝ):ℂ)≠0 := by exact_mod_cast (Real.log_pos hx).ne'
  fun_prop (disch := exact mul_ne_zero (pow_ne_zero 2 (sub_ne_zero.mpr hs)) hl)

theorem normal_bound {x b M : ℝ} (hx : 1<x) (hb : 1/2<b)
    {ρ s : ℂ} (hp : ρ.re≤1/2) (hr : b<s.re) (hs : ‖s‖<M) :
    ‖smoothingKernel x (ρ-s)‖ ≤
      (2/Real.log x)*((1+M)/(b-1/2)+1)^2/(1+‖ρ‖^2) := by
  let δ := b-1/2
  let K := (1+M)/δ+1
  have pos : 0<δ := sub_pos.mpr hb
  have d : δ≤‖ρ-s‖ := by
    have r := (s-ρ).re_le_norm
    rw [sub_re,norm_sub_rev] at r
    dsimp [δ]
    linarith
  have wp : 0<‖ρ-s‖ := pos.trans_le d
  have m0 : 0≤1+M := by linarith [norm_nonneg s]
  have one : 1+M ≤ (1+M)/δ*‖ρ-s‖ := by
    calc _ = (1+M)/δ*δ := by field_simp
         _ ≤ _ := mul_le_mul_of_nonneg_left d (div_nonneg m0 pos.le)
  have triangle : ‖ρ‖ ≤ ‖ρ-s‖+‖s‖ := by simpa using norm_add_le (ρ-s) s
  have k0 : 0≤K := by dsimp [K]; positivity
  have base : 1+‖ρ‖ ≤ K*‖ρ-s‖ := by dsimp [K]; linarith
  have sq := pow_le_pow_left₀ (by positivity : 0≤1+‖ρ‖) base 2
  have bound : 1+‖ρ‖^2 ≤ K^2*‖ρ-s‖^2 := by nlinarith only [sq,norm_nonneg ρ]
  apply (point_bound hx (by rw [sub_re]; linarith : (ρ-s).re<0)).trans
  change _ ≤ (2/Real.log x)*K^2/(1+‖ρ‖^2)
  have lx := Real.log_pos hx
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  calc _ ≤ 2*(K^2*‖ρ-s‖^2) := mul_le_mul_of_nonneg_left bound (by norm_num)
       _ = _ := by field_simp

/-- Normal convergence locally in the half-plane to the right of all listed
poles. Neither a height ordering nor separation between different poles is used. -/
theorem normal_kernel {ι : Type*} (ρ : ι → ℂ) (m : ι → ℝ) (hm : ∀ i, 0≤m i)
    (hr : ∀ i, (ρ i).re≤1/2) (sm : Summable (fun i => m i/(1+‖ρ i‖^2)))
    {x : ℝ} (hx : 1<x) {s : ℂ} (hs : 1/2<s.re) :
    Summable (fun i => (m i:ℂ)*smoothingKernel x (ρ i-s)) ∧
      DifferentiableAt ℂ (fun z => ∑' i,(m i:ℂ)*smoothingKernel x (ρ i-z)) s := by
  let b := (1/2+s.re)/2
  let M := ‖s‖+1
  let U : Set ℂ := {z | b<z.re} ∩ {z | ‖z‖<M}
  have ub : IsOpen U := (isOpen_lt continuous_const Complex.continuous_re).inter (isOpen_lt continuous_norm continuous_const)
  have sb : s∈U := ⟨by dsimp [b]; linarith, by dsimp [M]; linarith⟩
  have low : 1/2<b := by dsimp [b]; linarith
  let A := (2/Real.log x)*((1+M)/(b-1/2)+1)^2
  let u := fun i => A*(m i/(1+‖ρ i‖^2))
  have su : Summable u := sm.mul_left A
  have dom (i : ι) (w : ℂ) (hw : w∈U) : ‖(m i:ℂ)*smoothingKernel x (ρ i-w)‖ ≤ u i := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hm i)]
    have h := normal_bound (b:=b) (M:=M) hx low (hr i) hw.1 hw.2
    change ‖smoothingKernel x (ρ i-w)‖ ≤ A/(1+‖ρ i‖^2) at h
    exact (mul_le_mul_of_nonneg_left h (hm i)).trans_eq (by change m i*(A/(1+‖ρ i‖^2)) = A*(m i/(1+‖ρ i‖^2)); ring)
  have dif (i : ι) : DifferentiableOn ℂ (fun z => (m i:ℂ)*smoothingKernel x (ρ i-z)) U := by
    intro z hz
    have ne : ρ i ≠ z := by
      intro he
      have h := hr i
      rw [he] at h
      exact (not_lt_of_ge h) (low.trans hz.1)
    exact ((kernel_diff hx (ρ i) ne).const_mul _).differentiableWithinAt
  exact ⟨Summable.of_norm_bounded su (fun i => dom i s sb),
    (Complex.differentiableOn_tsum_of_summable_norm su dif ub dom s sb).differentiableAt (ub.mem_nhds sb)⟩

end W5Selberg
