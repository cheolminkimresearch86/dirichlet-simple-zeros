module

public import SelectedAnalysis.W5SelbergNormal
public import SelectedAnalysis.W5ComponentCount
public import Mathlib.Analysis.Complex.Convex

@[expose] public section

noncomputable section
open Real Complex Set Filter W3Log W3Actual W3ZeroShell W5Formula SelectedEnergy.Analytic W2Coeff
open scoped Topology
namespace W5Selberg
variable {q J : ℕ} [NeZero q]

def actualTerm (d : Family q J) (j : Fin J) (T : ℝ) (s : ℂ) (z : carrier d j) : ℂ :=
  (ord d j z : ℂ)*smoothingKernel (X T) ((z:ℂ)-s)

def parityTerm (κ : ℕ) (x : ℝ) (s : ℂ) (n : ℕ) : ℂ :=
  smoothingKernel x (-(2*(n:ℂ)+(κ:ℂ))-s)

def ComplexChsAt (d : Family q J) (j : Fin J) (T : ℝ) (s : ℂ) : Prop :=
    deriv (d.χ j).LFunction s/(d.χ j).LFunction s + truncated (d.χ j) T s =
      (∑' z : carrier d j, actualTerm d j T s z) + ∑' n : ℕ, parityTerm (W3Gamma.parity (d.χ j)) (X T) s n

theorem actual_normal (d : Family q J) (j : Fin J) (grh : ComponentGRH d)
    {T : ℝ} (hx : 1<X T) {s : ℂ} (hs : 1/2<s.re) :
    Summable (actualTerm d j T s) ∧ DifferentiableAt ℂ (fun w => ∑' z,actualTerm d j T w z) s := by
  let ρ := fun z : carrier d j => (z:ℂ)
  let m := fun z : carrier d j => (ord d j z : ℝ)
  have line (z : carrier d j) : (ρ z).re≤1/2 :=
    (grh j z z.property.2.1 z.property.2.2 z.property.1).le
  obtain ⟨C,hC,hu⟩ := W5ComponentCount.unit_count d j
  have sm := (summable_mass_inv_sq d grh j hC hu).subtype (fun z => z∈carrier d j)
  have sm2 : Summable (fun z : carrier d j => m z/(1+‖ρ z‖^2)) := by
    refine Summable.of_nonneg_of_le (fun z => by dsimp [m]; positivity) (fun z => ?_) sm
    have h := (ρ z).abs_im_le_norm
    have hsq := pow_le_pow_left₀ (abs_nonneg _) h 2
    rw [sq_abs] at hsq
    have he : mass d j (ρ z) = m z := by
      obtain ⟨hz,ha,hb⟩ := z.property
      simp [m,ρ,mass,ord,hz,ha,hb]
    change m z/(1+‖ρ z‖^2) ≤ mass d j (ρ z)/(1+(ρ z).im^2)
    rw [he]
    exact div_le_div_of_nonneg_left (by dsimp [m]; positivity) (by positivity) (by linarith)
  have g := normal_kernel ρ m (fun z => by dsimp [m]; positivity) line sm2 hx hs
  have eqn (w : ℂ) (z : carrier d j) : (m z:ℂ)*smoothingKernel (X T) (ρ z-w) = actualTerm d j T w z := by simp [m,ρ,actualTerm]
  simp_rw [eqn] at g
  exact g

set_option maxHeartbeats 1000000 in
theorem parity_normal (κ : ℕ) {x : ℝ} (hx : 1<x) {s : ℂ} (hs : 1/2<s.re) :
    Summable (parityTerm κ x s) ∧ DifferentiableAt ℂ (fun w => ∑' n,parityTerm κ x w n) s := by
  let ρ := fun n : ℕ => -(2*(n:ℂ)+(κ:ℂ))
  have rnorm (n : ℕ) : ‖ρ n‖=2*(n:ℝ)+(κ:ℝ) := by
    change ‖-(2*(n:ℂ)+(κ:ℂ))‖=_
    rw [norm_neg,show 2*(n:ℂ)+(κ:ℂ) = ((2*(n:ℝ)+(κ:ℝ) : ℝ):ℂ) by push_cast; rfl,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  have hsum := (summable_nat_add_iff (f:=fun n : ℕ => ((n:ℝ)^2)⁻¹) 1).2
    (Real.summable_nat_pow_inv.mpr (by norm_num : 1<2))
  have sup : Summable (fun n : ℕ => 2/((n:ℝ)+1)^2) := by
    simpa [div_eq_mul_inv] using hsum.mul_left (2:ℝ)
  have point (n : ℕ) : (1:ℝ)/(1+‖ρ n‖^2) ≤ 2/((n:ℝ)+1)^2 := by
    rw [rnorm]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    nlinarith [sq_nonneg ((n:ℝ)-1),Nat.cast_nonneg (α:=ℝ) n, Nat.cast_nonneg (α:=ℝ) κ,
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (Nat.cast_nonneg (α:=ℝ) κ)]
  have hu : Summable (fun n : ℕ => (1:ℝ)/(1+‖ρ n‖^2)) :=
    Summable.of_nonneg_of_le (fun _ => by positivity) point sup
  have g := normal_kernel ρ (fun _ => 1) (fun _ => zero_le_one)
    (fun n => by change (-(2*(n:ℂ)+(κ:ℂ))).re≤1/2; simp; linarith [Nat.cast_nonneg (α:=ℝ) n,Nat.cast_nonneg (α:=ℝ) κ]) hu hx hs
  have eqn (w : ℂ) (n : ℕ) : ((1:ℝ):ℂ)*smoothingKernel x (ρ n-w) = parityTerm κ x w n := by simp [ρ,parityTerm]
  simp_rw [eqn] at g
  exact g

theorem truncated_entire (χ : DirichletCharacter ℂ q) (T : ℝ) :
    Differentiable ℂ (truncated χ T) := by
  apply Differentiable.fun_sum
  intro i _
  have e : (fun s : ℂ => vM χ s (i.val+1)) =
      fun s : ℂ => (χ (i.val+1):ℂ)*((ArithmeticFunction.vonMangoldt (i.val+1) : ℝ):ℂ)*Complex.exp (-s*(Real.log (i.val+1):ℝ)) := by
    funext s
    simpa using vM_exp χ s (n:=i.val+1) (Nat.succ_pos i.val)
  exact Differentiable.const_mul (e ▸ (by fun_prop)) _

theorem chs_extend (d : Family q J) (j : Fin J) (grh : ComponentGRH d)
    {T : ℝ} (hx : 1<X T) (right : ∀ s : ℂ, 1<s.re → ComplexChsAt d j T s)
    {s : ℂ} (hs : 1/2<s.re) : ComplexChsAt d j T s := by
  let U : Set ℂ := {w | 1/2<w.re}
  have op : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  let L := (d.χ j).LFunction
  let lhs := fun w => deriv L w/L w + truncated (d.χ j) T w
  let rhs := fun w : ℂ => (∑' z : carrier d j,actualTerm d j T w z) +
    ∑' n : ℕ, parityTerm (W3Gamma.parity (d.χ j)) (X T) w n
  have hd : Differentiable ℂ L := DirichletCharacter.differentiable_LFunction (d.nonprincipal j)
  have hl : DifferentiableOn ℂ lhs U :=
    ((hd.deriv.differentiableOn.div hd.differentiableOn (fun w hw => component_ne_zero_right d grh j hw)).add (truncated_entire _ _).differentiableOn)
  have hr : DifferentiableOn ℂ rhs U := fun w hw =>
    (((actual_normal d j grh hx hw).2).add ((parity_normal (W3Gamma.parity (d.χ j)) hx hw).2)).differentiableWithinAt
  have eq : EqOn lhs rhs U := AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
    (hl.analyticOnNhd op) (hr.analyticOnNhd op) (convex_halfSpace_re_gt _).isPreconnected
    (show (2:ℂ) ∈ U by change 1/2<(2:ℂ).re; norm_num) (by
      have op1 : IsOpen {w : ℂ | (1:ℝ)<w.re} := isOpen_lt continuous_const Complex.continuous_re
      filter_upwards [op1.mem_nhds (show (2:ℂ)∈{w : ℂ | (1:ℝ)<w.re} by change 1<(2:ℂ).re; norm_num)] with w hw
      exact right w hw)
  exact eq (show s∈U from hs)

end W5Selberg
