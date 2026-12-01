module

public import SelectedAnalysis.W5DirichletRepresentation
public import SelectedAnalysis.W5AbelBounds
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Complex.Convex

public section

noncomputable section
open Filter Set Topology W2FixedStrip SelectedEnergy.Analytic W5Den W5AbelDifference
open scoped BigOperators

namespace W5DirichletRepresentation
variable {q J : ℕ} [NeZero q]

private theorem edge_entire (d : Family q J) (m M : ℕ) : Differentiable ℂ (edge d m M) := by
  unfold edge
  apply Differentiable.fun_sum
  intro j _
  exact (differentiable_kernel j (x:=((M+1:ℕ):ℝ)) (by positivity)).const_mul _

theorem rhs_analytic (d : Family q J) (m : ℕ) :
    AnalyticOnNhd ℂ (rhs d m 0) {s : ℂ | 2-(m:ℝ)<s.re} := by
  let U := {s : ℂ | 2-(m:ℝ)<s.re}
  have hu : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  intro s hs
  let N := ‖s‖+1
  let V := U ∩ {z : ℂ | ‖z‖ < N}
  have hv : IsOpen V := hu.inter (isOpen_lt continuous_norm continuous_const)
  have hmem : s∈V := ⟨hs,(show ‖s‖ < ‖s‖+1 from lt_add_one _)⟩
  obtain ⟨B,hB,hp⟩ := primitives_bound d m
  let C := B*(N+m)^m
  let u := fun i:ℕ => C * (((i+1:ℕ):ℝ)^(-(2:ℝ)))
  have hser : Summable u := ((summable_nat_add_iff (f:=fun n:ℕ => (n:ℝ)^(-(2:ℝ))) 1).2
    (Real.summable_nat_rpow.mpr (by norm_num))).mul_left C
  have ht : DifferentiableOn ℂ (fun w => ∑' i, term d m 0 i w) V := by
    refine Complex.differentiableOn_tsum_of_summable_norm (u:=u) hser ?_ hv ?_
    · intro i
      exact ((differentiable_kernel m (x:=((0+i+1:ℕ):ℝ)) (by positivity)).const_mul _).differentiableOn
    · intro i w hw
      have hrs : 2-(m:ℝ) < w.re := hw.1
      have hn : ‖w‖ < N := hw.2
      have hpow : (‖w‖+m)^m ≤ (N+m)^m :=
        pow_le_pow_left₀ (by positivity) (by linarith) _
      have hb := norm_kernel_right w m (x:=((i+1:ℕ):ℝ)) (by exact_mod_cast Nat.le_add_left 1 i) (by linarith)
      simp only [term,zero_add,norm_mul]
      calc _ ≤ B * ((‖w‖+m)^m * ((i+1:ℕ):ℝ)^(-(2:ℝ))) :=
              mul_le_mul (hp _) hb (norm_nonneg _) hB
           _ ≤ B*((N+m)^m * ((i+1:ℕ):ℝ)^(-(2:ℝ))) := by
              gcongr
           _ = _ := by dsimp [u,C]; ring
  have hd := ht.analyticOnNhd hv s hmem
  have he := (edge_entire d m 0).analyticAt s
  change AnalyticAt ℂ (fun z => head d 0 z - edge d m 0 z + ∑' i, term d m 0 i z) s
  simp only [head_zero,zero_sub]
  exact he.neg.add hd

/-- The continuation has already been identified with the Work 3 Dirichlet
combination throughout the connected half-plane of normal convergence. -/
theorem eq_rhs_continued (d : Family q J) (m : ℕ) {s : ℂ} (hs : 2<s.re+m) :
    familySum d s = rhs d m 0 s := by
  let U := {z : ℂ | 2-(m:ℝ)<z.re}
  have hc : IsPreconnected U := (convex_halfSpace_re_gt (2-(m:ℝ))).isPreconnected
  have hz : (3:ℂ) ∈ U := by change 2-(m:ℝ)<(3:ℂ).re; norm_num; linarith [Nat.cast_nonneg (α:=ℝ) m]
  have he : familySum d =ᶠ[𝓝 (3:ℂ)] rhs d m 0 := by
    filter_upwards [(Complex.continuous_re.isOpen_preimage (Set.Ioi (1:ℝ)) isOpen_Ioi).mem_nhds
      (show (1:ℝ)<(3:ℂ).re by norm_num)] with z hz
    exact eq_rhs d m 0 hz
  apply AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (fun z _ => analytic_familySum d z)
    (rhs_analytic d m) hc hz he
  change 2-(m:ℝ)<s.re
  linarith

end W5DirichletRepresentation
