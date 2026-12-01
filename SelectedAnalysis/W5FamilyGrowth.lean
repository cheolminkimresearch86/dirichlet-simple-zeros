module

public import SelectedAnalysis.W5AbelBounds
public import SelectedAnalysis.W5DirichletRepresentation
public import SelectedAnalysis.W5GrowthSelection

public section

noncomputable section
open Finset W5DirichletRepresentation W5Den W5AbelDifference W2FixedStrip SelectedEnergy.Analytic

namespace W5FamilyGrowth
variable {q J : ℕ} [NeZero q]

private def weight (i : ℕ) : ℝ := ((i+1:ℕ):ℝ)^(-(2:ℝ))

private theorem sum_weight : Summable weight := by
  exact (summable_nat_add_iff (f:=fun n : ℕ => (n:ℝ)^(-(2:ℝ))) 1).mpr
    (Real.summable_nat_rpow.mpr (by norm_num))

private theorem tail_bound (d : Family q J) (m : ℕ) (s : ℂ) (hs : 2<s.re+m)
    {B : ℝ} (hB : 0≤B) (hb : ∀ n, ‖primitives q (coeff d) m n‖≤B) :
    ‖∑' i, term d m 0 i s‖ ≤ (B*(‖s‖+m)^m)*(∑' i, weight i) := by
  have h (i : ℕ) : ‖term d m 0 i s‖ ≤ (B*(‖s‖+m)^m)*weight i := by
    simp only [term,zero_add,norm_mul]
    rw [mul_assoc]
    apply mul_le_mul (hb _)
    · exact norm_kernel_right s m (by norm_num) hs.le
    · exact norm_nonneg _
    · exact hB
  have hg := sum_weight.mul_left (B*(‖s‖+m)^m)
  have hf := Summable.of_nonneg_of_le (fun i => norm_nonneg _) h hg
  exact (norm_tsum_le_tsum_norm hf).trans (by simpa only [tsum_mul_left] using hf.tsum_le_tsum h hg)

theorem integer_bound_of_representation (d : Family q J) (m : ℕ) (A : ℝ) (hA : 0≤A)
    (heq : ∀ s : ℂ, 2<s.re+m → familySum d s = rhs d m 0 s) :
    ∃ C : ℝ, 0<C ∧ ∀ s : ℂ, -s.re≤A → 2<s.re+(m:ℝ) →
      ‖familySum d s‖ ≤ C*(1+‖s‖)^m := by
  obtain ⟨B,hB,hb⟩ := primitives_bound d m
  let E : ℝ := ∑ j ∈ range m, ‖primitives q (coeff d) (j+1) 0‖ *
    ((2:ℝ)^j * (1+(m:ℝ))^A)
  have hE : 0≤E := sum_nonneg (fun j _ => by positivity)
  let L := ∑' i, weight i
  have hL : 0≤L := tsum_nonneg (fun i => by dsimp [weight]; positivity)
  refine ⟨1+E+B*(1+(m:ℝ))^m*L,by positivity,?_⟩
  intro s hσ hs
  have hedge : ‖edge d m 0 s‖≤E := by
    apply (norm_sum_le _ _).trans
    apply sum_le_sum
    intro j hj
    rw [norm_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    apply norm_kernel_bounded_mesh s j (by norm_num) _ hA hσ
    norm_num
    exact_mod_cast (mem_range.mp hj).le
  have ht := tail_bound d m s hs hB hb
  have hsm : (‖s‖+(m:ℝ))^m ≤ (1+(m:ℝ))^m*(1+‖s‖)^m := by
    rw [←mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    nlinarith [mul_nonneg (show 0≤(m:ℝ) by positivity) (norm_nonneg s)]
  have hp : 1≤(1+‖s‖)^m := one_le_pow₀ (by linarith [norm_nonneg s])
  rw [heq s hs, rhs,head_zero,zero_sub]
  calc
    _ ≤ ‖edge d m 0 s‖ + ‖∑' i, term d m 0 i s‖ := by simpa only [norm_neg] using norm_add_le (-edge d m 0 s) (∑' i, term d m 0 i s)
    _ ≤ E + B * ((1+(m:ℝ))^m*(1+‖s‖)^m) * L :=
      add_le_add hedge (ht.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsm hB) hL))
    _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left hp hE, hp]

end W5FamilyGrowth
