module

public import SelectedAnalysis.W5DenPeriodic
public import SelectedAnalysis.W5AbelDifference
public import Mathlib.Analysis.PSeries

@[expose] public section

noncomputable section
open Finset Filter Topology W2FixedStrip SelectedEnergy.Analytic W5Den W5AbelDifference
namespace W5DirichletRepresentation
variable {q J : ℕ} [NeZero q]

def head (d : Family q J) (M : ℕ) (s : ℂ) : ℂ :=
  ∑ n ∈ range (M+1), LSeries.term (coeff d) s n

def edge (d : Family q J) (m M : ℕ) (s : ℂ) : ℂ :=
  ∑ j ∈ range m, primitives q (coeff d) (j+1) M * kernel s j ((M+1:ℕ):ℝ)

def term (d : Family q J) (m M i : ℕ) (s : ℂ) : ℂ :=
  primitives q (coeff d) m (M+i+1) * kernel s m ((M+i+1:ℕ):ℝ)

def rhs (d : Family q J) (m M : ℕ) (s : ℂ) : ℂ :=
  head d M s - edge d m M s + ∑' i, term d m M i s

@[simp] theorem head_zero (d : Family q J) (s : ℂ) : head d 0 s = 0 := by simp [head]

theorem difference_kernel (s : ℂ) (m n : ℕ) :
  difference (fun k : ℕ => (k:ℂ)^(-s)) m n = kernel s m (n:ℝ) := by
  induction m generalizing n with
  | zero => simp [difference,kernel]
  | succ m ih => simp only [difference,kernel,ih,Nat.cast_add_one]

private theorem kernel_summable {s : ℂ} (hs : 1<s.re) (m M : ℕ) :
    Summable (fun i : ℕ => ‖kernel s m ((M+i+1:ℕ):ℝ)‖) := by
  induction m generalizing M with
  | zero =>
    have hp := (summable_nat_add_iff (f:=fun n : ℕ => (n:ℝ)^(-s.re)) (M+1)).2
      (Real.summable_nat_rpow.mpr (by linarith))
    apply hp.congr
    intro i
    rw [kernel,Complex.ofReal_natCast,Complex.norm_natCast_cpow_of_pos (by omega),Complex.neg_re]
    congr 2 <;> omega
  | succ m ih =>
    apply Summable.of_nonneg_of_le (fun i => norm_nonneg _) _ ((ih M).add (ih (M+1)))
    intro i
    rw [kernel]
    convert norm_sub_le _ _ using 1
    norm_num [Nat.cast_add,add_assoc,add_left_comm,add_comm]

private theorem product_summable (d : Family q J) {s : ℂ} (hs : 1<s.re) (j m M : ℕ)
    (u : ℕ→ℕ) : Summable (fun i : ℕ =>
      primitives q (coeff d) j (u i) * kernel s m ((M+i+1:ℕ):ℝ)) := by
  obtain ⟨B,_,hB⟩ := primitives_bound d j
  apply Summable.of_norm_bounded ((kernel_summable hs m M).mul_left B)
  intro i
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hB _) (norm_nonneg _)

theorem term_summable (d : Family q J) (m M : ℕ) {s : ℂ} (hs : 1<s.re) :
    Summable (fun i => term d m M i s) := product_summable d hs m m M _

theorem edge_tendsto (d : Family q J) (m M : ℕ) {s : ℂ} (hs : 1<s.re) :
    Tendsto (fun K : ℕ => edge d m (M+K) s) atTop (𝓝 0) := by
  simpa only [edge,sum_const_zero] using
    tendsto_finsetSum (s:=range m) (fun j _ =>
      (product_summable d hs (j+1) j M (fun i => M+i)).tendsto_atTop_zero)

private theorem partial_identity (d : Family q J) (s : ℂ) (m M K : ℕ) :
    ∑ i ∈ range K, LSeries.term (coeff d) s (i+(M+1)) =
      edge d m (M+K) s - edge d m M s + ∑ i ∈ range K, term d m M i s := by
  have h := repeated_partial_summation d (fun k : ℕ => (k:ℂ)^(-s)) m M K
  simp only [edgeTerm,difference_kernel] at h
  unfold edge term
  rw [←h]
  apply sum_congr rfl
  intro i _
  rw [show i+(M+1)=M+i+1 by omega,LSeries.term_of_ne_zero (by omega)]
  rw [Complex.cpow_neg,div_eq_mul_inv]

theorem eq_rhs_of_summable (d : Family q J) (m M : ℕ) {s : ℂ} (hs : 1<s.re)
    (hterm : Summable (fun i => term d m M i s)) : familySum d s = rhs d m M s := by
  let f := LSeries.term (coeff d) s
  have hf : Summable f := series_summable d hs
  have hf' := (summable_nat_add_iff (f:=f) (M+1)).2 hf
  have ht := ((edge_tendsto d m M hs).sub_const (edge d m M s)).add hterm.hasSum.tendsto_sum_nat
  have he : ∑' i, f (i+(M+1)) = 0-edge d m M s+∑' i, term d m M i s := by
    apply tendsto_nhds_unique hf'.hasSum.tendsto_sum_nat
    apply ht.congr'
    exact Eventually.of_forall (fun K => (partial_identity d s m M K).symm)
  have hall := hf.sum_add_tsum_nat_add (M+1)
  change head d M s + ∑' i, f (i+(M+1)) = LSeries (coeff d) s at hall
  rw [series_family d hs,he] at hall
  unfold rhs
  rw [←hall]; abel

theorem eq_rhs (d : Family q J) (m M : ℕ) {s : ℂ} (hs : 1<s.re) :
    familySum d s = rhs d m M s := eq_rhs_of_summable d m M hs (term_summable d m M hs)

end W5DirichletRepresentation
