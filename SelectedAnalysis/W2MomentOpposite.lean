module

public import SelectedAnalysis.W2MomentsActual
public import SelectedAnalysis.W2ProductMean
public import SelectedAnalysis.W2Calls

@[expose] public section

noncomputable section
open scoped BigOperators Topology
open W2ProductMean W2Mean Finset Filter
namespace W2Moments

def single (k n : ℕ) : ℂ := if n=k then 1 else 0

theorem sparse_single (s : Finset ℕ) {n : ℕ} (hn : n ∈ s) (t : ℝ) :
    sparse s (single n) t = osc (-Real.log n) t := by
  unfold sparse
  rw [sum_eq_single_of_mem n hn]
  · simp [single]
  · intro x _ h; simp [single,h]

theorem norm_single (s : Finset ℕ) {n : ℕ} (hn : n ∈ s) :
    (∑ x ∈ s, ‖single n x‖^2) = 1 := by
  rw [sum_eq_single_of_mem n hn]
  · simp [single]
  · intro x _ h; simp [single,h]

theorem costNonneg {n : ℕ} (hn : 0<n) {T : ℝ} (ht : 0<T) : 0 ≤ W2Calls.loss n T := by
  unfold W2Calls.loss
  have h := Real.log_nonneg (show (1:ℝ)≤n by exact_mod_cast hn)
  positivity

/-- Decorrelation with each short frequency indexed by u/v. Both the weighted
and unweighted integrals are compared to the same short diagonal. -/
theorem word_opposite {q : ℕ} (χ : DirichletCharacter ℂ q) (K : ℝ → ℝ)
    {T z : ℝ} {D n u v : ℕ} (ht : 0<T) (hn : 0<n) (hD : 0<D) (hDz : (D:ℝ) ≤ z)
    (hu : u ∈ Icc 1 D) (hv : v ∈ Icc 1 D) :
    let coeff := W2Coeff.longVec χ K T z n
    let V := ∑ i, ‖coeff i‖^2
    let Q := fun t => osc (-Real.log u) t * star (osc (-Real.log v) t)
    ‖avg T T (fun t => Q t * (dp coeff t * star (dp coeff t))) - avg T T Q * (V:ℂ)‖ ≤
      (W2Calls.loss (D*n) T + W2Calls.loss D T)*V := by
  classical
  let s := Icc 1 D
  have huu : u ∈ s := hu
  have hvv : v ∈ s := hv
  let l := (Icc 1 n).filter fun p : ℕ => p.Prime ∧ z < (p:ℝ)
  let b := W2Coeff.longAt χ K T z
  let bc := W2Coeff.longVec χ K T z n
  let V := ∑ i, ‖bc i‖ ^ 2
  let Δ := ∑ n ∈ s, single u n * star (single v n)
  let Q := fun t => osc (-Real.log u) t * star (osc (-Real.log v) t)
  have hs (j : ℕ) (hj : j∈s) : 1 ≤ j ∧ j ≤ D := mem_Icc.mp hj
  have hl (j : ℕ) (hj : j∈l) : 1 ≤ j ∧ j ≤ n := mem_Icc.mp (mem_filter.mp hj).1
  have hp : pad n l b = bc := by
    funext i
    have hmem : i.val+1 ∈ Icc 1 n := mem_Icc.mpr ⟨Nat.succ_pos _,i.isLt⟩
    by_cases hh : (i.val+1).Prime ∧ z < ((i.val+1:ℕ):ℝ) <;>
      simp only [pad,l,mem_filter,hmem,true_and,hh,W2Coeff.longVec,bc,b,W2Coeff.longAt,ite_true,ite_false]
  have bpol (t : ℝ) : sparse l b t = dp bc t := by rw [←dp_pad n l b t hl,hp]
  have Vsq : ∑ p ∈ l, ‖b p‖ ^ 2 = V := by
    have h := size_pad n l b hl
    rw [hp] at h
    exact (Real.sqrt_inj (sum_nonneg fun _ _ => sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _)).mp h.symm
  have ev := opposite_sign (single u) (single v) b b (D*n) T T (Nat.mul_pos hD hn) ht
    (fun j hj => (hs j hj).1)
    (fun j hj p _ hd => (show (p:ℝ)≤D by exact_mod_cast (Nat.le_of_dvd (hs j hj).1 hd).trans (hs j hj).2))
    (fun p h => ⟨(mem_filter.mp h).2.1,hDz.trans_lt (mem_filter.mp h).2.2⟩)
    (fun j hj p hp' => Nat.mul_le_mul (hs j hj).2 (hl p hp').2)
  have dgl : (∑ p ∈ l, b p * star (b p)) = (V:ℂ) := by
    rw [← Vsq]; simp [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  have vpos : 0≤V := sum_nonneg fun _ _ => sq_nonneg _
  have ew : ‖avg T T (fun t => Q t * (dp bc t * star (dp bc t))) - Δ * (V:ℂ)‖ ≤
      W2Calls.loss (D*n) T * V := by
    simpa only [sparse_single s huu,sparse_single s hvv,bpol,star_mul,norm_single s huu,norm_single s hvv,
      dgl,Vsq,one_mul,mul_assoc,mul_left_comm,mul_comm,Real.sq_sqrt vpos,
      ← sq,avg,Q,Δ,W2Calls.loss] using ev
  have eu := elementary_log (pad D s (single u)) (pad D s (single v)) T T hD ht
  unfold crossMean at eu
  simp_rw [dp_pad D _ _ _ hs,sparse_single s huu,sparse_single s hvv] at eu
  rw [diag_pad _ _ _ _ hs,size_pad _ _ _ hs,size_pad _ _ _ hs,norm_single s huu,norm_single s hvv,
    Real.sqrt_one,mul_one,mul_one] at eu
  change ‖avg T T Q - Δ‖ ≤ W2Calls.loss D T at eu
  have e2 : ‖Δ*(V:ℂ)-avg T T Q*(V:ℂ)‖ ≤ W2Calls.loss D T*V := by
    rw [←sub_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg vpos,norm_sub_rev]
    exact mul_le_mul_of_nonneg_right eu vpos
  change ‖avg T T (fun t => Q t * _) - avg T T Q * (V:ℂ)‖ ≤ _
  rw [add_mul]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (Δ*(V:ℂ)) _).trans (add_le_add ew e2)

end W2Moments
