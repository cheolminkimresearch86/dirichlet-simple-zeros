module

public import SelectedAnalysis.W2Mean
public import SelectedAnalysis.W2MomentsProduct

@[expose] public section

open scoped BigOperators
noncomputable section
namespace W2ProductMean
open W2Mean W2Moments

def sparse (s : Finset ℕ) (a : ℕ → ℂ) (t : ℝ) : ℂ :=
  ∑ n ∈ s, a n * osc (-Real.log n) t

def pad (N : ℕ) (s : Finset ℕ) (a : ℕ → ℂ) (i : Fin N) : ℂ :=
  if i.val+1 ∈ s then a (i.val+1) else 0

theorem pad_sum {M : Type*} [AddCommMonoid M] (N : ℕ) (s : Finset ℕ) (f : ℕ → M)
    (hs : ∀ n ∈ s, 1 ≤ n ∧ n ≤ N) :
    (∑ i : Fin N, if i.val+1 ∈ s then f (i.val+1) else 0) = ∑ n ∈ s, f n := by
  rw [← Finset.sum_filter]
  apply Finset.sum_bij (fun i _ => i.val+1)
  · intro i hi
    exact (Finset.mem_filter.mp hi).2
  · intro i _ j _ he
    apply Fin.ext
    omega
  · intro n hn
    have h := hs n hn
    let i : Fin N := ⟨n-1,by omega⟩
    have e : i.val+1=n := by dsimp [i]; omega
    exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,e ▸ hn⟩,e⟩
  · intro i _
    rfl

theorem dp_pad (N : ℕ) (s : Finset ℕ) (a : ℕ → ℂ) (t : ℝ)
    (hs : ∀ n ∈ s, 1 ≤ n ∧ n ≤ N) :
    dp (pad N s a) t = sparse s a t := by
  unfold dp sparse
  convert pad_sum N s (fun n => a n * osc (-Real.log n) t) hs using 1
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : i.val+1 ∈ s <;> simp [pad,h,freq]

theorem diag_pad (N : ℕ) (s : Finset ℕ) (a b : ℕ → ℂ)
    (hs : ∀ n ∈ s, 1 ≤ n ∧ n ≤ N) :
    diag (pad N s a) (pad N s b) = ∑ n ∈ s, a n * star (b n) := by
  unfold diag
  convert pad_sum N s (fun n => a n * star (b n)) hs using 1
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : i.val+1 ∈ s <;> simp [pad,h]

theorem size_pad (N : ℕ) (s : Finset ℕ) (a : ℕ → ℂ)
    (hs : ∀ n ∈ s, 1 ≤ n ∧ n ≤ N) :
    size (pad N s a) = Real.sqrt (∑ n ∈ s, ‖a n‖^2) := by
  unfold size
  congr 1
  convert pad_sum N s (fun n => ‖a n‖^2) hs using 1
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : i.val+1 ∈ s <;> simp [pad,h]

theorem eval_product {s l : Finset ℕ} {y : ℝ} (a b : ℕ → ℂ) (t : ℝ)
    (hp : ∀ n ∈ s, 0<n)
    (hs : ∀ n ∈ s, ∀ p : ℕ, p.Prime → p ∣ n → (p:ℝ)≤y)
    (hl : ∀ p ∈ l, p.Prime ∧ y<(p:ℝ)) :
    sparse (productSupport s l) (productCoeff s l a b) t = sparse s a t * sparse l b t := by
  unfold sparse productSupport
  rw [Finset.sum_image (fun u hu v hv eq => product_unique hs hl hu hv eq),
      Finset.sum_product, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro n hn
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p hp'
  have pair : (n,p) ∈ s ×ˢ l := Finset.mem_product.mpr ⟨hn,hp'⟩
  have eq := productCoeff_at (a:=a) (b:=b) (product_unique hs hl) pair
  dsimp at eq ⊢
  rw [eq,Nat.cast_mul,Real.log_mul (by exact_mod_cast (hp n hn).ne')
    (by exact_mod_cast (hl p hp').1.ne_zero),neg_add, ← osc_mul]
  ring

/-- The actual opposite-sign product pair is integrated over one height interval.
Its coefficient normalization and diagonal factorize from unique prime supports. -/
theorem opposite_sign {s l : Finset ℕ} {y : ℝ} (a c b d : ℕ → ℂ)
    (N : ℕ) (S H : ℝ) (hN : 0<N) (hH : 0<H)
    (hp : ∀ n ∈ s, 0<n)
    (hs : ∀ n ∈ s, ∀ p : ℕ, p.Prime → p ∣ n → (p:ℝ)≤y)
    (hl : ∀ p ∈ l, p.Prime ∧ y<(p:ℝ))
    (hlen : ∀ n ∈ s, ∀ p ∈ l, n*p≤N) :
    ‖(H:ℂ)⁻¹ * (∫ t in S..S+H,
        (sparse s a t * sparse l b t) * star (sparse s c t * sparse l d t)) -
      (∑ n ∈ s,a n*star (c n))*(∑ p ∈ l,b p*star (d p))‖ ≤
      (4*(N:ℝ)/H)*(1+Real.log N) *
        Real.sqrt ((∑ n ∈ s,‖a n‖^2)*(∑ p ∈ l,‖b p‖^2)) *
        Real.sqrt ((∑ n ∈ s,‖c n‖^2)*(∑ p ∈ l,‖d p‖^2)) := by
  have ran : ∀ n ∈ productSupport s l, 1 ≤ n ∧ n ≤ N := by
    intro n hn
    obtain ⟨⟨m,p⟩,hm,rfl⟩ := Finset.mem_image.mp hn
    obtain ⟨hm,hp'⟩ := Finset.mem_product.mp hm
    exact ⟨Nat.mul_pos (hp m hm) (hl p hp').1.pos,hlen m hm p hp'⟩
  have res := elementary_log (pad N (productSupport s l) (productCoeff s l a b))
    (pad N (productSupport s l) (productCoeff s l c d)) S H hN hH
  unfold crossMean at res
  simp_rw [dp_pad N _ _ _ ran,eval_product _ _ _ hp hs hl] at res
  rw [diag_pad _ _ _ _ ran, mixed_diagonal _ _ _ _ hs hl,
    size_pad _ _ _ ran, size_pad _ _ _ ran, mixed_norm_sq _ _ hs hl, mixed_norm_sq _ _ hs hl] at res
  exact res

end W2ProductMean
