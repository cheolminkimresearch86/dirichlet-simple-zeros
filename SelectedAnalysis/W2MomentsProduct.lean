module

public import SelectedAnalysis.PrimeDiagonal
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section
open scoped BigOperators
namespace W2Moments

/-- The coefficient of the integer n in the product of two finite
Dirichlet polynomials, the second supported on the long primes. -/
def productCoeff (s l : Finset ℕ) (a b : ℕ → ℂ) (n : ℕ) : ℂ :=
  ∑ uv ∈ s ×ˢ l, if uv.1 * uv.2 = n then a uv.1 * b uv.2 else 0

def productSupport (s l : Finset ℕ) : Finset ℕ :=
  (s ×ˢ l).image (fun uv => uv.1 * uv.2)

/-- The size condition is on prime divisors of a short integer, not on that
integer. Hence a has no artificial length restriction in the mixed moments. -/
theorem product_unique {s l : Finset ℕ} {y : ℝ}
    (hs : ∀ a ∈ s, ∀ p : ℕ, p.Prime → p ∣ a → (p : ℝ) ≤ y)
    (hl : ∀ p ∈ l, p.Prime ∧ y < (p : ℝ)) :
    Set.InjOn (fun uv : ℕ × ℕ => uv.1 * uv.2) (s ×ˢ l : Finset (ℕ × ℕ)) := by
  rintro ⟨a,p⟩ h1 ⟨b,q⟩ h2 he
  obtain ⟨_,hpl⟩ := Finset.mem_product.mp h1
  obtain ⟨hbs,hql⟩ := Finset.mem_product.mp h2
  have ⟨ep,ea⟩ := SelectedAnalysis.separated_prime_diagonal
    (hl p hpl).1 (hl q hql).1
    (fun h => (not_lt_of_ge (hs b hbs p (hl p hpl).1 h)) (hl p hpl).2) he
  exact Prod.ext ea ep

theorem productCoeff_at {s l : Finset ℕ} {a b : ℕ → ℂ} {uv : ℕ × ℕ}
    (h : Set.InjOn (fun uv : ℕ × ℕ => uv.1 * uv.2) (s ×ˢ l : Finset (ℕ × ℕ)))
    (huv : uv ∈ s ×ˢ l) :
    productCoeff s l a b (uv.1 * uv.2) = a uv.1 * b uv.2 := by
  unfold productCoeff
  rw [Finset.sum_eq_single_of_mem uv huv]
  · simp
  · intro w hw hne
    exact if_neg (fun he => hne (h hw huv he))

/-- Exact coefficient inner product, with each integer n counted once.
The prime hypotheses imply unique representation; orthogonality of products
or factorization of norms is not assumed. -/
theorem mixed_diagonal {s l : Finset ℕ} {y : ℝ} (a c b d : ℕ → ℂ)
    (hs : ∀ n ∈ s, ∀ p : ℕ, p.Prime → p ∣ n → (p : ℝ) ≤ y)
    (hl : ∀ p ∈ l, p.Prime ∧ y < (p : ℝ)) :
    (∑ n ∈ productSupport s l, productCoeff s l a b n * star (productCoeff s l c d n)) =
      (∑ n ∈ s, a n * star (c n)) * (∑ p ∈ l, b p * star (d p)) := by
  classical
  have hu := product_unique hs hl
  unfold productSupport
  rw [Finset.sum_image (fun u hu' v hv' he => hu hu' hv' he)]
  calc
    _ = ∑ uv ∈ s ×ˢ l, (a uv.1 * star (c uv.1)) * (b uv.2 * star (d uv.2)) := by
      apply Finset.sum_congr rfl
      intro uv huv
      rw [productCoeff_at hu huv, productCoeff_at hu huv, star_mul]
      ring
    _ = _ := by rw [Finset.sum_product, Finset.sum_mul]; apply Finset.sum_congr rfl
                intro n _; rw [Finset.mul_sum]

theorem mixed_norm_sq {s l : Finset ℕ} {y : ℝ} (a b : ℕ → ℂ)
    (hs : ∀ n ∈ s, ∀ p : ℕ, p.Prime → p ∣ n → (p : ℝ) ≤ y)
    (hl : ∀ p ∈ l, p.Prime ∧ y < (p : ℝ)) :
    (∑ n ∈ productSupport s l, ‖productCoeff s l a b n‖^2) =
      (∑ n ∈ s, ‖a n‖^2) * (∑ p ∈ l, ‖b p‖^2) := by
  have hu := product_unique hs hl
  unfold productSupport
  rw [Finset.sum_image (fun u hu' v hv' he => hu hu' hv' he)]
  calc
    _ = ∑ uv ∈ s ×ˢ l, ‖a uv.1‖^2 * ‖b uv.2‖^2 := by
      apply Finset.sum_congr rfl
      intro uv huv
      rw [productCoeff_at hu huv,norm_mul,mul_pow]
    _ = _ := by rw [Finset.sum_product, Finset.sum_mul]; apply Finset.sum_congr rfl
                intro n _; rw [Finset.mul_sum]

end W2Moments
