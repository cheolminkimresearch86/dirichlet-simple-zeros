module

public import Mathlib.Data.Nat.Prime.Basic

public section

namespace SelectedAnalysis

/-- The large-prime diagonal in A2. The integers b and p use disjoint prime
ranges; b cannot be divisible by p. No diagonal equality is assumed. -/
theorem separated_prime_diagonal {a b p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hsep : ¬p ∣ b) (heq : a * p = b * q) : p = q ∧ a = b := by
  have hd : p ∣ a * p := dvd_mul_left p a
  rw [heq] at hd
  have hdq := (hp.dvd_mul.mp hd).resolve_left hsep
  have hpq := (hq.eq_one_or_self_of_dvd p hdq).resolve_left hp.ne_one
  subst q
  exact ⟨rfl, Nat.mul_right_cancel hp.pos heq⟩

end SelectedAnalysis
