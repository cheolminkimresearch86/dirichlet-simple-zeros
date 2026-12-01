module

public import W8Cost
public import W8GaussianData

@[expose] public section

noncomputable section
open Real MeasureTheory
open W8Bernstein
namespace W8Cost

def weighted (n : ℕ) : List ℤ → List ℤ
  | [] => []
  | b :: bs => ((n:ℤ)*b) :: weighted (n+1) bs

theorem eval_weighted_succ (cs : List ℤ) (n : ℕ) (x : ℝ) :
    eval (weighted (n+1) cs) x = eval cs x + eval (weighted n cs) x := by
  induction cs generalizing n with
  | nil => simp [eval,weighted]
  | cons a cs ih =>
    simp only [eval, weighted, Int.cast_mul, Int.cast_natCast, Nat.cast_add, Nat.cast_one]
    rw [ih (n+1)]
    push_cast
    ring

theorem eval_deriv (cs : List ℤ) (x : ℝ) :
    HasDerivAt (eval cs) (eval (weighted 1 cs.tail) x) x := by
  induction cs with
  | nil => simpa [eval,weighted] using hasDerivAt_const x (0:ℝ)
  | cons a cs ih =>
    have h := ((hasDerivAt_id x).mul ih).const_add (a:ℝ)
    change HasDerivAt (fun z : ℝ => (a:ℝ)+z*eval cs z) (eval (weighted 1 cs) x) x
    have he : eval (weighted 1 cs) x = eval cs x + x * eval (weighted 1 cs.tail) x := by
      cases cs with
      | nil => simp [weighted,eval]
      | cons b bs =>
        change (↑((1:ℤ)*b):ℝ) + x * eval (weighted (1+1) bs) x =
          ((b:ℝ) + x*eval bs x) + x * eval (weighted 1 bs) x
        rw [eval_weighted_succ bs 1 x]
        push_cast
        ring
    rw [he]
    simpa only [one_mul,id_eq,Pi.mul_apply] using h

theorem eval_continuous (cs : List ℤ) : Continuous (eval cs) :=
  continuous_iff_continuousAt.mpr fun x => (eval_deriv cs x).continuousAt

/-- Coefficient relation H - 2 H' = 2 F, starting at the coefficient of t^n. -/
def primitiveCheck (n : ℕ) : List ℤ → List ℤ → Bool
  | [], [] => true
  | a::as, b::bs =>
    (b == 2 * (a + ((n+1:ℕ):ℤ)*bs.headD 0)) && primitiveCheck (n+1) as bs
  | _, _ => false

theorem primitive_spec {cs hs : List ℤ} {n : ℕ} (h : primitiveCheck n cs hs = true) (x : ℝ) :
    eval hs x = 2*(eval cs x + eval (weighted (n+1) hs.tail) x) := by
  induction cs generalizing hs n with
  | nil => cases hs <;> simp_all [primitiveCheck,eval,weighted]
  | cons a as ih =>
    cases hs with
    | nil => simp [primitiveCheck] at h
    | cons b bs =>
      simp only [primitiveCheck, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨hb, ht⟩ := h
      have eqr : (b:ℝ) = 2*((a:ℝ)+(n+1)*(bs.headD 0:ℤ)) := by exact_mod_cast hb
      have htail := ih ht
      cases bs with
      | nil =>
        simp [eval,weighted] at htail eqr ⊢
        rw [htail]; simpa using eqr
      | cons c cs =>
        simp only [List.tail_cons] at htail ⊢
        change (b:ℝ) + x * eval (c::cs) x = 2 * (((a:ℝ)+x*eval as x) +
          (↑(((n+1:ℕ):ℤ)*c) + x*eval (weighted (n+1+1) cs) x))
        rw [htail]
        simp only [List.headD_cons] at eqr
        push_cast
        rw [eqr]
        ring

/-- Verifies the compact finite substitute for each incomplete-gamma moment. -/
theorem integral_primitive {cs hs : List ℤ} (h : primitiveCheck 0 cs hs = true) (R : ℝ) :
    (∫ x in (0:ℝ)..R, eval cs x * exp (-x/2)) =
      eval hs 0 - eval hs R * exp (-R/2) := by
  have h₁ : ∀ x : ℝ, HasDerivAt (fun t : ℝ => -(eval hs t * exp (-t/2)))
      (eval cs x * exp (-x/2)) x := by
    intro x
    have hE := (((hasDerivAt_id x).neg.div_const 2).exp)
    have hspec := primitive_spec h x
    change eval hs x = 2*(eval cs x + eval (weighted 1 hs.tail) x) at hspec
    have hdiff := ((eval_deriv hs x).mul hE).neg
    convert hdiff using 1 <;> first | rfl | (dsimp; rw [hspec]; ring)
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a:=(0:ℝ)) (b:=R) (fun x _ => h₁ x)
    (((eval_continuous cs).mul (by fun_prop : Continuous (fun t : ℝ => exp (-t/2)))).intervalIntegrable _ _)
  simpa [sub_eq_add_neg,add_comm] using hh

/-- Integer evaluation only; no binary floating point participates in a proof. -/
def horner (cs : List ℤ) (t : ℤ) : ℤ :=
  cs.foldr (fun a v => a+t*v) 0

theorem cast_horner (cs : List ℤ) (t : ℤ) : (horner cs t : ℝ) = eval cs (t:ℝ) := by
  induction cs with
  | nil => simp [horner,eval]
  | cons a cs ih => simpa [horner,eval] using congrArg (fun z:ℝ => (a:ℝ)+(t:ℝ)*z) ih

end W8Cost
