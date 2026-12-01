module

public import W8Bernstein

@[expose] public section

namespace W8Bernstein

def add : List ℤ → List ℤ → List ℤ
  | [], q => q
  | p, [] => p
  | a::as, b::bs => (a+b)::add as bs

def scale (k : ℤ) (p : List ℤ) : List ℤ := p.map (k * ·)

def mulLinear (a b : ℤ) (p : List ℤ) : List ℤ :=
  add (scale a p) (0 :: scale b p)

lemma eval_add (p q : List ℤ) (t : ℝ) : eval (add p q) t = eval p t + eval q t := by
  induction p generalizing q with
  | nil => simp [eval, add]
  | cons a as ih =>
    cases q with
    | nil => simp [add,eval]
    | cons b bs => simp only [add, eval, Int.cast_add, ih]; ring

lemma eval_scale (k : ℤ) (p : List ℤ) (t : ℝ) : eval (scale k p) t = k * eval p t := by
  induction p with
  | nil => simp [scale,eval]
  | cons a as ih =>
    change ((k*a:ℤ):ℝ) + t * eval (scale k as) t = k * ((a:ℝ) + t * eval as t)
    rw [Int.cast_mul,ih]; ring

lemma eval_linear (a b : ℤ) (p : List ℤ) (t : ℝ) :
    eval (mulLinear a b p) t = (a + b*t) * eval p t := by
  simp only [mulLinear, eval_add, eval_scale, eval, Int.cast_zero, zero_add]; ring

/-- Integer homogeneous Bernstein numerator and denominator under
    x = (a+b*u)/(c+d*u). No rational reduction, approximation, or oracle. -/
def transform (a b c d : ℤ) : List ℤ → List ℤ × List ℤ
  | [] => ([], [1])
  | h::t =>
    let (p,q) := transform a b c d t
    let den := mulLinear c d q
    (add (scale h den) (mulLinear a b p), den)

lemma transform_correct (a b c d : ℤ) (p : List ℤ) (u x : ℝ)
    (hpos : 0 < c + d*u) (hx : a + b*u = x*(c+d*u)) :
    0 < eval (transform a b c d p).2 u ∧
    eval (transform a b c d p).1 u = eval (transform a b c d p).2 u * eval p x := by
  induction p with
  | nil => simp [transform,eval]
  | cons v vs ih =>
    rcases he : transform a b c d vs with ⟨num,den⟩
    rw [he] at ih
    simp only [transform, he, eval_add,eval_scale,eval_linear,eval,Prod.fst,Prod.snd] at *
    exact ⟨mul_pos hpos ih.1, by rw [ih.2,hx]; ring⟩

def positiveCoeffs : List ℤ → Bool
  | [] => false
  | a::p => decide (0<a) && p.all (fun k => decide (0≤k))

lemma eval_nonneg {p : List ℤ} (h : p.all (fun k => decide (0≤k)) = true)
    {u : ℝ} (hu : 0 ≤ u) : 0 ≤ eval p u := by
  induction p with
  | nil => simp [eval]
  | cons a p ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    exact add_nonneg (by exact_mod_cast h.1) (mul_nonneg hu (ih h.2))

lemma eval_pos {p : List ℤ} (h : positiveCoeffs p = true)
    {u : ℝ} (hu : 0 ≤ u) : 0 < eval p u := by
  cases p with
  | nil => contradiction
  | cons a p =>
    simp only [positiveCoeffs, Bool.and_eq_true, decide_eq_true_eq] at h
    exact add_pos_of_pos_of_nonneg (by exact_mod_cast h.1) (mul_nonneg hu (eval_nonneg h.2 hu))

theorem positive_interval {p : List ℤ} (a b d : ℤ) (hd : 0 < d)
    (hc : positiveCoeffs (transform a b d d p).1 = true)
    {x : ℝ} (hl : a ≤ x*d) (hr : x*d < b) : 0 < eval p x := by
  let u := (x*d-a)/(b-x*d)
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have hden := sub_pos.mpr hr
  have hu : 0 ≤ u := div_nonneg (sub_nonneg.mpr hl) hden.le
  have hlt : 0 < (d:ℝ) + d*u := add_pos_of_pos_of_nonneg hd' (mul_nonneg hd'.le hu)
  have hratio : (a:ℝ) + b*u = x*(d+d*u) := by
    dsimp [u]; field_simp [ne_of_gt hden]; ring
  have hs := transform_correct a b d d p u x hlt hratio
  have ht := eval_pos hc hu
  rw [hs.2] at ht
  exact pos_of_mul_pos_right ht hs.1.le

theorem positive_tail {p : List ℤ} (M : ℤ)
    (hc : positiveCoeffs (transform M 1 1 0 p).1 = true)
    {x : ℝ} (hx : M ≤ x) : 0 < eval p x := by
  have hu := sub_nonneg.mpr hx
  have hs := transform_correct M 1 1 0 p (x-M) x (by simp) (by push_cast; ring)
  have ht := eval_pos hc hu
  rw [hs.2] at ht
  exact pos_of_mul_pos_right ht hs.1.le

end W8Bernstein
