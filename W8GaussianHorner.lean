module

public import W8GaussianFourier
public import W8Bernstein

@[expose] public section

open Polynomial W8GaussianFourier
open scoped Polynomial

namespace W8GaussianHorner

noncomputable def poly : List ℤ → ℚ[X]
  | [] => 0
  | a :: as => C (a : ℚ) + X * poly as

theorem aeval_poly (l : List ℤ) (x : ℝ) :
    aeval x (poly l) = W8Bernstein.eval l x := by
  induction l with
  | nil => simp [poly,W8Bernstein.eval]
  | cons a as ih => simp [poly,W8Bernstein.eval,ih]

def add : List ℤ → List ℤ → List ℤ
  | [], ys => ys
  | xs, [] => xs
  | a::as, b::bs => (a+b)::add as bs

theorem poly_add (l r : List ℤ) : poly (add l r) = poly l + poly r := by
  induction l generalizing r with
  | nil => simp [add,poly]
  | cons a as ih =>
    cases r with
    | nil => simp [add,poly]
    | cons b bs => simp [add,poly,ih] <;> ring

def scale (a : ℤ) (l : List ℤ) := l.map (a * ·)

theorem poly_scale (a : ℤ) (l : List ℤ) : poly (scale a l) = C (a : ℚ) * poly l := by
  induction l with
  | nil => simp [scale,poly]
  | cons b bs ih =>
    change C ((a*b : ℤ):ℚ)+X*poly (scale a bs) = _
    rw [ih,poly]
    push_cast
    simp only [map_mul, map_add, map_one]
    ring

def xmul : List ℤ → List ℤ
  | [] => []
  | a :: as => 0 :: a :: as

theorem poly_xmul (l : List ℤ) : poly (xmul l) = X * poly l := by
  cases l <;> simp [xmul,poly]

def weights (k : ℕ) : List ℤ → List ℤ
  | [] => []
  | a :: as => ((k : ℤ)*a) :: weights (k+1) as

theorem poly_weights (k : ℕ) (l : List ℤ) :
    poly (weights k l) = C (k : ℚ)*poly l + X*derivative (poly l) := by
  induction l generalizing k with
  | nil => simp [weights,poly]
  | cons a as ih =>
    simp only [weights,poly,Int.cast_mul,Int.cast_natCast,map_mul,ih,
      derivative_add,derivative_C,derivative_mul,derivative_X,one_mul,zero_add]
    push_cast
    simp only [map_mul, map_add, map_one]
    ring

def der (l : List ℤ) : List ℤ := weights 1 l.tail

theorem poly_der (l : List ℤ) : poly (der l) = derivative (poly l) := by
  cases l <;> simp [der,poly_weights,poly] <;> ring

def d (l : List ℤ) : List ℤ := add (scale 2 (der l)) (scale (-1) l)

theorem poly_d (l : List ℤ) : poly (d l) = D (poly l) := by
  have hc : C (2:ℚ) = (2:ℚ[X]) := by exact map_ofNat _ 2
  simp [d,poly_add,poly_scale,poly_der,D,sub_eq_add_neg,hc]

def b (l : List ℤ) : List ℤ := add (scale (-1) (d l)) (scale (-1) (xmul (d (d l))))

theorem poly_b (l : List ℤ) : poly (b l) = B (poly l) := by
  simp [b,poly_add,poly_scale,poly_xmul,poly_d,B,sub_eq_add_neg]

def transform : List ℤ → List ℤ
  | [] => []
  | a :: as => add [a] (b (transform as))

theorem pair_transform (l : List ℤ) : Pair (poly l) (poly (transform l)) := by
  induction l with
  | nil => simpa [poly,transform] using (Pair.one.scale 0)
  | cons a as ih =>
    have h := ((Pair.one.scale (a:ℚ)).add ih.mul_X)
    simpa [transform,poly_add,poly_b,poly] using h

end W8GaussianHorner
