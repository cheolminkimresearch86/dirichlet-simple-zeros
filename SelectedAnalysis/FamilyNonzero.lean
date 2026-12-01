module

public import SelectedAnalysis.OriginalStatement
public import Mathlib.NumberTheory.LSeries.Injectivity
public import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.NumberTheory.LSeries.Linearity

public section

open scoped BigOperators
open Filter

namespace SelectedEnergy.Analytic
variable {q J : ℕ} [NeZero q]

/-- The fixed real coefficients and unit phases cannot cancel identically.
Dedekind independence first gives a nonzero coefficient, while uniqueness of
an absolutely convergent Dirichlet expansion detects it on the real ray. -/
theorem familySum_nonzero (d : Family q J) : ∃ z : ℂ, familySum d z ≠ 0 := by
  classical
  let c : Fin J → ℂ := fun j => (d.b j : ℂ) * Complex.exp ((d.θ j : ℂ) * Complex.I)
  let a : Fin J → (ℕ → ℂ) := fun j => c j • (fun n : ℕ => d.χ j (n : ZMod q))
  let f : ℕ → ℂ := ∑ j, a j
  have hs {s : ℂ} (h : 1 < s.re) (j : Fin J) : LSeriesSummable (a j) s :=
    ((d.χ j).LSeriesSummable_of_one_lt_re h).smul (c j)
  have hab : LSeries.abscissaOfAbsConv f ≠ ⊤ := by
    have hconv : LSeriesSummable f (2 : ℂ) := LSeriesSummable.sum (fun i _ => hs (by norm_num) i)
    exact (lt_of_le_of_lt hconv.abscissaOfAbsConv_le (EReal.coe_lt_top _)).ne
  by_contra! hall
  have hev : (fun x : ℝ => LSeries f x) =ᶠ[atTop] 0 := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    have hsr : 1 < (x : ℂ).re := hx
    change LSeries (∑ j, a j) x = 0
    rw [LSeries_sum (fun j _ => hs hsr j)]
    convert hall (x : ℂ) using 1
    apply Finset.sum_congr rfl
    intro j _
    change LSeries (c j • (fun n : ℕ => d.χ j (n : ZMod q))) (x : ℂ) =
        c j * (d.χ j).LFunction (x : ℂ)
    rw [LSeries_smul, DirichletCharacter.LFunction_eq_LSeries _ hsr]
  have hcoeff := (LSeries_eventually_eq_zero_iff'.mp hev).resolve_right hab
  let map : Fin J → (ZMod q →* ℂ) := fun j => (d.χ j).toMonoidHom
  have hinj : Function.Injective map := by
    intro i j h
    apply d.distinct
    apply MulChar.ext'
    intro x
    exact DFunLike.congr_fun h x
  have hind := (linearIndependent_monoidHom (ZMod q) ℂ).comp map hinj
  have hsum : (∑ j, c j • ((map j : ZMod q → ℂ))) = 0 := by
    funext x
    have hpos : x.val + q ≠ 0 := by have := d.conductor_gt_one; omega
    have hx := hcoeff _ hpos
    simpa [f, a, map, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hx
  have hJ : 0 < J := d.allowed_size
  let j₀ : Fin J := ⟨0, hJ⟩
  have hc := linearIndependent_iff'.mp hind Finset.univ c hsum j₀ (Finset.mem_univ _)
  exact (mul_ne_zero (by exact_mod_cast d.coeff_ne_zero j₀) (Complex.exp_ne_zero _)) hc

theorem order_finite (d : Family q J) (z : ℂ) :
    (analytic_familySum d z).order ≠ ⊤ := by
  obtain ⟨w, hw⟩ := familySum_nonzero d
  let h : AnalyticOnNhd ℂ (familySum d) Set.univ := fun t _ => analytic_familySum d t
  have hmw : (analytic_familySum d w).order = 0 :=
    (analytic_familySum d w).order_eq_zero_iff.mpr hw
  exact h.analyticOrderAt_ne_top_of_isPreconnected isPreconnected_univ (Set.mem_univ w) (Set.mem_univ z)
    (by change (analytic_familySum d w).order ≠ ⊤; rw [hmw]; exact ENat.zero_ne_top)

end SelectedEnergy.Analytic
