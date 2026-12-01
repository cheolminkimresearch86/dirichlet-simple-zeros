module

public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

@[expose] public section

noncomputable section
open Set Complex MeasureTheory Filter HurwitzZeta

namespace W5Shift

/-- Throughout the closed vertical strip; no restriction on imaginary part. -/
def stripBound (f : ℂ → ℂ) (a b : ℝ) : Prop :=
  ∃ M : ℝ, 0≤M ∧ ∀ z : ℂ, a≤z.re → z.re≤b → ‖f z‖≤M

theorem mellin_strip {f : ℝ → ℂ} {a b : ℝ}
    (ha : MellinConvergent f (a:ℂ)) (hb : MellinConvergent f (b:ℂ)) :
    stripBound (mellin f) a b := by
  let g := fun (r : ℝ) (x : ℝ) => ‖(x:ℂ)^((r:ℂ)-1) • f x‖
  have p (r x : ℝ) (hx : 0<x) :
      g r x = x^(r-1)*‖f x‖ := by
    simp [g,norm_smul,Complex.norm_cpow_eq_rpow_re_of_pos hx]
  refine ⟨∫ x in Ioi (0:ℝ), g a x+g b x, integral_nonneg (fun _ => add_nonneg (norm_nonneg _) (norm_nonneg _)), ?_⟩
  intro z hza hzb
  apply (norm_integral_le_integral_norm _).trans
  apply integral_mono_of_nonneg (Eventually.of_forall (fun _ => norm_nonneg _)) (ha.norm.add hb.norm)
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t ht
  change ‖(t:ℂ)^(z-1) • f t‖ ≤ g a t + g b t
  rw [p _ _ ht,p _ _ ht,norm_smul,Complex.norm_cpow_eq_rpow_re_of_pos ht, sub_re,one_re,←add_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  by_cases ht1 : 1≤t
  · exact le_add_of_nonneg_of_le (Real.rpow_nonneg ht.le _) (Real.rpow_le_rpow_of_exponent_le ht1 (by linarith))
  · exact le_add_of_le_of_nonneg (Real.rpow_le_rpow_of_exponent_ge ht (le_of_not_ge ht1) (by linarith))
      (Real.rpow_nonneg ht.le _)

theorem strong_strip (P : WeakFEPair ℂ) (hp : IsStrongFEPair P) (a b : ℝ) :
    stripBound P.Λ a b := by
  rw [hp.Λ_eq]
  exact mellin_strip (hp.hasMellin _).1 (hp.hasMellin _).1

theorem weak_modified_strip (P : WeakFEPair ℂ) (a b : ℝ) :
    stripBound P.Λ₀ a b := by
  exact mellin_strip (P.isStrongFEPair_toStrongFEPair.hasMellin _).1
    (P.isStrongFEPair_toStrongFEPair.hasMellin _).1

theorem even_strip (u : UnitAddCircle) (a b : ℝ) :
    stripBound (completedHurwitzZetaEven₀ u) a b := by
  obtain ⟨M,hM,hm⟩ := weak_modified_strip (hurwitzEvenFEPair u) (a/2) (b/2)
  use M,hM
  intro z h1 h2
  rw [completedHurwitzZetaEven₀,norm_div]
  have hb := hm (z/2) (by simpa using (div_le_div_of_nonneg_right h1 (by norm_num : (0:ℝ)≤2)))
    (by simpa using (div_le_div_of_nonneg_right h2 (by norm_num : (0:ℝ)≤2)))
  simp only [Complex.norm_ofNat]
  linarith

theorem odd_strip (u : UnitAddCircle) (a b : ℝ) :
    stripBound (completedHurwitzZetaOdd u) a b := by
  obtain ⟨M,hM,hm⟩ := strong_strip (hurwitzOddFEPair u) (isStrong_hurwitzOddFEPair u) ((a+1)/2) ((b+1)/2)
  use M,hM
  intro z h1 h2
  rw [completedHurwitzZetaOdd,norm_div]
  have hb := hm ((z+1)/2) (by simp; linarith) (by simp; linarith)
  simp only [Complex.norm_ofNat]
  linarith

theorem component_strip {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ≠1)
    (hq : q≠1) (a b : ℝ) : stripBound χ.completedLFunction a b := by
  classical
  choose M hM hbound using (fun i : ZMod q => even_strip (ZMod.toAddCircle i) a b)
  choose N hN nbound using (fun i : ZMod q => odd_strip (ZMod.toAddCircle i) a b)
  let Q := (q:ℝ)^(-a)
  have q1 : 1≤(q:ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have qp : 0<q := Nat.pos_of_ne_zero (NeZero.ne q)
  have qpos : 0≤Q := Real.rpow_nonneg (le_trans zero_le_one q1) _
  refine ⟨Q*((∑ i, M i)+(∑ i, N i)),mul_nonneg qpos (add_nonneg (Finset.sum_nonneg (fun i _ => hM i)) (Finset.sum_nonneg (fun i _ => hN i))),?_⟩
  intro z h1 h2
  have qbound : ‖(q:ℂ)^(-z)‖≤Q := by
    rw [Complex.norm_natCast_cpow_of_pos qp,neg_re]
    exact Real.rpow_le_rpow_of_exponent_le q1 (neg_le_neg h1)
  have aux (G : ZMod q → ℂ) (m : ZMod q → ℝ) (hm : ∀ i, ‖G i‖≤m i) :
      ‖(q:ℂ)^(-z)*∑ i, χ i*G i‖ ≤ Q*(∑ i,m i) := by
    rw [norm_mul]
    refine mul_le_mul qbound ?_ (norm_nonneg _) qpos
    apply (norm_sum_le _ _).trans
    exact Finset.sum_le_sum (fun i _ => by rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one i)).trans (hm i))
  rw [DirichletCharacter.completedLFunction,ZMod.completedLFunction_eq,χ.map_zero' hq,χ.sum_eq_zero_of_ne_one hχ]
  simp only [mul_zero,zero_div,sub_zero,ZMod.completedLFunction₀,mul_add]
  exact (norm_add_le _ _).trans (add_le_add (aux _ _ (fun i => hbound i z h1 h2)) (aux _ _ (fun i => nbound i z h1 h2)))

end W5Shift
