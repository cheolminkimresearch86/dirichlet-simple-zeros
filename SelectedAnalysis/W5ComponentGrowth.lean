/-
Work 5. The right-line anchor is adapted from Zeta23.ThmE.LGrowth, Apache-2.0,
copyright (c) 2026 Anthropic, PBC. The component extraction is local.
-/
module

public import SelectedAnalysis.W5Denominator
public import Mathlib.NumberTheory.ZetaValues
public import Mathlib.Analysis.Real.Pi.Bounds

public section

noncomputable section
open Set Complex DirichletCharacter SelectedEnergy.Analytic
namespace W5ComponentGrowth
variable {q J : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}

/-- On Re s ≥ 2: ‖L(s,χ) − 1‖ ≤ π²/6 − 1 (Dirichlet series, |χ| ≤ 1). -/
theorem norm_LFunction_sub_one_le {s : ℂ} (hs : 2 ≤ s.re) :
    ‖χ.LFunction s - 1‖ ≤ Real.pi ^ 2 / 6 - 1 := by
  have hs1 : 1 < s.re := by linarith
  rw [LFunction_eq_LSeries χ hs1]
  set f : ℕ → ℂ := fun n => χ (n : ZMod q) with hf
  have hsum : Summable (LSeries.term f s) := LSeriesSummable_of_one_lt_re χ hs1
  have hsplit := hsum.sum_add_tsum_nat_add 2
  have h01 : ∑ i ∈ Finset.range 2, LSeries.term f s i = 1 := by
    simp [Finset.sum_range_succ, LSeries.term, hf]
  have hL : LSeries f s - 1 = ∑' i, LSeries.term f s (i + 2) := by
    rw [LSeries, ← hsplit, h01]; ring
  rw [hL]
  have hle : ∀ i : ℕ, ‖LSeries.term f s (i + 2)‖ ≤ 1 / ((i : ℝ) + 2) ^ 2 := by
    intro i
    have hpos : 0 < i + 2 := by omega
    rw [LSeries.term_of_ne_zero (by omega : i + 2 ≠ 0), norm_div,
      Complex.norm_natCast_cpow_of_pos hpos]
    have h1 : ‖f (i + 2)‖ ≤ 1 := χ.norm_le_one _
    have hbase : (1 : ℝ) ≤ ((i + 2 : ℕ) : ℝ) := by exact_mod_cast hpos
    have hpow : ((i + 2 : ℕ) : ℝ) ^ (2 : ℝ) ≤ ((i + 2 : ℕ) : ℝ) ^ s.re :=
      Real.rpow_le_rpow_of_exponent_le hbase hs
    rw [Real.rpow_two] at hpow
    have h2pos : (0 : ℝ) < ((i + 2 : ℕ) : ℝ) ^ 2 := by positivity
    have hσpos : (0 : ℝ) < ((i + 2 : ℕ) : ℝ) ^ s.re := by positivity
    calc ‖f (i + 2)‖ / ((i + 2 : ℕ) : ℝ) ^ s.re ≤ 1 / ((i + 2 : ℕ) : ℝ) ^ s.re :=
          div_le_div_of_nonneg_right h1 hσpos.le
      _ ≤ 1 / ((i + 2 : ℕ) : ℝ) ^ 2 := one_div_le_one_div_of_le h2pos hpow
      _ = 1 / ((i : ℝ) + 2) ^ 2 := by push_cast; ring
  have htwo : HasSum (fun n : ℕ => 1 / ((n : ℝ) + 2) ^ 2) (Real.pi ^ 2 / 6 - 1) := by
    have h := (hasSum_nat_add_iff' 2).mpr hasSum_zeta_two
    norm_num [Finset.sum_range_succ] at h
    exact h.congr_fun fun n => by ring
  have hsum' : Summable (fun i => LSeries.term f s (i + 2)) := (summable_nat_add_iff 2).mpr hsum
  calc ‖∑' i, LSeries.term f s (i + 2)‖ ≤ ∑' i, ‖LSeries.term f s (i + 2)‖ :=
        norm_tsum_le_tsum_norm hsum'.norm
    _ ≤ ∑' n : ℕ, 1 / ((n : ℝ) + 2) ^ 2 := hsum'.norm.tsum_le_tsum hle htwo.summable
    _ = Real.pi ^ 2 / 6 - 1 := htwo.tsum_eq

/-- Lower bound at the Jensen disc centre: 1/3 ≤ ‖L(s,χ)‖ for Re s ≥ 2. -/
theorem LFunction_lower_bound_two {s : ℂ} (hs : 2 ≤ s.re) : (1 / 3 : ℝ) ≤ ‖χ.LFunction s‖ := by
  have h := norm_LFunction_sub_one_le (χ := χ) hs
  have h' : ‖(1 : ℂ)‖ - ‖1 - χ.LFunction s‖ ≤ ‖χ.LFunction s‖ := by
    simpa using norm_sub_norm_le (1 : ℂ) (1 - χ.LFunction s)
  rw [norm_sub_rev] at h'
  simp only [norm_one] at h'
  nlinarith [Real.pi_lt_d2, Real.pi_pos, sq_nonneg (3.15 - Real.pi), mul_pos (sub_pos.mpr Real.pi_lt_d2) (by linarith [Real.pi_pos] : 0 < 3.15 + Real.pi)]


theorem center_lower (d : Family q J) (j : Fin J) (t : ℝ) :
    (1/3:ℝ) ≤ ‖(d.χ j).LFunction ((2:ℂ)+t*Complex.I)‖ :=
  LFunction_lower_bound_two (by simp)

private def doubleAt (d : Family q J) (j : Fin J) : Family q J :=
  { d with b := fun k => if k=j then 2*d.b k else d.b k
           coeff_ne_zero := fun k => by split <;> simp [d.coeff_ne_zero k] }

theorem component_difference (d : Family q J) (j : Fin J) (z : ℂ) :
    familySum ({ d with
        b := fun k => if k=j then 2*d.b k else d.b k
        coeff_ne_zero := fun k => by split <;> simp [d.coeff_ne_zero k] } : Family q J) z - familySum d z =
      W2FixedStrip.weight d j * (d.χ j).LFunction z := by
  change familySum (doubleAt d j) z - familySum d z =
      W2FixedStrip.weight d j * (d.χ j).LFunction z
  classical
  unfold familySum
  rw [← Finset.sum_sub_distrib,Finset.sum_eq_single j]
  · simp [doubleAt,W2FixedStrip.weight,W2Completion.unit]; ring
  · intro i _ hi
    simp [doubleAt,hi]
  · simp

theorem component_disk_growth (d : Family q J) (j : Fin J) :
    ∃ C : ℝ, 1≤C ∧ ∀ y : ℝ, ∀ z∈Metric.sphere ((2:ℂ)+y*Complex.I) 4,
      ‖(d.χ j).LFunction z‖ ≤ C*(2+|y|)^6 := by
  obtain ⟨A,hA,ha⟩ := W5End.integer_bounds d 6 2 (by norm_num)
  obtain ⟨B,hB,hb⟩ := W5End.integer_bounds (doubleAt d j) 6 2 (by norm_num)
  let w := W2FixedStrip.weight d j
  have hw : 0<‖w‖ := norm_pos_iff.mpr
    (mul_ne_zero (Complex.ofReal_ne_zero.mpr (d.coeff_ne_zero j)) (Complex.exp_ne_zero _))
  let C := ((B+A)*4^6)/‖w‖
  refine ⟨max 1 C,le_max_left ..,?_⟩
  intro y z hz
  let c : ℂ := 2+y*Complex.I
  have hd : ‖z-c‖=4 := by simpa [Metric.mem_sphere,dist_eq_norm,c] using hz
  have hc : c.re=2 := by simp [c]
  have hr := Complex.abs_re_le_norm (z-c)
  rw [Complex.sub_re,hc,hd] at hr
  have hs : -z.re≤2 := by linarith [(abs_le.mp hr).1]
  have hx : 2<z.re+(6:ℝ) := by linarith
  have h := norm_sub_le (familySum (doubleAt d j) z) (familySum d z)
  have diff : familySum (doubleAt d j) z - familySum d z =
      W2FixedStrip.weight d j * (d.χ j).LFunction z := component_difference d j z
  rw [diff,norm_mul] at h
  have hl : 1+‖z‖ ≤ 4*(2+|y|) := by
    have hh : ‖z‖ ≤ ‖z-c‖+‖c‖ := norm_le_norm_sub_add z c
    have hc' : ‖c‖ ≤ 2+|y| := by simpa [c,norm_mul,Real.norm_eq_abs] using norm_add_le (2:ℂ) ((y:ℂ)*Complex.I)
    linarith [abs_nonneg y]
  have high := add_le_add (hb z hs hx) (ha z hs hx)
  have pow : (1+‖z‖)^6 ≤ 4^6*(2+|y|)^6 := by rw [←mul_pow]; exact pow_le_pow_left₀ (by positivity) hl _
  have HH : ‖w‖*‖(d.χ j).LFunction z‖ ≤ ((B+A)*4^6)*(2+|y|)^6 := by
    calc _ ≤ B*(1+‖z‖)^6 + A*(1+‖z‖)^6 := h.trans high
         _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left pow (add_nonneg hB.le hA.le)]
  apply le_trans (b:=C*(2+|y|)^6) _ (mul_le_mul_of_nonneg_right (le_max_right 1 C) (by positivity))
  dsimp [C]
  rw [div_mul_eq_mul_div]
  exact (le_div_iff₀ hw).mpr (by simpa [mul_comm ‖w‖] using HH)

end W5ComponentGrowth
