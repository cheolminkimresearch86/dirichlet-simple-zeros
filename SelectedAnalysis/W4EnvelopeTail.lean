module

public import SelectedAnalysis.W4Envelope
public import Mathlib.Analysis.Normed.Group.Tannery

@[expose] public section

noncomputable section
open Filter Set MeasureTheory
open scoped Topology ENNReal
open W2ComponentCount W3EndMajorant SelectedEnergy.Analytic

namespace W4Envelope

def powerWeight (s : ℝ) (n : ℤ) := 1 / (1+|(n:ℝ)|)^s

theorem powerWeight_nonneg (s : ℝ) (n : ℤ) : 0 ≤ powerWeight s n := by
  unfold powerWeight
  positivity

theorem powerWeight_summable {s : ℝ} (hs : 1<s) : Summable (powerWeight s) := by
  have hh : Summable (fun n : ℕ => 1/((n:ℝ)+1)^s) := by
    simpa using (summable_nat_add_iff (f:=fun n : ℕ => 1/(n:ℝ)^s) 1).2
      (Real.summable_one_div_nat_rpow.mpr hs)
  apply Summable.of_nat_of_neg <;> simpa [powerWeight,add_comm] using hh

theorem covers_of_decay {K : ℝ → ℝ} {s B : ℝ} (hs : 0 ≤ s)
    (hB : 0 ≤ B) (hdec : ∀ u, |K u| ≤ B / (1+|u|)^s) :
    Covers K (fun n => (B*2^s)*powerWeight s n) := by
  intro n u hnu
  have hn : 1+|(n:ℝ)| ≤ 2*(1+|u|) := by
    have h := abs_abs_sub_abs_le_abs_sub (n:ℝ) u
    rw [abs_sub_comm (n:ℝ) u] at h
    linarith [le_abs_self (|(n:ℝ)| - |u|),abs_nonneg u]
  have hr := Real.rpow_le_rpow (by positivity : 0 ≤ 1+|(n:ℝ)|) hn hs
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (by positivity)] at hr
  change |K u| ≤ B*2^s * (1 / (1+|(n:ℝ)|)^s)
  rw [←mul_div_assoc,mul_one]
  apply (hdec u).trans
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  calc _ ≤ B*(2^s*(1+|u|)^s) := mul_le_mul_of_nonneg_left hr hB
       _ = _ := by ring

def binValues (K : ℝ → ℝ) (n : ℤ) := (fun u : ℝ => |K u|) '' {u | |u-n| ≤ 1/2}

def binSup (K : ℝ → ℝ) (n : ℤ) : ℝ := sSup (binValues K n)

private theorem bin_nonempty (K : ℝ → ℝ) (n : ℤ) : (binValues K n).Nonempty :=
  ⟨_, n, by norm_num, rfl⟩

theorem binSup_covers {K : ℝ → ℝ} {w : ℤ → ℝ} (h : Covers K w) : Covers K (binSup K) := by
  intro n u hu
  apply le_csSup (a := |K u|) (α := ℝ)
  · exact ⟨w n, fun _ ⟨u,hu,e⟩ => e ▸ h n u hu⟩
  · exact ⟨u,hu,rfl⟩

theorem binSup_le {K : ℝ → ℝ} {w : ℤ → ℝ} (h : Covers K w) (n : ℤ) : binSup K n ≤ w n :=
  csSup_le (bin_nonempty K n) (fun _ ⟨u,hu,e⟩ => e ▸ h n u hu)

theorem binSup_nonneg {K : ℝ → ℝ} {w : ℤ → ℝ} (h : Covers K w) (n : ℤ) : 0 ≤ binSup K n :=
  (abs_nonneg (K (n:ℝ))).trans (binSup_covers h n n (by norm_num))

theorem binSup_summable {K : ℝ → ℝ} {w : ℤ → ℝ} (h : Covers K w) (hs : Summable w) :
    Summable (binSup K) := Summable.of_nonneg_of_le (binSup_nonneg h) (binSup_le h) hs

theorem binSup_summable_of_decay {K : ℝ → ℝ} {s B : ℝ} (hs : 1 < s) (hB : 0 ≤ B)
    (hd : ∀ u, |K u| ≤ B / (1+|u|)^s) : Summable (binSup K) :=
  binSup_summable (covers_of_decay (by linarith) hB hd) ((powerWeight_summable hs).mul_left _)

def farWeight (w : ℤ → ℝ) (L : ℝ) (n : ℤ) := if L-1/2 < |(n:ℝ)| then w n else 0

def far (K : ℝ → ℝ) (L u : ℝ) := if L < |u| then K u else 0

theorem farWeight_nonneg {w : ℤ → ℝ} (hw : ∀ n, 0 ≤ w n) (L : ℝ) (n : ℤ) :
    0 ≤ farWeight w L n := by unfold farWeight; split <;> simp_all

theorem farWeight_le {w : ℤ → ℝ} (hw : ∀ n, 0 ≤ w n) (L : ℝ) (n : ℤ) :
    farWeight w L n ≤ w n := by unfold farWeight; split <;> simp_all

theorem covers_far {K : ℝ → ℝ} {w : ℤ → ℝ} (h : Covers K w) (hw : ∀ n, 0 ≤ w n) (L : ℝ) :
    Covers (far K L) (farWeight w L) := by
  intro n u hu
  by_cases hl : L < |u|
  · have hf : L-1/2 < |(n:ℝ)| := by
      have e := abs_abs_sub_abs_le_abs_sub u (n:ℝ)
      linarith [le_abs_self (|u|-|(n:ℝ)|)]
    simpa only [far,farWeight,if_pos hl,if_pos hf] using h n u hu
  · simpa [far,hl] using farWeight_nonneg hw L n

theorem farWeight_summable {w : ℤ → ℝ} (hw : ∀ n, 0 ≤ w n) (hs : Summable w) (L : ℝ) :
    Summable (farWeight w L) :=
  Summable.of_nonneg_of_le (farWeight_nonneg hw L) (farWeight_le hw L) hs

theorem farWeight_tendsto_zero {w : ℤ → ℝ} (hw : ∀ n, 0 ≤ w n) (hs : Summable w) :
    Tendsto (fun L : ℝ => ∑' n, farWeight w L n) atTop (𝓝 0) := by
  have h := tendsto_tsum_of_dominated_convergence (f := fun L : ℝ => farWeight w L)
    (g := fun _ : ℤ => (0:ℝ)) (𝓕 := atTop) hs
    (fun n => tendsto_const_nhds.congr' (by
      filter_upwards [eventually_ge_atTop (|(n:ℝ)|+1/2)] with L hl
      simp only [farWeight, if_neg (show ¬ L-1/2 < |(n:ℝ)| by linarith)]))
    (.of_forall fun L n => by
      rw [Real.norm_eq_abs,abs_of_nonneg (farWeight_nonneg hw L n)]
      exact farWeight_le hw L n)
  simpa only [tsum_zero] using h

theorem actual_far_eLpNorm {q J : ℕ} [NeZero q] (d : Family q J) (j : Fin J) (T L : ℝ)
    {K : ℝ → ℝ} (hK : Measurable K) {w : ℤ → ℝ} (hw : ∀ n, 0 ≤ w n)
    (hs : Summable w) (hk : Covers K w) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (actualD d j (far K L) T) p volume ≤
      ENNReal.ofReal (∑' n, farWeight w L n) * eLpNorm (actualD d j cell T) p volume :=
  actual_eLpNorm d j T (Measurable.ite (measurableSet_lt measurable_const continuous_abs.measurable)
    hK measurable_const) (farWeight_nonneg hw L) (farWeight_summable hw hs L) (covers_far hk hw L) hp

end W4Envelope
