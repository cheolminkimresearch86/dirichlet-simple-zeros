module

public import SelectedAnalysis.W3ZeroBridge
public import SelectedAnalysis.W3ActualSigned
public import SelectedAnalysis.W3EndUnit
public import SelectedAnalysis.W3WeilPrime
public import SelectedAnalysis.W3ArchWindow
public import SelectedAnalysis.W3ExtGamma
public import SelectedAnalysis.W3LogIntegrable
public import SelectedAnalysis.W2ActualA5
public import SelectedAnalysis.W2SquareWinner

@[expose] public section

noncomputable section
open Set Filter MeasureTheory W3Actual W2Coeff W2Calls W2FourierActual W2Window
open SelectedEnergy.Analytic
open scoped Topology BigOperators
namespace W3ClassicalBridge
variable {q J : ℕ} [NeZero q]

/-- Literal classical explicit formula for arbitrary compactly supported C² tests.
Kept as an openly parameterized proposition until the external proof is ported. -/
def ExplicitFormula (d : Family q J) (j : Fin J) : Prop :=
  ∀ k : ℝ → ℂ, ContDiff ℝ 2 k → HasCompactSupport k →
    Summable (fun z : carrier d j =>
      ((analyticOrderAt (d.χ j).LFunction z.val).toNat : ℂ) * paperFT k ((z.val - 1/2)/Complex.I)) ∧
    (∑' z : carrier d j, ((analyticOrderAt (d.χ j).LFunction z.val).toNat : ℂ) *
      paperFT k ((z.val-1/2)/Complex.I)) =
      -(∑' n : ℕ, W3WeilPrime.term (d.χ j) k n) +
       (1/(2*Real.pi) : ℂ) * ∫ r : ℝ, paperFT k r * ((W3Gamma.bracket (d.χ j) r : ℝ) : ℂ)

theorem all_signed_identity (d : Family q J) (grh : ComponentGRH d) (j : Fin J)
    (ef : ExplicitFormula d j) (K : SchwartzMap ℝ ℝ) (he : Function.Even (K : ℝ → ℝ))
    {a T : ℝ} (hT : 1 < T) (hs : tsupport (transform K) ⊆ Ioo (-a) a) (v : ℝ) :
    W3ZeroShell.signedD d j K T v - W2ExplicitBridge.fullD (d.χ j) (fourierWeight K) a T v =
      W3ArchWindow.arch (W3Gamma.bracket (d.χ j)) K T v - fourierWeight K 0 := by
  have h := (ef (test K T v) (test_contDiff K T v) (test_compact K hT hs v)).2
  change (∑' z : carrier d j, paperTerm d j K T v z) = _ at h
  rw [paper_sum_eq_signedD d grh j K he hT hs] at h
  simp_rw [paperFT_test_real K he hT hs v, ← Complex.ofReal_mul] at h
  rw [integral_complex_ofReal] at h
  have e := congrArg Complex.re h
  rw [W3WeilPrime.fullD_from_literature_prime (d.χ j) he hT hs]
  change _ - (fourierWeight K 0 - (∑' n, W3WeilPrime.term (d.χ j) (test K T v) n).re) = _
  simp [Complex.mul_re, W3ArchWindow.arch,one_div] at e ⊢
  linarith

/-- Positive narrow Fourier majorant at a fixed scale. Both the summability
and the identity are taken directly from EF; no local zero count enters. -/
theorem count_from_explicit (d : Family q J) (grh : ComponentGRH d) (j : Fin J)
    (ef : ExplicitFormula d j) :
    ∃ C : ℝ, 0 ≤ C ∧ W3ZeroShell.UnitCount (W3ZeroShell.mass d j) C := by
  let H := W3EndMajorant.H
  let T := W3EndUnit.T₀
  have hT : 1<T := W3EndUnit.one_lt_T₀
  have hs := W3EndMajorant.H_band
  have he := W3EndMajorant.H_even
  obtain ⟨C,hC⟩ := W3Gamma.bracket_global (d.χ j)
  obtain ⟨A,D,hD,ha⟩ := W3ArchWindow.fixed_growth (W3Gamma.bracket (d.χ j)) hC H hT W3EndUnit.cT_T₀
  let M := |A+W3EndUnit.primeBudget (d.χ j)|
  have hp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨M/Real.log 2 + 2*D, add_nonneg (div_nonneg (abs_nonneg _) hp.le) (by linarith),?_⟩
  intro u F hF
  let v := u+1/2
  have sm := (W3Actual.paper_summable_iff d grh j H he hT hs v).mp
    (ef (test H T v) (test_contDiff H T v) (test_compact H hT hs v)).1
  have fin := W3EndUnit.finite_le_signed d j u sm F hF
  have iden := all_signed_identity d grh j ef H he hT hs v
  have pr := (le_abs_self _).trans (W3EndUnit.fullD_offset_le (d.χ j) v)
  have hv : |v| ≤ |u|+1/2 := by simpa [v] using (abs_add_le u (1/2:ℝ))
  have ll : Real.log (3+|v|) ≤ 2*Real.log (2+|u|) := by
    have h := Real.log_le_log (show 0<3+|v| by positivity)
      (show 3+|v| ≤ (2+|u|)^2 by nlinarith [sq_nonneg |u|,abs_nonneg u])
    simpa only [Real.log_pow,Nat.cast_ofNat] using h
  have lb : Real.log 2 ≤ Real.log (2+|u|) := Real.log_le_log (by norm_num) (by linarith [abs_nonneg u])
  have m : M ≤ (M/Real.log 2)*Real.log (2+|u|) := by
    calc M = (M/Real.log 2)*Real.log 2 := (div_mul_cancel₀ M hp.ne').symm
         _ ≤ _ := mul_le_mul_of_nonneg_left lb (div_nonneg (abs_nonneg _) hp.le)
  have aup := ha v
  have dl := mul_le_mul_of_nonneg_left ll hD
  have absM : A+W3EndUnit.primeBudget (d.χ j) ≤ M := le_abs_self _
  change ∑ z ∈ F, W3ZeroShell.mass d j z ≤ (M/Real.log 2 + 2*D)*Real.log (2+|u|)
  change ∑ z ∈ F, W3ZeroShell.mass d j z ≤ W3ZeroShell.signedD d j H T v at fin
  change W2ExplicitBridge.fullD (d.χ j) (fourierWeight H) (1/4) T v - fourierWeight H 0 ≤ _ at pr
  linarith only [fin,iden,pr,aup,dl,absM,m]

theorem actual_l2 (d : Family q J) (grh : ComponentGRH d) (j : Fin J)
    (ef : ExplicitFormula d j)
    (K : SchwartzMap ℝ ℝ) (he : Function.Even (K : ℝ→ℝ)) {a : ℝ} (h0 : 0<a) (h1 : a<1)
    (hs : tsupport (transform K) ⊆ Ioo (-a) a) :
    Tendsto (fun T => ∫ v, (W2ComponentCount.actualD d j K T v -
      D (d.χ j) (fourierWeight K) a T v)^2 ∂mu T) atTop (𝓝 0) := by
  obtain ⟨A,hA,hN⟩ := count_from_explicit d grh j ef
  obtain ⟨C,hC⟩ := W3Gamma.bracket_global (d.χ j)
  let H := ∫ x : ℝ, |K x| *((C+4)+|x|)
  have hzero : fourierWeight K 0 = ∫ x : ℝ, K x := by
    simp [fourierWeight, Real.fourier_real_eq_integral_exp_smul, integral_complex_ofReal]
  apply W3ZeroBridge.actual_from_global d j K h0 h1 hs (C:=A) (H:=|H|) hA (abs_nonneg _) hN
  filter_upwards [eventually_gt_atTop (1:ℝ),Real.tendsto_log_atTop.eventually_ge_atTop (2*Real.pi)] with T hT hc
  have hcp : 1 ≤ cT T := (le_div_iff₀ (by positivity : (0:ℝ)<2*Real.pi)).mpr (by simpa using hc)
  have hcn : cT T ≠ 0 := by linarith
  intro t ht
  rw [all_signed_identity d grh j ef K he hT hs,hzero]
  have b := W3ArchWindow.bound (W3Gamma.bracket (d.χ j)) (W3Gamma.bracket_continuous (d.χ j)) hC K
    (v:=cT T*t) hT hcp (by simpa [hcn] using ht.1) (by simpa [hcn] using ht.2)
  exact b.trans ((by
    rw [div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (le_abs_self H) (inv_pos.mpr (Real.log_pos hT)).le) : _)

theorem count_weighted_weak (d : Family q J) (grh : ComponentGRH d) (j : Fin J)
    (ef : ExplicitFormula d j)
    (K : SchwartzMap ℝ ℝ) (hn : ∀v,0≤K v) (he : Function.Even (K : ℝ→ℝ)) (hm : (∫x:ℝ,K x)=1)
    {a : ℝ} (h0 : 0<a) (h1 : a<1) (hs : tsupport (transform K) ⊆ Ioo (-a) a) :
    Tendsto (W2ComponentCount.finiteCount d j K) atTop (𝓝 (W2GaussianWeak.standard J)) :=
  W2ComponentCount.count_weak d j K hn he hm h0 h1 hs (actual_l2 d grh j ef K he h0 h1 hs)

theorem selected_A5 (d : Family q J) (grh : ComponentGRH d) (j : Fin J)
    (ef : ExplicitFormula d j)
    (K : SchwartzMap ℝ ℝ) (hn : ∀v,0≤K v) (he : Function.Even (K : ℝ→ℝ)) (hm : (∫x:ℝ,K x)=1)
    {a : ℝ} (h0 : 0<a) (h1 : a<1) (hs : tsupport (transform K) ⊆ Ioo (-a) a)
    {C : ℝ} (rate : ∀ᶠ T : ℝ in atTop, ∀ k, (∫ v in W2Selection.omega T,W2Selection.logError (d.χ k) T v)
      ≤ W2Selection.V T*C*W T^(-(3/8:ℝ))) :
    Tendsto (fun T => ∫v in W2Selection.trueWinner d T j,W2ComponentCount.actualD d j K T v ∂mu T)
      atTop (𝓝 (1/(J:ℝ))) :=
  W2ComponentCount.A5 d j K hn he hm h0 h1 hs (actual_l2 d grh j ef K he h0 h1 hs)
    (rate.mono fun T h k => ⟨W3Log.logError_integrable _ (d.nonprincipal k) T,h k⟩)

theorem selected_A4 {n : ℕ} (d : Family q (n+1)) (grh : ComponentGRH d) (j : Fin (n+1))
    (ef : ExplicitFormula d j)
    (K : SchwartzMap ℝ ℝ) (he : Function.Even (K : ℝ→ℝ)) {a : ℝ} (h0 : 0<a) (h1 : a<1)
    (hs : tsupport (transform K) ⊆ Ioo (-a) a) {M C : ℝ}
    (fourth : ∀ᶠ T in atTop, (∫ v,W2ComponentCount.actualD d j K T v^4 ∂mu T) ≤ M)
    (rate : ∀ᶠ T : ℝ in atTop, ∀ k, (∫ v in W2Selection.omega T,W2Selection.logError (d.χ k) T v)
      ≤ W2Selection.V T*C*W T^(-(3/8:ℝ))) :
    Tendsto (fun T => ∫v in W2Selection.trueWinner d T j,W2ComponentCount.actualD d j K T v^2 ∂mu T)
      atTop (𝓝 (W2SquareWinner.fourierEnergy K a / ((n+1:ℕ):ℝ))) :=
  W2SquareWinner.actual_selected d j K he h0 h1 hs (actual_l2 d grh j ef K he h0 h1 hs)
    fourth (rate.mono fun T h k => ⟨W3Log.logError_integrable _ (d.nonprincipal k) T,h k⟩)

end W3ClassicalBridge
