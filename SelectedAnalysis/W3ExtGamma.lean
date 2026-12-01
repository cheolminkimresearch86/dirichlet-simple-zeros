module

public import SelectedAnalysis.W3ExtStirling
public import SelectedAnalysis.W2ComponentCount

@[expose] public section

/-! The primitive Dirichlet gamma bracket in the full-line Weil formula.
The source bracket includes log(q/π); the normalizing log T comes
from (2π c_T)⁻¹, including the Jacobian of the translated test. -/
noncomputable section
open Filter Real
open scoped Topology
namespace W3Gamma
open SelectedEnergy.Analytic
variable {q J : ℕ} [NeZero q]

/-- κ=0 for even characters, κ=1 for odd characters. -/
def parity (χ : DirichletCharacter ℂ q) : ℕ := by
  classical
  exact if χ.Even then 0 else 1

def bracket (χ : DirichletCharacter ℂ q) (r : ℝ) : ℝ :=
  (Complex.digamma (1 / 4 + (parity χ : ℂ) / 2 + Complex.I * r / 2)).re +
    Real.log ((q : ℝ) / Real.pi)

theorem parity_le_one (χ : DirichletCharacter ℂ q) : parity χ ≤ 1 := by
  classical
  unfold parity
  split <;> decide

/-- Actual character-dependent archimedean integrand. Holds on both signed tails. -/
theorem bracket_stirling (χ : DirichletCharacter ℂ q) {r : ℝ} (hr : 1 ≤ |r|) :
    |bracket χ r - (Real.log (|r| / 2) + Real.log ((q : ℝ) / Real.pi))| ≤ 20 / r^2 := by
  have hp := parity_le_one χ
  have hp' : (parity χ : ℝ) ≤ 1 := by exact_mod_cast hp
  let a : ℝ := 1 / 4 + (parity χ : ℝ) / 2
  have ha : 0 < a := by dsimp [a]; positivity
  have ha' : a ≤ 1 := by dsimp [a]; linarith
  have ht : 1 / 2 ≤ |r/2| := by rw [abs_div,abs_two]; linarith
  have h := Zeta23.StirlingVert.re_digamma_stirling' ha ha' ht
  have hz : (a : ℂ) + Complex.I * ((r/2 : ℝ) : ℂ) =
        1 / 4 + (parity χ : ℂ) / 2 + Complex.I * r / 2 := by
    dsimp [a]
    push_cast
    ring
  rw [hz,abs_div,abs_two] at h
  unfold bracket
  rw [add_sub_add_right_eq_sub]
  convert h using 1 <;> ring

/-- In the enlarged physical window the bracket differs from log T by a
height-independent explicit bound, uniform over both parities. -/
theorem bracket_window (χ : DirichletCharacter ℂ q) {T r : ℝ}
    (hT : 2 ≤ T) (hl : T-1 ≤ r) (hu : r ≤ 2*T+1) :
    |bracket χ r - Real.log T| ≤ 20 + Real.log 4 + |Real.log ((q : ℝ) / Real.pi)| := by
  have hT0 : 0 < T := by linarith
  have hr : 1 ≤ r := by linarith
  have hr0 : 0 < r := by linarith
  have herr := bracket_stirling χ (show 1 ≤ |r| by rw [abs_of_pos hr0]; exact hr)
  rw [abs_of_pos hr0] at herr
  have hscale : 20 / r^2 ≤ 20 := by
    rw [div_le_iff₀ (sq_pos_of_pos hr0)]
    nlinarith [sq_nonneg (r-1)]
  have hratio : 1/4 ≤ (r/2)/T := by rw [le_div_iff₀ hT0]; linarith
  have hratio' : (r/2)/T ≤ 4 := by rw [div_le_iff₀ hT0]; linarith
  have hlog : |Real.log (r/2) - Real.log T| ≤ Real.log 4 := by
    rw [← Real.log_div (by positivity) hT0.ne', abs_le]
    constructor
    · have h := Real.log_le_log (by norm_num : (0:ℝ) < 1/4) hratio
      simpa [Real.log_div] using h
    · exact Real.log_le_log (by positivity) hratio'
  calc |bracket χ r - Real.log T|
      = |(bracket χ r - (Real.log (r/2) + Real.log ((q:ℝ)/Real.pi))) +
            (Real.log (r/2) - Real.log T) + Real.log ((q:ℝ)/Real.pi)| := by ring_nf
    _ ≤ (|(bracket χ r - (Real.log (r/2) + Real.log ((q:ℝ)/Real.pi)))| +
           |(Real.log (r/2) - Real.log T)|) + |Real.log ((q:ℝ)/Real.pi)| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ _ := by linarith

/-- Uniform normalized error in the actual V3 v-height window, with any
physical offset of magnitude at most one. -/
theorem family_window_uniform (d : Family q J) (j : Fin J) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop, ∀ v : ℝ,
      v ∈ Set.Ioc (W2Coeff.cT T*T) (2*(W2Coeff.cT T*T)) → ∀ u : ℝ, |u| ≤ 1 →
      |bracket (d.χ j) (v / W2Coeff.cT T + u) / Real.log T - 1| < ε := by
  intro ε hε
  let C := 20 + Real.log 4 + |Real.log ((q:ℝ)/Real.pi)|
  have ht : Tendsto (fun T : ℝ => C / Real.log T) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (Real.tendsto_log_atTop.inv_tendsto_atTop.const_mul C)
  filter_upwards [eventually_ge_atTop (2:ℝ), ht.eventually (gt_mem_nhds hε)] with T hT he
  intro v hv u hu
  have hT1 : 1 < T := by linarith
  have hlog := Real.log_pos hT1
  have hc : 0 < W2Coeff.cT T := div_pos hlog (by positivity)
  have hl : T ≤ v / W2Coeff.cT T := by rw [le_div_iff₀ hc]; linarith [hv.1]
  have hh : v / W2Coeff.cT T ≤ 2*T := by rw [div_le_iff₀ hc]; linarith [hv.2]
  have hun := abs_le.mp hu
  have b := bracket_window (d.χ j) hT (r := v / W2Coeff.cT T+u) (by linarith) (by linarith)
  rw [show bracket (d.χ j) (v / W2Coeff.cT T + u) / Real.log T - 1 =
        (bracket (d.χ j) (v / W2Coeff.cT T + u) - Real.log T) / Real.log T by field_simp,
    abs_div, abs_of_pos hlog]
  exact (div_le_div_of_nonneg_right b hlog.le).trans_lt he


theorem bracket_continuous (χ : DirichletCharacter ℂ q) : Continuous (bracket χ) := by
  let z : ℝ → ℂ := fun r => 1/4 + (parity χ : ℂ)/2 + Complex.I * r / 2
  have hz : Continuous z := by dsimp [z]; fun_prop
  have hr (r : ℝ) : 0 < (z r).re := by
    dsimp [z]; simp; positivity
  have hder (r : ℝ) : ContinuousAt Complex.digamma (z r) := by
    have ha : AnalyticAt ℂ Complex.Gamma (z r) := by
      rw [Complex.analyticAt_iff_eventually_differentiableAt]
      filter_upwards [(show IsOpen {w : ℂ | 0 < w.re} from isOpen_lt continuous_const Complex.continuous_re).mem_nhds (hr r)] with w hw
      apply Complex.differentiableAt_Gamma
      intro m hm
      rw [hm] at hw
      change 0 < (-(m : ℂ)).re at hw
      simp only [Complex.neg_re, Complex.natCast_re, Left.neg_pos_iff] at hw
      exact (not_lt_of_ge (Nat.cast_nonneg m)) hw
    have hgn : Complex.Gamma (z r) ≠ 0 := Complex.Gamma_ne_zero (fun m hm => by
      have h := hr r
      rw [hm] at h
      simp only [Complex.neg_re, Complex.natCast_re, Left.neg_pos_iff] at h
      exact (not_lt_of_ge (Nat.cast_nonneg m)) h)
    exact (ha.deriv.continuousAt.div ha.continuousAt hgn : ContinuousAt
      (fun w => deriv Complex.Gamma w / Complex.Gamma w) (z r))
  have hc : Continuous (fun r => Complex.digamma (z r)) :=
    continuous_iff_continuousAt.mpr (fun r => (hder r).comp (hz.continuousAt))
  exact (Complex.continuous_re.comp hc).add continuous_const

private theorem bracket_global_aux (χ : DirichletCharacter ℂ q) {A : ℝ}
    (hA : 1 ≤ A) (hA' : A ≤ 3) :
    ∃ C : ℝ, ∀ r : ℝ, |bracket χ r - Real.log (A+|r|)| ≤ C := by
  have hcont : Continuous (fun r : ℝ => |bracket χ r - Real.log (A+|r|)|) :=
    ((bracket_continuous χ).sub ((continuous_const.add continuous_abs).log
      (fun r => ne_of_gt (by change 0 < A + |r|; linarith [abs_nonneg r])))).abs
  obtain ⟨B,hB⟩ := (isCompact_Icc (α := ℝ) (a := -1) (b := 1)).bddAbove_image hcont.continuousOn
  refine ⟨max B (20 + |Real.log ((q:ℝ)/Real.pi)| + Real.log 8), fun r => ?_⟩
  by_cases hr : |r| ≤ 1
  · exact (hB (Set.mem_image_of_mem _ (abs_le.mp hr))).trans (le_max_left _ _)
  have hr1 := le_of_lt (lt_of_not_ge hr)
  have hr0 : 0 < |r| := by linarith
  have herr := bracket_stirling χ hr1
  have hb : 20/r^2 ≤ 20 := by
    rw [← sq_abs, div_le_iff₀ (sq_pos_of_pos hr0)]
    nlinarith [sq_nonneg (|r|-1)]
  have badj : |Real.log (|r|/2) - Real.log (A+|r|)| ≤ Real.log 8 := by
    rw [abs_sub_comm, ← Real.log_div (by positivity) (by positivity),abs_of_nonneg]
    · apply Real.log_le_log (by positivity)
      rw [div_le_iff₀ (by positivity)]
      linarith
    · apply Real.log_nonneg
      rw [one_le_div (by positivity)]
      linarith
  calc |bracket χ r - Real.log (A+|r|)|
      = |(bracket χ r - (Real.log (|r|/2)+Real.log ((q:ℝ)/Real.pi))) +
           Real.log ((q:ℝ)/Real.pi) + (Real.log (|r|/2)-Real.log (A+|r|))| := by ring_nf
    _ ≤ (|bracket χ r - (Real.log (|r|/2)+Real.log ((q:ℝ)/Real.pi))| +
            |Real.log ((q:ℝ)/Real.pi)|) + |Real.log (|r|/2)-Real.log (A+|r|)| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ _ := (show _ ≤ 20 + |Real.log ((q:ℝ)/Real.pi)| + Real.log 8 by linarith).trans
      (le_max_right _ _)

theorem bracket_global (χ : DirichletCharacter ℂ q) :
    ∃ C : ℝ, ∀ r : ℝ, |bracket χ r - Real.log (3+|r|)| ≤ C :=
  bracket_global_aux χ (by norm_num) (by norm_num)

theorem bracket_global_two (χ : DirichletCharacter ℂ q) :
    ∃ C : ℝ, ∀ r : ℝ, |bracket χ r - Real.log (2+|r|)| ≤ C :=
  bracket_global_aux χ (by norm_num) (by norm_num)

end W3Gamma
