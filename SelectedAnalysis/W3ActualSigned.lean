module

public import SelectedAnalysis.W3Actual
public import SelectedAnalysis.W3ZeroMass

@[expose] public section

noncomputable section
open Set Filter MeasureTheory
open scoped Topology
open SelectedEnergy.Analytic W2FourierActual W2Coeff
namespace W3Actual
variable {q J : ℕ} [NeZero q]

/-- This ordering of conjuncts agrees literally with Zeta23.ThmE.IsNontrivialZeroL. -/
def carrier (d : Family q J) (j : Fin J) : Set ℂ :=
  {ρ | (d.χ j).LFunction ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1}

/-- Literal term of the full-line EF, with both signs of the ordinate and the
original nontrivial-zero carrier. -/
def paperTerm (d : Family q J) (j : Fin J) (K : ℝ → ℝ) (T v : ℝ) (z : ℂ) : ℂ :=
  ((analyticOrderAt (d.χ j).LFunction z).toNat : ℂ) *
    paperFT (test K T v) ((z - 1/2) / Complex.I)

theorem paperTerm_indicator (d : Family q J) (h : ComponentGRH d) (j : Fin J)
    (K : SchwartzMap ℝ ℝ) (he : Function.Even (K : ℝ → ℝ)) {a T : ℝ} (hT : 1 < T)
    (hs : tsupport (transform K) ⊆ Ioo (-a) a) (v : ℝ) :
    (carrier d j).indicator (paperTerm d j K T v) = fun z =>
      ((W3ZeroShell.mass d j z * K (v - cT T*z.im) : ℝ) : ℂ) := by
  classical
  funext z
  by_cases hz : z ∈ carrier d j
  · obtain ⟨hz0,hr,hr'⟩ := hz
    rw [indicator_of_mem (show z ∈ carrier d j from ⟨hz0,hr,hr'⟩)]
    rw [paperTerm, gammaOf_eq_im d h j hr hr' hz0, paperFT_test_real K he hT hs]
    simp [W3ZeroShell.mass, hr, hr', hz0]
  · have hf : ¬(0 < z.re ∧ z.re < 1 ∧ (d.χ j).LFunction z = 0) :=
      fun ⟨u,v,w⟩ => hz ⟨w,u,v⟩
    simp [indicator_of_notMem hz, W3ZeroShell.mass,hf]

/-- The genuine source summability input transports to summability of the
real series on the global signed-ordinate carrier. -/
theorem paper_summable_iff (d : Family q J) (h : ComponentGRH d) (j : Fin J)
    (K : SchwartzMap ℝ ℝ) (he : Function.Even (K : ℝ → ℝ)) {a T : ℝ} (hT : 1 < T)
    (hs : tsupport (transform K) ⊆ Ioo (-a) a) (v : ℝ) :
    Summable (fun z : carrier d j => paperTerm d j K T v z) ↔
      Summable (fun z : ℂ => W3ZeroShell.mass d j z * K (v-cT T*z.im)) := by
  change Summable (paperTerm d j K T v ∘ ((↑) : carrier d j → ℂ)) ↔ _
  rw [summable_subtype_iff_indicator, paperTerm_indicator d h j K he hT hs v,
    Complex.summable_ofReal]

/-- Full-line paper zero sum is exactly the real signed-ordinate V3 sum.
No reflection, pairing or deletion of a central root occurs. -/
theorem paper_sum_eq_signedD (d : Family q J) (h : ComponentGRH d) (j : Fin J)
    (K : SchwartzMap ℝ ℝ) (he : Function.Even (K : ℝ → ℝ)) {a T : ℝ} (hT : 1 < T)
    (hs : tsupport (transform K) ⊆ Ioo (-a) a) (v : ℝ) :
    (∑' z : carrier d j, paperTerm d j K T v z) = (W3ZeroShell.signedD d j K T v : ℂ) := by
  rw [tsum_subtype (carrier d j) (paperTerm d j K T v), paperTerm_indicator d h j K he hT hs v,
    W3ZeroShell.signedD, Complex.ofReal_tsum]

end W3Actual
