module

public import SelectedAnalysis.W5ShiftTrueLog
public import SelectedAnalysis.W5SelbergRay
public import SelectedAnalysis.W5SelbergNear
public import SelectedAnalysis.W5ShiftMass

@[expose] public section

noncomputable section
open Real Complex Complex.Hadamard Set MeasureTheory Filter SelectedEnergy.Analytic
open W3Actual W3ZeroShell W5Selberg
namespace W5Shift
variable {q J : ℕ} [NeZero q] (d : Family q J) (j : Fin J)

theorem occurrence_carrier (grh : ComponentGRH d) (p : zeroOccurrence d j) :
    divisorZeroIndex₀_val p ∈ carrier d j := by
  let z := divisorZeroIndex₀_val p
  have line : z.re=1/2 := occurrence_on_line d j grh p
  have h0 : 0<z.re := by linarith
  have h1 : z.re<1 := by linarith
  have hz : (d.χ j).completedLFunction z=0 := by
    rw [(actual_hadamard d j grh).choose_spec.choose_spec,
      divisorCanonicalProduct_eq_zero_at_index 1 _ (actual_inverse_square d j grh) p,mul_zero]
  rw [completed_right d j h0] at hz
  exact ⟨(mul_eq_zero.mp hz).resolve_left (W3Actual.gamma_ne_zero _ h0),h0,h1⟩

def nearOccurrences (T : ℝ) : Finset (zeroOccurrence d j) := by
  classical
  exact (nearZeros d j T).biUnion (divisorZeroIndex₀_fiberFinset (f:=(d.χ j).completedLFunction))

theorem not_near (grh : ComponentGRH d) {T : ℝ} {p : zeroOccurrence d j}
    (hp : p∉nearOccurrences d j T) : 3*T < |(divisorZeroIndex₀_val p).im| := by
  classical
  apply lt_of_not_ge
  intro hy
  apply hp
  apply Finset.mem_biUnion.mpr
  exact ⟨_,(mem_nearZeros d j T _).mpr ⟨occurrence_carrier d j grh p,hy⟩,
    (mem_divisorZeroIndex₀_fiberFinset (f:=(d.χ j).completedLFunction) (z₀:=divisorZeroIndex₀_val p) p).mpr rfl⟩

theorem near_card {C T : ℝ} (hc : 0≤C) (count : UnitCount (mass d j) C) (ht : 3≤T) :
    ((nearOccurrences d j T).card:ℝ) ≤ (21*C)*T*Real.log T := by
  classical
  let S := nearZeros d j T
  let f := (d.χ j).completedLFunction
  have hle : (nearOccurrences d j T).card ≤ ∑ z∈S, (divisorZeroIndex₀_fiberFinset (f:=f) z).card :=
    Finset.card_biUnion_le
  have conv (z : ℂ) (hz : z∈S) :
      ((divisorZeroIndex₀_fiberFinset (f:=f) z).card : ℝ) = mass d j z := by
    obtain ⟨⟨hl,h0,h1⟩,_⟩ := (mem_nearZeros d j T z).mp hz
    have nz : z≠0 := by intro he; simpa [he] using h0
    have eq := divisorZeroIndex₀_fiberFinset_card_eq_analyticOrderNatAt
      (DirichletCharacter.differentiable_completedLFunction (d.nonprincipal j)) nz
    simp [f,mass,h0,h1,hl,eq,analyticOrderNatAt,completed_order d j h0]
  have bound := near_mass hc count ht S (fun z hz => ((mem_nearZeros d j T z).mp hz).2)
  apply le_trans (Nat.cast_le.mpr hle)
  rw [Nat.cast_sum]
  exact (Finset.sum_congr rfl conv).le.trans bound

theorem far_loss (grh : ComponentGRH d) {T h t : ℝ} (hT : 3≤T)
    (ht : t∈Icc T (2*T)) {p : zeroOccurrence d j} (hp : p∉nearOccurrences d j T) :
    loss h (t-(divisorZeroIndex₀_val p).im) ≤ 8*h^2*‖divisorZeroIndex₀_val p‖⁻¹^(1+1) := by
  let z := divisorZeroIndex₀_val p
  have far : 3*T < |z.im| := not_near d j grh hp
  have h1 := abs_sub_abs_le_abs_sub z.im t
  rw [abs_of_nonneg (by linarith [ht.1] : 0≤t),abs_sub_comm z.im t] at h1
  have far1 : 1≤|t-z.im| := by linarith [ht.2]
  have point : ‖z‖ ≤ 4*|t-z.im| := by
    have hnorm := Complex.norm_le_abs_re_add_abs_im z
    have hr : z.re=1/2 := occurrence_on_line d j grh p
    rw [hr,abs_of_pos (by norm_num : (0:ℝ)<1/2)] at hnorm
    linarith [ht.2]
  have pos : 0 < ‖z‖ := norm_pos_iff.mpr p.2
  have sep : 0<(t-z.im)^2 := by rw [←sq_abs]; positivity
  have sq := pow_le_pow_left₀ (norm_nonneg z) point 2
  have sq' : ‖z‖^2 ≤ 16*(t-z.im)^2 := by norm_num [mul_pow,sq_abs] at sq; exact sq
  change loss h (t-z.im) ≤ 8*h^2*‖z‖⁻¹^(1+1)
  apply (loss_le_sq _ _).trans
  rw [div_pow,show (1+1:ℕ)=2 by rfl,inv_pow,←div_eq_mul_inv]
  apply (le_div_iff₀ (sq_pos_of_pos pos)).2
  calc _ = (h^2*‖z‖^2/2)/(t-z.im)^2 := by ring
       _ ≤ _ := by
         apply (div_le_iff₀ sep).2
         nlinarith only [mul_le_mul_of_nonneg_left sq' (sq_nonneg h)]

end W5Shift
