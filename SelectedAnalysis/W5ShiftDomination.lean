module

public import SelectedAnalysis.W5ShiftArch
public import SelectedAnalysis.W5ShiftOccurrence

@[expose] public section

noncomputable section
open Real Complex Complex.Hadamard Set MeasureTheory Filter SelectedEnergy.Analytic
open W5Formula W3ZeroShell
open scoped Topology
namespace W5Shift
variable {q J : ℕ} [NeZero q] (d : Family q J) (j : Fin J)

def invMassTotal : ℝ := ∑' p : zeroOccurrence d j, ‖divisorZeroIndex₀_val p‖⁻¹^(1+1)
def nearBank (T h t : ℝ) : ℝ := ∑ p∈nearOccurrences d j T, loss h (t-(divisorZeroIndex₀_val p).im)

theorem invMass_nonneg : 0 ≤ invMassTotal d j := tsum_nonneg (fun p => by positivity)

theorem loss_bound (grh : ComponentGRH d) {T h t : ℝ} (hT : 3≤T)
    (ht : t∈Icc T (2*T)) (hh : 0<h)
    (hz : ∀ p : zeroOccurrence d j, t≠(divisorZeroIndex₀_val p).im) :
    (∑' p : zeroOccurrence d j, loss h (t-(divisorZeroIndex₀_val p).im)) ≤
      nearBank d j T h t + 8*h^2*invMassTotal d j := by
  classical
  let F := nearOccurrences d j T
  let a := fun p : zeroOccurrence d j => loss h (t-(divisorZeroIndex₀_val p).im)
  let n := fun p : zeroOccurrence d j => if p∈F then a p else 0
  let l := fun p : zeroOccurrence d j => 8*h^2*‖divisorZeroIndex₀_val p‖⁻¹^(1+1)
  have ns : Summable n := summable_of_ne_finset_zero (s:=F) (fun p hp => by simp [n,hp])
  have ls : Summable l := (actual_inverse_square d j grh).mul_left (8*h^2)
  have point (p : zeroOccurrence d j) : a p ≤ n p + l p := by
    by_cases hp : p∈F
    · simp only [n,if_pos hp,le_add_iff_nonneg_right]; dsimp [l]; positivity
    · simpa [n,hp,l,a] using far_loss d j grh (h:=h) hT ht hp
  have all := (true_log_hasSum d j grh t h hh hz).summable.tsum_le_tsum point (ns.add ls)
  have val : ∑' p,n p = nearBank d j T h t := by
    rw [tsum_eq_sum (s:=F) (fun p hp => by simp [n,hp])]
    exact Finset.sum_congr rfl (fun p hp => by change p∈F at hp; simp [n,hp,a])
  simpa only [ns.tsum_add ls,val,l,tsum_mul_left,invMassTotal] using all

theorem off_zero_ae :
    ∀ᵐ t : ℝ, ∀ p : zeroOccurrence d j, t ≠ (divisorZeroIndex₀_val p).im := by
  let C := (d.χ j).completedLFunction
  let S := Complex.im '' (MeromorphicOn.divisor C univ).support
  have cs : S.Countable := (MeromorphicOn.divisor_support_countable C univ).image _
  filter_upwards [compl_mem_ae_iff.mpr (cs.measure_zero (volume : Measure ℝ))] with t ht
  intro p eqn
  exact ht ⟨_,divisorZeroIndex₀_val_mem_divisor_support' p,eqn.symm⟩

theorem completed_offzero (grh : ComponentGRH d) {t : ℝ}
    (hz : ∀ p : zeroOccurrence d j, t≠(divisorZeroIndex₀_val p).im) :
    (d.χ j).completedLFunction (atHeight (1/2) t)≠0 := by
  obtain ⟨A,B,hf⟩ := actual_hadamard d j grh
  rw [hf]
  refine mul_ne_zero (Complex.exp_ne_zero _) (divisorCanonicalProduct_ne_zero_of_forall_ne 1 _
    (actual_inverse_square d j grh) ?_)
  intro p he
  apply hz p
  simpa [atHeight] using congrArg Complex.im he

theorem ordinary_log_control (grh : ComponentGRH d) :
    ∃ G : ℝ, 0<G ∧ ∀ {T h : ℝ}, 3≤T → 0<h → h≤1 →
    ∀ᵐ t : ℝ, t∈Icc T (2*T) →
    |Real.log ‖(d.χ j).LFunction (atHeight (1/2) t)‖ -
      Real.log ‖(d.χ j).LFunction (atHeight (1/2+h) t)‖| ≤
      nearBank d j T h t + 8*h^2*invMassTotal d j + G*h*Real.log T := by
  obtain ⟨G,hG,hg⟩ := arch_horizontal (d.χ j)
  refine ⟨G,hG,?_⟩
  intro T h ht hh h1
  filter_upwards [off_zero_ae d j] with t hz
  intro window
  let C := (d.χ j).completedLFunction
  let s := atHeight (1/2) t
  let sh := atHeight (1/2+h) t
  have p : C s≠0 := completed_offzero d j grh hz
  have qh : C sh≠0 := completed_nonzero_right d grh j (by simp [sh,atHeight]; linarith)
  have a := completed_log_split d j (t:=t) (by norm_num : (0:ℝ)<1/2) p
  have b := completed_log_split d j (t:=t) (by linarith : (0:ℝ)<1/2+h) qh
  have est := hg ht hh h1 window
  have val := (true_log_hasSum d j grh t h hh hz).tsum_eq
  have ht' : atHeight (1/2) t + (h:ℂ) = atHeight (1/2+h) t := by unfold atHeight; push_cast; ring
  rw [ht'] at val
  have poin := loss_bound d j grh ht window hh hz
  have nn : 0 ≤ ∑' p : zeroOccurrence d j, loss h (t-(divisorZeroIndex₀_val p).im) := tsum_nonneg (fun p => loss_nonneg _ _)
  rw [abs_le] at est ⊢
  constructor <;> linarith only [a,b,val,est.1,est.2,poin,nn]

end W5Shift
