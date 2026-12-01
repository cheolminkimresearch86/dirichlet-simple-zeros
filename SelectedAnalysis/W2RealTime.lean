module

public import SelectedAnalysis.W2ShortWords
public import SelectedAnalysis.W2HaarWords
public import SelectedAnalysis.W2MomentsActual

@[expose] public section

noncomputable section
open Finset Filter MeasureTheory UnitAddTorus W2PrimeWords W2Moments W2Mean SelectedEnergy.Covariance
open scoped Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] instMeasureSpaceUnitAddCircle
local instance rwProb : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
local instance W2RealTimeProb (N : ℕ) : IsProbabilityMeasure (volume : Measure (UnitAddTorus (Fin N))) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.pi (fun _ : Fin N => (volume : Measure UnitAddCircle))))
local instance W2RealTimeCompact (N : ℕ) : IsFiniteMeasureOnCompacts (volume : Measure (UnitAddTorus (Fin N))) :=
  ⟨fun {_} _ => measure_lt_top (volume : Measure (UnitAddTorus (Fin N))) _⟩


namespace W2RealTime
variable {q : ℕ}
abbrev Ch (q : ℕ) := DirichletCharacter ℂ q
def timeCol (T : ℝ) (η : Ch q) (t : ℝ) := dp (shortC η T) t
def haarCol (T : ℝ) (η : Ch q) (x : UnitAddTorus (Fin (cutoff T))) : ℂ :=
  ∑ i, col η T i * phase i x

theorem actual_sum {M : ℕ} {a : ℕ → ℂ} (h : ∀ n, ¬ n.Prime → a n = 0) (g : ℕ → ℂ) :
    (∑ p ∈ primesTo M, a p * g p) = ∑ i : Fin M, a (i.val+1) * g (i.val+1) := by
  rw [one_to_N M (fun n => a n * g n)]
  exact sum_filter_of_ne (fun n _ hn => by by_contra hp; exact hn (by rw [h n hp,zero_mul]))

theorem actual_timeCol (T t : ℝ) (η : Ch q) :
    (∑ p ∈ shortSet T, W2Coeff.shortAt η T (W2Coeff.X T) p * osc (-Real.log p) t) = timeCol T η t := by
  rw [show shortSet T = primesTo (cutoff T) from rfl, actual_sum
    (fun n hn => by simp [W2Coeff.shortAt,hn])]
  unfold timeCol dp freq
  push_cast
  rfl

theorem actual_haarCol (T : ℝ) (x : UnitAddTorus (Fin (cutoff T))) (η : Ch q) :
    (∑ p ∈ shortSet T, W2Coeff.shortAt η T (W2Coeff.X T) p * primePhase (cutoff T) p x) = haarCol T η x := by
  rw [show shortSet T = primesTo (cutoff T) from rfl,actual_sum
    (fun n hn => by simp [W2Coeff.shortAt,hn])]
  simp_rw [primePhase_eq_coordinate]
  rfl

def test {A : Type*} {r k l : ℕ} (R : Fin r → A) (P : Fin k → A) (N : Fin l → A) (v : A → ℂ) : ℂ :=
  (∏ i, ((v (R i)).re : ℂ)) * (∏ i, v (P i)) * star (∏ i, v (N i))

private theorem test_cont {A X : Type*} [TopologicalSpace X] {r k l : ℕ}
    (R : Fin r → A) (P : Fin k → A) (N : Fin l → A) (v : A → X → ℂ) (hc : ∀ a, Continuous (v a)) :
    Continuous (fun x => test R P N (fun a => v a x)) :=
  ((continuous_finsetProd _ (fun i _ => Complex.continuous_ofReal.comp (Complex.continuous_re.comp (hc (R i))))).mul
    (continuous_finsetProd _ (fun i _ => hc (P i)))).mul ((continuous_finsetProd _ (fun i _ => hc (N i))).star)

private theorem test_split {A : Type*} {r k l : ℕ} (R : Fin (r+1) → A) (P : Fin k → A)
    (N : Fin l → A) (v : A → ℂ) :
    test R P N v = (2:ℂ)⁻¹ * (test (Fin.tail R) (Fin.cons (R 0) P) N v +
      test (Fin.tail R) P (Fin.cons (R 0) N) v) := by
  unfold test
  have factor {n : ℕ} (a : A) (B : Fin n → A) :
      (∏ i, v (@Fin.cons n (fun _ => A) a B i)) = v a * ∏ i, v (B i) := by
    rw [Fin.prod_univ_succ]; simp
  rw [Fin.prod_univ_succ (f:=fun i => ((v (R i)).re : ℂ)),factor,factor]
  simp only [Fin.cons_zero,Fin.cons_succ,Fin.tail,star_mul',Complex.re_eq_add_conj,
    Complex.star_def]
  ring

def discrepancy {r k l : ℕ} (R : Fin r → Ch q) (P : Fin k → Ch q) (N : Fin l → Ch q) (T : ℝ) : ℂ :=
  avg T T (fun t => test R P N (fun η => timeCol T η t)) -
    ∫ x : UnitAddTorus (Fin (cutoff T)), test R P N (fun η => haarCol T η x)

private theorem step {r k l : ℕ} (R : Fin (r+1) → Ch q) (P : Fin k → Ch q) (N : Fin l → Ch q) (T : ℝ) :
    discrepancy R P N T = (2:ℂ)⁻¹ * (discrepancy (Fin.tail R) (Fin.cons (R 0) P) N T +
      discrepancy (Fin.tail R) P (Fin.cons (R 0) N) T) := by
  have tc (η : Ch q) : Continuous (timeCol T η) := dp_cont _
  have hc (η : Ch q) : Continuous (haarCol T η) :=
    continuous_finsetSum _ (fun i _ => continuous_const.mul (phase i).continuous)
  unfold discrepancy
  simp_rw [test_split R P N]
  rw [avg_mul_const,avg_add T T (test_cont _ _ _ _ tc) (test_cont _ _ _ _ tc),
    integral_const_mul,integral_add ((test_cont _ _ _ _ hc).integrable_of_hasCompactSupport (.of_compactSpace _))
    ((test_cont _ _ _ _ hc).integrable_of_hasCompactSupport (.of_compactSpace _))]
  ring

theorem discrepancy_zero [NeZero q] {r k l : ℕ} (R : Fin r → Ch q) (P : Fin k → Ch q) (N : Fin l → Ch q) :
    Tendsto (discrepancy R P N) atTop (𝓝 0) := by
  induction r generalizing k l with
  | zero =>
    apply (short_time_minus_balanced P N).congr
    intro T
    have hmem : ∀ p∈shortSet T, 1 ≤ p ∧ p ≤ cutoff T := fun p hp => mem_Icc.mp (mem_filter.mp hp).1
    rw [← haar_balanced_pair (shortSet T) (shortSet T) (actual P T) (actual N T) hmem hmem]
    simp only [timePair,poly,phasePolynomial,discrepancy,avg,test,Finset.univ_eq_empty,
      Finset.prod_empty,one_mul,actual, actual_timeCol,actual_haarCol]
  | succ r ih =>
    have h := ((ih (Fin.tail R) (Fin.cons (R 0) P) N).add (ih (Fin.tail R) P (Fin.cons (R 0) N))).const_mul (2:ℂ)⁻¹
    simp only [add_zero,mul_zero] at h
    exact h.congr (fun T => (step R P N T).symm)

/-- Every ordered real-coordinate height monomial of the actual short polynomial
agrees asymptotically with the corresponding genuine product-Haar integral. -/
theorem real_time_haar [NeZero q] {r : ℕ} (χ : Fin r → Ch q) :
    Tendsto (fun T => avg T T (Umon χ T) -
      ∫ x : UnitAddTorus (Fin (cutoff T)), ∏ i, (model (col (χ i) T) x : ℂ)) atTop (𝓝 0) := by
  have e := discrepancy_zero χ (Fin.elim0 : Fin 0 → Ch q) (Fin.elim0 : Fin 0 → Ch q)
  apply e.congr
  intro T
  simp only [discrepancy,test,Finset.univ_eq_empty,Finset.prod_empty,star_one,mul_one,haarCol,
    Complex.re_sum,model,Umon,timeCol]
  rfl

end W2RealTime
