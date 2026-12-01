module

public import SelectedAnalysis.W5CountActual
public import SelectedAnalysis.W5CountGrowth
public import SelectedAnalysis.W5JensenEndpoint

public section

noncomputable section
open Filter Set Topology MeasureTheory SelectedEnergy.Analytic
namespace W5CountDisk
variable {q J : ℕ} [NeZero q]

/-- Fixed shoulders and a fixed comparison constant cost O(H) after averaging in t. -/
theorem shoulder_budget (a b κ : ℝ) (ha : 0≤a) (hb : 0≤b) :
    ∃ C : ℝ, ∀ᶠ H : ℝ in atTop, (H+b)*(κ+a*Real.log (2*H)) ≤ a*(H*Real.log H)+C*H := by
  let M := |κ+a*Real.log 2|
  have hm : 0≤M := abs_nonneg _
  have hup : κ+a*Real.log 2≤M := le_abs_self _
  refine ⟨M+b*M+b*a,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ)] with H hH
  have hpos : 0<H := zero_lt_one.trans_le hH
  rw [Real.log_mul (by norm_num) hpos.ne']
  have hL : Real.log H≤H := (Real.log_le_sub_one_of_pos hpos).trans (by linarith)
  have h1 := mul_le_mul_of_nonneg_left hup (by linarith : 0≤H+b)
  have h2 := mul_le_mul_of_nonneg_left hH (mul_nonneg hb hm)
  have h3 := mul_le_mul_of_nonneg_left hL (mul_nonneg hb ha)
  nlinarith only [h1,h2,h3]

/-- The radius is chosen after the same strip and real centre are fixed. The
only analytic input here is the actual family polynomial bound, with exact slope
one on the negative real half-plane. -/
theorem radius_of_growth_generic (d : Family q J) {p : ℝ} (hp : 0≤p) (growth : growthWith d p)
    {l r : ℝ} (hlr : l<r) : ∃ c : ℝ, r≤c ∧ 0<c-l ∧ ∀ R : ℝ, max 1 (c-l) < R → ∃ C : ℝ, ∀ᶠ H : ℝ in atTop,
      (wholeCount d l r H : ℝ) * (2*(R-(c-l)-(c-l)*Real.log (R/(c-l)))) ≤
        (p+R/Real.pi)*(H*Real.log H)+C*H := by
  obtain ⟨A,hA,ha⟩ := family_jensen d
  let c := max A r
  have hcA : A≤c := le_max_left .. 
  have hrc : r≤c := le_max_right ..
  have hc : 0≤c := by linarith
  obtain ⟨m,hm,mc⟩ := ha c hcA
  have c₀ (t : ℝ) : familySum d ((c:ℂ)+t*Complex.I) ≠ 0 :=
    norm_pos_iff.mp (hm.trans_le (mc t 1).1)
  have hD : 0<c-l := sub_pos.mpr (hlr.trans_le hrc)
  refine ⟨c,hrc,hD,?_⟩
  intro R hR
  have hdr : c-l≤R := (le_max_right _ _).trans hR.le
  have hr : 0<R := hD.trans_le hdr
  let b := R-(c-l)
  have hb : 0≤b := sub_nonneg.mpr hdr
  obtain ⟨k,_,circle⟩ := circle_growth_generic d hp growth hc hr
  let a := p+R/Real.pi
  have hα : 0≤a := by dsimp [a]; positivity
  obtain ⟨C,tail⟩ := shoulder_budget a (2*b) (k-Real.log m) hα (by positivity)
  refine ⟨C,?_⟩
  filter_upwards [tail,eventually_ge_atTop (1+b+R)] with H hlarge hH
  have hx : 0≤H := by linarith
  let K := k-Real.log m+a*Real.log (2*H)
  have bound (t : ℝ) (ht : t∈Icc (-b) (H+b)) :
      Real.circleAverage (fun z => Real.log ‖familySum d z‖) ((c:ℂ)+t*Complex.I) R -
        Real.log ‖familySum d ((c:ℂ)+t*Complex.I)‖ ≤ K := by
    have hT : |t|≤H+b := abs_le.mpr ⟨by linarith [ht.1],ht.2⟩
    have upper := circle t (2*H) (by linarith)
    have low := Real.log_le_log hm (mc t R).1
    dsimp [K,a]
    linarith
  have cut := averaged_wholeCount d hlr hrc hdr hx c₀ (fun _ => K) intervalIntegrable_const bound
  have length : ∫ _t in (-b)..(H+b),K = (H+2*b)*K := by rw [intervalIntegral.integral_const,smul_eq_mul]; ring
  change _ ≤ ∫ _t in (-b)..(H+b),K at cut
  rw [length] at cut
  exact cut.trans hlarge

theorem radius_of_growth (d : Family q J) (growth : W5JensenObligations.polynomialGrowth q J d)
    {l r : ℝ} (hlr : l<r) : ∃ c : ℝ, r≤c ∧ 0<c-l ∧ W5JensenEndpoint.radiusBudget d l r (c-l) :=
  radius_of_growth_generic d (p:=1) (by norm_num) growth hlr

theorem radius_of_growth4 (d : Family q J) (growth : W5JensenObligations.polynomialGrowth4 q J d)
    {l r : ℝ} (hlr : l<r) : ∃ c : ℝ, r≤c ∧ 0<c-l ∧ W5JensenEndpoint.radiusBudget4 d l r (c-l) :=
  radius_of_growth_generic d (p:=4) (by norm_num) growth hlr

end W5CountDisk
