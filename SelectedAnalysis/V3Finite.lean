module

public import SelectedAnalysis.RealTransfer
public import SelectedAnalysis.CarrierParity
public import SelectedAnalysis.PhaseOrder
public import SelectedAnalysis.FiniteWindows
public import SelectedAnalysis.FamilyNonzero

@[expose] public section

noncomputable section
namespace SelectedAnalysis.V3Finite
open Set Filter Topology SelectedEnergy.Finite SelectedEnergy.Analytic
open SelectedAnalysis

structure Cluster where
  block : ℕ
  start : ℕ
  size : ℕ
  odd : Odd size

def oddRecords (idx lo : ℕ) : List ℕ → List Cluster
  | [] => []
  | m::ms =>
    let rest := oddRecords idx (lo+m) ms
    if h : Odd m then ⟨idx,lo,m,h⟩ :: rest else rest

theorem length_oddRecords (idx lo : ℕ) (cs : List ℕ) :
    (oddRecords idx lo cs).length = odds cs := by
  induction cs generalizing lo with
  | nil => rfl
  | cons m cs ih =>
    by_cases h : Odd m
    · simp [oddRecords,h,ih,odds,sumList,Nat.odd_iff.mp h,Nat.add_comm]
    · simp [oddRecords,h,ih,odds,sumList,Nat.not_odd_iff.mp h]

def blockRecords (idx : ℕ) : List ℕ → List Cluster
  | [] => []
  | m::cs => oddRecords idx m cs.dropLast

theorem length_blockRecords (idx : ℕ) (cs : List ℕ) :
    (blockRecords idx cs).length = inside cs := by
  cases cs with
  | nil => rfl
  | cons m cs => exact length_oddRecords idx m cs.dropLast

def records (idx : ℕ) : Layout → List Cluster
  | [] => []
  | cs::bs => blockRecords idx cs ++ records (idx+1) bs

theorem length_records (idx : ℕ) (bs : Layout) :
    (records idx bs).length = internal bs := by
  induction bs generalizing idx with
  | nil => rfl
  | cons cs bs ih =>
    simp [records,List.length_append,length_blockRecords,ih,internal,sumList]

def tag (bs : Layout) (i : Fin (internal bs)) : Cluster :=
  (records 0 bs).get ⟨i.val, (length_records 0 bs).symm ▸ i.isLt⟩

def clusterZeros (bs : Layout) (x : ℕ → ℕ → ℝ) (i : Fin (internal bs)) :=
  let c := tag bs i
  (List.range c.size).map (fun r => x c.block (c.start+r))

theorem cluster_odd (bs : Layout) (x : ℕ → ℕ → ℝ) (i : Fin (internal bs)) :
    Odd (clusterZeros bs x i).length := by
  simpa only [clusterZeros,List.length_map,List.length_range] using (tag bs i).odd

variable {q J : ℕ} [NeZero q]

def component (d : Family q J) (j : Fin J) (z : ℂ) : ℂ :=
  ((d.b j : ℂ) * Complex.exp ((d.θ j : ℂ)*Complex.I)) * (d.χ j).LFunction z
def realForm (A : ℝ → ℂ) (F : ℂ → ℂ) (t : ℝ) := (A t * F (crit t)).re

theorem component_analytic (d : Family q J) (j : Fin J) (z : ℂ) :
    AnalyticAt ℂ (component d j) z :=
  analyticAt_const.mul ((DirichletCharacter.differentiable_LFunction (d.nonprincipal j)).analyticAt z)

theorem form_analytic (A : ℝ → ℂ) (F : ℂ → ℂ) (t : ℝ)
    (ha : AnalyticAt ℝ A t) (hf : AnalyticAt ℂ F (crit t)) :
    AnalyticAt ℝ (realForm A F) t :=
  (Complex.reCLM.analyticAt _).comp (ha.mul (hf.restrictScalars.comp (analytic_crit t)))

abbrev carrier (d : Family q J) (A : ℝ → ℂ) (winner : ℕ → Fin J)
    (bs : Layout) (i : Fin (internal bs)) :=
  realForm A (component d (winner (tag bs i).block))

/-- A genuine finite-window bridge for the original zero-count convention.
The list of roots in each internal odd bracket is extracted from the very same
block positions used in the real-valued energy; equality with the real analytic
order of that block's actual carrier is the explicit enumeration obligation.
Endpoint dominance, disjointness and gap geometry are local input, not assumed
zero-count or energy estimates. Heights represent unscaled ordinates; `scale`
is the scale at which the pair kernel evaluates them. -/
theorem family_window_transfer (d : Family q J) (T H : ℝ) (hT : 0≤T) (hTH : T≤H)
    (bs : Layout) (ord : ℕ → ℕ → ℝ) (scale : ℝ) (winner : ℕ → Fin J)
    (k : ℝ → ℝ) (tau err : ℝ) (hz : k 0=1) (hn : ∀ t, 0≤k t)
    (hk : ∀ t, |t|≤tau → 1-err≤k t)
    (small : SelectedEnergy.RealTransfer.gaps (fun b r => scale * ord b r) tau 0 bs)
    (A : ℝ → ℂ) (hA : ∀ t, AnalyticAt ℝ A t) (hAn : ∀ t, A t≠0)
    (realPhase : ∀ t, ((realForm A (familySum d) t : ℝ):ℂ) = A t * familySum d (crit t))
    (a b : Fin (internal bs) → ℝ) (hab : ∀ i, a i < b i)
    (range : ∀ i, T≤a i ∧ b i≤H)
    (sep : Pairwise fun i j => Disjoint (Ioo (a i) (b i)) (Ioo (a j) (b j)))
    (listed : ∀ i, ∀ z ∈ clusterZeros bs ord i, z ∈ Ioo (a i) (b i))
    (complete : ∀ i t, t ∈ Ioo (a i) (b i) →
      (form_analytic _ _ t (hA t) (component_analytic d (winner (tag bs i).block) _)).order =
        (CarrierParity.multiplicity t (clusterZeros bs ord i) : ℕ∞))
    (dom : ∀ i, ∀ t ∈ ({a i,b i} : Set ℝ),
      |realForm A (familySum d) t - carrier d A winner bs i t| < |carrier d A winner bs i t|) :
    2*(n bs:ℝ) - SelectedEnergy.RealTransfer.energy
      (fun b i j => k (scale * ord b i - scale * ord b j)) 0 bs -
      2*(bs.length:ℝ) - 2*(P bs:ℝ)*err ≤ (oddCount d H:ℝ) - (oddCount d T:ℝ) := by
  classical
  let S := oddLocations d H \ oddLocations d T
  have hH := (finite_window_data d 0 1 H).2
  have hsub : oddLocations d T ⊆ oddLocations d H := by
    rintro z ⟨re',hp,ht,z',o⟩
    exact ⟨re',hp,ht.trans hTH,z',o⟩
  have hS : S.Finite := hH.diff
  let Q : Finset ℂ := hS.toFinset
  let Br (i : Fin (internal bs)) : Set ℂ := {z | z.im ∈ Ioo (a i) (b i)}
  have dis : Pairwise (fun i j => Disjoint (Br i) (Br j)) := by
    intro i j hij
    exact Set.disjoint_left.mpr fun _ hi hj => Set.disjoint_left.mp (sep hij) hi hj
  have hits (i : Fin (internal bs)) : ∃ z ∈ Q, z ∈ Br i := by
    let f := realForm A (familySum d)
    let g := carrier d A winner bs i
    have gg : AnalyticOnNhd ℝ g (Icc (a i) (b i)) :=
      fun t _ => form_analytic _ _ t (hA t) (component_analytic d _ _)
    have ep (t : ℝ) (ht : t ∈ ({a i,b i}:Set ℝ)) : 0 < f t * g t := by
      have h := CarrierParity.dominance_at (dom i t ht)
      change 0 < (g t + (f t-g t))*g t at h
      simpa only [add_sub_cancel] using h
    have e1 := ep (a i) (by simp)
    have e2 := ep (b i) (by simp)
    have s1 : g (a i)≠0 := by intro h; simp [h] at e1
    have s2 : g (b i)≠0 := by intro h; simp [h] at e2
    have flips := CarrierParity.analytic_carrier_switch _ (hab i) (listed i)
      (cluster_odd bs ord i) gg s1 s2 (fun t ht => complete i t ht)
    have hs := CarrierParity.transfer_switch flips e1 e2
    obtain ⟨x,hx,hz',ho⟩ := complex_odd_zero_in_bracket (F := familySum d) (r := f) (A := A)
      (hab i) (fun t _ => form_analytic _ _ t (hA t) (analytic_familySum d _)) hs
      (fun _ _ => analytic_familySum d _) (fun t _ => hA t) (fun t _ => hAn t)
      (fun _ _ => Filter.Eventually.of_forall realPhase) (fun _ _ => order_finite d _)
    have im : (crit x).im = x := by simp [crit]
    have reC : (crit x).re = 1/2 := by simp [crit]
    have hlow : T < x := (range i).1.trans_lt hx.1
    have hhigh : x ≤ H := hx.2.le.trans (range i).2
    refine ⟨crit x,?_,?_⟩
    · apply hS.mem_toFinset.mpr
      constructor
      · exact ⟨reC, im.symm ▸ hT.trans_lt hlow, im.symm ▸ hhigh,hz',ho⟩
      · intro h
        exact (not_le_of_gt hlow) (im ▸ h.2.2.1)
    · change (crit x).im ∈ Ioo _ _
      simpa [im] using hx
  have he := SelectedEnergy.RealTransfer.kernel_transfer bs (fun b r => scale*ord b r)
    k tau err hz hn hk small Q Br dis hits
  have nc := Set.ncard_diff_add_ncard_of_subset hsub hH
  have cardEq : Q.card = S.ncard := (Set.ncard_eq_toFinset_card S hS).symm
  rw [cardEq] at he
  change S.ncard + oddCount d T = oddCount d H at nc
  have realEq : (S.ncard:ℝ) + (oddCount d T:ℝ) = (oddCount d H:ℝ) := by exact_mod_cast nc
  linarith

#print axioms family_window_transfer
end SelectedAnalysis.V3Finite
