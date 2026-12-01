module

public import SelectedAnalysis.W4Clusters
public import SelectedAnalysis.W2LayoutCost
public import SelectedAnalysis.W5DenVertical

@[expose] public section

noncomputable section
open Set SelectedEnergy.Finite SelectedEnergy.RealTransfer SelectedEnergy.Analytic
open SelectedAnalysis SelectedAnalysis.V3Finite
open scoped BigOperators ComplexConjugate

namespace W7Singleton

/-- This counts runs of exactly one occurrence; coordinates need not be distinct. -/
def single (cs : List ℕ) : ℕ := cs.count 1

def singles : Layout → ℕ
  | [] => 0
  | cs :: bs => single cs + singles bs

/-- Every slot of a nontrivial consecutive run has a distinct neighbouring
column of the same row. Taking one such column per row charges at most the
full ordered energy, even when the neighbour's coordinate coincides. -/
theorem run_energy (k : ℝ → ℝ) (x : ℕ → ℝ) (τ η : ℝ) (k0 : k 0 = 1)
    (kp : ∀ z, 0 ≤ k z) (hk : ∀ z, |z| ≤ τ → 1-η ≤ k z)
    (b lo m : ℕ) (fit : lo+m ≤ b)
    (close : ∀ r, r+1 < m → |x (lo+r)-x (lo+r+1)| ≤ τ) :
    (m:ℝ) + (1-η)*((m:ℝ)-(if m=1 then 1 else 0)) ≤
      rows (fun i => row (fun j => k (x i-x j)) b) lo m := by
  by_cases hm : m=1
  · subst m
    simpa [rows,k0] using row_one (fun j => k (x lo-x j)) (fun _ => kp _) lo b (by omega)
  rw [ite_eq_right hm,sub_zero,W4Clusters.rows_as_sum]
  calc
    _ = ∑ _i : Fin m, (1+(1-η)) := by simp; ring
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i _
      have hi := i.isLt
      by_cases hnext : i.val+1<m
      · have h := row_two (fun j => k (x (lo+i)-x j)) (fun _ => kp _) (lo+i) (lo+i+1) b
            (by omega) (by omega) (by omega)
        simpa [k0] using (add_le_add (le_refl (1:ℝ)) (hk _ (close _ hnext))).trans
          (by simpa [k0] using h)
      · have he : lo+(i.val-1)+1=lo+i := by omega
        have hg := close (i.val-1) (by omega)
        rw [he,abs_sub_comm] at hg
        have h := row_two (fun j => k (x (lo+i)-x j)) (fun _ => kp _) (lo+i) (lo+(i.val-1)) b
            (by omega) (by omega) (by omega)
        exact (add_le_add (le_refl (1:ℝ)) (hk _ hg)).trans (by simpa [k0] using h)

theorem row_energy (k : ℝ → ℝ) (x : ℕ → ℝ) (τ η : ℝ) (k0 : k 0 = 1)
    (kp : ∀ z, 0 ≤ k z) (hk : ∀ z, |z| ≤ τ → 1-η ≤ k z)
    (b lo : ℕ) (cs : List ℕ) (fit : lo+count cs ≤ b) (hr : W4Clusters.Runs x τ lo cs) :
    (count cs:ℝ)+(1-η)*((count cs:ℝ)-(single cs:ℝ)) ≤
    rows (fun i => row (fun j => k (x i-x j)) b) lo (count cs) := by
  induction cs generalizing lo with
  | nil => simp [single,count,sumList,rows]
  | cons m ms ih =>
    change lo+(m+count ms)≤b at fit
    obtain ⟨_,hc,_,ht⟩ := hr
    have h := run_energy k x τ η k0 kp hk b lo m (by omega) hc
    have g := ih (lo+m) (by omega) ht
    change (↑(m+count ms):ℝ)+(1-η)*(↑(m+count ms)-(single (m::ms):ℝ)) ≤
      rows _ lo (m+count ms)
    rw [rows_add]
    by_cases hm : m=1
    · subst m; simp [single] at h ⊢; unfold single at g; linarith
    · simp [single,hm] at h ⊢; unfold single at g; linarith

/-- R7 on the original full-square energy for any subset of retained grid
indices. Filtering changes only the index enumeration, never the rows. -/
theorem actual_R7 {q J : ℕ} [NeZero q] (d : Family q J) (j₀ : Fin J)
    (T R : ℝ) (indices : Finset ℕ) (k : ℝ→ℝ) (k0 : k 0=1)
    (kp : ∀ z, 0≤k z) (hc : Continuous k)
    (hη : W2Blocks.kernelErr k (W2Blocks.tau T)<1) :
    let f := fun i => W4Clusters.sizes d j₀ T R (W4Clusters.blockId indices i)
    let x := fun i j => W2Coeff.cT T * W4Clusters.ord d j₀ T R (W4Clusters.blockId indices i) j
    let bs := W4Clusters.makeLayout f 0 indices.card
    let E := energy (fun b i j => k (x b i-x b j)) 0 bs
    let η := W2Blocks.kernelErr k (W2Blocks.tau T)
    (n bs:ℝ)+(1-η)*((n bs:ℝ)-(singles bs:ℝ)) ≤ E ∧
      2*(n bs:ℝ)-E-η/(1-η)*(E-(n bs:ℝ)) ≤ (singles bs:ℝ) := by
  dsimp only
  let f := fun i => W4Clusters.sizes d j₀ T R (W4Clusters.blockId indices i)
  let x := fun i j => W2Coeff.cT T * W4Clusters.ord d j₀ T R (W4Clusters.blockId indices i) j
  let K := fun b i j => k (x b i-x b j)
  let η := W2Blocks.kernelErr k (W2Blocks.tau T)
  have acc (b m : ℕ) :
      (n (W4Clusters.makeLayout f b m):ℝ)+(1-η)*((n (W4Clusters.makeLayout f b m):ℝ)-
      (singles (W4Clusters.makeLayout f b m):ℝ)) ≤ energy K b (W4Clusters.makeLayout f b m) := by
    induction m generalizing b with
    | zero => simp [W4Clusters.makeLayout,singles,n,sumList,SelectedEnergy.RealTransfer.energy]
    | succ m ih =>
      have v := row_energy k (x b) (W2Blocks.tau T) η k0 kp
        (fun _ h => W2Blocks.short_credit hc h) (count (f b)) 0 (f b) (by simp)
        (W4Clusters.actual_spec d j₀ T R _).2
      have w := ih (b+1)
      change (↑(count (f b)+_):ℝ)+(1-η)*(↑(count (f b)+_)-↑(single (f b)+_)) ≤ _ + _
      push_cast
      dsimp only [K] at ⊢
      dsimp only [n,K] at w
      linarith only [v,w]
  have lower := acc 0 indices.card
  refine ⟨lower,?_⟩
  have solve (N E S : ℝ) (h : N+(1-η)*(N-S) ≤ E) :
      2*N-E-η/(1-η)*(E-N) ≤ S := by
    have hpos : 0 < 1-η := sub_pos.mpr hη
    field_simp [hpos.ne']
    nlinarith
  exact solve _ _ _ lower

/-- Exact singleton indices among the original internal odd-run records. -/
def interiorTags (bs : Layout) : Finset (Fin (internal bs)) :=
  Finset.univ.filter fun i => (tag bs i).size = 1

private def isSingle (c : Cluster) : Bool := c.size == 1

private theorem card_odd (a lo : ℕ) (cs : List ℕ) :
    (oddRecords a lo cs).countP isSingle = single cs := by
  induction cs generalizing lo with
  | nil => rfl
  | cons m ms ih =>
    by_cases ho : Odd m
    · simp [oddRecords,ho,isSingle,List.countP_cons,single,List.count_cons]
      exact ih (lo+m)
    · have hm : m ≠ 1 := by intro e; exact ho (e ▸ (by decide : Odd 1))
      simp [oddRecords,ho,ih,single,hm]

private theorem single_le_dropLast (cs : List ℕ) : single cs ≤ single cs.dropLast + 1 := by
  by_cases h : cs = []
  · simp [h,single]
  · have eqn := congrArg (List.count 1) (List.dropLast_append_getLast h)
    simp only [List.count_append,List.count_singleton] at eqn
    unfold single
    split at eqn <;> omega

private theorem record_boundary (a : ℕ) (cs : List ℕ) :
    single cs ≤ (blockRecords a cs).countP isSingle + 2 := by
  cases cs with
  | nil => simp [single,blockRecords]
  | cons m cs =>
    have h := single_le_dropLast cs
    rw [blockRecords,card_odd]
    by_cases hm : m=1 <;> simp [single,hm] at * <;> omega

theorem interior_count_bound (bs : Layout) :
    singles bs ≤ (interiorTags bs).card + 2*bs.length := by
  have h (a : ℕ) : singles bs ≤ (records a bs).countP isSingle + 2*bs.length := by
    induction bs generalizing a with
    | nil => simp [singles,records]
    | cons cs bs ih =>
      have h₁ := record_boundary a cs
      have h₂ := ih (a+1)
      simp only [singles,records,List.countP_append,List.length_cons]
      omega
  suffices e : List.ofFn (tag bs) = records 0 bs by
    have e' := List.countP_ofFn (tag bs) isSingle
    rw [e] at e'
    simpa [interiorTags,isSingle] using e' ▸ h 0
  apply List.ext_getElem
  · simp [length_records]
  · intro i _ _
    simp [tag]

/-- On the original physical ordinates a singleton tag gives precisely one
actual L-function zero of multiplicity one between its two shared cuts.
The GRH specialization extends the enumeration to the open complex strip. -/
theorem winner_orders {q J : ℕ} [NeZero q] {d : Family q J} (hg : ComponentGRH d)
    {T : ℝ} {K : ℝ → ℝ} (w : W2LayoutCost.Window d T K) (i : Fin (internal w.bs))
    (hs : i ∈ interiorTags w.bs) :
    let j := w.winner (tag w.bs i).block
    ∃ t ∈ Ioo (w.left i) (w.right i),
      ∀ z : ℂ, 0 < z.re → z.re < 1 → z.im ∈ Ioo (w.left i) (w.right i) →
      analyticOrderAt (d.χ j).LFunction z = if z = crit t then 1 else 0 := by
  classical
  let c := tag w.bs i
  let t := w.ord c.block c.start
  have cs : c.size = 1 := (Finset.mem_filter.mp hs).2
  have zs : clusterZeros w.bs w.ord i = [t] := by
    change (List.range c.size).map (fun r => w.ord c.block (c.start+r)) = [t]
    simp [cs,List.range_succ,t]
  refine ⟨t,w.listed i t (by simp [zs]),?_⟩
  intro z h0 h1 hz
  by_cases hL : (d.χ (w.winner c.block)).LFunction z = 0
  · have re := hg (w.winner c.block) z h0 h1 hL
    have eqz : z=crit z.im := Complex.ext (by simp [crit,re]) (by simp [crit])
    have eqo := w.complete i z.im hz
    rw [zs] at eqo
    change analyticOrderAt (d.χ (w.winner c.block)).LFunction (crit z.im) = _ at eqo
    rw [←eqz] at eqo
    by_cases ht : z.im=t
    · rw [ite_eq_left (eqz.trans (congrArg crit ht))]
      simpa [SelectedAnalysis.CarrierParity.multiplicity,ht] using eqo
    · have ne : z ≠ crit t := by intro h; exact ht (by simp [h,crit])
      rw [ite_eq_right ne]
      simpa [SelectedAnalysis.CarrierParity.multiplicity,ht] using eqo
  · have ha := (DirichletCharacter.differentiable_LFunction (d.nonprincipal (w.winner c.block))).analyticAt z
    have ord0 := ha.order_eq_zero_iff.mpr hL
    by_cases he : z=crit t
    · have h := w.complete i t (w.listed i t (by simp [zs]))
      rw [zs] at h
      change analyticOrderAt (d.χ (w.winner c.block)).LFunction (crit t) = _ at h
      rw [←he] at h
      change analyticOrderAt (d.χ (w.winner c.block)).LFunction z = 0 at ord0
      simp [SelectedAnalysis.CarrierParity.multiplicity,ord0] at h
    · simpa [he] using ord0

end W7Singleton
