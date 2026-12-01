module

public import SelectedAnalysis.W4Clusters

@[expose] public section

noncomputable section
namespace W4Clusters
open SelectedEnergy.Finite SelectedAnalysis.V3Finite
open Set

theorem count_append (p s : List ℕ) : count (p++s) = count p + count s := by
  induction p with
  | nil => simp [count,sumList]
  | cons a p ih =>
    change a + count (p++s) = a + count p + count s
    rw [ih,Nat.add_assoc]

theorem member_odd {b lo : ℕ} {cs : List ℕ} {c : Cluster} (h : c ∈ oddRecords b lo cs) :
    c.block = b ∧ ∃ p s : List ℕ, cs = p ++ c.size :: s ∧ c.start = lo + count p := by
  induction cs generalizing lo with
  | nil => simp [oddRecords] at h
  | cons m ms ih =>
    simp only [oddRecords] at h
    by_cases ho : Odd m
    · rw [dif_pos ho,List.mem_cons] at h
      rcases h with rfl|h
      · exact ⟨rfl,[],ms,rfl,by simp [count,sumList]⟩
      obtain ⟨hb,p,s,he,ha⟩ := ih h
      exact ⟨hb,m::p,s,by simp [he],by change _ = lo + (m+count p); omega⟩
    · rw [dif_neg ho] at h
      obtain ⟨hb,p,s,he,ha⟩ := ih h
      exact ⟨hb,m::p,s,by simp [he],by change _ = lo + (m+count p); omega⟩

theorem member_block {b : ℕ} {cs : List ℕ} {c : Cluster} (h : c ∈ blockRecords b cs) :
    c.block=b ∧ ∃ p s : List ℕ, p ≠ [] ∧ s ≠ [] ∧
      cs = p ++ c.size :: s ∧ c.start = count p := by
  cases cs with
  | nil => simp [blockRecords] at h
  | cons m ms =>
    obtain ⟨hb,p,s,he,ha⟩ := member_odd h
    have hn : ms ≠ [] := by
      intro e
      subst ms
      simp at he
    have he' := List.dropLast_concat_getLast hn
    rw [he] at he'
    refine ⟨hb,m::p,s++[ms.getLast hn],by simp,by simp,?_,ha⟩
    simpa only [List.append_assoc,List.cons_append] using congrArg (List.cons m) he'.symm

/-- Integer index range for the actual record in the retained layout,
with the nonempty edge runs needed for bracketing. -/
theorem member_layout {f : ℕ → List ℕ} {i m : ℕ} {c : Cluster}
    (h : c ∈ records i (makeLayout f i m)) :
    i ≤ c.block ∧ c.block < i+m ∧ ∃ p s : List ℕ, p ≠ [] ∧ s ≠ [] ∧
      f c.block = p ++ c.size :: s ∧ c.start = count p := by
  induction m generalizing i with
  | zero => simp [makeLayout,records] at h
  | succ m ih =>
    change c ∈ blockRecords i (f i) ++ records (i+1) (makeLayout f (i+1) m) at h
    rcases List.mem_append.mp h with h|h
    · obtain ⟨hb,hp⟩ := member_block h
      exact ⟨by omega,by omega,hb ▸ hp⟩
    · obtain ⟨hl,hr,hp⟩ := ih h
      exact ⟨by omega,by omega,hp⟩

theorem run_cut {x : ℕ → ℝ} {τ : ℝ} (lo : ℕ) (p : List ℕ) (m : ℕ) (s : List ℕ)
    (hp : p ≠ []) (h : Runs x τ lo (p++m::s)) :
    τ < |x (lo+count p-1)-x (lo+count p)| := by
  induction p generalizing lo with
  | nil => contradiction
  | cons c cs ih =>
    obtain ⟨_,_,hnext,htail⟩ := h
    cases cs with
    | nil => simpa [count,sumList] using hnext (by simp)
    | cons n ns =>
      have H := ih (lo+c) (by simp) htail
      simpa [count,sumList,Nat.add_assoc] using H

theorem count_pos_of_runs {x : ℕ → ℝ} {τ : ℝ} (lo : ℕ) (p : List ℕ)
    (hp : p ≠ []) (h : Runs x τ lo p) : 0 < count p := by
  cases p with
  | nil => contradiction
  | cons m ms =>
    have hh := h.1
    change 0 < m+count ms
    omega

theorem runs_drop_prefix {x : ℕ → ℝ} {τ : ℝ} (lo : ℕ) (p s : List ℕ)
    (h : Runs x τ lo (p++s)) : Runs x τ (lo+count p) s := by
  induction p generalizing lo with
  | nil => simpa [count,sumList] using h
  | cons m ms ih =>
    have z := ih (lo+m) h.2.2.2
    simpa [count,sumList,Nat.add_assoc] using z

theorem count_prefix_pos {x : ℕ → ℝ} {τ : ℝ} (lo : ℕ) (p s : List ℕ)
    (hp : p ≠ []) (h : Runs x τ lo (p++s)) : 0 < count p := by
  cases p with
  | nil => contradiction
  | cons m ms =>
    have hh := h.1
    change 0 < m+count ms
    omega

theorem valid_tag {f : ℕ → List ℕ} {x : ℕ → ℕ → ℝ} {τ : ℝ} {m : ℕ}
    (hs : ∀ b, Runs (x b) τ 0 (f b)) (t : Fin (internal (makeLayout f 0 m))) :
    let c := tag (makeLayout f 0 m) t
    c.block < m ∧ 0<c.start ∧ 0<c.size ∧ c.start+c.size < count (f c.block) ∧
    τ < |x c.block (c.start-1)-x c.block c.start| ∧
    τ < |x c.block (c.start+c.size-1)-x c.block (c.start+c.size)| := by
  let c := tag (makeLayout f 0 m) t
  have cm : c ∈ records 0 (makeLayout f 0 m) := List.get_mem _ _
  obtain ⟨_,hb,p,s,hp,hn,he,hstart⟩ := member_layout cm
  have h := hs c.block
  rw [he] at h
  have h1 := run_cut 0 p c.size s hp h
  have hm := runs_drop_prefix 0 p (c.size::s) h
  have h₂ := count_prefix_pos 0 p _ hp h
  have h₃ := count_pos_of_runs (0+count p+c.size) s hn hm.2.2.2
  have hp' : count (f c.block) = count p + (c.size + count s) := by rw [he,count_append]; rfl
  have h4 := hm.2.2.1 hn
  change c.block < m ∧ 0<c.start ∧ 0<c.size ∧ c.start+c.size < count (f c.block) ∧
    τ < |x c.block (c.start-1)-x c.block c.start| ∧
    τ < |x c.block (c.start+c.size-1)-x c.block (c.start+c.size)|
  refine ⟨by omega,by omega,hm.1,by omega,?_,?_⟩
  · simpa [hstart] using h1
  · simpa [hstart] using h4


def Before (c d : Cluster) := c.block < d.block ∨
  (c.block = d.block ∧ c.start+c.size ≤ d.start)

theorem odd_ordered (b lo : ℕ) (cs : List ℕ) : (oddRecords b lo cs).Pairwise Before := by
  induction cs generalizing lo with
  | nil => simp [oddRecords]
  | cons m ms ih =>
    simp only [oddRecords]
    split_ifs with h
    · apply List.pairwise_cons.mpr
      refine ⟨?_,ih _⟩
      intro c hc
      obtain ⟨hblock,p,_,_,hstart⟩ := member_odd hc
      exact Or.inr ⟨hblock.symm,by change lo+m ≤ c.start; omega⟩
    · exact ih _

theorem block_ordered (b : ℕ) (cs : List ℕ) : (blockRecords b cs).Pairwise Before := by
  cases cs with
  | nil => simp [blockRecords]
  | cons m ms => exact odd_ordered _ _ _

theorem layout_ordered (f : ℕ → List ℕ) (i m : ℕ) :
    (records i (makeLayout f i m)).Pairwise Before := by
  induction m generalizing i with
  | zero => simp [records,makeLayout]
  | succ m ih =>
    change (blockRecords i (f i) ++ records (i+1) (makeLayout f (i+1) m)).Pairwise Before
    rw [List.pairwise_append]
    refine ⟨block_ordered _ _,ih _,?_⟩
    intro c hc d hd
    have hc' := (member_block hc).1
    have hd' := (member_layout hd).1
    exact Or.inl (by omega)

theorem tag_order {f : ℕ → List ℕ} {m : ℕ}
    {i j : Fin (internal (makeLayout f 0 m))} (h : i<j) :
    Before (tag (makeLayout f 0 m) i) (tag (makeLayout f 0 m) j) := by
  apply (layout_ordered f 0 m).rel_getElem_of_lt
  exact h

end W4Clusters
