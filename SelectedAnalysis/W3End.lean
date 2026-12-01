module

public import SelectedAnalysis.W2LayoutCost
public import SelectedAnalysis.W2FixedStrip

public section

noncomputable section
open Set Filter Topology W2Blocks W2Denominator W2CosineCost W2LayoutCost
open SelectedEnergy.Finite SelectedEnergy.Analytic

namespace W3End
variable {q J : ℕ} [NeZero q]

/-- The ordered pair energy on exactly this layout contains one unit diagonal
entry for each occurrence, including coincident ordinates. -/
theorem count_le_energy {d : Family q J} {T : ℝ} {K : ℝ → ℝ}
    (w : Window d T K) (h0 : K 0 = 1) (hn : ∀ t, 0 ≤ K t) :
    (n w.bs : ℝ) ≤ pairEnergy w := by
  let x := fun b i => W2Coeff.cT T * w.ord b i
  have adm := SelectedEnergy.RealTransfer.admissible_of_gaps x K (tau T) 0 h0
    (fun t _ => hn t) w.bs 0 w.small
  simpa [pairEnergy,x] using
    SelectedEnergy.RealTransfer.selected_energy _ 0 w.bs 0 (fun _ _ _ => hn _) adm

/-- Uniform over all admissible windows at the same height. Thus the
witness may depend on T and on the precision requested for A7 and A8. -/
theorem matching_from_pair_upper {d : Family q J} {K : ℝ → ℝ} (h0 : K 0 = 1)
    (hn : ∀ t, 0 ≤ K t) (hc : Continuous K) (C ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, ∀ w : Window d T K, pairEnergy w ≤ C * scale T →
      2*(P w.bs : ℝ)*kernelErr K (tau T) ≤ ε*scale T := by
  have hlim : Tendsto (fun T => C * kernelErr K (tau T)) atTop (𝓝 0) := by
    simpa using (err_tendsto hc h0).const_mul C
  filter_upwards [scale_eventually_pos, tau_nonneg_eventually,
    hlim.eventually_lt_const hε] with T hs ht he
  intro w hE
  have hp : 2*(P w.bs : ℝ) ≤ (n w.bs : ℝ) := by exact_mod_cast paired_le w.bs
  calc _ ≤ (C*scale T)*kernelErr K (tau T) :=
          mul_le_mul_of_nonneg_right ((hp.trans (count_le_energy w h0 hn)).trans hE) (err_nonneg hc ht)
       _ = (C*kernelErr K (tau T))*scale T := by ring
       _ ≤ ε*scale T := mul_le_mul_of_nonneg_right he.le hs.le

/-- Every tagged occurrence at height above the strip cutoff belongs to that strip.
All remaining tags on the target window are counted at a single fixed height. -/
theorem strip_count_le_add (d : Family q J) {s t : ℝ} (hstrip : FixedStrip d s t) (l r : ℝ) :
    ∃ M : ℕ, ∀ H : ℝ, wholeCount d l r H ≤ wholeCount d s t H + M := by
  obtain ⟨_, _, H₀, hst⟩ := hstrip
  refine ⟨wholeCount d l r H₀, ?_⟩
  intro H
  have sub : occurrences d l r H ⊆ occurrences d s t H ∪ occurrences d l r H₀ := by
    rintro ⟨z,i⟩ ⟨hl,hr,hpos,hH,hz,hi⟩
    by_cases hh : H₀ < z.im
    · exact Or.inl ⟨(hst z hh hz).1,(hst z hh hz).2,hpos,hH,hz,hi⟩
    · exact Or.inr ⟨hl,hr,hpos,le_of_not_gt hh,hz,hi⟩
  exact (Set.ncard_le_ncard sub ((finite_window_data d s t H).1.union
    (finite_window_data d l r H₀).1)).trans (Set.ncard_union_le _ _)

/-- One upper estimate for the true combination in one containing strip
controls the denominator in every fixed target strip, with no uniformity
in its endpoints assumed. -/
theorem upper_transfer (d : Family q J) {s t : ℝ} (hs : FixedStrip d s t)
    (hupper : ∀ z>1, ∀ᶠ H : ℝ in atTop, (wholeCount d s t H:ℝ)/scale H < z)
    (l r : ℝ) : ∀ z>1, ∀ᶠ H : ℝ in atTop, (wholeCount d l r H:ℝ)/scale H < z := by
  obtain ⟨M,hM⟩ := strip_count_le_add d hs l r
  have hscale : Tendsto scale atTop atTop :=
    (tendsto_id.atTop_mul_atTop₀ Real.tendsto_log_atTop).atTop_div_const (by positivity)
  intro z hz
  let y := (z+1)/2
  have hy : 1 < y := by dsimp [y]; linarith
  have hyz : 0 < z-y := by dsimp [y]; linarith
  filter_upwards [hupper y hy, (hscale.const_div_atTop (M:ℝ)).eventually_lt_const hyz,
    scale_eventually_pos] with H h1 h2 hS
  have h3 : (wholeCount d l r H : ℝ) ≤ wholeCount d s t H + (M : ℝ) := by
    exact_mod_cast hM H
  have h4 := div_le_div_of_nonneg_right h3 hS.le
  rw [add_div] at h4
  linarith

/-- Conditional endpoint, showing each outstanding V3-specific window
estimate openly. The same geometric and multiplicity witness supplies all
three costs. The denominator premise is for the combination in one strip. -/
theorem original_of_layouts_one_strip
    (supply : ∀ (q J : ℕ) [NeZero q] (d : Family q J), ComponentGRH d →
      ∀ a ∈ Ioo (0:ℝ) 1, ∃ K : ℝ → ℝ, K 0=1 ∧ (∀t, 0≤K t) ∧ Continuous K ∧
        ∀ ε>0, ∀ᶠ T : ℝ in atTop, ∃ w : Window d T K,
          (1-ε)*scale T ≤ (n w.bs:ℝ) ∧ pairEnergy w ≤ (A a+B a+ε)*scale T ∧
          (w.bs.length:ℝ) ≤ ε*scale T)
    (upper : ∀ (q J : ℕ) [NeZero q] (d : Family q J), ComponentGRH d →
      ∃ s t : ℝ, FixedStrip d s t ∧
        ∀ z>1, ∀ᶠ H : ℝ in atTop, (wholeCount d s t H:ℝ)/scale H < z) :
    OriginalV3 := by
  intro q J inst d hgrh
  obtain ⟨s,t,hs,hu⟩ := upper q J d hgrh
  refine ⟨order_finite d, W2FixedStrip.fixed_strip d, ?_⟩
  intro l r hstrip
  refine ⟨finite_window_data d l r, ?_⟩
  apply family_from_layouts d l r hstrip.1 hstrip.2.1 _ (upper_transfer d hs hu l r)
  intro a ha
  obtain ⟨K,h0,hn,hc,h⟩ := supply q J d hgrh a ha
  refine ⟨K,h0,hn,hc,?_⟩
  intro ε hε
  filter_upwards [h ε hε,matching_from_pair_upper (d:=d) h0 hn hc (A a+B a+ε) ε hε]
    with T hw herr
  obtain ⟨w,hcount,hpair,hlen⟩ := hw
  exact ⟨w,hcount,hpair,hlen,herr w hpair⟩

#print axioms count_le_energy
#print axioms matching_from_pair_upper
#print axioms strip_count_le_add
#print axioms upper_transfer
#print axioms original_of_layouts_one_strip
end W3End
