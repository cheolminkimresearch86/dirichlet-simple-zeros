module

public import SelectedAnalysis.V3Finite
public import SelectedAnalysis.W2Scales
public import SelectedAnalysis.W2Coefficients

@[expose] public section

/-! The modulus paid by a matched pair in the retained blocks. The cutoff is
in normalized ordinates and the bracket endpoints remain physical ordinates. -/
noncomputable section
namespace W2Blocks
open Set Real Filter Topology SelectedEnergy.Finite SelectedEnergy.Analytic
open SelectedAnalysis SelectedAnalysis.V3Finite

def tau (T : ℝ) := W2Scales.W T ^ (-(1/4 : ℝ))
def kernelErr (k : ℝ → ℝ) (t : ℝ) :=
  sSup ((fun u : ℝ => |1-k u|) '' Icc (-t) t)

private theorem err_bounded {k : ℝ → ℝ} (hc : Continuous k) (t : ℝ) :
    BddAbove ((fun u : ℝ => |1-k u|) '' Icc (-t) t) :=
  isCompact_Icc.bddAbove_image ((continuous_const.sub hc).abs.continuousOn)

theorem err_ge {k : ℝ → ℝ} (hc : Continuous k) {t u : ℝ} (hu : |u| ≤ t) :
    |1-k u| ≤ kernelErr k t :=
  le_csSup (err_bounded hc t) ⟨u,abs_le.mp hu,rfl⟩

theorem err_nonneg {k : ℝ → ℝ} (hc : Continuous k) {t : ℝ} (ht : 0≤t) :
    0 ≤ kernelErr k t :=
  (abs_nonneg _).trans (err_ge hc (u:=0) (by simpa using ht))

theorem short_credit {k : ℝ → ℝ} (hc : Continuous k) {t u : ℝ} (hu : |u| ≤ t) :
    1 - kernelErr k t ≤ k u := by
  linarith [le_abs_self (1-k u), err_ge hc hu]

theorem tau_tendsto : Tendsto tau atTop (𝓝 0) :=
  (tendsto_rpow_neg_atTop (by norm_num : 0<(1/4:ℝ))).comp W2Scales.W_atTop

theorem tau_nonneg_eventually : ∀ᶠ T : ℝ in atTop, 0≤tau T :=
  (W2Scales.W_atTop.eventually_ge_atTop 0).mono fun _ h => Real.rpow_nonneg h _

theorem err_tendsto {k : ℝ → ℝ} (hc : Continuous k) (h0 : k 0=1) :
    Tendsto (fun T => kernelErr k (tau T)) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro e he
  obtain ⟨δ,hδ,hclose⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x:=0)) (e/2) (half_pos he)
  filter_upwards [tau_nonneg_eventually,tau_tendsto.eventually_lt_const hδ] with T ht ht'
  have hmem : (0:ℝ) ∈ Icc (-(tau T)) (tau T) := ⟨neg_nonpos.mpr ht,ht⟩
  have hs : kernelErr k (tau T) ≤ e/2 := by
    unfold kernelErr
    apply csSup_le ((Set.nonempty_of_mem hmem).image _)
    rintro _ ⟨u,hu,rfl⟩
    have near : dist u 0 < δ := by simpa [Real.dist_eq] using (abs_le.mpr hu).trans_lt ht'
    simpa [Real.dist_eq,h0,abs_sub_comm] using (hclose near).le
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (err_nonneg hc ht)]
  linarith

theorem paired_le (bs : Layout) : 2 * P bs ≤ n bs := by
  induction bs with
  | nil => exact Nat.le_refl 0
  | cons cs bs ih =>
    have h := count_split cs
    change 2*(pairs cs + P bs) ≤ count cs + n bs
    omega

/-- A global O(V) occurrence bound suffices for the normalized matching
error, even when the retained layouts change with height. -/
theorem normalized_matching_error {k : ℝ → ℝ} (hc : Continuous k) (h0 : k 0=1)
    (bs : ℝ → Layout) (V : ℝ → ℝ) (hV : ∀ᶠ T in atTop, 0 < V T)
    {C : ℝ} (hn : ∀ᶠ T in atTop, (n (bs T) : ℝ) ≤ C * V T) :
    Tendsto (fun T => 2*(P (bs T):ℝ)*kernelErr k (tau T)/V T) atTop (𝓝 0) := by
  have hlim : Tendsto (fun T => C*kernelErr k (tau T)) atTop (𝓝 0) := by
    simpa using (err_tendsto hc h0).const_mul C
  apply squeeze_zero' _ _ hlim
  · filter_upwards [hV, tau_nonneg_eventually] with T hpos ht
    apply div_nonneg _ hpos.le
    exact mul_nonneg (by positivity) (err_nonneg hc ht)
  · filter_upwards [hV,hn,tau_nonneg_eventually] with T hpos hbound ht
    apply (div_le_iff₀ hpos).mpr
    have hpair : 2*(P (bs T):ℝ) ≤ (n (bs T) : ℝ) := by exact_mod_cast paired_le (bs T)
    calc _ ≤ (C*V T)*kernelErr k (tau T) :=
        mul_le_mul_of_nonneg_right (hpair.trans hbound) (err_nonneg hc ht)
         _ = _ := by ring

/-- Original finite family theorem at actual dyadic endpoints, actual scale and exact modulus.
     The bracket data, sign witnesses and actual multiplicity enumeration are explicit inputs. -/
theorem dyadic_family_transfer {q J : ℕ} [NeZero q] (d : Family q J) (T : ℝ) (hT : 0≤T)
    (bs : Layout) (ord : ℕ → ℕ → ℝ) (winner : ℕ → Fin J)
    (k : ℝ → ℝ) (hz : k 0=1) (hn : ∀ t, 0≤k t)
    (hc : Continuous k)
    (small : SelectedEnergy.RealTransfer.gaps (fun b r => W2Coeff.cT T * ord b r) (tau T) 0 bs)
    (A : ℝ → ℂ) (hA : ∀ t, AnalyticAt ℝ A t) (hAn : ∀ t, A t≠0)
    (realPhase : ∀ t, ((realForm A (familySum d) t : ℝ):ℂ) = A t * familySum d (crit t))
    (a b : Fin (internal bs) → ℝ) (hab : ∀ i, a i < b i)
    (range : ∀ i, T≤a i ∧ b i≤2*T)
    (sep : Pairwise fun i j => Disjoint (Ioo (a i) (b i)) (Ioo (a j) (b j)))
    (listed : ∀ i, ∀ z ∈ clusterZeros bs ord i, z ∈ Ioo (a i) (b i))
    (complete : ∀ i t, t ∈ Ioo (a i) (b i) →
      (form_analytic _ _ t (hA t) (component_analytic d (winner (tag bs i).block) _)).order =
        (CarrierParity.multiplicity t (clusterZeros bs ord i) : ℕ∞))
    (dom : ∀ i, ∀ t ∈ ({a i,b i} : Set ℝ),
      |realForm A (familySum d) t - carrier d A winner bs i t| < |carrier d A winner bs i t|) :
    2*(n bs:ℝ) - SelectedEnergy.RealTransfer.energy
      (fun b i j => k (W2Coeff.cT T * ord b i - W2Coeff.cT T * ord b j)) 0 bs -
      2*(bs.length:ℝ) - 2*(P bs:ℝ)*kernelErr k (tau T) ≤ (oddCount d (2*T):ℝ) - (oddCount d T:ℝ) := by
  exact family_window_transfer d T (2*T) hT (by linarith) bs ord (W2Coeff.cT T) winner k
    (tau T) (kernelErr k (tau T)) hz hn (fun _ ht => short_credit hc ht)
    small A hA hAn realPhase a b hab range sep listed complete dom

end W2Blocks
