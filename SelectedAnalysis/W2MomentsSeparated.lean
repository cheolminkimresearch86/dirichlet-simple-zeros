module

public import SelectedAnalysis.W2MomentsConstant
public import SelectedAnalysis.W2ShortDerivative

@[expose] public section

noncomputable section
open scoped BigOperators Topology
open W2Mean Filter
namespace W2Moments

def wave {ι : Type*} [Fintype ι] (c : ι → ℂ) (w : ι → ℝ) (t : ℝ) :=
  ∑ i, c i * osc (w i) t

theorem wave_mul {ι κ : Type*} [Fintype ι] [Fintype κ]
    (c : ι → ℂ) (w : ι → ℝ) (b : κ → ℂ) (z : κ → ℝ) (t : ℝ) :
    wave c w t * wave b z t = wave (fun ij : ι × κ => c ij.1 * b ij.2)
      (fun ij => w ij.1 + z ij.2) t := by
  unfold wave
  rw [Fintype.sum_mul_sum,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [← osc_mul]; ring

theorem wave_prod {ι κ : Type*} [DecidableEq ι] [Fintype ι] [Fintype κ]
    (c : ι → κ → ℂ) (w : ι → κ → ℝ) (t : ℝ) :
    (∏ i, wave (c i) (w i) t) = wave (fun u : ι → κ => ∏ i, c i (u i))
      (fun u => ∑ i, w i (u i)) t := by
  unfold wave
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro u _
  rw [Finset.prod_mul_distrib]
  congr 1
  generalize (Finset.univ : Finset ι) = s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    simp only [Finset.prod_insert hx, Finset.sum_insert hx, ih, osc_mul]

def sc {N : ℕ} (c : Fin N → ℂ) (p : Fin N × Bool) : ℂ :=
  (if p.2 then c p.1 else star (c p.1)) / 2

def sf {N : ℕ} (p : Fin N × Bool) : ℝ := if p.2 then -freq p.1 else freq p.1

theorem real_wave {N : ℕ} (c : Fin N → ℂ) (t : ℝ) :
    ((dp c t).re : ℂ) = wave (sc c) sf t := by
  rw [Complex.re_eq_add_conj]
  unfold wave dp
  simp only [Fintype.sum_prod_type,Fintype.sum_bool,sc,sf,Bool.false_eq_true,if_false,if_true,
    map_sum, map_mul,Finset.sum_add_distrib,← Finset.sum_div]
  simp only [← Complex.star_def,osc_star,neg_neg]
  rw [add_div]
  apply congrArg₂ (·+·)
  · rw [Finset.sum_div]; apply Finset.sum_congr rfl; intro i _; ring
  · rw [Finset.sum_div]; apply Finset.sum_congr rfl; intro i _; ring

theorem sc_mass {N : ℕ} (c : Fin N → ℂ) :
    (∑ u, ‖sc c u‖) = ∑ i, ‖c i‖ := by
  simp only [Fintype.sum_prod_type,Fintype.sum_bool,sc,Bool.false_eq_true,if_false,if_true,
    norm_div,norm_star,Complex.norm_ofNat]
  apply Finset.sum_congr rfl; intro i _; ring

theorem prod_mass {ι κ : Type*} [DecidableEq ι] [Fintype ι] [Fintype κ] (c : ι → κ → ℂ) :
    (∑ u : ι → κ, ‖∏ i, c i (u i)‖) = ∏ i, ∑ j, ‖c i j‖ := by
  rw [Fintype.prod_sum]; simp only [norm_prod]

theorem mul_mass {ι κ : Type*} [Fintype ι] [Fintype κ] (c : ι → ℂ) (d : κ → ℂ) :
    (∑ p : ι × κ, ‖c p.1 * d p.2‖) = (∑ i, ‖c i‖) * (∑ j, ‖d j‖) := by
  simp only [norm_mul,Fintype.sum_prod_type,Fintype.sum_mul_sum]

/-- Uniform scalar integral bound for every real-part short monomial times k long
unconjugated factors. The phase of each nonzero long term is at least g. -/
theorem mixed_one_sided {r k N M : ℕ} (c : Fin r → Fin N → ℂ) (b : Fin M → ℂ)
    (S H y g : ℝ) (hH : 0 < H) (hy : 0 ≤ y)
    (short : ∀ i : Fin N, freq i ≤ y)
    (long : ∀ i, b i ≠ 0 → g ≤ freq i) (sep : 1 ≤ (k:ℝ)*g - (r:ℝ)*y) :
    ‖avg S H (fun t => (∏ i, ((dp (c i) t).re : ℂ)) * (dp b t)^k)‖ ≤
      (2/H) * (∏ i, ∑ j, ‖c i j‖) * (∑ i, ‖b i‖)^k := by
  classical
  let A := fun u : Fin r → Fin N × Bool => ∏ i, sc (c i) (u i)
  let w := fun u : Fin r → Fin N × Bool => ∑ i, sf (u i)
  let L := fun v : Fin k → Fin M => ∏ i, b (v i)
  let z := fun v : Fin k → Fin M => ∑ i, -freq (v i)
  have ex (t : ℝ) : (∏ i, ((dp (c i) t).re : ℂ)) * (dp b t)^k =
      wave (fun uv : (Fin r → Fin N × Bool) × (Fin k → Fin M) => A uv.1 * L uv.2) (fun uv => w uv.1 + z uv.2) t := by
    simp_rw [real_wave]
    rw [wave_prod]
    rw [show (dp b t)^k = ∏ _i : Fin k, wave b (fun i => -freq i) t by simp [dp,wave]]
    rw [wave_prod,wave_mul]
  have hz := waves_bound Finset.univ
    (fun uv : (Fin r → Fin N × Bool) × (Fin k → Fin M) => A uv.1 * L uv.2)
    (fun uv => w uv.1 + z uv.2) S H hH (by
      rintro ⟨u,v⟩ _ hn
      have hb : ∀ j, b (v j) ≠ 0 := by
        intro j hj
        apply hn
        have : L v = 0 := Finset.prod_eq_zero (Finset.mem_univ j) hj
        simp [this]
      have h1 : w u ≤ (r:ℝ)*y := by
        calc _ ≤ ∑ _i : Fin r, y := by
               apply Finset.sum_le_sum; intro i _
               have h := short (u i).1
               have hn' : 0 ≤ freq (u i).1 := Real.log_nonneg (by have h0 : (0:ℝ) ≤ (u i).1.val := Nat.cast_nonneg _; linarith)
               unfold sf
               split <;> linarith
             _ = _ := by simp
      have h2 : z v ≤ -(k:ℝ)*g := by
        calc _ ≤ ∑ _i : Fin k, -g := Finset.sum_le_sum fun i _ => neg_le_neg (long _ (hb i))
             _ = _ := by simp
      exact le_trans (by linarith : 1 ≤ -(w u + z v)) (neg_le_abs _))
  simp_rw [ex]
  calc _ ≤ _ := hz
       _ = _ := by rw [mul_mass,prod_mass,prod_mass]; simp only [sc_mass,Finset.prod_const,
           Finset.card_univ,Fintype.card_fin]; ring

end W2Moments
