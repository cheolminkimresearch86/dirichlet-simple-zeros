module

public import W10CGLActualFourier

@[expose] public section

noncomputable section
open Real W8Bernstein FourierTransform
open scoped FourierTransform Real
namespace W10CGL

/-- Integer Gram numerator divided by the common denominator of the published primal matrix and basis. -/
def gramPoly (t : ℝ) := eval gramCoeffs t / ((matrixDen * lagDen^2 : ℕ) : ℝ)

theorem gramPoly_eq_P (t : ℝ) : gramPoly t = P t := by
  have h := congrArg (fun cs => eval cs t) gram_reduced
  change eval (scale (PDen : ℤ) gramCoeffs) t =
    eval (scale ((matrixDen*lagDen^2 : ℕ) : ℤ) PCoeffs) t at h
  simp only [eval_scale,Int.cast_natCast] at h
  unfold gramPoly P
  apply (div_eq_div_iff (by exact_mod_cast (show (matrixDen*lagDen^2 : ℕ) ≠ 0 by decide))
    (by exact_mod_cast (show PDen ≠ 0 by decide))).2
  linarith only [h]

def gramPrimal (x : ℝ) : ℂ := ((cutoff - π*x^2)*gramPoly (π*x^2)*exp (-π*x^2) : ℝ)

theorem fourier_gramPrimal : 𝓕 gramPrimal = dual := by
  have h : gramPrimal = primal := by funext x; simp only [gramPrimal,primal,gramPoly_eq_P]
  rw [h,actual_fourier]

end W10CGL
