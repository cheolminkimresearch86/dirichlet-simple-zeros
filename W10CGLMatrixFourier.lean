module

public import W10CGLGramFourier

@[expose] public section

noncomputable section
open Real W8Bernstein FourierTransform
open scoped FourierTransform Real
namespace W10CGL
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

/-- Polynomial coefficients of the quadratic form computed from the original integer matrix rows
and the scaled Laguerre vectors. -/
def matrixGramCoeffs : List Int :=
  (List.zipWith (fun v m => pcMul v (rowCombination m lag)) lag matrix).foldr pcAdd []

theorem originalMatrix_to_gram : matrixGramCoeffs = gramCoeffs := by
  change [pcMul lagRow0 (rowCombination matrixRow0 lag),
    pcMul lagRow1 (rowCombination matrixRow1 lag),
    pcMul lagRow2 (rowCombination matrixRow2 lag),
    pcMul lagRow3 (rowCombination matrixRow3 lag),
    pcMul lagRow4 (rowCombination matrixRow4 lag),
    pcMul lagRow5 (rowCombination matrixRow5 lag),
    pcMul lagRow6 (rowCombination matrixRow6 lag),
    pcMul lagRow7 (rowCombination matrixRow7 lag),
    pcMul lagRow8 (rowCombination matrixRow8 lag),
    pcMul lagRow9 (rowCombination matrixRow9 lag),
    pcMul lagRow10 (rowCombination matrixRow10 lag),
    pcMul lagRow11 (rowCombination matrixRow11 lag),
    pcMul lagRow12 (rowCombination matrixRow12 lag),
    pcMul lagRow13 (rowCombination matrixRow13 lag),
    pcMul lagRow14 (rowCombination matrixRow14 lag),
    pcMul lagRow15 (rowCombination matrixRow15 lag),
    pcMul lagRow16 (rowCombination matrixRow16 lag),
    pcMul lagRow17 (rowCombination matrixRow17 lag),
    pcMul lagRow18 (rowCombination matrixRow18 lag),
    pcMul lagRow19 (rowCombination matrixRow19 lag),
    pcMul lagRow20 (rowCombination matrixRow20 lag),
    pcMul lagRow21 (rowCombination matrixRow21 lag),
    pcMul lagRow22 (rowCombination matrixRow22 lag),
    pcMul lagRow23 (rowCombination matrixRow23 lag),
    pcMul lagRow24 (rowCombination matrixRow24 lag),
    pcMul lagRow25 (rowCombination matrixRow25 lag),
    pcMul lagRow26 (rowCombination matrixRow26 lag),
    pcMul lagRow27 (rowCombination matrixRow27 lag),
    pcMul lagRow28 (rowCombination matrixRow28 lag),
    pcMul lagRow29 (rowCombination matrixRow29 lag),
    pcMul lagRow30 (rowCombination matrixRow30 lag),
    pcMul lagRow31 (rowCombination matrixRow31 lag),
    pcMul lagRow32 (rowCombination matrixRow32 lag),
    pcMul lagRow33 (rowCombination matrixRow33 lag),
    pcMul lagRow34 (rowCombination matrixRow34 lag),
    pcMul lagRow35 (rowCombination matrixRow35 lag),
    pcMul lagRow36 (rowCombination matrixRow36 lag),
    pcMul lagRow37 (rowCombination matrixRow37 lag),
    pcMul lagRow38 (rowCombination matrixRow38 lag),
    pcMul lagRow39 (rowCombination matrixRow39 lag),
    pcMul lagRow40 (rowCombination matrixRow40 lag)].foldr pcAdd [] = gramCoeffs
  rw [gramRow0_check,gramRow1_check,gramRow2_check,gramRow3_check,gramRow4_check,gramRow5_check,gramRow6_check,gramRow7_check,gramRow8_check,gramRow9_check,gramRow10_check,gramRow11_check,gramRow12_check,gramRow13_check,gramRow14_check,gramRow15_check,gramRow16_check,gramRow17_check,gramRow18_check,gramRow19_check,gramRow20_check,gramRow21_check,gramRow22_check,gramRow23_check,gramRow24_check,gramRow25_check,gramRow26_check,gramRow27_check,gramRow28_check,gramRow29_check,gramRow30_check,gramRow31_check,gramRow32_check,gramRow33_check,gramRow34_check,gramRow35_check,gramRow36_check,gramRow37_check,gramRow38_check,gramRow39_check,gramRow40_check]
  exact gram_sum

def matrixPrimal (x : ℝ) : ℂ :=
  ((cutoff - π*x^2) * (eval matrixGramCoeffs (π*x^2) / ((matrixDen*lagDen^2 : ℕ) : ℝ)) * exp (-π*x^2) : ℝ)

theorem fourier_originalMatrix : 𝓕 matrixPrimal = dual := by
  have eq : matrixPrimal = gramPrimal := by
    funext x
    simp only [matrixPrimal,gramPrimal,gramPoly,originalMatrix_to_gram]
  rw [eq,fourier_gramPrimal]

end W10CGL
