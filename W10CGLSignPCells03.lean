module

public import W10CGLData
public import W8BernsteinCheck

public section

namespace W10CGL.CellsP
open W8Bernstein
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
theorem leaf15 : positiveCoeffs (transform 25 26 2 2 PCoeffs).1 = true := by decide +kernel
theorem leaf16 : positiveCoeffs (transform 13 14 1 1 PCoeffs).1 = true := by decide +kernel
theorem leaf17 : positiveCoeffs (transform 14 16 1 1 PCoeffs).1 = true := by decide +kernel
theorem leaf18 : positiveCoeffs (transform 16 20 1 1 PCoeffs).1 = true := by decide +kernel
theorem leaf19 : positiveCoeffs (transform 20 21 1 1 PCoeffs).1 = true := by decide +kernel
end W10CGL.CellsP
