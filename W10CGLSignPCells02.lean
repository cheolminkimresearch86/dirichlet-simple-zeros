module

public import W10CGLData
public import W8BernsteinCheck

public section

namespace W10CGL.CellsP
open W8Bernstein
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
theorem leaf10 : positiveCoeffs (transform 20 21 2 2 PCoeffs).1 = true := by decide +kernel
theorem leaf11 : positiveCoeffs (transform 21 22 2 2 PCoeffs).1 = true := by decide +kernel
theorem leaf12 : positiveCoeffs (transform 11 12 1 1 PCoeffs).1 = true := by decide +kernel
theorem leaf13 : positiveCoeffs (transform 48 49 4 4 PCoeffs).1 = true := by decide +kernel
theorem leaf14 : positiveCoeffs (transform 49 50 4 4 PCoeffs).1 = true := by decide +kernel
end W10CGL.CellsP
