module

public import W10CGLData
public import W8BernsteinCheck

public section

namespace W10CGL.CellsP
open W8Bernstein
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
theorem leaf50 : positiveCoeffs (transform 88 90 1 1 PCoeffs).1 = true := by decide +kernel
theorem leaf51 : positiveCoeffs (transform 90 92 1 1 PCoeffs).1 = true := by decide +kernel
theorem leaf52 : positiveCoeffs (transform 92 96 1 1 PCoeffs).1 = true := by decide +kernel
theorem leaf53 : positiveCoeffs (transform 96 100 1 1 PCoeffs).1 = true := by decide +kernel
theorem leaf54 : positiveCoeffs (transform 100 102 1 1 PCoeffs).1 = true := by decide +kernel
end W10CGL.CellsP
