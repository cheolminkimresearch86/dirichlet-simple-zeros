module

public import W10CGLData
public import W8BernsteinCheck

public section

namespace W10CGL.CellsP
open W8Bernstein
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
theorem leaf0 : positiveCoeffs (transform 0 4 1 1 PCoeffs).1 = true := by decide +kernel
theorem leaf1 : positiveCoeffs (transform 4 6 1 1 PCoeffs).1 = true := by decide +kernel
theorem leaf2 : positiveCoeffs (transform 6 7 1 1 PCoeffs).1 = true := by decide +kernel
theorem leaf3 : positiveCoeffs (transform 28 29 4 4 PCoeffs).1 = true := by decide +kernel
theorem leaf4 : positiveCoeffs (transform 29 30 4 4 PCoeffs).1 = true := by decide +kernel
end W10CGL.CellsP
