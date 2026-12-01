module

public import W10CGLData
public import W8BernsteinCheck

public section

namespace W10CGL.CellsP
open W8Bernstein
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
theorem leaf55 : positiveCoeffs (transform 102 104 1 1 PCoeffs).1 = true := by decide +kernel
theorem leaf56 : positiveCoeffs (transform 104 108 1 1 PCoeffs).1 = true := by decide +kernel
theorem leaf57 : positiveCoeffs (transform 108 112 1 1 PCoeffs).1 = true := by decide +kernel
theorem leaf58 : positiveCoeffs (transform 112 128 1 1 PCoeffs).1 = true := by decide +kernel
theorem leaf59 : positiveCoeffs (transform 128 160 1 1 PCoeffs).1 = true := by decide +kernel
end W10CGL.CellsP
