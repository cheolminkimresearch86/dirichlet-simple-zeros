module

public import W10CGLData
public import W8BernsteinCheck

public section

namespace W10CGL.CellsP
open W8Bernstein
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
theorem leaf25 : positiveCoeffs (transform 26 28 1 1 PCoeffs).1 = true := by decide +kernel
theorem leaf26 : positiveCoeffs (transform 28 30 1 1 PCoeffs).1 = true := by decide +kernel
theorem leaf27 : positiveCoeffs (transform 30 32 1 1 PCoeffs).1 = true := by decide +kernel
theorem leaf28 : positiveCoeffs (transform 32 36 1 1 PCoeffs).1 = true := by decide +kernel
theorem leaf29 : positiveCoeffs (transform 36 37 1 1 PCoeffs).1 = true := by decide +kernel
end W10CGL.CellsP
