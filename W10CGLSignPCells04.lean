module

public import W10CGLData
public import W8BernsteinCheck

public section

namespace W10CGL.CellsP
open W8Bernstein
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
theorem leaf20 : positiveCoeffs (transform 21 22 1 1 PCoeffs).1 = true := by decide +kernel
theorem leaf21 : positiveCoeffs (transform 22 23 1 1 PCoeffs).1 = true := by decide +kernel
theorem leaf22 : positiveCoeffs (transform 23 24 1 1 PCoeffs).1 = true := by decide +kernel
theorem leaf23 : positiveCoeffs (transform 24 25 1 1 PCoeffs).1 = true := by decide +kernel
theorem leaf24 : positiveCoeffs (transform 25 26 1 1 PCoeffs).1 = true := by decide +kernel
end W10CGL.CellsP
