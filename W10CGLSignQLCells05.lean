module

public import W10CGLData
public import W8BernsteinCheck

public section

namespace W10CGL.CellsQL
open W8Bernstein
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
theorem leaf25 : positiveCoeffs (transform 28 30 1 1 QLCoeffs).1 = true := by decide +kernel
theorem leaf26 : positiveCoeffs (transform 30 32 1 1 QLCoeffs).1 = true := by decide +kernel
theorem leaf27 : positiveCoeffs (transform 32 34 1 1 QLCoeffs).1 = true := by decide +kernel
theorem leaf28 : positiveCoeffs (transform 34 36 1 1 QLCoeffs).1 = true := by decide +kernel
theorem leaf29 : positiveCoeffs (transform 36 40 1 1 QLCoeffs).1 = true := by decide +kernel
end W10CGL.CellsQL
