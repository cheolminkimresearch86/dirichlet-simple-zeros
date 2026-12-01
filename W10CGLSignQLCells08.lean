module

public import W10CGLData
public import W8BernsteinCheck

public section

namespace W10CGL.CellsQL
open W8Bernstein
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
theorem leaf40 : positiveCoeffs (transform 72 76 1 1 QLCoeffs).1 = true := by decide +kernel
theorem leaf41 : positiveCoeffs (transform 76 78 1 1 QLCoeffs).1 = true := by decide +kernel
theorem leaf42 : positiveCoeffs (transform 78 80 1 1 QLCoeffs).1 = true := by decide +kernel
theorem leaf43 : positiveCoeffs (transform 80 96 1 1 QLCoeffs).1 = true := by decide +kernel
theorem leaf44 : positiveCoeffs (transform 96 112 1 1 QLCoeffs).1 = true := by decide +kernel
end W10CGL.CellsQL
