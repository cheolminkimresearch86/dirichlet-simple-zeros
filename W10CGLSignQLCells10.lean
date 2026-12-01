module

public import W10CGLData
public import W8BernsteinCheck

public section

namespace W10CGL.CellsQL
open W8Bernstein
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
theorem leaf50 : positiveCoeffs (transform 144 152 1 1 QLCoeffs).1 = true := by decide +kernel
theorem leaf51 : positiveCoeffs (transform 152 160 1 1 QLCoeffs).1 = true := by decide +kernel
theorem leaf52 : positiveCoeffs (transform 160 192 1 1 QLCoeffs).1 = true := by decide +kernel
theorem leaf53 : positiveCoeffs (transform 192 256 1 1 QLCoeffs).1 = true := by decide +kernel
theorem leaf54 : positiveCoeffs (transform 256 512 1 1 QLCoeffs).1 = true := by decide +kernel
end W10CGL.CellsQL
