module

public import W10CGLData
public import W8BernsteinCheck

public section

namespace W10CGL.CellsQL
open W8Bernstein
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
theorem leaf5 : positiveCoeffs (transform 218 219 64 64 QLCoeffs).1 = true := by decide +kernel
theorem leaf6 : positiveCoeffs (transform 219 220 64 64 QLCoeffs).1 = true := by decide +kernel
theorem leaf7 : positiveCoeffs (transform 55 56 16 16 QLCoeffs).1 = true := by decide +kernel
theorem leaf8 : positiveCoeffs (transform 7 8 2 2 QLCoeffs).1 = true := by decide +kernel
theorem leaf9 : positiveCoeffs (transform 4 8 1 1 QLCoeffs).1 = true := by decide +kernel
end W10CGL.CellsQL
