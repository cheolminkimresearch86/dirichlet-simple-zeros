module

public import W10CGLData
public import W8BernsteinCheck

public section

namespace W10CGL.CellsQL
open W8Bernstein
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
theorem leaf10 : positiveCoeffs (transform 8 10 1 1 QLCoeffs).1 = true := by decide +kernel
theorem leaf11 : positiveCoeffs (transform 10 11 1 1 QLCoeffs).1 = true := by decide +kernel
theorem leaf12 : positiveCoeffs (transform 22 23 2 2 QLCoeffs).1 = true := by decide +kernel
theorem leaf13 : positiveCoeffs (transform 23 24 2 2 QLCoeffs).1 = true := by decide +kernel
theorem leaf14 : positiveCoeffs (transform 12 13 1 1 QLCoeffs).1 = true := by decide +kernel
end W10CGL.CellsQL
