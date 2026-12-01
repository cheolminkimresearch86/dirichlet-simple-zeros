module

public import W10CGLData
public import W8BernsteinCheck

public section

namespace W10CGL.CellsQL
open W8Bernstein
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
theorem leaf45 : positiveCoeffs (transform 112 114 1 1 QLCoeffs).1 = true := by decide +kernel
theorem leaf46 : positiveCoeffs (transform 114 116 1 1 QLCoeffs).1 = true := by decide +kernel
theorem leaf47 : positiveCoeffs (transform 116 120 1 1 QLCoeffs).1 = true := by decide +kernel
theorem leaf48 : positiveCoeffs (transform 120 128 1 1 QLCoeffs).1 = true := by decide +kernel
theorem leaf49 : positiveCoeffs (transform 128 144 1 1 QLCoeffs).1 = true := by decide +kernel
end W10CGL.CellsQL
