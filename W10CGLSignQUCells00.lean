module

public import W10CGLData
public import W8BernsteinCheck

public section

namespace W10CGL.CellsQU
open W8Bernstein
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
theorem leaf0 : positiveCoeffs (transform 0 2 1 1 QUCoeffs).1 = true := by decide +kernel
theorem leaf1 : positiveCoeffs (transform 2 3 1 1 QUCoeffs).1 = true := by decide +kernel
theorem leaf2 : positiveCoeffs (transform 12 13 4 4 QUCoeffs).1 = true := by decide +kernel
theorem leaf3 : positiveCoeffs (transform 26 27 8 8 QUCoeffs).1 = true := by decide +kernel
theorem leaf4 : positiveCoeffs (transform 108 109 32 32 QUCoeffs).1 = true := by decide +kernel
end W10CGL.CellsQU
