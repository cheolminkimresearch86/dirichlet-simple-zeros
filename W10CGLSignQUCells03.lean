module

public import W10CGLData
public import W8BernsteinCheck

public section

namespace W10CGL.CellsQU
open W8Bernstein
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
theorem leaf15 : positiveCoeffs (transform 52 53 4 4 QUCoeffs).1 = true := by decide +kernel
theorem leaf16 : positiveCoeffs (transform 53 54 4 4 QUCoeffs).1 = true := by decide +kernel
theorem leaf17 : positiveCoeffs (transform 27 28 2 2 QUCoeffs).1 = true := by decide +kernel
theorem leaf18 : positiveCoeffs (transform 14 16 1 1 QUCoeffs).1 = true := by decide +kernel
theorem leaf19 : positiveCoeffs (transform 16 20 1 1 QUCoeffs).1 = true := by decide +kernel
end W10CGL.CellsQU
