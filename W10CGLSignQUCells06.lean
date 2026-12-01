module

public import W10CGLData
public import W8BernsteinCheck

public section

namespace W10CGL.CellsQU
open W8Bernstein
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
theorem leaf30 : positiveCoeffs (transform 40 44 1 1 QUCoeffs).1 = true := by decide +kernel
theorem leaf31 : positiveCoeffs (transform 44 46 1 1 QUCoeffs).1 = true := by decide +kernel
theorem leaf32 : positiveCoeffs (transform 46 48 1 1 QUCoeffs).1 = true := by decide +kernel
theorem leaf33 : positiveCoeffs (transform 48 50 1 1 QUCoeffs).1 = true := by decide +kernel
theorem leaf34 : positiveCoeffs (transform 50 52 1 1 QUCoeffs).1 = true := by decide +kernel
end W10CGL.CellsQU
