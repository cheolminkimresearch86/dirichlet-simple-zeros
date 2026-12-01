module

public import W10CGLData
public import W8BernsteinCheck

public section

namespace W10CGL.CellsQU
open W8Bernstein
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
theorem leaf20 : positiveCoeffs (transform 20 22 1 1 QUCoeffs).1 = true := by decide +kernel
theorem leaf21 : positiveCoeffs (transform 22 24 1 1 QUCoeffs).1 = true := by decide +kernel
theorem leaf22 : positiveCoeffs (transform 24 26 1 1 QUCoeffs).1 = true := by decide +kernel
theorem leaf23 : positiveCoeffs (transform 26 27 1 1 QUCoeffs).1 = true := by decide +kernel
theorem leaf24 : positiveCoeffs (transform 27 28 1 1 QUCoeffs).1 = true := by decide +kernel
end W10CGL.CellsQU
