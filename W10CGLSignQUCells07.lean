module

public import W10CGLData
public import W8BernsteinCheck

public section

namespace W10CGL.CellsQU
open W8Bernstein
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
theorem leaf35 : positiveCoeffs (transform 52 56 1 1 QUCoeffs).1 = true := by decide +kernel
theorem leaf36 : positiveCoeffs (transform 56 64 1 1 QUCoeffs).1 = true := by decide +kernel
theorem leaf37 : positiveCoeffs (transform 64 66 1 1 QUCoeffs).1 = true := by decide +kernel
theorem leaf38 : positiveCoeffs (transform 66 68 1 1 QUCoeffs).1 = true := by decide +kernel
theorem leaf39 : positiveCoeffs (transform 68 72 1 1 QUCoeffs).1 = true := by decide +kernel
end W10CGL.CellsQU
