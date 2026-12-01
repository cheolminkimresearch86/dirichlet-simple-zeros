module

public import W10CGLData
public import W8BernsteinCheck

public section

namespace W10CGL.CellsQU
open W8Bernstein
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
theorem leaf55 : positiveCoeffs (transform 512 1024 1 1 QUCoeffs).1 = true := by decide +kernel
theorem tailCert : positiveCoeffs (transform 1024 1 1 0 QUCoeffs).1 = true := by decide +kernel
end W10CGL.CellsQU
