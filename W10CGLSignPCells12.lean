module

public import W10CGLData
public import W8BernsteinCheck

public section

namespace W10CGL.CellsP
open W8Bernstein
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
theorem leaf60 : positiveCoeffs (transform 160 192 1 1 PCoeffs).1 = true := by decide +kernel
theorem leaf61 : positiveCoeffs (transform 192 256 1 1 PCoeffs).1 = true := by decide +kernel
theorem leaf62 : positiveCoeffs (transform 256 512 1 1 PCoeffs).1 = true := by decide +kernel
theorem leaf63 : positiveCoeffs (transform 512 1024 1 1 PCoeffs).1 = true := by decide +kernel
theorem tailCert : positiveCoeffs (transform 1024 1 1 0 PCoeffs).1 = true := by decide +kernel
end W10CGL.CellsP
