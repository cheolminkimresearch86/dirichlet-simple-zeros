module

public import W10CGLData
public import W8BernsteinCheck

public section

namespace W10CGL.CellsP
open W8Bernstein
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
theorem leaf45 : positiveCoeffs (transform 64 68 1 1 PCoeffs).1 = true := by decide +kernel
theorem leaf46 : positiveCoeffs (transform 68 72 1 1 PCoeffs).1 = true := by decide +kernel
theorem leaf47 : positiveCoeffs (transform 72 76 1 1 PCoeffs).1 = true := by decide +kernel
theorem leaf48 : positiveCoeffs (transform 76 80 1 1 PCoeffs).1 = true := by decide +kernel
theorem leaf49 : positiveCoeffs (transform 80 88 1 1 PCoeffs).1 = true := by decide +kernel
end W10CGL.CellsP
