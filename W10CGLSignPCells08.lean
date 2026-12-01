module

public import W10CGLData
public import W8BernsteinCheck

public section

namespace W10CGL.CellsP
open W8Bernstein
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
theorem leaf40 : positiveCoeffs (transform 99 100 2 2 PCoeffs).1 = true := by decide +kernel
theorem leaf41 : positiveCoeffs (transform 50 52 1 1 PCoeffs).1 = true := by decide +kernel
theorem leaf42 : positiveCoeffs (transform 52 56 1 1 PCoeffs).1 = true := by decide +kernel
theorem leaf43 : positiveCoeffs (transform 56 60 1 1 PCoeffs).1 = true := by decide +kernel
theorem leaf44 : positiveCoeffs (transform 60 64 1 1 PCoeffs).1 = true := by decide +kernel
end W10CGL.CellsP
