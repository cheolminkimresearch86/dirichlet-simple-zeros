module

public import W10CGLData
public import W8BernsteinCheck

public section

namespace W10CGL.CellsP
open W8Bernstein
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
theorem leaf35 : positiveCoeffs (transform 44 45 1 1 PCoeffs).1 = true := by decide +kernel
theorem leaf36 : positiveCoeffs (transform 45 46 1 1 PCoeffs).1 = true := by decide +kernel
theorem leaf37 : positiveCoeffs (transform 46 48 1 1 PCoeffs).1 = true := by decide +kernel
theorem leaf38 : positiveCoeffs (transform 48 49 1 1 PCoeffs).1 = true := by decide +kernel
theorem leaf39 : positiveCoeffs (transform 98 99 2 2 PCoeffs).1 = true := by decide +kernel
end W10CGL.CellsP
