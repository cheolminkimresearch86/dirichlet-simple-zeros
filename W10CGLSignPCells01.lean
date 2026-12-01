module

public import W10CGLData
public import W8BernsteinCheck

public section

namespace W10CGL.CellsP
open W8Bernstein
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
theorem leaf5 : positiveCoeffs (transform 15 16 2 2 PCoeffs).1 = true := by decide +kernel
theorem leaf6 : positiveCoeffs (transform 16 17 2 2 PCoeffs).1 = true := by decide +kernel
theorem leaf7 : positiveCoeffs (transform 17 18 2 2 PCoeffs).1 = true := by decide +kernel
theorem leaf8 : positiveCoeffs (transform 18 19 2 2 PCoeffs).1 = true := by decide +kernel
theorem leaf9 : positiveCoeffs (transform 19 20 2 2 PCoeffs).1 = true := by decide +kernel
end W10CGL.CellsP
