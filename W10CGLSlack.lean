module

public import W10CGLData
public import W8BernsteinCheck

public section

namespace W10CGL
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

open W8Bernstein
theorem costSlackCertificate : positiveCoeffs (transform 31659825 31659826 10000000 10000000 slackCoeffs).1 = true := by decide +kernel
theorem costSlackPositive (x : ℝ) (hl : 31659825 ≤ x*10000000) (hr : x*10000000 < 31659826) : 0 < eval slackCoeffs x := positive_interval 31659825 31659826 10000000 (by decide) costSlackCertificate hl hr

end W10CGL
