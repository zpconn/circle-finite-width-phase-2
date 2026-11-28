module
public import FiniteKappaNumbers
import all FiniteKappaNumbers
import all CircleInterval

public section
namespace CircleFiniteCertificate
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem passes_11 : passes 11 = true := by decide +kernel
theorem passes_23 : passes 23 = true := by decide +kernel
theorem passes_35 : passes 35 = true := by decide +kernel
theorem passes_47 : passes 47 = true := by decide +kernel
theorem passes_59 : passes 59 = true := by decide +kernel
theorem passes_71 : passes 71 = true := by decide +kernel
theorem passes_83 : passes 83 = true := by decide +kernel
theorem passes_95 : passes 95 = true := by decide +kernel

end CircleFiniteCertificate
