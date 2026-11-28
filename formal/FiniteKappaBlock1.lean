module
public import FiniteKappaNumbers
import all FiniteKappaNumbers
import all CircleInterval

public section
namespace CircleFiniteCertificate
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem passes_9 : passes 9 = true := by decide +kernel
theorem passes_21 : passes 21 = true := by decide +kernel
theorem passes_33 : passes 33 = true := by decide +kernel
theorem passes_45 : passes 45 = true := by decide +kernel
theorem passes_57 : passes 57 = true := by decide +kernel
theorem passes_69 : passes 69 = true := by decide +kernel
theorem passes_81 : passes 81 = true := by decide +kernel
theorem passes_93 : passes 93 = true := by decide +kernel

end CircleFiniteCertificate
