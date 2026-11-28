module
public import FiniteKappaNumbers
import all FiniteKappaNumbers
import all CircleInterval

public section
namespace CircleFiniteCertificate
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem passes_15 : passes 15 = true := by decide +kernel
theorem passes_27 : passes 27 = true := by decide +kernel
theorem passes_39 : passes 39 = true := by decide +kernel
theorem passes_51 : passes 51 = true := by decide +kernel
theorem passes_63 : passes 63 = true := by decide +kernel
theorem passes_75 : passes 75 = true := by decide +kernel
theorem passes_87 : passes 87 = true := by decide +kernel
theorem passes_99 : passes 99 = true := by decide +kernel

end CircleFiniteCertificate
