module
public import FiniteKappaNumbers
import all FiniteKappaNumbers
import all CircleInterval

public section
namespace CircleFiniteCertificate
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem passes_19 : passes 19 = true := by decide +kernel
theorem passes_31 : passes 31 = true := by decide +kernel
theorem passes_43 : passes 43 = true := by decide +kernel
theorem passes_55 : passes 55 = true := by decide +kernel
theorem passes_67 : passes 67 = true := by decide +kernel
theorem passes_79 : passes 79 = true := by decide +kernel
theorem passes_91 : passes 91 = true := by decide +kernel

end CircleFiniteCertificate
