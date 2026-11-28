module
public import FiniteKappaNumbers
import all FiniteKappaNumbers
import all CircleInterval

public section
namespace CircleFiniteCertificate
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem passes_13 : passes 13 = true := by decide +kernel
theorem passes_25 : passes 25 = true := by decide +kernel
theorem passes_37 : passes 37 = true := by decide +kernel
theorem passes_49 : passes 49 = true := by decide +kernel
theorem passes_61 : passes 61 = true := by decide +kernel
theorem passes_73 : passes 73 = true := by decide +kernel
theorem passes_85 : passes 85 = true := by decide +kernel
theorem passes_97 : passes 97 = true := by decide +kernel

end CircleFiniteCertificate
