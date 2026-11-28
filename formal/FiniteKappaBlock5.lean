module
public import FiniteKappaNumbers
import all FiniteKappaNumbers
import all CircleInterval

public section
namespace CircleFiniteCertificate
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem passes_17 : passes 17 = true := by decide +kernel
theorem passes_29 : passes 29 = true := by decide +kernel
theorem passes_41 : passes 41 = true := by decide +kernel
theorem passes_53 : passes 53 = true := by decide +kernel
theorem passes_65 : passes 65 = true := by decide +kernel
theorem passes_77 : passes 77 = true := by decide +kernel
theorem passes_89 : passes 89 = true := by decide +kernel

end CircleFiniteCertificate
