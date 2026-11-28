module
public import FiniteKappaCertificate
public import FiniteKappaSeven
public import FiniteKappaBlock1
public import FiniteKappaBlock2
public import FiniteKappaBlock3
public import FiniteKappaBlock4
public import FiniteKappaBlock5
public import FiniteKappaBlock6
import Mathlib.Tactic

public section
open CircleFiniteMesh
namespace CircleFiniteCertificate

theorem finite_passes {n : ℕ} (hl : 7≤n) (hu : n≤99) (ho : Odd n) : passes n = true := by
  obtain ⟨k,hk⟩ := ho
  have hlo : 3≤k := by omega
  have hhi : k≤49 := by omega
  subst n
  interval_cases k
  · exact passes_7
  · exact passes_9
  · exact passes_11
  · exact passes_13
  · exact passes_15
  · exact passes_17
  · exact passes_19
  · exact passes_21
  · exact passes_23
  · exact passes_25
  · exact passes_27
  · exact passes_29
  · exact passes_31
  · exact passes_33
  · exact passes_35
  · exact passes_37
  · exact passes_39
  · exact passes_41
  · exact passes_43
  · exact passes_45
  · exact passes_47
  · exact passes_49
  · exact passes_51
  · exact passes_53
  · exact passes_55
  · exact passes_57
  · exact passes_59
  · exact passes_61
  · exact passes_63
  · exact passes_65
  · exact passes_67
  · exact passes_69
  · exact passes_71
  · exact passes_73
  · exact passes_75
  · exact passes_77
  · exact passes_79
  · exact passes_81
  · exact passes_83
  · exact passes_85
  · exact passes_87
  · exact passes_89
  · exact passes_91
  · exact passes_93
  · exact passes_95
  · exact passes_97
  · exact passes_99

theorem finite_mesh_rate_order {n : ℕ} (hl : 7≤n) (hu : n≤99) (ho : Odd n) :
    (0 < rate1 n (1/2) ∧ rate1 n (1/2) ≤ rate0 n (1/2)) ∧
    (0 < rate1 n 2 ∧ rate1 n 2 ≤ rate0 n 2) :=
  passes_rate_order (finite_passes hl hu ho)

/-- Signed paired coefficient, uniformly over the admissible label traces. -/
theorem finite_mixed_margin {n : ℕ} (hl : 7≤n) (hu : n≤99) (ho : Odd n)
    (slow : Trace n (1/2)) (fast : Trace n 2) : coefficient slow + 0.11684 < coefficient fast :=
  certified_margin (by omega) (finite_passes hl hu ho) slow fast

theorem finite_mixed_positive {n : ℕ} (hl : 7≤n) (hu : n≤99) (ho : Odd n)
    (slow : Trace n (1/2)) (fast : Trace n 2) : coefficient slow < coefficient fast := by
  linarith [finite_mixed_margin hl hu ho slow fast]

end CircleFiniteCertificate
