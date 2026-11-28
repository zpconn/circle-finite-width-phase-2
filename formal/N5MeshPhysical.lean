module
public import MeshPhysical
public import N5KappaPaths
import all MeshPhysical
import all NGridIdentification
import all N5KappaPaths
import all N5KappaPositive
import Mathlib.Tactic

/-! Five-node positivity for the same physical mesh coefficient as the
large-grid and finite interval calculations. -/
public section
noncomputable section
namespace CircleFiniteMesh

/-- Both rates and tangential orientations may select any jointly measurable
absolutely continuous Clarke families from the original initial labels. -/
theorem five_physical_positive (f : MeshPaths 5 2) (s : MeshPaths 5 (1/2)) :
    0 < physicalCoefficient f - physicalCoefficient s := by
  obtain ⟨al,_,bl,bu⟩ := CircleFiniteWidth.N5RateData.fast_rates
  obtain ⟨cl,_,dl,du⟩ := CircleFiniteWidth.N5RateData.slow_rates
  have hf : 0<rate1 5 2 := by rw [(n5_rates 2).2];linarith
  have hs : 0<rate1 5 (1/2) := by rw [(n5_rates (1/2)).2];linarith
  have of' : rate1 5 2 ≤ rate0 5 2 := by rw [(n5_rates 2).1,(n5_rates 2).2];linarith
  have os : rate1 5 (1/2) ≤ rate0 5 (1/2) := by rw [(n5_rates (1/2)).1,(n5_rates (1/2)).2];linarith
  rw [physicalCoefficient_eq f (by norm_num) hf of',physicalCoefficient_eq s (by norm_num) hs os]
  apply five_mesh_positive
  intro d
  have H := CircleKappaFive.early_paths (fivePathsFor d f)
  unfold CircleKappaFive.earlyHistory at H ⊢
  simpa only [fivePathsFor_toTrace] using H

end CircleFiniteMesh
