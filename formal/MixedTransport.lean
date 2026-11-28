module
public import NThreeMeshPhysical
public import N5MeshPhysical
public import FiniteKappaRange
public import LargeGridSign
public import KappaGridLimit
import all KappaFaceBounds
import Mathlib.Tactic

/-! Positivity and the large-grid limit for the physical one-face
transport of the mixed target, with unrestricted measurable Clarke choices. -/
public section
noncomputable section
open Real Filter CircleKappaLargeGrid
open scoped Topology
namespace CircleFiniteMesh

private theorem large_rate_order {n : ℕ} (hn : 99≤n) :
    (0<rate1 n (1/2) ∧ rate1 n (1/2)≤rate0 n (1/2)) ∧
    (0<rate1 n 2 ∧ rate1 n 2≤rate0 n 2) := by
  have hp : 0<n := by omega
  have h := (grid_weight_bounds hn).1
  rw [rate0_alias hp (by norm_num : (0:ℝ)≤2) (by norm_num),
    rate1_alias hp (by norm_num : (0:ℝ)≤2) (by norm_num),
    rate0_alias hp (by norm_num : (0:ℝ)≤1/2) (by norm_num),
    rate1_alias hp (by norm_num : (0:ℝ)≤1/2) (by norm_num)]
  exact ⟨⟨h.slow_pos,h.slow_order⟩,⟨h.fast_pos,h.fast_order⟩⟩

/-- The signed physical coefficient divided by the grid size. Each input
consists of two absolutely continuous characteristics per oriented node,
their initial positions, measurable physical gates, and the scalar ODE. -/
def normalizedKappa {n : ℕ} (fast : MeshPaths n 2) (slow : MeshPaths n (1/2)) : ℝ :=
  physicalCoefficient fast - physicalCoefficient slow

theorem all_odd_positive {n : ℕ} (hn : 3≤n) (ho : Odd n)
    (fast : MeshPaths n 2) (slow : MeshPaths n (1/2)) : 0 < normalizedKappa fast slow := by
  unfold normalizedKappa
  by_cases hbig : 99≤n
  · obtain ⟨hs,hf⟩ := large_rate_order hbig
    have hp : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
    rw [physicalCoefficient_eq fast hp hf.1 hf.2, physicalCoefficient_eq slow hp hs.1 hs.2]
    exact large_mixed_positive hbig _ _
  by_cases hmid : 7≤n
  · obtain ⟨hs,hf⟩ := CircleFiniteCertificate.finite_mesh_rate_order hmid (by omega) ho
    have hp : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
    rw [physicalCoefficient_eq fast hp hf.1 hf.2, physicalCoefficient_eq slow hp hs.1 hs.2]
    exact sub_pos.mpr (CircleFiniteCertificate.finite_mixed_positive hmid (by omega) ho _ _)
  have hsmall : n=3 ∨ n=5 := by
    obtain ⟨k,hk⟩ := ho
    omega
  rcases hsmall with he|he <;> subst n
  · exact three_physical_positive fast slow
  · exact five_physical_positive fast slow

/-- Normalization is uniform over all measurable physical gate choices as
the grid grows. The constant is an independently evaluated real integral. -/
theorem physical_limit (ε : ℝ) (hε : 0<ε) :
    ∀ᶠ n : ℕ in atTop, Odd n → ∀ (fast : MeshPaths n 2) (slow : MeshPaths n (1/2)),
      |normalizedKappa fast slow - CircleKappa.continuumPaired| < ε := by
  filter_upwards [eventually_ge_atTop 99,uniform_coefficient_limit ε hε] with n hn hu
  intro _ fast slow
  obtain ⟨hs,hf⟩ := large_rate_order hn
  have hp : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  rw [normalizedKappa,physicalCoefficient_eq fast hp hf.1 hf.2,
    physicalCoefficient_eq slow hp hs.1 hs.2]
  exact hu _ _

theorem physical_limit_interval :
    ∀ᶠ n : ℕ in atTop, Odd n → ∀ (fast : MeshPaths n 2) (slow : MeshPaths n (1/2)),
      0.53930430860 < normalizedKappa fast slow ∧ normalizedKappa fast slow < 0.53930430862 := by
  filter_upwards [eventually_ge_atTop 99,uniform_coefficient_enclosure] with n hn hu
  intro _ fast slow
  obtain ⟨hs,hf⟩ := large_rate_order hn
  have hp : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  rw [normalizedKappa,physicalCoefficient_eq fast hp hf.1 hf.2,
    physicalCoefficient_eq slow hp hs.1 hs.2]
  exact hu _ _

end CircleFiniteMesh
