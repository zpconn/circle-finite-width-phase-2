module
public import MeshPhysical
public import N3KappaPhysical
import all NGridIdentification
import all MeshPhysical
import all N3KappaPhysical
import all N3KappaEnvelope
import all KappaLargeGrid
import Mathlib.Tactic

/-! The three-node physical coefficient with the same node indexing,
normalization, and arbitrary measurable Clarke paths as all larger grids. -/
public section
noncomputable section
open Real CircleKappaLargeGrid CircleKappaThree CircleKappaGate CircleKappa MeasureTheory

namespace CircleFiniteMesh

private theorem class_inv (i : Fin 3) (d : Bool) : threeClass (threeClass i d) d = i := by
  cases d <;> simp [threeClass]

private def classPath {τ : ℝ} (p : MeshPaths 3 τ) (d : Bool) (k : Fin 3) :
    PathFamily 3 (CircleFiniteWidth.N3RateData.rate0 τ) (CircleFiniteWidth.N3RateData.rate1 τ)
      ((![1,-1/2,-1/2] : Fin 3 → ℝ) k) ((![1/4,0,-1/4] : Fin 3 → ℝ) k) :=
  movePath (n3_rates τ).1 (n3_rates τ).2
    (by simpa only [class_inv] using (n3_geometry (threeClass k d) d).1)
    (by simpa only [class_inv] using (n3_geometry (threeClass k d) d).2)
    (p (threeClass k d) d)

def threePathsFor {τ : ℝ} (p : MeshPaths 3 τ) (d : Bool) : ThreeFaces τ where
  main := classPath p d 0
  center := classPath p d 1
  oblique := classPath p d 2

private def flux {n a b c C : ℝ} (p : PathFamily n a b c C) (t : ℝ) :=
  projected (C*decay b t) (selfVelocity n a b c t) (p.gp t) (p.gm t)

private theorem flux_move {n a b c C a' b' c' C' : ℝ} (ha : a=a') (hb : b=b') (hc : c=c')
    (hC : C=C') (f : PathFamily n a b c C) (t : ℝ) :
    flux (movePath ha hb hc hC f) t = flux f t := by
  subst a';subst b';subst c';subst C';rfl

private theorem class_flux {τ : ℝ} (p : MeshPaths 3 τ) (d : Bool) (k : Fin 3) (t : ℝ) :
    faceFlux (classPath p d k) t = nodeFlux p (threeClass k d) d t := by
  change flux (classPath p d k) t = flux (p (threeClass k d) d) t
  exact flux_move _ _ _ _ _ _

/-- Each orientation contains its three physical incidences with their own
gate trajectories and their own late-time releases. -/
theorem three_orientation_flux {τ : ℝ} (p : MeshPaths 3 τ) (d : Bool) (t : ℝ) :
    threeFlux (threePathsFor p d) t = orientationFlux p d t := by
  change faceFlux (classPath p d 0) t+faceFlux (classPath p d 1) t+
    faceFlux (classPath p d 2) t = _
  rw [class_flux p d 0 t,class_flux p d 1 t,class_flux p d 2 t,orientationFlux,Fin.sum_univ_three]
  cases d
  · change nodeFlux p 0 false t+nodeFlux p 2 false t+nodeFlux p 1 false t =
      nodeFlux p 0 false t+nodeFlux p 1 false t+nodeFlux p 2 false t
    ring
  · rfl

theorem three_mesh_normalization (f : MeshPaths 3 2) (s : MeshPaths 3 (1/2)) :
    physicalThree (threePathsFor s) (threePathsFor f) = 3*(physicalCoefficient f - physicalCoefficient s) := by
  simp only [physicalThree,physicalOrientation,three_orientation_flux,physicalCoefficient,orientedCoefficient,n3_row]
  ring

/-- The N=3 branch of physical coefficient positivity. Its fast spectrum
has the reversed ordering, and all six gate histories use the full
three-node characteristic proof. -/
theorem three_physical_positive (f : MeshPaths 3 2) (s : MeshPaths 3 (1/2)) :
    0 < physicalCoefficient f-physicalCoefficient s := by
  have h := physicalThree_positive (threePathsFor s) (threePathsFor f)
  rw [three_mesh_normalization] at h
  linarith

end CircleFiniteMesh
