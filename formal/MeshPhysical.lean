module
public import NGridIdentification
public import KappaPathTrace
import all NGridIdentification
import all KappaPathTrace
import all KappaLargeGrid
import all KappaPositive
import Mathlib.Tactic

/-! The mixed-target observable on arbitrary physical label trajectories.
Its definition applies before ordering the two decay rates. -/
public section
noncomputable section
open Real Set MeasureTheory CircleKappaLargeGrid CircleKappaGate CircleKappa

namespace CircleFiniteMesh

abbrev MeshPaths (n : ℕ) (τ : ℝ) := (i : Fin n) → (d : Bool) →
  PathFamily n (rate0 n τ) (rate1 n τ) (cos (angle n i)) (speed n i d)

@[expose] def nodeFlux {n : ℕ} {τ : ℝ} (p : MeshPaths n τ) (i : Fin n) (d : Bool) (t : ℝ) :=
  projected (speed n i d*decay (rate1 n τ) t)
    (selfVelocity n (rate0 n τ) (rate1 n τ) (cos (angle n i)) t) ((p i d).gp t) ((p i d).gm t)

@[expose] def orientationFlux {n : ℕ} {τ : ℝ} (p : MeshPaths n τ) (d : Bool) (t : ℝ) :=
  ∑ i, nodeFlux p i d t

/-- The mixed coefficient divided by grid size, from the actual gates at
both tangencies of every node and the exact physical spectrum. -/
@[expose] def physicalCoefficient {n : ℕ} {τ : ℝ} (p : MeshPaths n τ) : ℝ :=
  orientedCoefficient n τ (fun d => ∫ t in Ioi (0:ℝ), orientationFlux p d t)

def MeshPaths.toTraces {n : ℕ} {τ : ℝ} (p : MeshPaths n τ) (hn : 0<(n:ℝ))
    (hb : 0<rate1 n τ) (hba : rate1 n τ≤rate0 n τ) : Trace n τ :=
  fun i d => (p i d).toTrace hn hb hba

/-- The ordered-rate characteristic formula computes the actual observable.
In particular the finite sum may be interchanged with time integration,
because each physical face flux is absolutely integrable. -/
theorem physicalCoefficient_eq {n : ℕ} {τ : ℝ} (p : MeshPaths n τ)
    (hn : 0<(n:ℝ)) (hb : 0<rate1 n τ) (hba : rate1 n τ≤rate0 n τ) :
    physicalCoefficient p = coefficient (p.toTraces hn hb hba) := by
  have hn' : 0<n := by exact_mod_cast hn
  rw [physicalCoefficient,mesh_oriented_coefficient hn']
  congr 1
  funext d
  have hint (i : Fin n) : IntegrableOn (nodeFlux p i d) (Ioi (0:ℝ)) := by
    have h := ((p i d).integrable hn hb hba).const_mul ((n:ℝ)⁻¹)
    unfold IntegrableOn nodeFlux
    simpa only [nodeFlux,←mul_assoc,inv_mul_cancel₀ hn.ne',one_mul] using h
  unfold orientationFlux
  rw [integral_finsetSum Finset.univ (fun i _ => hint i)]
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  have entry : ((p.toTraces hn hb hba) i d).value = (n:ℝ)*(∫ t in Ioi (0:ℝ), nodeFlux p i d t) := by
    change (∫ t in Ioi (0:ℝ), (n:ℝ)*nodeFlux p i d t) = _
    rw [integral_const_mul]
  rw [entry,mul_div_cancel_left₀ _ hn.ne']

/-- Equal parameters preserve the trajectories and both gate selections. -/
def movePath {n a b c C a' b' c' C' : ℝ} (ha : a=a') (hb : b=b') (hc : c=c') (hC : C=C')
    (f : PathFamily n a b c C) : PathFamily n a' b' c' C' := ha ▸ hb ▸ hc ▸ hC ▸ f

theorem movePath_gates {n a b c C a' b' c' C' : ℝ} (ha : a=a') (hb : b=b') (hc : c=c') (hC : C=C')
    (f : PathFamily n a b c C) : (movePath ha hb hc hC f).gp=f.gp ∧ (movePath ha hb hc hC f).gm=f.gm := by
  subst a';subst b';subst c';subst C';exact ⟨rfl,rfl⟩

private theorem movePath_trace {n a b c C a' b' c' C' : ℝ} (ha : a=a') (hb : b=b')
    (hc : c=c') (hC : C=C') (f : PathFamily n a b c C) (hn : 0<n) (hp : 0<b) (hba : b≤a) :
    moveFace ha hb hc hC (f.toTrace hn hp hba) =
      (movePath ha hb hc hC f).toTrace hn (hb ▸ hp) (ha ▸ hb ▸ hba) := by
  subst a';subst b';subst c';subst C';rfl

/-- The opposite direction is evaluated on its own path at the reflected
physical index. It can make a different gate selection. -/
def fivePathsFor {τ : ℝ} (d : Bool) (p : MeshPaths 5 τ) (i : Fin 5) :
    PathFamily 5 (CircleFiniteWidth.N5RateData.rate0 τ) (CircleFiniteWidth.N5RateData.rate1 τ)
      (CircleFiniteWidth.N5RateData.c i) (CircleFiniteWidth.N5RateData.faceC i) :=
  match d with
  | true => movePath (n5_rates τ).1 (n5_rates τ).2 (n5_geometry i).2.1 (n5_geometry i).2.2.1 (p i true)
  | false => movePath (n5_rates τ).1 (n5_rates τ).2
      ((n5_geometry (-i)).2.1.trans (CircleFiniteWidth.N5RateData.c_neg i))
      (by rw [(n5_geometry (-i)).2.2.2,CircleFiniteWidth.N5RateData.reverseFaceC_eq, neg_neg]) (p (-i) false)

theorem fivePathsFor_toTrace {τ : ℝ} (d : Bool) (p : MeshPaths 5 τ) (i : Fin 5)
    (hb : 0<rate1 5 τ) (hba : rate1 5 τ≤rate0 5 τ) (hn : 0<(5:ℝ)) :
    fiveFacesFor d (p.toTraces hn hb hba) i = (fivePathsFor d p i).toTrace hn
      (by rwa [← (n5_rates τ).2]) (by rwa [← (n5_rates τ).1,← (n5_rates τ).2]) := by
  cases d <;> apply movePath_trace

end CircleFiniteMesh
