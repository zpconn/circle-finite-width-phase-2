import CounterTraining
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! Uniqueness of the actual coupled parameter flow for every Gaussian initialization
for which candidate trajectories exist, independently of the chosen rare event. -/
noncomputable section
open Filter Set
open scoped Topology BigOperators
namespace CircleFiniteWidth.CounterTraining
open CounterModel CounterGeometry ActivationBands CounterGrid CounterExpectation

private abbrev Param (b : ℕ) := (Neuron b → ℝ) × (Neuron b → ℝ × ℝ)

private def vectorField {b : ℕ} (τ : ℝ) (u : Param b) : Param b :=
  (fun n => ∑ i, residualScale u.1 u.2 i * sigma (dot (u.2 n) (node i)),
   fun n => ∑ i, (residualScale u.1 u.2 i * τ * u.1 n * deriv sigma (dot (u.2 n) (node i))) • node i)

private theorem smoothField {b : ℕ} (τ : ℝ) : ContDiff ℝ 1 (vectorField (b:=b) τ) := by
  have hsig : ContDiff ℝ 1 sigma := sigma_smooth
  have hdsig : ContDiff ℝ 1 (deriv sigma) := (sigma_smooth (n:=2)).deriv'
  have rd (i : Fin 3) : ContDiff ℝ 1 (fun u : Param b => residualScale u.1 u.2 i) := by
    unfold residualScale gridOutput dot;fun_prop
  unfold vectorField dot
  fun_prop

private theorem fullDerivative {b : ℕ} {s : Seed b} {τ : ℝ} {A : ℝ → Neuron b → ℝ}
    {W : ℝ → Neuron b → ℝ × ℝ} (H : Solves s τ A W) {t : ℝ} (ht : 0≤t) :
    HasDerivAt (fun x => (A x,W x)) (vectorField τ (A t,W t)) t := by
  exact (hasDerivAt_pi.2 (H.readGradient t ht)).prodMk (hasDerivAt_pi.2 (H.hiddenGradient t ht))

/-- Any two actual solutions from the same initialized parameters agree at every
nonnegative time. Compactness is needed only on the images of a finite interval. -/
theorem solution_unique {b : ℕ} {s : Seed b} {τ : ℝ} {A A' : ℝ → Neuron b → ℝ}
    {W W' : ℝ → Neuron b → ℝ × ℝ} (H : Solves s τ A W) (H' : Solves s τ A' W')
    {T : ℝ} (ht : 0≤T) : A T=A' T ∧ W T=W' T := by
  let f := fun t => (A t,W t);let g := fun t => (A' t,W' t)
  let S := (f '' Icc 0 T) ∪ (g '' Icc 0 T)
  have fc : ContinuousOn f (Icc 0 T) := fun _ hx => (fullDerivative H hx.1).continuousAt.continuousWithinAt
  have gc : ContinuousOn g (Icc 0 T) := fun _ hx => (fullDerivative H' hx.1).continuousAt.continuousWithinAt
  have cs : IsCompact S := (isCompact_Icc.image_of_continuousOn fc).union (isCompact_Icc.image_of_continuousOn gc)
  obtain ⟨K,hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact cs (smoothField τ).locallyLipschitz.locallyLipschitzOn
  have h0 : f 0=g 0 := Prod.ext (funext fun n => (H.initRead n).trans (H'.initRead n).symm)
    (funext fun n => (H.initWeight n).trans (H'.initWeight n).symm)
  have eq : EqOn f g (Icc 0 T) := ODE_solution_unique_of_mem_Icc_right
    (v:=fun _ => vectorField τ) (s:=fun _ => S) (fun _ _ => hK) fc
    (fun _ hx => (fullDerivative H hx.1).hasDerivWithinAt)
    (fun _ hx => Or.inl (mem_image_of_mem f ⟨hx.1,hx.2.le⟩)) gc
    (fun _ hx => (fullDerivative H' hx.1).hasDerivWithinAt)
    (fun _ hx => Or.inr (mem_image_of_mem g ⟨hx.1,hx.2.le⟩)) h0
  exact Prod.mk.inj (eq ⟨ht,le_rfl⟩)

/-- The normalized circle mean of every compatible actual solution on a rare box
has the specified endpoint. Existence is supplied separately by `trains_on_box`. -/
theorem actual_population_limit {b k : ℕ} {s : Seed b} {τ : ℝ} (hb : 8≤b)
    (hs : s∈box (Pair b) (bandCenter k)) (hp : 0<τ) (hτ : τ≤2) (hδ : bandHeight k≤1/100)
    {A : ℝ → Neuron b → ℝ} {W : ℝ → Neuron b → ℝ × ℝ} (H : Solves s τ A W) :
    Tendsto (fun t => population sigma (rootWidth b)⁻¹ (A t) (W t)) atTop (𝓝 (endY s k τ)) := by
  obtain ⟨B,Z,S,ah,wh,_⟩ := trains_on_box hb hs hp hτ hδ
  have lim := population_tendsto (sigma_smooth (n:=1)).continuous (rootWidth b)⁻¹ ah wh
  apply lim.congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  obtain ⟨ea,ew⟩ := solution_unique S H ht
  rw [ea,ew]

end CircleFiniteWidth.CounterTraining
