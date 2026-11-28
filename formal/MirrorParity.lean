module

public import CircleFlowPath
public import CircleEscape
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Tactic

/-!
# Mirrored first variations of the empirical tangent kernel

A site is a physical input together with its scalar activation. A globally
frozen gate is a linear activation whose slope depends on the *initial*
neuron and the input. Thus different pairs and sites may have different
frozen masks. The residual in a velocity is shared by all branches.
-/
public section
noncomputable section
namespace MirrorParity
open Filter MeasureTheory
open scoped Topology

abbrev Plane := ℝ × ℝ
abbrev Param := ℝ × Plane

def dot (w x : Plane) : ℝ := x.1*w.1 + x.2*w.2

structure Site where
  x : Plane
  act : ℝ → ℝ
  smooth : ContDiff ℝ 3 act

def smoothSite (σ : ℝ → ℝ) (hσ : ContDiff ℝ 3 σ) (x : Plane) : Site := ⟨x,σ,hσ⟩

def frozenSite (g : ℝ) (x : Plane) : Site :=
  ⟨x, fun z => g*z, by fun_prop⟩

def circleGrid (N : ℕ) (i : Fin N) : Plane :=
  ((CircleEscape.gridPoint N i).re, (CircleEscape.gridPoint N i).im)

def anglePoint (s : ℝ) : Plane := (Real.cos s,Real.sin s)

@[expose] def reflect : Param →L[ℝ] Param :=
  (-(ContinuousLinearMap.fst ℝ ℝ Plane)).prod (ContinuousLinearMap.snd ℝ ℝ Plane)

@[simp] theorem reflect_apply (p : Param) : reflect p = (-p.1,p.2) := rfl
@[simp] theorem reflect_reflect (p : Param) : reflect (reflect p) = p := by simp

def val (f : Site) (w : Plane) := f.act (dot w f.x)
def slope (f : Site) (w : Plane) := deriv f.act (dot w f.x)

@[simp] theorem frozen_slope (g : ℝ) (x w : Plane) : slope (frozenSite g x) w = g := by
  unfold slope frozenSite
  simp

def kernel (τ : ℝ) (u v : Site) (p : Param) : ℝ :=
  val u p.2 * val v p.2 + τ*p.1^2 * slope u p.2 * slope v p.2 * dot u.x v.x

@[simp] theorem kernel_reflect (τ : ℝ) (u v : Site) (p : Param) :
    kernel τ u v (reflect p) = kernel τ u v p := by simp [kernel]

theorem kernel_differentiable (τ : ℝ) (u v : Site) : Differentiable ℝ (kernel τ u v) := by
  have hu := u.smooth.differentiable (by decide)
  have hv := v.smooth.differentiable (by decide)
  have hu' := (u.smooth.of_le (show (2 : WithTop ℕ∞) ≤ 3 by decide)).differentiable_deriv_two
  have hv' := (v.smooth.of_le (show (2 : WithTop ℕ∞) ≤ 3 by decide)).differentiable_deriv_two
  unfold kernel val slope dot
  fun_prop

/-- One neuron in the full-batch negative-gradient field. The residual can
depend on every neuron in the actual network. The normalization is $1/N$. -/
def field {N : ℕ} (τ : ℝ) (r : Fin N → ℝ) (x : Fin N → Site) (p : Param) : Param :=
  (-(1/(N:ℝ)) * ∑ i, r i * val (x i) p.2,
    (-(τ/(N:ℝ))*p.1 * ∑ i, r i * slope (x i) p.2 * (x i).x.1,
     -(τ/(N:ℝ))*p.1 * ∑ i, r i * slope (x i) p.2 * (x i).x.2))

theorem field_reflect {N : ℕ} (τ : ℝ) (r : Fin N → ℝ) (x : Fin N → Site) (p : Param) :
    field τ r x (reflect p) = -(reflect (field τ r x p)) := by
  simp [field]

/-- The finite parameter row in the coordinate layout of the pinned CircleFlow
library, for either smooth or frozen sites. -/
def jacRow {L : ℕ} (ε : ℝ) (query : Fin L → Site) (p : Fin L → Param) :
    CircleFlowPath.State L := fun k =>
  let j := k.1
  let s := query j
  ε * ![val s (p j).2, (p j).1*slope s (p j).2*s.x.1,
                          (p j).1*slope s (p j).2*s.x.2] k.2

/-- Reading the three coordinates of the predecessor's actual layer-rate
velocity yields exactly epsilon times the field above. -/
theorem field_is_network_velocity {N L : ℕ} (τ ε : ℝ) (x : Fin L → Fin N → Site)
    (p : Fin L → Param) (r : Fin N → ℝ) (j : Fin L) :
    let V := CircleFlowPath.velocity τ (fun i => jacRow ε (fun k => x k i) p) r
    (V (j,0), V (j,1), V (j,2)) = ε • field τ r (x j) (p j) := by
  dsimp [CircleFlowPath.velocity, CircleFlowPath.gradient, CircleFlowPath.rate,
    jacRow, field]
  ext <;> simp <;> ring_nf <;> simp only [Finset.mul_sum] <;>
    apply Finset.sum_congr rfl <;> intros <;> ring

theorem kernel_pair_derivative {τ s : ℝ} {u v : Site} {P M : ℝ → Param} {d : Param}
    (hpos : HasDerivAt P d s) (hneg : HasDerivAt M (-reflect d) s)
    (hinit : M s = reflect (P s)) :
    HasDerivAt (fun t => kernel τ u v (P t) + kernel τ u v (M t)) 0 s := by
  have hp := (kernel_differentiable τ u v (P s)).hasFDerivAt
  have hm : HasDerivAt (fun t => reflect (M t)) (-d) s := by
    simpa only [Function.comp_def, map_neg, reflect_reflect] using
      reflect.hasFDerivAt.comp_hasDerivAt s hneg
  have hn : HasFDerivAt (kernel τ u v) (fderiv ℝ (kernel τ u v) (P s)) (reflect (M s)) := by
    simpa only [hinit, reflect_reflect] using hp
  simpa only [Pi.add_def, Function.comp_def, kernel_reflect, map_neg, add_neg_cancel] using
    (hp.comp_hasDerivAt s hpos).add (hn.comp_hasDerivAt s hm)

/-- Instantaneous time derivative for paths solving the actual field equations
at a mirrored state, at arbitrary inverse root width and common residual. -/
theorem kernel_pair_flow {N : ℕ} (τ ε s : ℝ) (u v : Site) (x : Fin N → Site)
    (r : Fin N → ℝ) (P M : ℝ → Param) (hinit : M s = reflect (P s))
    (hp : HasDerivAt P (ε • field τ r x (P s)) s)
    (hm : HasDerivAt M (ε • field τ r x (M s)) s) :
    HasDerivAt (fun t => kernel τ u v (P t) + kernel τ u v (M t)) 0 s := by
  apply kernel_pair_derivative hp _ hinit
  simpa only [hinit, field_reflect, map_smul, smul_neg] using hm

/-- Check the row coordinates against the derivative of the actual neuron
output. This also covers the fixed-mask output even when its present
preactivation has changed sign. -/
theorem neuron_output_derivative (u : Site) {a wx wy : ℝ → ℝ} {da dx dy t : ℝ}
    (ha : HasDerivAt a da t) (hx : HasDerivAt wx dx t) (hy : HasDerivAt wy dy t) :
    HasDerivAt (fun s => a s * val u (wx s, wy s))
      (da * val u (wx t,wy t) +
        a t*slope u (wx t,wy t)*u.x.1*dx + a t*slope u (wx t,wy t)*u.x.2*dy) t := by
  have hd := (hx.const_mul u.x.1).add (hy.const_mul u.x.2)
  have hf := (u.smooth.differentiable (by decide) (dot (wx t,wy t) u.x)).hasDerivAt
  have h := ha.mul (hf.comp t hd)
  apply h.congr_deriv
  dsimp [val,slope,dot]
  ring

/-- The kernel is the actual layer-rate weighted product of two Jacobian
rows in the three-coordinate model. -/
theorem jacRow_gram {L : ℕ} (τ ε : ℝ) (u v : Fin L → Site)
    (p : Fin L → Param) (j : Fin L) :
    ∑ k : Fin 3, CircleFlowPath.rate τ (j,k) * jacRow ε u p (j,k) * jacRow ε v p (j,k)
      = ε^2 * kernel τ (u j) (v j) (p j) := by
  rw [Fin.sum_univ_three]
  simp [CircleFlowPath.rate, jacRow, kernel, dot]
  ring

/-- First variation of an integrated ODE with its small parameter factored
out. Only continuity of the accumulated force at zero is used. -/
theorem kick_derivative {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : E) (B : ℝ → E) (hB : ContinuousAt B 0) :
    HasDerivAt (fun s : ℝ => p+s • B s) (B 0) 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  apply (hB.tendsto.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hn : s ≠ 0 := hs
  simp [smul_smul,hn]

def impulse {N : ℕ} (τ : ℝ) (r : ℝ → ℝ → Fin N → ℝ) (x : Fin N → Site)
    (P : ℝ → ℝ → Param) (s T : ℝ) : Param :=
  ∫ t in (0:ℝ)..T, field τ (r s t) x (P s t)

/-- Finite-horizon integral equation, only in a neighborhood of zero kick.
Global backward solutions and trajectories at arbitrarily large kick are
unnecessary. -/
def SolvesAt {N : ℕ} (p : Param) (τ T : ℝ) (r : ℝ → ℝ → Fin N → ℝ)
    (x : Fin N → Site) (P : ℝ → ℝ → Param) : Prop :=
  ∀ᶠ s in 𝓝 (0:ℝ), ∀ t ∈ Set.uIcc 0 T, P s t = p+s • impulse τ r x P s t

theorem SolvesAt.zero {N : ℕ} {p : Param} {τ T : ℝ} {r : ℝ → ℝ → Fin N → ℝ}
    {x : Fin N → Site} {P : ℝ → ℝ → Param} (h : SolvesAt p τ T r x P)
    {t : ℝ} (ht : t ∈ Set.uIcc 0 T) : P 0 t = p := by
  have h0 : ∀ v ∈ Set.uIcc 0 T, P 0 v = p+(0:ℝ) • impulse τ r x P 0 v := mem_of_mem_nhds h
  simpa using h0 t ht

/-- First endpoint displacement at fixed physical time, obtained from the
network integral equation, using its common (possibly nonlinear) residual.
Continuity of its parameter-dependent impulse is the analytic hypothesis. -/
theorem endpoint_first_variation {N : ℕ} {p : Param} {τ T : ℝ}
    {r : ℝ → ℝ → Fin N → ℝ} {x : Fin N → Site} {P : ℝ → ℝ → Param}
    (hflow : SolvesAt p τ T r x P)
    (hcont : ContinuousAt (fun s => impulse τ r x P s T) 0) :
    HasDerivAt (fun s => P s T) (∫ t in (0:ℝ)..T, field τ (r 0 t) x p) 0 := by
  have hz : impulse τ r x P 0 T = ∫ t in (0:ℝ)..T, field τ (r 0 t) x p := by
    apply intervalIntegral.integral_congr
    intro t ht
    change field τ (r 0 t) x (P 0 t) = _
    rw [hflow.zero ht]
  rw [← hz]
  apply (kick_derivative p _ hcont).congr_of_eventuallyEq
  exact hflow.mono fun s hs => hs T Set.right_mem_uIcc

/-- The negative branch's actual first impulse is minus the reflection of the
positive branch's impulse. In particular its scalar readout variation agrees
and its hidden-vector variation is opposite. -/
theorem reflected_impulse {N : ℕ} {p : Param} {τ T : ℝ} {r : ℝ → Fin N → ℝ}
    {x : Fin N → Site} (hi : IntervalIntegrable (fun t => field τ (r t) x p) volume 0 T) :
    (∫ t in (0:ℝ)..T, field τ (r t) x (reflect p)) =
      -reflect (∫ t in (0:ℝ)..T, field τ (r t) x p) := by
  simp only [field_reflect, intervalIntegral.integral_neg, reflect.intervalIntegral_comp_comm hi]

/-- Exact zero kick derivative at a fixed terminal time, proved from both
integral equations; no derivatives of the parameter solutions are assumed. -/
theorem endpoint_kernel_parity {N : ℕ} {p : Param} {τ T : ℝ}
    {r : ℝ → ℝ → Fin N → ℝ} {x : Fin N → Site} {P M : ℝ → ℝ → Param}
    (u v : Site)
    (hp : SolvesAt p τ T r x P)
    (hm : SolvesAt (reflect p) τ T r x M)
    (hcp : ContinuousAt (fun s => impulse τ r x P s T) 0)
    (hcm : ContinuousAt (fun s => impulse τ r x M s T) 0)
    (hi : IntervalIntegrable (fun t => field τ (r 0 t) x p) volume 0 T) :
    HasDerivAt (fun s => kernel τ u v (P s T) + kernel τ u v (M s T)) 0 0 := by
  have dP := endpoint_first_variation hp hcp
  have dM := endpoint_first_variation hm hcm
  rw [reflected_impulse hi] at dM
  apply kernel_pair_derivative dP dM
  rw [hp.zero Set.right_mem_uIcc,hm.zero Set.right_mem_uIcc]

def empirical {L : ℕ} (c τ : ℝ) (u v : Fin L → Site)
    (P M : Fin L → ℝ → Param) (t : ℝ) :=
  c * ∑ j, (kernel τ (u j) (v j) (P j t) + kernel τ (u j) (v j) (M j t))

/-- The initial kernel is still the actual seed's empirical average. -/
theorem empirical_initial {L : ℕ} (c τ s : ℝ) (u v : Fin L → Site)
    (P M : Fin L → ℝ → Param) (h : ∀ j, M j s = reflect (P j s)) :
    empirical c τ u v P M s = c*∑ j, 2*kernel τ (u j) (v j) (P j s) := by
  simp only [empirical,h,kernel_reflect,two_mul]

/-- Summing the actual mirrored first variations cancels them on each
individual empirical design. The normalization c may include neuron width and
training-grid factors. -/
theorem empirical_first_variation {L : ℕ} (c τ s : ℝ) (u v : Fin L → Site)
    {P M : Fin L → ℝ → Param} {d : Fin L → Param}
    (hp : ∀ j, HasDerivAt (P j) (d j) s) (hm : ∀ j, HasDerivAt (M j) (-reflect (d j)) s)
    (h : ∀ j, M j s = reflect (P j s)) : HasDerivAt (empirical c τ u v P M) 0 s := by
  unfold empirical
  simpa only [Finset.sum_const_zero, mul_zero] using!
    (HasDerivAt.fun_sum (u:=Finset.univ)
      (fun j _ => kernel_pair_derivative (τ:=τ) (u:=u j) (v:=v j) (hp j) (hm j) (h j))).const_mul c

/-- Arc length on the angle interval. The circle row applies the normalization. -/
def angles : Measure ℝ := volume.restrict (Set.Icc 0 (2*Real.pi))

def circleRow {L : ℕ} (c τ : ℝ) (u : ℝ → Fin L → Site) (v : Fin L → Site)
    (P M : Fin L → ℝ → Param) (s : ℝ) : ℝ :=
  (1/(2*Real.pi)) * ∫ t, empirical c τ (u t) v P M s ∂angles

/-- The same Jacobian product, integrated over query angle. Measurability
and a locally integrable Lipschitz envelope state precisely the analytic
conditions for differentiating the integral. The derivative inside the
integral is proved by the finite-network theorem above, including for masks
that depend on angle and the initial neuron. -/
theorem circleRow_first_variation {L : ℕ} (c τ s : ℝ) (u : ℝ → Fin L → Site)
    (v : Fin L → Site) {P M : Fin L → ℝ → Param} {d : Fin L → Param}
    (hp : ∀ j, HasDerivAt (P j) (d j) s) (hm : ∀ j, HasDerivAt (M j) (-reflect (d j)) s)
    (h : ∀ j, M j s = reflect (P j s)) {U : Set ℝ} {B : ℝ → ℝ}
    (hU : U ∈ 𝓝 s)
    (hMeas : ∀ᶠ e in 𝓝 s, AEStronglyMeasurable (fun t => empirical c τ (u t) v P M e) angles)
    (hInt : Integrable (fun t => empirical c τ (u t) v P M s) angles)
    (hLip : ∀ᵐ t ∂angles, LipschitzOnWith (Real.nnabs (B t)) (empirical c τ (u t) v P M) U)
    (hB : Integrable B angles) :
    HasDerivAt (circleRow c τ u v P M) 0 s := by
  have hd : ∀ᵐ t ∂angles, HasDerivAt (empirical c τ (u t) v P M) 0 s :=
    ae_of_all _ fun t => empirical_first_variation c τ s (u t) v hp hm h
  obtain ⟨_, h'⟩ := hasDerivAt_integral_of_dominated_loc_of_lip hU hMeas hInt
    (aestronglyMeasurable_const (b:=(0:ℝ))) hLip hB hd
  unfold circleRow
  simpa only [integral_zero, mul_zero] using! h'.const_mul (1/(2*Real.pi))


/-- The mirrored output at initialization vanishes for every input, regardless
of the realized empirical kernel. -/
theorem mirrored_initial_output {L : ℕ} (ε : ℝ) (u : Fin L → Site) (p : Fin L → Param) :
    ε * ∑ j, ((p j).1*val (u j) (p j).2 +
      (reflect (p j)).1*val (u j) (reflect (p j)).2) = 0 := by simp

/-- C³ of the activation gives C² of the true tangent atom. -/
theorem kernel_contDiff_two (τ : ℝ) (u v : Site) : ContDiff ℝ 2 (kernel τ u v) := by
  have hu := u.smooth.of_le (show (2 : WithTop ℕ∞) ≤ 3 by decide)
  have hv := v.smooth.of_le (show (2 : WithTop ℕ∞) ≤ 3 by decide)
  have hu' : ContDiff ℝ 2 (deriv u.act) := u.smooth.deriv'
  have hv' : ContDiff ℝ 2 (deriv v.act) := v.smooth.deriv'
  unfold kernel val slope dot
  fun_prop

/-- The unscaled time derivative of the kernel along the network field. -/
def drift {N : ℕ} (τ : ℝ) (u v : Site) (x : Fin N → Site) (rp : (Fin N → ℝ) × Param) : ℝ :=
  fderiv ℝ (kernel τ u v) rp.2 (field τ rp.1 x rp.2)

theorem drift_reflect {N : ℕ} (τ : ℝ) (u v : Site) (x : Fin N → Site)
    (r : Fin N → ℝ) (p : Param) :
    drift τ u v x (r,reflect p) = -drift τ u v x (r,p) := by
  have h := ((kernel_differentiable τ u v (reflect p)).hasFDerivAt.comp p reflect.hasFDerivAt).fderiv
  have he : kernel τ u v ∘ reflect = kernel τ u v := funext fun z => kernel_reflect τ u v z
  rw [he] at h
  have hv := DFunLike.congr_fun h (field τ r x p)
  simpa only [drift, field_reflect, map_neg, ContinuousLinearMap.comp_apply, neg_inj] using hv.symm

/-- The parameter velocity is jointly C¹ in the residual and the neuron. -/
theorem field_contDiff_one {N : ℕ} (τ : ℝ) (x : Fin N → Site) :
    ContDiff ℝ 1 (fun rp : (Fin N → ℝ) × Param => field τ rp.1 x rp.2) := by
  have hx (i : Fin N) : ContDiff ℝ 1 (x i).act := (x i).smooth.of_le (by decide)
  have hx' (i : Fin N) : ContDiff ℝ 1 (deriv (x i).act) :=
    (show ContDiff ℝ 2 (deriv (x i).act) from (x i).smooth.deriv').of_le (by decide)
  unfold field val slope dot
  fun_prop

/-- Local derivative control is furnished by the activation regularity, jointly
in the common residual and the full neuron parameter. -/
theorem drift_contDiff_one {N : ℕ} (τ : ℝ) (u v : Site) (x : Fin N → Site) :
    ContDiff ℝ 1 (drift τ u v x) := by
  have hK : ContDiff ℝ 1 (fderiv ℝ (kernel τ u v)) :=
    (kernel_contDiff_two τ u v).fderiv_right (by decide)
  exact (hK.comp contDiff_snd).clm_apply (field_contDiff_one τ x)

/-- Uniform Lipschitz bound on each compact parameter/residual ball. No
Lipschitz hypothesis on the empirical kernel or its drift is required. -/
theorem drift_lipschitz_ball {N : ℕ} (τ : ℝ) (u v : Site) (x : Fin N → Site) (B : ℝ) :
    ∃ K : NNReal, LipschitzOnWith K (drift τ u v x) (Metric.closedBall 0 B) :=
  (drift_contDiff_one τ u v x).contDiffOn.exists_lipschitzOnWith
    (by decide) (convex_closedBall _ _) (isCompact_closedBall _ _)

/-- Local pathwise O(epsilon²) motion along the actual nonlinear field.
The ball and displacement budget are the localization inputs; the drift
Lipschitz constant is produced from C³ before any trajectory is chosen. -/
theorem quadratic_flow_bound {N : ℕ} (τ : ℝ) (u v : Site) (x : Fin N → Site) (B : ℝ) :
    ∃ K : NNReal, ∀ (ε D T : ℝ) (r : ℝ → Fin N → ℝ) (P M : ℝ → Param),
    0 ≤ T → M 0 = reflect (P 0) →
    (∀ t ∈ Set.Icc 0 T, ∀ q ∈ [P t,M t,P 0,M 0], (r t,q) ∈ Metric.closedBall 0 B) →
    (∀ t ∈ Set.Icc 0 T, ‖P t-P 0‖ + ‖M t-M 0‖ ≤ D*|ε|) →
    (∀ t ∈ Set.Icc 0 T, HasDerivAt P (ε • field τ (r t) x (P t)) t) →
    (∀ t ∈ Set.Icc 0 T, HasDerivAt M (ε • field τ (r t) x (M t)) t) →
    |(kernel τ u v (P T)+kernel τ u v (M T)) -
      (kernel τ u v (P 0)+kernel τ u v (M 0))| ≤ K*D*ε^2*T := by
  obtain ⟨K,hK⟩ := drift_lipschitz_ball τ u v x B
  refine ⟨K, ?_⟩
  intro ε D T r P M hT hinit hball hmotion hp hm
  let f := fun t => kernel τ u v (P t)+kernel τ u v (M t)
  let g := fun t => drift τ u v x (r t,P t) + drift τ u v x (r t,M t)
  have hd (t : ℝ) (ht : t ∈ Set.Icc 0 T) : HasDerivAt f (ε*g t) t := by
    have a := (kernel_differentiable τ u v (P t)).hasFDerivAt.comp_hasDerivAt t (hp t ht)
    have b := (kernel_differentiable τ u v (M t)).hasFDerivAt.comp_hasDerivAt t (hm t ht)
    simpa only [f,g,drift,Function.comp_def,Pi.add_def, map_smul, smul_eq_mul, mul_add] using! a.add b
  have bound (t : ℝ) (ht : t ∈ Set.Ico 0 T) : ‖ε*g t‖ ≤ K*D*ε^2 := by
    have hc := Set.Ico_subset_Icc_self ht
    have bd (q z : Param) (hq : q ∈ [P t,M t,P 0,M 0]) (hz : z ∈ [P t,M t,P 0,M 0]) :
        |drift τ u v x (r t,q)-drift τ u v x (r t,z)| ≤ K*‖q-z‖ := by
      have l := hK.dist_le_mul (r t,q) (hball t hc q hq) (r t,z) (hball t hc z hz)
      rw [Real.dist_eq, Prod.dist_eq, dist_self, max_eq_right dist_nonneg, dist_eq_norm] at l
      exact l
    have hzero : drift τ u v x (r t,M 0) = -drift τ u v x (r t,P 0) := by
      rw [hinit,drift_reflect]
    have hg : |g t| ≤ K*(‖P t-P 0‖+‖M t-M 0‖) := by
      have hz : g t = (drift τ u v x (r t,P t)-drift τ u v x (r t,P 0))+
        (drift τ u v x (r t,M t)-drift τ u v x (r t,M 0)) := by rw [hzero]; dsimp [g]; ring
      rw [hz,mul_add]
      exact (abs_add_le ..).trans (add_le_add (bd _ _ (by simp) (by simp)) (bd _ _ (by simp) (by simp)))
    rw [Real.norm_eq_abs,abs_mul]
    calc |ε| * |g t| ≤ |ε| * (K*(D*|ε|)) :=
          mul_le_mul_of_nonneg_left (hg.trans (mul_le_mul_of_nonneg_left (hmotion t hc) K.coe_nonneg))
            (abs_nonneg ε)
         _ = K*D*ε^2 := by rw [← sq_abs ε]; ring
  have last := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun t ht => (hd t ht).hasDerivWithinAt) bound T (Set.right_mem_Icc.mpr hT)
  simpa only [f,sub_zero,Real.norm_eq_abs] using last

/-- A priori local bound along the ODE, uniform in the kick, elapsed time
and choice of actual trajectory inside the ball. The field supplies the
O(|ε|T) displacement used in the O(ε² T²) kernel estimate. -/
theorem compact_flow_quadratic {N : ℕ} (τ : ℝ) (u v : Site) (x : Fin N → Site) (B : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ε T : ℝ) (r : ℝ → Fin N → ℝ) (P M : ℝ → Param),
    0 ≤ T → M 0 = reflect (P 0) →
    (∀ t ∈ Set.Icc 0 T, ∀ q ∈ [P t,M t,P 0,M 0], (r t,q) ∈ Metric.closedBall 0 B) →
    (∀ t ∈ Set.Icc 0 T, HasDerivAt P (ε • field τ (r t) x (P t)) t) →
    (∀ t ∈ Set.Icc 0 T, HasDerivAt M (ε • field τ (r t) x (M t)) t) →
    |(kernel τ u v (P T)+kernel τ u v (M T)) -
      (kernel τ u v (P 0)+kernel τ u v (M 0))| ≤ C*ε^2*T^2 := by
  obtain ⟨K,hK⟩ := quadratic_flow_bound τ u v x B
  obtain ⟨A,hA⟩ := (isCompact_closedBall (0 : (Fin N → ℝ) × Param) B).exists_bound_of_continuousOn
    (field_contDiff_one τ x).continuous.continuousOn
  refine ⟨K*(2*|A|), by positivity, ?_⟩
  intro ε T r P M hT hinit hball hp hm
  have displ (Q : ℝ → Param)
      (hq : ∀ t ∈ Set.Icc 0 T, (r t,Q t) ∈ Metric.closedBall 0 B)
      (hvel : ∀ t ∈ Set.Icc 0 T, HasDerivAt Q (ε • field τ (r t) x (Q t)) t)
      (t : ℝ) (ht : t ∈ Set.Icc 0 T) : ‖Q t-Q 0‖ ≤ |ε| * |A| * T := by
    have bnd (z : ℝ) (hz : z ∈ Set.Ico 0 T) : ‖ε • field τ (r z) x (Q z)‖ ≤ |ε| * |A| := by
      rw [norm_smul,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left
        ((hA (r z,Q z) (hq z (Set.Ico_subset_Icc_self hz))).trans (le_abs_self A)) (abs_nonneg ε)
    have b := norm_image_sub_le_of_norm_deriv_le_segment'
      (fun z hz => (hvel z hz).hasDerivWithinAt) bnd t ht
    rw [sub_zero] at b
    exact b.trans (mul_le_mul_of_nonneg_left ht.2 (by positivity))
  have motion (t : ℝ) (ht : t ∈ Set.Icc 0 T) :
      ‖P t-P 0‖+‖M t-M 0‖ ≤ (2 * |A| * T)*|ε| := by
    have hp' := displ P (fun z hz => hball z hz _ (by simp)) hp t ht
    have hm' := displ M (fun z hz => hball z hz _ (by simp)) hm t ht
    linarith only [hp',hm']
  calc _ ≤ K*(2 * |A| * T)*ε^2*T := hK ε (2 * |A| * T) T r P M hT hinit hball motion hp hm
       _ = _ := by ring

/-- Gate selected by the *initial* hidden vector, unchanged at all later
parameters, for training inputs as well as circle queries. -/
def globalFrozen (w₀ x : Plane) : Site :=
  frozenSite (if 0 < dot w₀ x then 1 else 0) x

def residual {N L : ℕ} (ε : ℝ) (x : Fin L → Fin N → Site) (y : Fin N → ℝ)
    (P M : Fin L → Param) (i : Fin N) :=
  ε * ∑ j, ((P j).1*val (x j i) (P j).2 + (M j).1*val (x j i) (M j).2) - y i

/-- Exact pathwise parity with the actual nonlinear finite-network residual
inside both layer updates. The hypothesis is the physical parameter ODE at
this time, expressed with the field identified by field_is_network_velocity. -/
theorem actual_network_time_derivative {N L : ℕ} (τ ε c s : ℝ)
    (x : Fin L → Fin N → Site) (u v : Fin L → Site) (y : Fin N → ℝ)
    (P M : Fin L → ℝ → Param) (hinit : ∀ j, M j s = reflect (P j s))
    (hp : ∀ j, HasDerivAt (P j) (ε • field τ
      (residual ε x y (fun k => P k s) (fun k => M k s)) (x j) (P j s)) s)
    (hm : ∀ j, HasDerivAt (M j) (ε • field τ
      (residual ε x y (fun k => P k s) (fun k => M k s)) (x j) (M j s)) s) :
    HasDerivAt (empirical c τ u v P M) 0 s := by
  apply empirical_first_variation c τ s u v hp _ hinit
  intro j
  simpa only [hinit j,field_reflect,map_smul,smul_neg] using hm j

/-- Analytic inputs for the kick derivative at a fixed observation time.
Only continuity of each *accumulated* force at zero and its integrability at
zero are required. All neurons use the same unapproximated residual r(s,t).
No derivative in kick, no curvature cancellation and no equality to a
population Gram are input fields. -/
structure Family (N L : ℕ) (τ T : ℝ) where
  init : Fin L → Param
  train : Fin L → Fin N → Site
  r : ℝ → ℝ → Fin N → ℝ
  pos : Fin L → ℝ → ℝ → Param
  neg : Fin L → ℝ → ℝ → Param
  pos_flow : ∀ j, SolvesAt (init j) τ T r (train j) (pos j)
  neg_flow : ∀ j, SolvesAt (reflect (init j)) τ T r (train j) (neg j)
  pos_cont : ∀ j, ContinuousAt (fun s => impulse τ r (train j) (pos j) s T) 0
  neg_cont : ∀ j, ContinuousAt (fun s => impulse τ r (train j) (neg j) s T) 0
  integrable : ∀ j, IntervalIntegrable (fun t => field τ (r 0 t) (train j) (init j)) volume 0 T

variable {N L : ℕ} {τ T : ℝ}

def Family.first (F : Family N L τ T) (j : Fin L) : Param :=
  ∫ t in (0:ℝ)..T, field τ (F.r 0 t) (F.train j) (F.init j)

theorem Family.pos_jet (F : Family N L τ T) (j : Fin L) :
    HasDerivAt (fun s => F.pos j s T) (F.first j) 0 :=
  endpoint_first_variation (F.pos_flow j) (F.pos_cont j)

theorem Family.neg_jet (F : Family N L τ T) (j : Fin L) :
    HasDerivAt (fun s => F.neg j s T) (-reflect (F.first j)) 0 := by
  simpa only [Family.first, reflected_impulse (F.integrable j)] using
    endpoint_first_variation (F.neg_flow j) (F.neg_cont j)

theorem Family.initial_pair (F : Family N L τ T) (j : Fin L) :
    F.neg j 0 T = reflect (F.pos j 0 T) := by
  rw [(F.neg_flow j).zero Set.right_mem_uIcc,(F.pos_flow j).zero Set.right_mem_uIcc]

/-- The initial pair sum is the actual empirical atom and its first-order
variation vanishes, for arbitrary test inputs and fixed seed data. -/
theorem Family.kernel_expansion (F : Family N L τ T) (c : ℝ) (u v : Fin L → Site) :
    let A := empirical c τ u v (fun j s => F.pos j s T) (fun j s => F.neg j s T)
    A 0 = c*∑ j, 2*kernel τ (u j) (v j) (F.init j) ∧ HasDerivAt A 0 0 := by
  constructor
  · apply Eq.trans (empirical_initial c τ 0 u v _ _ F.initial_pair)
    simp only [fun j => (F.pos_flow j).zero Set.right_mem_uIcc]
  · exact empirical_first_variation c τ 0 u v F.pos_jet F.neg_jet F.initial_pair

/-- An integrated leading coefficient cancels for every query family,
without any interchange of limits and integrals. -/
theorem angular_drift_zero (F : Family N L τ T) (u : ℝ → Fin L → Site)
    (v : Fin L → Site) (r : Fin N → ℝ) :
    (∫ a, ∑ j, (drift τ (u a j) (v j) (F.train j) (r,F.init j) +
      drift τ (u a j) (v j) (F.train j) (r,reflect (F.init j))) ∂angles) = 0 := by
  simp only [drift_reflect,add_neg_cancel,Finset.sum_const_zero,integral_zero]

/-- Derivative of the actual angle-integrated empirical row, including the
analytic conditions for exchanging the derivative and circle integral. -/
theorem Family.circle_expansion (F : Family N L τ T) (c : ℝ)
    (u : ℝ → Fin L → Site) (v : Fin L → Site) {U : Set ℝ} {B : ℝ → ℝ} (hU : U ∈ 𝓝 0)
    (hMeas : ∀ᶠ s in 𝓝 0, AEStronglyMeasurable
      (fun a => empirical c τ (u a) v (fun j t => F.pos j t T) (fun j t => F.neg j t T) s) angles)
    (hInt : Integrable (fun a => empirical c τ (u a) v
      (fun j t => F.pos j t T) (fun j t => F.neg j t T) 0) angles)
    (hLip : ∀ᵐ a ∂angles, LipschitzOnWith (Real.nnabs (B a))
      (empirical c τ (u a) v (fun j t => F.pos j t T) (fun j t => F.neg j t T)) U)
    (hB : Integrable B angles) :
    HasDerivAt (circleRow c τ u v (fun j s => F.pos j s T) (fun j s => F.neg j s T)) 0 0 :=
  circleRow_first_variation c τ 0 u v F.pos_jet F.neg_jet F.initial_pair hU hMeas hInt hLip hB

/-- Circle-grid training block for a single scalar C³ activation at all sites. -/
theorem smooth_grid_parity (F : Family N L τ T) (c : ℝ) (σ : ℝ → ℝ)
    (hσ : ContDiff ℝ 3 σ) (i l : Fin N)
    (hgrid : ∀ j k, F.train j k = smoothSite σ hσ (circleGrid N k)) :
    HasDerivAt (empirical c τ (fun _ => smoothSite σ hσ (circleGrid N i))
      (fun _ => smoothSite σ hσ (circleGrid N l)) (fun j s => F.pos j s T) (fun j s => F.neg j s T)) 0 0 := by
  simpa only [hgrid] using (F.kernel_expansion c (fun j => F.train j i) (fun j => F.train j l)).2

/-- Globally frozen grid, using each pair's *own* initial mask at every site. -/
theorem frozen_grid_parity (F : Family N L τ T) (c : ℝ) (i l : Fin N)
    (hgrid : ∀ j k, F.train j k = globalFrozen (F.init j).2 (circleGrid N k)) :
    HasDerivAt (empirical c τ (fun j => globalFrozen (F.init j).2 (circleGrid N i))
      (fun j => globalFrozen (F.init j).2 (circleGrid N l))
      (fun j s => F.pos j s T) (fun j s => F.neg j s T)) 0 0 := by
  simpa only [hgrid] using (F.kernel_expansion c (fun j => F.train j i) (fun j => F.train j l)).2

/-- Aggregate the per-pair quadratic bounds without replacing the empirical
initial value by a population expectation. With c=1/m the constants average. -/
theorem empirical_quadratic {L : ℕ} (c τ ε t : ℝ) (u v : Fin L → Site)
    (P M : Fin L → ℝ → Param) (C : Fin L → ℝ)
    (hb : ∀ j, |(kernel τ (u j) (v j) (P j t)+kernel τ (u j) (v j) (M j t)) -
      (kernel τ (u j) (v j) (P j 0)+kernel τ (u j) (v j) (M j 0))| ≤ C j*ε^2) :
    |empirical c τ u v P M t-empirical c τ u v P M 0| ≤ |c| *((∑ j, C j)*ε^2) := by
  unfold empirical
  rw [← mul_sub,abs_mul,← Finset.sum_sub_distrib,Finset.sum_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg c)
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => hb j)

/-- Uniformity across widths on a common ball. The fixed collection of site
choices is a singleton for smooth training and query inputs. For frozen
gates it can be indexed by the N training bits and the two query bits.
Its kernel-motion constant is chosen before the width or seed. -/
theorem finite_palette_quadratic {N : ℕ} {ι : Type*} [Fintype ι] (τ B : ℝ)
    (x : ι → Fin N → Site) (u v : ι → Site) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (L : ℕ) (k : Fin L → ι) (c ε T : ℝ)
    (r : ℝ → Fin N → ℝ) (P M : Fin L → ℝ → Param),
    |c| * (L:ℝ) ≤ 1 → 0 ≤ T → (∀ j, M j 0 = reflect (P j 0)) →
    (∀ j t, t ∈ Set.Icc 0 T → ∀ q ∈ [P j t,M j t,P j 0,M j 0], (r t,q) ∈ Metric.closedBall 0 B) →
    (∀ j t, t ∈ Set.Icc 0 T → HasDerivAt (P j) (ε • field τ (r t) (x (k j)) (P j t)) t) →
    (∀ j t, t ∈ Set.Icc 0 T → HasDerivAt (M j) (ε • field τ (r t) (x (k j)) (M j t)) t) →
    |empirical c τ (u ∘ k) (v ∘ k) P M T-empirical c τ (u ∘ k) (v ∘ k) P M 0| ≤ C*ε^2*T^2 := by
  classical
  choose D hD hbound using fun z => compact_flow_quadratic τ (u z) (v z) (x z) B
  let C := ∑ z, D z
  have hC : 0 ≤ C := Finset.sum_nonneg fun z _ => hD z
  refine ⟨C,hC,?_⟩
  intro L k c ε T r P M hc hT hinit hball hp hm
  have bd (j : Fin L) : D (k j) ≤ C := Finset.single_le_sum (fun z _ => hD z) (Finset.mem_univ (k j))
  have each (j : Fin L) := (hbound (k j) ε T r (P j) (M j) hT (hinit j) (hball j) (hp j) (hm j)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (bd j) (sq_nonneg ε)) (sq_nonneg T))
  have b := empirical_quadratic c τ ε T (u ∘ k) (v ∘ k) P M (fun _ => C*T^2)
    (by intro j; simpa only [Function.comp_apply,mul_right_comm C] using each j)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at b
  calc _ ≤ |c| * ((L:ℝ)*(C*T^2)*ε^2) := b
       _ = (|c| * (L:ℝ))*(C*ε^2*T^2) := by ring
       _ ≤ 1*(C*ε^2*T^2) := mul_le_mul_of_nonneg_right hc (by positivity)
       _ = _ := one_mul _

/-- Substitution of the physical root-width kick, without a limiting argument. -/
theorem quadratic_kick_eq_inverse_width (m : ℕ) :
    (1/Real.sqrt (m:ℝ))^2 = 1/(m:ℝ) := by
  rw [div_pow,one_pow,Real.sq_sqrt (Nat.cast_nonneg m)]


/-- At the affine first variation the mirror pair is exactly a central
difference about the realized neuron; the identity holds at every kick s. -/
theorem affine_mirror_identity (τ s : ℝ) (u v : Site) (p d : Param) :
    kernel τ u v (p+s • d) + kernel τ u v (reflect p+s • (-reflect d)) =
    kernel τ u v (p+s • d) + kernel τ u v (p-s • d) := by
  rw [show reflect p+s • (-reflect d) = reflect (p-s • d) by
    rw [map_sub,map_smul,smul_neg,sub_eq_add_neg], kernel_reflect]

/-- Both physical circle queries have zero integrated first-order coefficient.
Smooth sites use the same activation on the circle as on the grid. Frozen
sites retain each pair's own initial test-input gate at every angle. -/
theorem angular_smooth_and_frozen (F : Family N L τ T) (σ : ℝ → ℝ)
    (hσ : ContDiff ℝ 3 σ) (i : Fin N) (r : Fin N → ℝ) :
    let D := fun (u : ℝ → Fin L → Site) (v : Fin L → Site) =>
      ∫ a, ∑ j, (drift τ (u a j) (v j) (F.train j) (r,F.init j) +
        drift τ (u a j) (v j) (F.train j) (r,reflect (F.init j))) ∂angles
    D (fun a _ => smoothSite σ hσ (anglePoint a)) (fun _ => smoothSite σ hσ (circleGrid N i)) = 0 ∧
    D (fun a j => globalFrozen (F.init j).2 (anglePoint a))
      (fun j => globalFrozen (F.init j).2 (circleGrid N i)) = 0 :=
  ⟨angular_drift_zero F _ _ r, angular_drift_zero F _ _ r⟩

/-- Passing quantitative per-angle motion estimates to the empirical circle
row retains the same order using an integrable envelope for their constants. -/
theorem circleRow_quadratic {L : ℕ} (c τ ε t : ℝ) (u : ℝ → Fin L → Site)
    (v : Fin L → Site) (P M : Fin L → ℝ → Param) {B : ℝ → ℝ}
    (h0 : Integrable (fun a => empirical c τ (u a) v P M 0) angles)
    (ht : Integrable (fun a => empirical c τ (u a) v P M t) angles)
    (hB : Integrable B angles)
    (h : ∀ᵐ a ∂angles, |empirical c τ (u a) v P M t-empirical c τ (u a) v P M 0| ≤ B a*ε^2) :
    |circleRow c τ u v P M t-circleRow c τ u v P M 0| ≤
      (1/(2*Real.pi))*((∫ a, B a ∂angles)*ε^2) := by
  have key := norm_integral_le_of_norm_le
    (f:=fun a => empirical c τ (u a) v P M t-empirical c τ (u a) v P M 0) (hB.mul_const (ε^2))
    (by simpa only [Real.norm_eq_abs] using h)
  unfold circleRow
  rw [← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < 1/(2*Real.pi)), ← integral_sub ht h0]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simpa only [Real.norm_eq_abs, integral_mul_const] using key

end MirrorParity
