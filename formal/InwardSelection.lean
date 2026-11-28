module
public import KappaRepeller
public import ClarkeKink
import all ClarkeKink
import Mathlib.Tactic

/-! Identification of the attracted gate for an arbitrary absolutely continuous
Clarke trajectory on an inward interval. The position contracts to its explicit
stopped characteristic, and equality of velocities identifies the gate on the
interval's interior, including the positive-measure set of sliding labels. -/
public section
noncomputable section
open Real Set Filter MeasureTheory CircleKink
open scoped Topology
namespace CircleInwardSelection

def caught (L R : ℝ → ℝ) (z : ℝ) := if z≤0 then caughtLeft z L else caughtRight z R

private theorem avoid_level {T : ℝ} {F : ℝ → ℝ} (h : StrictMonoOn F (Icc 0 T)) (v : ℝ) :
    ∀ᵐ t ∂volume.restrict (Ioc 0 T), F t≠v := by
  let E := {t | t ∈ Ioc (0:ℝ) T ∧ F t=v}
  have he : E.Subsingleton := fun x hx y hy =>
    h.injOn ⟨hx.1.1.le,hx.1.2⟩ ⟨hy.1.1.le,hy.1.2⟩ (hx.2.trans hy.2.symm)
  apply (ae_restrict_iff' measurableSet_Ioc).2
  filter_upwards [he.countable.ae_notMem volume] with t ht hI hf
  exact ht ⟨hI,hf⟩

theorem gate_eq {T z : ℝ} {X G l r L R : ℝ → ℝ}
    (ac : ∀ t ∈ Icc 0 T, AbsolutelyContinuousOnInterval X 0 t)
    (ode : ∀ᵐ t ∂volume.restrict (Ioc 0 T), SolvesAt (l t) (r t) X G t)
    (init : X 0=z) (L0 : L 0=0) (R0 : R 0=0)
    (cL : ContDiff ℝ 1 L) (cR : ContDiff ℝ 1 R)
    (dL : ∀ t, HasDerivAt L (l t) t) (dR : ∀ t, HasDerivAt R (-r t) t)
    (sgn : ∀ t∈Icc 0 T, 0<l t ∧ r t<0) :
    ∀ᵐ t ∂volume.restrict (Ioc 0 T), G t=contactGate (L t) (R t) (slideGate (l t) (r t)) z := by
  let Y := caught L R z
  let g := fun t => contactGate (L t) (R t) (slideGate (l t) (r t)) z
  have mL : StrictMonoOn L (Icc 0 T) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc ..) cL.continuous.continuousOn
    intro t ht
    rw [(dL t).deriv]
    exact (sgn t (interior_subset ht)).1
  have mR : StrictMonoOn R (Icc 0 T) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc ..) cR.continuous.continuousOn
    intro t ht
    rw [(dR t).deriv]
    exact neg_pos.mpr (sgn t (interior_subset ht)).2
  have odeY : ∀ᵐ t ∂volume.restrict (Ioc 0 T), SolvesAt (l t) (r t) Y g t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc,avoid_level mL (-z),avoid_level mR z]
      with t ht hL hR
    obtain ⟨lp,rn⟩ := sgn t ⟨ht.1.le,ht.2⟩
    by_cases hz : z≤0
    · simpa only [Y,caught,ite_eq_left hz,g] using caughtLeft_solves
        (L:=L) (R:=R) hz lp rn (dL t) (fun e => hL (by linarith) : z+L t≠0)
    · simpa only [Y,caught,ite_eq_right hz,g] using caughtRight_solves
        (L:=L) (R:=R) (lt_of_not_ge hz) lp rn (dR t) (fun e => hR (by linarith) : z-R t≠0)
  have cY (t : ℝ) : AbsolutelyContinuousOnInterval Y 0 t := by
    by_cases hz : z≤0
    · simp only [Y,caught,ite_eq_left hz]
      apply (LipschitzWith.id (α:=ℝ)).min_const (0:ℝ) |>.comp_absolutelyContinuousOnInterval
      exact (contDiff_const.add cL).contDiffOn.absolutelyContinuousOnInterval
    · simp only [Y,caught,ite_eq_right hz]
      apply (LipschitzWith.id (α:=ℝ)).max_const (0:ℝ) |>.comp_absolutelyContinuousOnInterval
      exact (contDiff_const.sub cR).contDiffOn.absolutelyContinuousOnInterval
  have matchX : EqOn X Y (Icc 0 T) := by
    intro t ht
    apply inward_unique ht.1 (ac t ht) (cY t)
    · have sub : Ioc (0:ℝ) t ⊆ Ioc 0 T := Ioc_subset_Ioc_right ht.2
      have mon := ae_mono (Measure.restrict_mono_set (μ:=volume) sub)
      filter_upwards [ode.filter_mono mon,odeY.filter_mono mon,ae_restrict_mem measurableSet_Ioc]
        with u hx hy hu
      have sig := sgn u ⟨hu.1.le,hu.2.trans ht.2⟩
      exact ⟨by linarith [sig.1,sig.2],hx,hy⟩
    · rw [init]
      by_cases hz : z≤0 <;> simp [Y,caught,caughtLeft,caughtRight,L0,R0,hz,le_of_not_ge]
  filter_upwards [ode,odeY,ae_restrict_mem measurableSet_Ioc,ae_restrict_of_ae (μ:=volume) ((Set.countable_singleton T).ae_notMem volume)]
    with t gx gy ht hne
  have ti : t∈Ioo (0:ℝ) T := ⟨ht.1,lt_of_le_of_ne ht.2 hne⟩
  have loc := matchX.eventuallyEq_of_mem (mem_of_superset (isOpen_Ioo.mem_nhds ti) Ioo_subset_Icc_self)
  have vel := gx.2.unique (gy.2.congr_of_eventuallyEq loc)
  change G t = g t
  have sig := sgn t ⟨ht.1.le,ht.2⟩
  unfold normalVelocity at vel
  have eq : (G t - g t)*(l t-r t)=0 := by linarith only [vel]
  exact sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_right (by linarith [sig.1,sig.2]))

/-- Absolutely continuous paths carrying the gate from its original label.
The gate has arguments time, then label, as in the face integral. -/
structure Ensemble (T : ℝ) (l r : ℝ → ℝ) (gate : ℝ → ℝ → ℝ) where
  path : ℝ → ℝ → ℝ
  start : ∀ z, path z 0=z
  ac : ∀ z t, t∈Icc 0 T → AbsolutelyContinuousOnInterval (path z) 0 t
  ode : ∀ z, ∀ᵐ t ∂volume.restrict (Ioc 0 T), SolvesAt (l t) (r t) (path z) (fun u=>gate u z) t
  joint : Measurable (fun p : ℝ × ℝ => gate p.2 p.1)

/-- Simultaneous identification of the mirrored gates for almost all times
and spatial labels, including the gate of a sliding particle. The gates need
only be jointly measurable and solve the ODE almost everywhere. -/
theorem paired_gates {T : ℝ} {l r L R : ℝ → ℝ} {gp gm : ℝ → ℝ → ℝ}
    (p : Ensemble T (fun t=>-l t) (fun t=>-r t) gp) (m : Ensemble T l r gm)
    (L0 : L 0=0) (R0 : R 0=0) (cL : ContDiff ℝ 1 L) (cR : ContDiff ℝ 1 R)
    (ml : Measurable l) (mr : Measurable r)
    (dL : ∀ t, HasDerivAt L (l t) t) (dR : ∀ t, HasDerivAt R (-r t) t)
    (sgn : ∀ t∈Icc 0 T, 0<l t ∧ r t<0) :
    ∀ᵐ t ∂volume.restrict (Ioc 0 T), ∀ᵐ z : ℝ,
      gp t z=initialGate z ∧ gm t z=contactGate (L t) (R t) (slideGate (l t) (r t)) z := by
  have M : Measurable (fun x : ℝ×ℝ =>
      contactGate (L x.2) (R x.2) (slideGate (l x.2) (r x.2)) x.1) := by
    unfold contactGate slideGate
    apply Measurable.ite (measurableSet_le measurable_fst measurable_const)
    · apply Measurable.ite (measurableSet_le ((cL.continuous.measurable.comp measurable_snd).neg) measurable_fst) _ measurable_const
      exact (ml.comp measurable_snd).div ((ml.comp measurable_snd).sub (mr.comp measurable_snd))
    · apply Measurable.ite (measurableSet_le measurable_fst (cR.continuous.measurable.comp measurable_snd)) _ measurable_const
      exact (ml.comp measurable_snd).div ((ml.comp measurable_snd).sub (mr.comp measurable_snd))
  have I : Measurable (fun x : ℝ×ℝ => initialGate x.1)  := by
    unfold initialGate
    exact Measurable.ite (measurableSet_lt measurable_const measurable_fst) measurable_const measurable_const
  apply (Measure.ae_ae_comm (p:=fun z t => gp t z=initialGate z ∧
    gm t z=contactGate (L t) (R t) (slideGate (l t) (r t)) z) (measurableSet_eq_fun p.joint I |>.inter (measurableSet_eq_fun m.joint M))).1
  filter_upwards [(Set.countable_singleton (0:ℝ)).ae_notMem volume] with z hn
  have N := gate_eq (m.ac z) (m.ode z) (m.start z) L0 R0 cL cR dL dR sgn
  filter_upwards [p.ode z,N,ae_restrict_mem measurableSet_Ioc] with t hP hM ht
  refine ⟨?_,hM⟩
  have sig : (p.path z 0<0 → p.path z t<0) ∧ (0<p.path z 0 → 0<p.path z t) := by
    apply repeller_preserves ht.1.le (p.ac z t ⟨ht.1.le,ht.2⟩) (G:=fun u=> gp u z)
      (l:=fun u => -l u) (r:=fun u=>-r u)
    have sub : Ioc (0:ℝ) t ⊆ Ioc 0 T := Ioc_subset_Ioc_right ht.2
    have mon := ae_mono (Measure.restrict_mono_set volume sub)
    filter_upwards [(p.ode z).filter_mono mon,ae_restrict_mem measurableSet_Ioc] with u h hu
    have h' := sgn u ⟨hu.1.le,hu.2.trans ht.2⟩
    exact ⟨by linarith [h'.1],by linarith [h'.2],h⟩
  rw [p.start z] at sig
  rcases lt_or_gt_of_ne (show z≠0 from hn) with neg|pos
  · simpa [initialGate,not_lt_of_gt neg] using hP.1.2.2.1 (sig.1 neg)
  · simpa [initialGate,pos] using hP.1.2.2.2 (sig.2 pos)

end CircleInwardSelection
