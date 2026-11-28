module
public import N3KappaPaths
public import KappaPathTrace
public import InwardSelection
import all N3KappaPaths
import all N3KappaTransport
import all N3KappaEnvelope
import all N3Kappa
import all KappaGateEnvelope
import all KappaPositive
import all KappaLargeGrid
import all KappaPathTrace
import all ClarkeKink
import all InwardSelection
import Mathlib.Tactic

/-! The three-node contrast as an integral of the gates of arbitrary measurable
paired Clarke trajectories, including all capture and release histories. -/
public section
noncomputable section
open Real Set MeasureTheory Filter CircleKink CircleKappa CircleKappaGate
open CircleKappaLargeGrid CircleThroughSelection CircleFiniteWidth.N3RateData
namespace CircleKappaThree

def faceFlux {a b c C : ℝ} (f : PathFamily 3 a b c C) (t : ℝ) :=
  projected (C*decay b t) (self a b c t) (f.gp t) (f.gm t)

structure ThreeFaces (τ : ℝ) where
  main : PathFamily 3 (rate0 τ) (rate1 τ) 1 (1/4)
  center : PathFamily 3 (rate0 τ) (rate1 τ) (-1/2) 0
  oblique : PathFamily 3 (rate0 τ) (rate1 τ) (-1/2) (-1/4)

def threeFlux {τ : ℝ} (f : ThreeFaces τ) (t : ℝ) :=
  faceFlux f.main t + faceFlux f.center t + faceFlux f.oblique t

def physicalOrientation (s : ThreeFaces (1/2)) (f : ThreeFaces 2) :=
  (3/π)*(4*rowFactor 2*(∫ t, threeFlux f t ∂μ)-(rowFactor (1/2)/4)*(∫ t, threeFlux s t ∂μ))

def physicalThree (s : Bool → ThreeFaces (1/2)) (f : Bool → ThreeFaces 2) :=
  (physicalOrientation (s false) (f false) + physicalOrientation (s true) (f true))/2

private theorem vel_ids (a b c C t : ℝ) :
    leftV 3 a b c C t= -leftSpeed a b c C t ∧ rightV 3 a b c C t=rightDepth a b c C t := by
  unfold leftV rightV selfVelocity leftSpeed rightDepth self
  constructor <;> ring

private def fromPhysical {a b c C : ℝ} (f : PathFamily 3 a b c C) : PairedPaths a b c C where
  pathP := f.xp
  pathM := f.xm
  gateP := f.gp
  gateM := f.gm
  initP := f.xp0
  initM := f.xm0
  acP := fun z t ht => (f.pos z).ac 0 t le_rfl ht
  acM := fun z t ht => (f.neg z).ac 0 t le_rfl ht
  graphP := fun t z ht => f.gp_gate t ht z
  graphM := fun t z ht => f.gm_gate t ht z
  dynP := by
    intro z t ht
    rw [←restrict_Ioc_eq_restrict_Icc]
    filter_upwards [(f.pos z).ode 0 t le_rfl ht] with u hu
    rw [hu.2.deriv]
    exact force_from_graph _ _ _ _ _ _
  dynM := by
    intro z t ht
    rw [←restrict_Ioc_eq_restrict_Icc]
    filter_upwards [(f.neg z).ode 0 t le_rfl ht] with u hu
    rw [hu.2.deriv,←force_from_graph]
    unfold normalVelocity leftV rightV selfVelocity self
    ring
  measP := fun _ _ => f.gp_meas.comp (measurable_const.prodMk measurable_id)
  measM := fun _ _ => f.gm_meas.comp (measurable_const.prodMk measurable_id)
  timeMeas := by
    have hm (p : ℕ) : Measurable (fun t => D p (f.gp t) (f.gm t)) := by
      apply StronglyMeasurable.measurable
      apply StronglyMeasurable.integral_prod_right
      apply Measurable.stronglyMeasurable
      have ini : Measurable initGate := Measurable.ite measurableSet_Ioi measurable_const measurable_const
      exact ((f.gp_meas.pow_const p).add (f.gm_meas.pow_const p)).sub
        (measurable_const.mul (ini.comp measurable_snd))
    apply Measurable.aestronglyMeasurable
    unfold projected self decay
    fun_prop (disch := first | exact hm 1 | exact hm 2)

private theorem moment_inward {a b c C t : ℝ} {f : PathFamily 3 a b c C}
    (hg : ∀ᵐ z : ℝ, f.gp t z=initialGate z ∧
        f.gm t z=contactGate (leftClock a b c C t) (rightClock a b c C t)
          (1/2-C*decay b t/self a b c t) z) : faceFlux f t=inwardRaw a b c C t := by
  have mom (p : ℕ) : D (p+1) (f.gp t) (f.gm t) =
      moment (leftClock a b c C t) (rightClock a b c C t) (1/2-C*decay b t/self a b c t) p := by
    apply integral_congr_ae
    filter_upwards [hg] with z hz
    rw [traceDensity,hz.1,hz.2]
    unfold initialGate initGate
    split <;> simp
    ring
  unfold faceFlux projected inwardRaw projectedFace
  rw [show (1:ℕ)=0+1 by decide, mom 0,mom 1]
  unfold leftClock rightClock
  ring

private theorem inward_eq {a b c C T : ℝ} (f : PathFamily 3 a b c C) (pa : 0<a) (pb : 0<b)
    (ht : 0≤T) (hsg : ∀ t∈Icc 0 T, InwardAt a b c C t) :
    ∀ᵐ t ∂volume.restrict (Ioc 0 T), faceFlux f t=inwardRaw a b c C t := by
  let l := leftSpeed a b c C
  let r := fun t => -rightDepth a b c C t
  have vel (t : ℝ) : -l t = leftV 3 a b c C t ∧ -r t=rightV 3 a b c C t := by
    simp only [l,r,neg_neg]
    exact ⟨(vel_ids ..).1.symm,(vel_ids ..).2.symm⟩
  let p : CircleInwardSelection.Ensemble T (fun t=> -l t) (fun t=> -r t) f.gp := {
    path := f.xp, start := f.xp0, ac := fun z t h => (f.pos z).ac 0 t le_rfl h.1,
    ode := fun z => (f.pos z).ode 0 T le_rfl ht |>.mono (fun u hu => by simpa only [(vel u).1,(vel u).2] using hu),
    joint := f.gp_meas.comp measurable_swap }
  let m : CircleInwardSelection.Ensemble T l r f.gm := {
    path := f.xm, start := f.xm0, ac := fun z t h => (f.neg z).ac 0 t le_rfl h.1,
    ode := fun z => (f.neg z).ode 0 T le_rfl ht |>.mono (fun u hu => by simpa only [←(vel u).1,←(vel u).2,neg_neg] using hu),
    joint := f.gm_meas.comp measurable_swap }
  have d := clocks_deriv pa pb c C
  have S := CircleInwardSelection.paired_gates p m (clocks_zero a b c C).1 (clocks_zero a b c C).2
    (by unfold leftClock cumSelf kick decay;fun_prop)
    (by unfold rightClock cumSelf kick decay;fun_prop)
    (by unfold l leftSpeed self decay;fun_prop)
    (by unfold r rightDepth self decay;fun_prop)
    (fun x => (d x).1) (fun x => by simpa [r] using (d x).2)
    (fun x hx => ⟨(hsg x hx).1,neg_neg_of_pos (hsg x hx).2⟩)
  filter_upwards [S,ae_restrict_mem measurableSet_Ioc] with t hg ht'
  apply moment_inward
  simpa only [l,r,clocks_slide (hsg t ⟨ht'.1.le,ht'.2⟩)] using hg

private theorem moment_through {a b c C t : ℝ} {f : PathFamily 3 a b c C}
    (hg : ∀ᵐ z : ℝ,
      f.gp t z=crossMinus (-(C*kick b t)-cumSelf a b c t/2) z ∧
      f.gm t z=crossPlus (-(C*kick b t)+cumSelf a b c t/2) z) : faceFlux f t=throughRaw a b c C t := by
  have mom (p : ℕ) : D (p+1) (f.gp t) (f.gm t) =
      crossingMoment (-(C*kick b t)+cumSelf a b c t/2) (-(C*kick b t)-cumSelf a b c t/2) p := by
    apply integral_congr_ae
    filter_upwards [hg] with z hz
    rw [traceDensity,hz.1,hz.2]
    unfold initialGate initGate
    split <;> simp <;> ring
  unfold faceFlux projected throughRaw projectedFace
  rw [show (1:ℕ)=0+1 by decide,mom 0,mom 1]
  ring

private theorem through_eq {a b c C t T : ℝ} (f : PathFamily 3 a b c C)
    (pa : 0<a) (pb : 0<b) (ht : t∈Icc 0 T) (hsg : ∀ x∈Icc 0 T, ThroughAt a b c C x) :
    faceFlux f t=throughRaw a b c C t := by
  let l := leftV 3 a b c C
  let r := rightV 3 a b c C
  let L := ∫ u in (0:ℝ)..t, l u
  let R := ∫ u in (0:ℝ)..t, r u
  have hl : Continuous l := by unfold l leftV selfVelocity decay;fun_prop
  have hr : Continuous r := by unfold r rightV selfVelocity decay;fun_prop
  have sl (u : ℝ) (hu : u∈Icc 0 T) : 0 < -l u := by
    change 0 < -(leftV 3 a b c C u)
    rw [(vel_ids ..).1,neg_neg]
    exact (hsg u hu).1
  have sr (u : ℝ) (hu : u∈Icc 0 T) : 0 < -r u := by
    change 0 < -(rightV 3 a b c C u)
    rw [(vel_ids ..).2]
    exact neg_pos.mpr (hsg u hu).2
  have ids := integrated_speeds (N:=3) (c:=c) (C:=C) (t:=t) pa pb
  have eL : -L= -(C*kick b t)+cumSelf a b c t/2 := by
    dsimp [L,l];rw [ids.1];unfold selfKick cumSelf;ring
  have eR : -R= -(C*kick b t)-cumSelf a b c t/2 := by
    dsimp [R,r];rw [ids.2];unfold selfKick cumSelf;ring
  apply moment_through
  filter_upwards [volume.ae_ne (-R),volume.ae_ne L] with z hz hi
  have sol : Characteristic (fun u => -(-l u)) (fun u => -(-r u)) (f.xp z) (fun u => f.gp u z) := by
    simpa only [neg_neg] using f.pos z
  have pg := minus_gate_on (l:=fun u => -l u) (r:=fun u => -r u) sol hl.neg hr.neg sl sr
    ht.1 ht.2 (f.gp_gate t ht.1 z) (by simpa only [f.xp0,intervalIntegral.integral_neg] using hz)
  have mg := plus_gate_on (f.neg z) hl.neg hr.neg sl sr
    ht.1 ht.2 (f.gm_gate t ht.1 z) (by simpa only [f.xm0,intervalIntegral.integral_neg,neg_neg] using hi)
  rw [intervalIntegral.integral_neg] at pg mg
  change f.gp t z=crossMinus (-R) (f.xp z 0) at pg
  change f.gm t z=crossPlus (-L) (f.xm z 0) at mg
  simpa only [f.xp0,f.xm0,eL,eR] using And.intro pg mg

private theorem restrict_window {P : ℝ → Prop} {T : ℝ} (h : ∀ᵐ t ∂volume.restrict (Ioc 0 T), P t) :
    ∀ᵐ t ∂μ, t≤T → P t := by
  filter_upwards [ae_restrict_of_ae (μ:=volume) ((ae_restrict_iff' measurableSet_Ioc).mp h),
    ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t ht hp hT
  exact ht ⟨hp,hT⟩

private theorem all_windows {P : ℝ → Prop} (h : ∀ n : ℕ, ∀ᵐ t ∂volume.restrict (Ioc 0 (n:ℝ)), P t) :
    ∀ᵐ t ∂μ, P t := by
  have H : ∀ᵐ t ∂μ, ∀ n : ℕ, t≤(n:ℝ) → P t := ae_all_iff.mpr (fun n => restrict_window (h n))
  filter_upwards [H] with t ht
  obtain ⟨n,hn⟩ := exists_nat_ge t
  exact ht n hn

private def actualTails (s : ThreeFaces (1/2)) (f : ThreeFaces 2) : ThreeTails :=
  ThreePaths.tails ⟨fromPhysical s.main,fromPhysical s.center,fromPhysical f.oblique⟩

private theorem physical_rates (s : ThreeFaces (1/2)) (f : ThreeFaces 2) :
    (∀ᵐ t ∂μ, threeFlux f t = fastRaw _ _ (actualTails s f).fastOblique t) ∧
    (∀ᵐ t ∂μ, threeFlux s t = slowRaw _ _ (actualTails s f).slowMain (actualTails s f).slowCenter t) := by
  have pf : 0<rate0 2 := by linarith [fast_bounds.1]
  have qf : 0<rate1 2 := by linarith [fast_bounds.2.2.1]
  have ps : 0<rate0 (1/2) := by linarith [slow_bounds.1]
  have qs : 0<rate1 (1/2) := by linarith [slow_bounds.2.2.1]
  have fm := all_windows (fun n => inward_eq f.main pf qf (Nat.cast_nonneg n) (fun _ hu => (fast_windows hu.1).1.1))
  have fc := all_windows (fun n => inward_eq f.center pf qf (Nat.cast_nonneg n) (fun _ hu => (fast_windows hu.1).1.2))
  have sm := restrict_window (inward_eq s.main ps qs (by norm_num : (0:ℝ)≤20) (fun _ hu => ((slow_windows hu.1).1 hu.2).1))
  have sc := restrict_window (inward_eq s.center ps qs (by norm_num : (0:ℝ)≤20) (fun _ hu => ((slow_windows hu.1).1 hu.2).2))
  constructor
  · filter_upwards [fm,fc,ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t m k ht
    unfold threeFlux fastRaw
    rw [m,k]
    split_ifs with he
    · rw [through_eq f.oblique pf qf ⟨ht.le,he⟩ (fun _ hu => (fast_windows hu.1).2 hu.2)]
    · rfl
  · filter_upwards [sm,sc,ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t m k ht
    unfold threeFlux slowRaw
    rw [through_eq s.oblique ps qs (T:=t) ⟨ht.le,le_rfl⟩ (fun _ hu => (slow_windows hu.1).2)]
    split_ifs with he
    · rw [m he,k he]
    · rfl

private theorem physicalOrientation_eq (s : ThreeFaces (1/2)) (f : ThreeFaces 2) :
    physicalOrientation s f = orientationCoefficient (actualTails s f) := by
  unfold physicalOrientation orientationCoefficient
  rw [integral_congr_ae (physical_rates s f).1,integral_congr_ae (physical_rates s f).2]

/-- All three raw Lebesgue face projections are absolutely integrable in positive physical time,
at either rate or, more generally, at any two positive mode decay rates. -/
theorem faceFlux_integrable {a b c C : ℝ} (f : PathFamily 3 a b c C) (pa : 0<a) (pb : 0<b) :
    Integrable (faceFlux f) μ := itail pa pb ((fromPhysical f).toFaceTail pa pb)

theorem threeFlux_integrable {τ : ℝ} (f : ThreeFaces τ) (pa : 0<rate0 τ) (pb : 0<rate1 τ) :
    Integrable (threeFlux f) μ :=
  ((faceFlux_integrable f.main pa pb).add (faceFlux_integrable f.center pa pb)).add
    (faceFlux_integrable f.oblique pa pb)

/-- Certified lower bound on the signed contrast computed directly from the
raw first and second gate moments of any measurable paired Clarke paths at
both rates. No switch choices or release tables enter the input. -/
theorem physicalThree_positive (s : Bool → ThreeFaces (1/2)) (f : Bool → ThreeFaces 2) :
    0.02 < physicalThree s f := by
  unfold physicalThree
  rw [physicalOrientation_eq,physicalOrientation_eq]
  exact mixedThree_positive _ _

end CircleKappaThree
