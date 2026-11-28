module
public import N3Kappa
import all N3Kappa
import all N3KappaEnvelope
import all N3KappaTransport
import all KappaPositive
import all ClarkeKink
import all KappaGateEnvelope
import Mathlib.Tactic

/-! Connection between the normalized Clarke equations and the travel tubes
used for the certified three-node contrast. The time coordinate precedes the
initial normal label in each gate trace. -/
public section
noncomputable section
open Real Set MeasureTheory CircleKappa CircleKink CircleKappaGate
open CircleFiniteWidth.N3RateData
namespace CircleKappaThree

def force (a b c C g t : ℝ) := C*decay b t + (g-1/2)*self a b c t

theorem force_from_graph (a b c C g t : ℝ) :
    normalVelocity (C*decay b t - self a b c t/2)
      (C*decay b t + self a b c t/2) g = force a b c C g t := by
  unfold normalVelocity force
  ring

def speedEnvelope (a b c C t : ℝ) :=
  (|C| + |c|/6)*decay b t + (1/6)*decay a t

theorem force_bound {a b c C g t : ℝ} (hg : g ∈ Icc (0:ℝ) 1) :
    |force a b c C g t| ≤ speedEnvelope a b c C t := by
  have ha : 0 ≤ decay a t := (exp_pos _).le
  have hb : 0 ≤ decay b t := (exp_pos _).le
  have hhalf : |g-1/2| ≤ 1/2 := abs_le.mpr ⟨by linarith [hg.1], by linarith [hg.2]⟩
  have hs : |self a b c t| ≤ (decay a t + |c| *decay b t)/3 := by
    unfold self
    rw [abs_div,abs_of_nonneg (by norm_num : (0:ℝ)≤3)]
    gcongr
    simpa [abs_mul,abs_of_nonneg ha,abs_of_nonneg hb] using abs_add_le (decay a t) (c*decay b t)
  unfold force speedEnvelope
  calc
    _ ≤ |C*decay b t| + |(g-1/2)*self a b c t| := abs_add_le _ _
    _ ≤ |C| *decay b t + (1/2)*((decay a t + |c| *decay b t)/3) := by
      rw [abs_mul,abs_of_nonneg hb,abs_mul]
      gcongr
    _ = _ := by ring

private theorem travel_nonneg {a b c C : ℝ} (pa : 0<a) (pb : 0<b) :
    0 ≤ travel a b c C := by unfold travel; positivity

private theorem ispeed (a b c C t : ℝ) : IntervalIntegrable (speedEnvelope a b c C) volume 0 t := by
  apply Continuous.intervalIntegrable; unfold speedEnvelope decay;fun_prop

theorem integrated_speed {a b c C : ℝ} (pa : 0<a) (pb : 0<b) (t : ℝ) :
    (∫ u in (0:ℝ)..t, speedEnvelope a b c C u) ≤ travel a b c C := by
  have k (r : ℝ) (hr : 0<r) : kick r t ≤ 1/r := by
    unfold kick
    exact div_le_div_of_nonneg_right (by linarith [decay_nonneg r t]) hr.le
  unfold speedEnvelope travel
  rw [intervalIntegral.integral_add (by unfold decay;apply Continuous.intervalIntegrable;fun_prop)
    (by unfold decay;apply Continuous.intervalIntegrable;fun_prop),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    integrated_decay pa,integrated_decay pb]
  calc
    _ ≤ (|C|+|c|/6)*(1/b)+(1/6)*(1/a) := by gcongr <;> apply k <;> assumption
    _ = _ := by ring

/-- A pair of true normalized scalar paths, with the original initial labels,
measurable spatial gates and the almost-everywhere Clarke equations.
Measurability of the time projection is stated explicitly. -/
structure PairedPaths (a b c C : ℝ) where
  pathP : ℝ → ℝ → ℝ
  pathM : ℝ → ℝ → ℝ
  gateP : ℝ → ℝ → ℝ
  gateM : ℝ → ℝ → ℝ
  initP : ∀ z, pathP z 0=z
  initM : ∀ z, pathM z 0=z
  acP : ∀ z t, 0≤t → AbsolutelyContinuousOnInterval (pathP z) 0 t
  acM : ∀ z t, 0≤t → AbsolutelyContinuousOnInterval (pathM z) 0 t
  graphP : ∀ t z, 0≤t → GateAt (pathP z t) (gateP t z)
  graphM : ∀ t z, 0≤t → GateAt (pathM z t) (gateM t z)
  dynP : ∀ z t, 0≤t → ∀ᵐ u ∂volume.restrict (Icc 0 t),
    deriv (pathP z) u = force a b c C (gateP u z) u
  dynM : ∀ z t, 0≤t → ∀ᵐ u ∂volume.restrict (Icc 0 t),
    deriv (pathM z) u = -force a b c C (gateM u z) u
  measP : ∀ t, 0≤t → Measurable (gateP t)
  measM : ∀ t, 0≤t → Measurable (gateM t)
  timeMeas : AEStronglyMeasurable (fun t => projected (C*decay b t) (self a b c t) (gateP t) (gateM t)) μ

def PairedPaths.toFaceTail {a b c C : ℝ} (p : PairedPaths a b c C) (pa : 0<a) (pb : 0<b) :
    FaceTail a b c C where
  plus := p.gateP
  minus := p.gateM
  measurable := p.timeMeas
  tube := by
    intro t ht
    apply tube_of_paths ht (travel_nonneg pa pb) p.pathP p.pathM p.initP p.initM
      (fun z => p.acP z t ht) (fun z => p.acM z t ht) (ispeed a b c C t) (integrated_speed pa pb t)
    · intro z
      filter_upwards [p.dynP z t ht,ae_restrict_mem (μ:=volume) measurableSet_Icc] with u hu hI
      rw [hu]
      exact force_bound ⟨(p.graphP u z hI.1).1,(p.graphP u z hI.1).2.1⟩
    · intro z
      filter_upwards [p.dynM z t ht,ae_restrict_mem (μ:=volume) measurableSet_Icc] with u hu hI
      rw [hu,abs_neg]
      exact force_bound ⟨(p.graphM u z hI.1).1,(p.graphM u z hI.1).2.1⟩
    · exact p.measP t ht
    · exact p.measM t ht
    · exact fun z => ⟨(p.graphP t z ht).1,(p.graphP t z ht).2.1⟩
    · exact fun z => ⟨(p.graphM t z ht).1,(p.graphM t z ht).2.1⟩
    · exact fun z => (p.graphP t z ht).2.2
    · exact fun z => (p.graphM t z ht).2.2

structure ThreePaths where
  slowMain : PairedPaths (rate0 (1/2)) (rate1 (1/2)) 1 (1/4)
  slowCenter : PairedPaths (rate0 (1/2)) (rate1 (1/2)) (-1/2) 0
  fastOblique : PairedPaths (rate0 2) (rate1 2) (-1/2) (-1/4)

def ThreePaths.tails (p : ThreePaths) : ThreeTails where
  slowMain := p.slowMain.toFaceTail (by linarith [slow_bounds.1]) (by linarith [slow_bounds.2.2.1])
  slowCenter := p.slowCenter.toFaceTail (by linarith [slow_bounds.1]) (by linarith [slow_bounds.2.2.1])
  fastOblique := p.fastOblique.toFaceTail (by linarith [fast_bounds.1]) (by linarith [fast_bounds.2.2.1])

/-- The unknown release histories in the contrast may be taken from arbitrary
actual Clarke solutions satisfying the stated spatial and temporal measurability. -/
theorem paths_positive (left right : ThreePaths) : 0.02 < mixedThree left.tails right.tails :=
  mixedThree_positive _ _

/-- Signed one-sided velocities of the negative-readout characteristic,
together with the primitives vanishing at the initial time. -/
def leftSpeed (a b c C t : ℝ) := self a b c t/2 - C*decay b t
def rightDepth (a b c C t : ℝ) := self a b c t/2 + C*decay b t
def leftClock (a b c C t : ℝ) := cumSelf a b c t/2 - C*kick b t
def rightClock (a b c C t : ℝ) := cumSelf a b c t/2 + C*kick b t

theorem kick_deriv {a : ℝ} (ha : 0<a) (t : ℝ) : HasDerivAt (kick a) (decay a t) t := by
  have h := (((((hasDerivAt_id t).const_mul (-a)).exp).const_sub 1).div_const a)
  convert h using 1
  · rfl
  · dsimp [decay]
    field_simp

theorem clocks_deriv {a b : ℝ} (pa : 0<a) (pb : 0<b) (c C t : ℝ) :
    HasDerivAt (leftClock a b c C) (leftSpeed a b c C t) t ∧
    HasDerivAt (rightClock a b c C) (rightDepth a b c C t) t := by
  have A := kick_deriv pa t
  have B := kick_deriv pb t
  have d := (((A.add (B.const_mul c)).div_const 3).div_const 2)
  exact ⟨d.sub (B.const_mul C),d.add (B.const_mul C)⟩

theorem clocks_zero (a b c C : ℝ) :
    leftClock a b c C 0=0 ∧ rightClock a b c C 0=0 := by
  simp [leftClock,rightClock,cumSelf,kick,decay]

def InwardAt (a b c C t : ℝ) := 0<leftSpeed a b c C t ∧ 0<rightDepth a b c C t
def ThroughAt (a b c C t : ℝ) := 0<leftSpeed a b c C t ∧ rightDepth a b c C t<0

private theorem classify {a b t : ℝ} :
    (decay b t < 2*decay a t → InwardAt a b 1 (1/4) t ∧ InwardAt a b (-1/2) 0 t) ∧
    (decay a t < 2*decay b t → ThroughAt a b (-1/2) (-1/4) t) := by
  have A : 0 < decay a t := exp_pos _
  have B : 0 < decay b t := exp_pos _
  dsimp [InwardAt, ThroughAt,leftSpeed,rightDepth,self]
  constructor
  · intro h
    exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩
  · intro h
    exact ⟨by linarith,by linarith⟩

/-- Exact sign classification of all fast and slow three-point windows.
In particular the unspecified tail can start strictly before the physical
reversal without changing the bound. -/
theorem fast_windows {t : ℝ} (ht : 0≤t) :
    (InwardAt (rate0 2) (rate1 2) 1 (1/4) t ∧ InwardAt (rate0 2) (rate1 2) (-1/2) 0 t) ∧
    (t≤5 → ThroughAt (rate0 2) (rate1 2) (-1/2) (-1/4) t) := by
  rcases fast_bounds with ⟨ha,hA,hb,hB,_⟩
  refine ⟨classify.1 ?_, fun h => classify.2 ?_⟩
  · exact (decay_mono (by linarith : rate0 2 ≤ rate1 2) ht).trans_lt
      (lt_two_mul_self (show 0<decay (rate0 2) t from exp_pos _))
  · apply decay_ratio
    have d : rate1 2-rate0 2 ≤ 0.113 := by linarith
    linarith [mul_le_mul_of_nonneg_right d ht,Real.log_two_gt_d9]

theorem slow_windows {t : ℝ} (ht : 0≤t) :
    (t≤20 → InwardAt (rate0 (1/2)) (rate1 (1/2)) 1 (1/4) t ∧
      InwardAt (rate0 (1/2)) (rate1 (1/2)) (-1/2) 0 t) ∧
    ThroughAt (rate0 (1/2)) (rate1 (1/2)) (-1/2) (-1/4) t := by
  rcases slow_bounds with ⟨ha,hA,hb,hB,_⟩
  refine ⟨fun h => classify.1 ?_, classify.2 ?_⟩
  · apply decay_ratio
    have d : rate0 (1/2)-rate1 (1/2) ≤ 0.014 := by linarith
    linarith [mul_le_mul_of_nonneg_right d ht,Real.log_two_gt_d9]
  · exact (decay_mono (by linarith : rate1 (1/2) ≤ rate0 (1/2)) ht).trans_lt
      (lt_two_mul_self (show 0<decay (rate1 (1/2)) t from exp_pos _))

theorem clocks_slide {a b c C t : ℝ} (h : InwardAt a b c C t) :
    slideGate (leftSpeed a b c C t) (-rightDepth a b c C t) =
    1/2 - C*decay b t/self a b c t := by
  have sp : 0<self a b c t := by
    obtain ⟨hl,hr⟩ := h
    unfold leftSpeed at hl
    unfold rightDepth at hr
    linarith
  unfold slideGate leftSpeed rightDepth
  rw [show self a b c t/2-C*decay b t - -(self a b c t/2+C*decay b t) = self a b c t by ring]
  field_simp

/-- Contact trajectories on both entering sides satisfy the actual variable-rate
Clarke equation away from the arrival label. That label has zero spatial mass. -/
theorem inward_contact_solves {a b c C t : ℝ} (pa : 0<a) (pb : 0<b) (hi : InwardAt a b c C t) (z : ℝ) :
    (z≤0 → z+leftClock a b c C t≠0 →
      SolvesAt (leftSpeed a b c C t) (-rightDepth a b c C t)
        (caughtLeft z (leftClock a b c C))
        (fun x => contactGate (leftClock a b c C x) (rightClock a b c C x)
          (slideGate (leftSpeed a b c C x) (-rightDepth a b c C x)) z) t) ∧
    (0<z → z-rightClock a b c C t≠0 →
      SolvesAt (leftSpeed a b c C t) (-rightDepth a b c C t)
        (caughtRight z (rightClock a b c C))
        (fun x => contactGate (leftClock a b c C x) (rightClock a b c C x)
          (slideGate (leftSpeed a b c C x) (-rightDepth a b c C x)) z) t) := by
  obtain ⟨l,r⟩ := clocks_deriv pa pb c C t
  constructor
  · exact fun hz he => caughtLeft_solves (l:=leftSpeed a b c C) (r:=fun x => -rightDepth a b c C x) hz hi.1 (neg_neg_of_pos hi.2) l he
  · exact fun hz he => caughtRight_solves (l:=leftSpeed a b c C) (r:=fun x => -rightDepth a b c C x) hz hi.1 (neg_neg_of_pos hi.2) (by simpa using r) he

end CircleKappaThree
