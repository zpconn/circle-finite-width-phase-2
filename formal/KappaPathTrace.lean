module
public import KappaLargeGrid
public import ThroughSelection
import all KappaLargeGrid
import all ThroughSelection
import all ClarkeKink
import all KappaPositive
import Mathlib.Tactic

/-! Actual two-branch absolutely continuous Clarke histories yield finite-grid traces.
The displacement envelope, regular crossing gates, and absolute time integrability
follow from the differential inclusion and joint gate measurability. -/
public section
noncomputable section
open Real Set MeasureTheory Filter CircleKappa CircleKink CircleKappaGate CircleThroughSelection
namespace CircleKappaLargeGrid

@[expose] def leftV (N a b c C t : ℝ) := C*decay b t-selfVelocity N a b c t/2
@[expose] def rightV (N a b c C t : ℝ) := C*decay b t+selfVelocity N a b c t/2

/-- Positions have arguments (label,time); gates have arguments (time,label).
A pointwise representative of the physical gate graph is fixed, while the velocity
inclusion holds almost everywhere in time along each individual path. -/
structure PathFamily (N a b c C : ℝ) where
  xp : ℝ → ℝ → ℝ
  xm : ℝ → ℝ → ℝ
  gp : ℝ → ℝ → ℝ
  gm : ℝ → ℝ → ℝ
  xp0 : ∀ z, xp z 0=z
  xm0 : ∀ z, xm z 0=z
  gp_meas : Measurable (Function.uncurry gp)
  gm_meas : Measurable (Function.uncurry gm)
  gp_gate : ∀ t≥0, ∀ z, GateAt (xp z t) (gp t z)
  gm_gate : ∀ t≥0, ∀ z, GateAt (xm z t) (gm t z)
  pos : ∀ z, Characteristic (leftV N a b c C) (rightV N a b c C) (xp z) (fun t => gp t z)
  neg : ∀ z, Characteristic (fun t => -leftV N a b c C t) (fun t => -rightV N a b c C t)
    (xm z) (fun t => gm t z)

private theorem self_bound {N a b c t : ℝ} (hn : 0<N) (hb : b≤a) (ht : 0≤t) :
    |selfVelocity N a b c t| /2 ≤ mag c/(2*N)*decay b t := by
  have hAB : decay a t ≤ decay b t := exp_le_exp.mpr
    (by nlinarith [mul_nonneg (sub_nonneg.mpr hb) ht])
  have h := affine_envelope (show 0≤decay a t from (exp_pos _).le) hAB c
  unfold selfVelocity
  rw [abs_div,abs_of_pos hn]
  field_simp
  linarith

private theorem cont_left (N a b c C : ℝ) : Continuous (leftV N a b c C) := by
  unfold leftV selfVelocity decay
  fun_prop
private theorem cont_right (N a b c C : ℝ) : Continuous (rightV N a b c C) := by
  unfold rightV selfVelocity decay
  fun_prop

private theorem speed_bound {N a b c C t : ℝ} (hn : 0<N) (hb : b≤a) (ht : 0≤t) :
    |leftV N a b c C t| ≤ reach N c C*decay b t ∧
    |rightV N a b c C t| ≤ reach N c C*decay b t := by
  have h := self_bound (c:=c) hn hb ht
  have hs := abs_sub (C*decay b t) (selfVelocity N a b c t/2)
  have hp := abs_add_le (C*decay b t) (selfVelocity N a b c t/2)
  rw [abs_mul,abs_of_pos (show 0<decay b t from exp_pos _),abs_div,
    abs_of_pos (by norm_num : (0:ℝ)<2)] at hs hp
  unfold leftV rightV reach
  constructor <;> nlinarith

private theorem speed_sign {N a b c C t : ℝ} (hn : 0<N) (hb : b≤a) (ht : 0≤t) :
    (mag c/(2*N)<C → 0<leftV N a b c C t ∧ 0<rightV N a b c C t) ∧
    (mag c/(2*N)< -C → leftV N a b c C t<0 ∧ rightV N a b c C t<0) := by
  have h := self_bound (c:=c) hn hb ht
  have hD : 0<decay b t := exp_pos _
  have low := neg_abs_le (selfVelocity N a b c t)
  have high := le_abs_self (selfVelocity N a b c t)
  unfold leftV rightV
  constructor <;> intro hr <;>
    have hstrict := mul_lt_mul_of_pos_right hr hD <;>
    constructor <;> linarith

private theorem integrated_speeds {N a b c C t : ℝ} (ha : 0<a) (hb : 0<b) :
    (∫ u in (0:ℝ)..t, leftV N a b c C u)=C*kick b t-selfKick N a b c t/2 ∧
    (∫ u in (0:ℝ)..t, rightV N a b c C u)=C*kick b t+selfKick N a b c t/2 := by
  have ac : Continuous (decay a) := by unfold decay; fun_prop
  have bc : Continuous (decay b) := by unfold decay; fun_prop
  have lc : IntervalIntegrable (fun u => C*decay b u) volume 0 t := (bc.const_mul C).intervalIntegrable _ _
  have sc : IntervalIntegrable (fun u => selfVelocity N a b c u/2) volume 0 t := by
    apply Continuous.intervalIntegrable
    unfold selfVelocity; fun_prop
  have si : (∫ u in (0:ℝ)..t, selfVelocity N a b c u/2)=selfKick N a b c t/2 := by
    simp only [selfVelocity,selfKick,intervalIntegral.integral_div,
      intervalIntegral.integral_add (ac.intervalIntegrable _ _) ((bc.const_mul c).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul,kick_int ha,kick_int hb]
  constructor
  · simp only [leftV,intervalIntegral.integral_sub lc sc,si,intervalIntegral.integral_const_mul,kick_int hb]
  · simp only [rightV,intervalIntegral.integral_add lc sc,si,intervalIntegral.integral_const_mul,kick_int hb]

private theorem vel_bound {l r g V : ℝ} (hl : |l|≤V) (hr : |r|≤V) (hg : g∈Icc (0:ℝ) 1) :
    |normalVelocity l r g|≤V := by
  unfold normalVelocity
  have h := abs_add_le ((1-g)*l) (g*r)
  rw [abs_mul,abs_mul,abs_of_nonneg hg.1,abs_of_nonneg (sub_nonneg.mpr hg.2)] at h
  nlinarith only [h,mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hg.2),mul_le_mul_of_nonneg_left hr hg.1]

theorem PathFamily.tube {N a b c C t : ℝ} (f : PathFamily N a b c C)
    (hn : 0<N) (hb : 0<b) (hba : b≤a) (ht : 0<t) :
    Tube (reach N c C*kick b t) (f.gp t) (f.gm t) := by
  let V := fun u => reach N c C*decay b u
  have hM : 0≤ mag c := (abs_nonneg _).trans (le_max_left _ _)
  have hr : 0≤reach N c C := add_nonneg (abs_nonneg _) (div_nonneg hM (by positivity))
  have hV : Continuous V := by unfold V decay; fun_prop
  apply tube_of_paths (V:=V) ht.le (mul_nonneg hr (kick_nonneg hb ht.le)) f.xp f.xm f.xp0 f.xm0
    (fun z => (f.pos z).ac 0 t le_rfl ht.le) (fun z => (f.neg z).ac 0 t le_rfl ht.le)
    (hV.intervalIntegrable _ _) (by simp [V,intervalIntegral.integral_const_mul,kick_int hb])
  · intro z
    rw [←restrict_Ioc_eq_restrict_Icc]
    filter_upwards [(f.pos z).ode 0 t le_rfl ht.le,ae_restrict_mem measurableSet_Ioc] with u hu htu
    rw [hu.2.deriv]
    exact vel_bound (speed_bound hn hba htu.1.le).1 (speed_bound hn hba htu.1.le).2 ⟨hu.1.1,hu.1.2.1⟩
  · intro z
    rw [←restrict_Ioc_eq_restrict_Icc]
    filter_upwards [(f.neg z).ode 0 t le_rfl ht.le,ae_restrict_mem measurableSet_Ioc] with u hu htu
    rw [hu.2.deriv]
    apply vel_bound (by simpa only [abs_neg] using (speed_bound (c:=c) (C:=C) hn hba htu.1.le).1)
      (by simpa only [abs_neg] using (speed_bound (c:=c) (C:=C) hn hba htu.1.le).2) ⟨hu.1.1,hu.1.2.1⟩
  · exact f.gp_meas.comp (measurable_const.prodMk measurable_id)
  · exact f.gm_meas.comp (measurable_const.prodMk measurable_id)
  · intro z; exact ⟨(f.gp_gate t ht.le z).1,(f.gp_gate t ht.le z).2.1⟩
  · intro z; exact ⟨(f.gm_gate t ht.le z).1,(f.gm_gate t ht.le z).2.1⟩
  · intro z; exact (f.gp_gate t ht.le z).2.2
  · intro z; exact (f.gm_gate t ht.le z).2.2

theorem through_slice {N a b c C t : ℝ} (f : PathFamily N a b c C)
    (hn : 0<N) (hb : 0<b) (hba : b≤a) (reg : mag c/(2*N)< |C|) (ht : 0≤t) :
    ∀ᵐ z ∂volume, f.gp t z=(crossingGates N a b c C t).1 z ∧
      f.gm t z=(crossingGates N a b c C t).2 z := by
  let l := leftV N a b c C
  let r := rightV N a b c C
  have hl : Continuous l := cont_left _ _ _ _ _
  have hr : Continuous r := cont_right _ _ _ _ _
  let L := ∫ u in (0:ℝ)..t, l u
  let R := ∫ u in (0:ℝ)..t, r u
  obtain ⟨eL,eR⟩ := integrated_speeds (N:=N) (c:=c) (C:=C) (t:=t) (hb.trans_le hba) hb
  change L=_ at eL
  change R=_ at eR
  by_cases hC : 0≤C
  · rw [abs_of_nonneg hC] at reg
    have hh (u : ℝ) (hu : 0≤u) : 0<l u ∧ 0<r u := (speed_sign hn hba hu).1 reg
    filter_upwards [volume.ae_ne (-L),volume.ae_ne R] with z hz hz'
    have pg := plus_gate (f.pos z) hl hr (fun u hu => (hh u hu).1) (fun u hu => (hh u hu).2)
      ht (f.gp_gate t ht z) (by simpa only [f.xp0] using hz)
    have mg := minus_gate (f.neg z) hl hr (fun u hu => (hh u hu).1) (fun u hu => (hh u hu).2)
      ht (f.gm_gate t ht z) (by simpa only [f.xm0] using hz')
    change f.gp t z=crossPlus L (f.xp z 0) at pg
    change f.gm t z=crossMinus R (f.xm z 0) at mg
    simpa only [f.xp0,f.xm0,eL,eR,crossingGates,ite_eq_left hC] using And.intro pg mg
  · rw [abs_of_neg (lt_of_not_ge hC)] at reg
    have hh (u : ℝ) (hu : 0≤u) : 0< -l u ∧ 0< -r u := by
      obtain ⟨a',b'⟩ := (speed_sign hn hba hu).2 reg
      exact ⟨neg_pos.mpr a',neg_pos.mpr b'⟩
    filter_upwards [volume.ae_ne (-R),volume.ae_ne L] with z hz hz'
    have sol : Characteristic (fun u => -(-l u)) (fun u => -(-r u)) (f.xp z) (fun u => f.gp u z) := by
      simpa only [neg_neg] using f.pos z
    have pg := minus_gate (l:=fun u => -l u) (r:=fun u => -r u) sol hl.neg hr.neg
      (fun u hu => (hh u hu).1) (fun u hu => (hh u hu).2)
      ht (f.gp_gate t ht z) (by simpa only [f.xp0,intervalIntegral.integral_neg] using hz)
    have mg := plus_gate (f.neg z) hl.neg hr.neg (fun u hu => (hh u hu).1) (fun u hu => (hh u hu).2)
      ht (f.gm_gate t ht z) (by simpa only [f.xm0,intervalIntegral.integral_neg,neg_neg] using hz')
    rw [intervalIntegral.integral_neg] at pg mg
    change f.gp t z=crossMinus (-R) (f.xp z 0) at pg
    change f.gm t z=crossPlus (-L) (f.xm z 0) at mg
    have eL' : -L = -C*kick b t+selfKick N a b c t/2 := by rw [eL];ring
    have eR' : -R = -C*kick b t-selfKick N a b c t/2 := by rw [eR];ring
    simpa only [f.xp0,f.xm0,eL',eR',crossingGates,ite_eq_right hC] using And.intro pg mg

/-- Both regular-face gates and the exceptional-face reachable tube follow
from the actual ODE, with no assumptions on the output of either integral. -/
@[expose] def PathFamily.toTrace {N a b c C : ℝ} (f : PathFamily N a b c C)
    (hn : 0<N) (hb : 0<b) (hba : b≤a) : FaceTrace N a b c C where
  plus := f.gp
  minus := f.gm
  tube := fun _ ht => f.tube hn hb hba ht
  through := fun reg => (ae_restrict_iff' measurableSet_Ioi).2
    (ae_of_all _ fun _ ht => through_slice f hn hb hba reg (le_of_lt ht))

/-- The actual projected endpoint is an absolutely convergent time integral. -/
theorem PathFamily.integrable {N a b c C : ℝ} (f : PathFamily N a b c C)
    (hn : 0<N) (hb : 0<b) (hba : b≤a) : IntegrableOn
    (fun t => N*projected (C*decay b t) (selfVelocity N a b c t) (f.gp t) (f.gm t)) (Ioi (0:ℝ)) := by
  have hm (p : ℕ) : Measurable (fun t => D p (f.gp t) (f.gm t)) := by
    apply StronglyMeasurable.measurable
    apply StronglyMeasurable.integral_prod_right
    apply Measurable.stronglyMeasurable
    have ini : Measurable initGate := Measurable.ite measurableSet_Ioi measurable_const measurable_const
    exact ((f.gp_meas.pow_const p).add (f.gm_meas.pow_const p)).sub
      (measurable_const.mul (ini.comp measurable_snd))
  have hs : Measurable (fun t => N*projected (C*decay b t) (selfVelocity N a b c t) (f.gp t) (f.gm t)) := by
    unfold projected selfVelocity decay
    fun_prop (disch := first | exact hm 1 | exact hm 2)
  apply ((product_integrable hb hb).const_mul ((4*N*|C| + mag c)*reach N c C)).mono'
    hs.aestronglyMeasurable
  exact (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun t ht =>
    face_integrand_bound hn hb hba ht (f.tube hn hb hba ht))

end CircleKappaLargeGrid
