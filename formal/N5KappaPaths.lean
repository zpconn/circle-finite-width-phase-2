module
public import N5KappaPositive
public import InwardSelection
public import KappaPathTrace
import all N5KappaPositive
import all N5WeakFaces
import all KappaPathTrace
import all KappaLargeGrid
import all KappaPositive
import all ClarkeKink
import Mathlib.Tactic

/-! On the weak fast faces the actual, measurable, paired Clarke paths force
the inward history. The two parameterized families may choose arbitrary
admissible releases at later times. -/
public section
noncomputable section
open Real Set MeasureTheory CircleKappa CircleKink CircleKappaLargeGrid
open CircleInwardSelection CircleFiniteWidth.N5RateData
namespace CircleKappaFive

private theorem kick_derivative {q : ℝ} (hq : 0<q) (t : ℝ) :
    HasDerivAt (kick q) (decay q t) t := by
  have d := (((((hasDerivAt_id t).const_mul (-q)).exp).const_sub 1).div_const q)
  convert d using 1
  · rfl
  · dsimp [decay]
    field_simp

/-- The path hypotheses are just the scalar ODE, its initial condition,
absolute continuity, and measurability. Contact gates are a conclusion. -/
theorem captures_of_paths {a b c C : ℝ} (f : PathFamily 5 a b c C)
    (ha : a≤0.41214) (hb : 0.40134≤b) (hba : b≤a)
    (hc : 0.309≤c) (hC : |C|≤0.112) :
    Captures (f.toTrace (by norm_num) (by linarith) hba) := by
  let l := fun t => -leftV 5 a b c C t
  let r := fun t => -rightV 5 a b c C t
  let L := fun t => selfKick 5 a b c t/2-C*kick b t
  let R := fun t => selfKick 5 a b c t/2+C*kick b t
  have p : Ensemble 12 (fun t=>-l t) (fun t=>-r t) f.gp := {
    path := f.xp
    start := f.xp0
    ac := fun z t ht => (f.pos z).ac 0 t le_rfl ht.1
    ode := fun z => by simpa only [l,r,neg_neg] using (f.pos z).ode 0 12 le_rfl (by norm_num)
    joint := f.gp_meas.comp measurable_swap }
  have m : Ensemble 12 l r f.gm := {
    path := f.xm
    start := f.xm0
    ac := fun z t ht => (f.neg z).ac 0 t le_rfl ht.1
    ode := fun z => (f.neg z).ode 0 12 le_rfl (by norm_num)
    joint := f.gm_meas.comp measurable_swap }
  have dk (t : ℝ) : HasDerivAt (selfKick 5 a b c) (selfVelocity 5 a b c t) t :=
    ((kick_derivative (by linarith : 0<a) t).add ((kick_derivative (by linarith : 0<b) t).const_mul c)).div_const 5
  have dL (t : ℝ) : HasDerivAt L (l t) t := by
    convert ((dk t).div_const 2).sub ((kick_derivative (by linarith : 0<b) t).const_mul C) using 1
    dsimp [l,leftV];ring
  have dR (t : ℝ) : HasDerivAt R (-r t) t := by
    convert ((dk t).div_const 2).add ((kick_derivative (by linarith : 0<b) t).const_mul C) using 1
    dsimp [r,rightV];ring
  have sg (t : ℝ) (ht : t∈Icc 0 12) : 0<l t ∧ r t<0 := by
    have en := abs_lt.mp (early_sign ha hb hc hC ht.1 ht.2)
    dsimp [l,r,leftV,rightV];constructor <;> linarith [en.1,en.2]
  have d := paired_gates p m
    (show L 0=0 by simp [L,selfKick,kick,decay])
    (show R 0=0 by simp [R,selfKick,kick,decay])
    (by unfold L selfKick kick decay;fun_prop) (by unfold R selfKick kick decay;fun_prop)
    (by unfold l leftV selfVelocity decay;fun_prop) (by unfold r rightV selfVelocity decay;fun_prop)
    dL dR sg
  filter_upwards [d,ae_restrict_mem measurableSet_Ioc] with t h ht
  have en := early_sign ha hb hc hC ht.1.le ht.2
  have ds : 0<selfVelocity 5 a b c t := by linarith [abs_nonneg (C*decay b t)]
  have theta : slideGate (l t) (r t)=1/2-C*decay b t/selfVelocity 5 a b c t := by
    unfold slideGate l r leftV rightV
    rw [show -(C*decay b t-selfVelocity 5 a b c t/2) - -(C*decay b t+selfVelocity 5 a b c t/2)
      = selfVelocity 5 a b c t by ring]
    field_simp
    ring
  rw [theta] at h
  exact h

theorem early_paths (f : (i : Fin 5) → PathFamily 5 (rate0 2) (rate1 2) (c i) (faceC i)) :
    earlyHistory (fun i => (f i).toTrace (by norm_num) (by linarith [fast_rates.2.2.1])
      (by linarith [fast_rates.1,fast_rates.2.2.2])) := by
  obtain ⟨a,a',b,b'⟩ := fast_rates
  have sel (i : Fin 5) (w : i=1 ∨ i=4) := captures_of_paths (f i) a'.le b.le
    (by linarith) (weak_data i w).1 (weak_data i w).2.2
  exact ⟨sel 1 (Or.inl rfl),sel 4 (Or.inr rfl)⟩

end CircleKappaFive
