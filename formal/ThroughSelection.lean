module
public import ClarkeKink
import all ClarkeKink
public import Mathlib

/-! The occupied strips for arbitrary absolutely continuous solutions in a
strict through-flow. Gates at the single grazing label may be chosen freely. -/
public section
noncomputable section
open Real Set MeasureTheory Filter CircleKink
namespace CircleThroughSelection

structure Characteristic (l r X G : ℝ → ℝ) : Prop where
  ac : ∀ a b, 0≤a → a≤b → AbsolutelyContinuousOnInterval X a b
  ode : ∀ a b, 0≤a → a≤b → ∀ᵐ t ∂volume.restrict (Ioc a b), SolvesAt (l t) (r t) X G t

private theorem pos_integral {l : ℝ → ℝ} (hl : Continuous l) {T a b : ℝ} (ha : 0≤a) (hab : a<b) (hb : b≤T)
    (lp : ∀ t∈Icc 0 T, 0<l t) : 0 < ∫ t in a..b, l t :=
  intervalIntegral.intervalIntegral_pos_of_pos_on (hl.intervalIntegrable _ _) (fun x hx => lp x ⟨by linarith [hx.1],by linarith [hx.2]⟩) hab

theorem increasing_on {l r X G : ℝ → ℝ} (sol : Characteristic l r X G)
    (hl : Continuous l) (hr : Continuous r) {T : ℝ} (lp : ∀ t∈Icc 0 T, 0<l t) (rp : ∀ t∈Icc 0 T, 0<r t)
    {a b : ℝ} (ha : 0≤a) (hab : a<b) (hT : b≤T) : X a < X b := by
  have ac := sol.ac a b ha hab.le
  have hmin := (hl.min hr).intervalIntegrable (μ:=volume) a b
  have hp := pos_integral (hl.min hr) ha hab hT (fun t ht => lt_min (lp t ht) (rp t ht))
  rw [← sub_pos, ← ac.integral_deriv_eq_sub]
  apply hp.trans_le
  rw [intervalIntegral.integral_of_le hab.le,intervalIntegral.integral_of_le hab.le]
  apply integral_mono_ae hmin.1 ac.intervalIntegrable_deriv.1
  filter_upwards [sol.ode a b ha hab.le] with t ht
  rw [ht.2.deriv]
  have h₀ := ht.1.1
  have h₁ := ht.1.2.1
  change min (l t) (r t) ≤ (1-G t)*l t+G t*r t
  nlinarith only [mul_le_mul_of_nonneg_left (min_le_left (l t) (r t)) (sub_nonneg.mpr h₁),
    mul_le_mul_of_nonneg_left (min_le_right (l t) (r t)) h₀]

private theorem before_contact {l r X G : ℝ → ℝ} (sol : Characteristic l r X G)
    (hl : Continuous l) (hr : Continuous r) {T : ℝ} (lp : ∀ t∈Icc 0 T, 0<l t) (rp : ∀ t∈Icc 0 T, 0<r t)
    {b : ℝ} (hb : 0≤b) (hT : b≤T) (hx : X b≤0) : X b-X 0 = ∫ t in (0:ℝ)..b, l t := by
  rw [← (sol.ac 0 b le_rfl hb).integral_deriv_eq_sub,intervalIntegral.integral_of_le hb,
    intervalIntegral.integral_of_le hb]
  apply integral_congr_ae
  have ne : ∀ᵐ x : ℝ, x ≠ b := by apply ae_iff.mpr; simp
  filter_upwards [sol.ode 0 b le_rfl hb,ae_restrict_mem measurableSet_Ioc,
    ae_restrict_of_ae (μ:=volume) ne] with t ht htime hne
  have neg := (increasing_on sol hl hr lp rp htime.1.le (lt_of_le_of_ne htime.2 hne) hT).trans_le hx
  rw [ht.2.deriv,ht.1.2.2.1 neg]
  simp [normalVelocity]

theorem positive_threshold_on {l r X G : ℝ → ℝ} (sol : Characteristic l r X G)
    (hl : Continuous l) (hr : Continuous r) {T : ℝ} (lp : ∀ t∈Icc 0 T, 0<l t) (rp : ∀ t∈Icc 0 T, 0<r t)
    {t : ℝ} (ht : 0≤t) (hT : t≤T) : 0<X t ↔ 0<X 0+∫ u in (0:ℝ)..t, l u := by
  by_cases h : X t ≤ 0
  · have he := before_contact sol hl hr lp rp ht hT h
    constructor <;> intro hh <;> linarith
  have hpos := lt_of_not_ge h
  refine ⟨fun _ => ?_, fun _ => hpos⟩
  by_cases h0 : 0<X 0
  · have nonneg := intervalIntegral.integral_nonneg (μ:=volume) ht (fun u hu => (lp u ⟨hu.1,hu.2.trans hT⟩).le)
    linarith
  obtain ⟨s,hs,hs0⟩ := intermediate_value_Icc ht
    ((sol.ac 0 t le_rfl ht).continuousOn.mono (Icc_subset_uIcc)) (show 0 ∈ Icc (X 0) (X t) from ⟨le_of_not_gt h0,hpos.le⟩)
  have hslt : s<t := lt_of_le_of_ne hs.2 (fun he => hpos.ne' (he ▸ hs0))
  have e := before_contact sol hl hr lp rp hs.1 (hs.2.trans hT) hs0.le
  have step := intervalIntegral.integral_add_adjacent_intervals
    (hl.intervalIntegrable (μ:=volume) 0 s) (hl.intervalIntegrable (μ:=volume) s t)
  linarith [pos_integral hl hs.1 hslt hT lp]

/-- At every label except the moving threshold, the gate is fully determined.
Here the ODE is imposed almost everywhere, including for paths during contact. -/
theorem plus_gate_on {l r X G : ℝ → ℝ} (sol : Characteristic l r X G)
    (hl : Continuous l) (hr : Continuous r) {T : ℝ} (lp : ∀ t∈Icc 0 T, 0<l t) (rp : ∀ t∈Icc 0 T, 0<r t)
    {t : ℝ} (ht : 0≤t) (hT : t≤T) (gate : GateAt (X t) (G t))
    (hz : X 0 ≠ -(∫ u in (0:ℝ)..t, l u)) :
    G t = crossPlus (∫ u in (0:ℝ)..t, l u) (X 0) := by
  have he := positive_threshold_on sol hl hr lp rp ht hT
  unfold crossPlus
  split_ifs with h
  · apply gate.2.2.2 (he.mpr (by rcases eq_or_lt_of_le h with hh|hh <;> first | exact (hz hh.symm).elim | linarith))
  · apply gate.2.2.1
    have htmp : X t ≤ 0 := le_of_not_gt (fun hpos => by linarith [he.mp hpos])
    have e := before_contact sol hl hr lp rp ht hT htmp
    linarith

theorem reflected_gate {x g : ℝ} (gate : GateAt x g) : GateAt (-x) (1-g) := by
  refine ⟨by linarith [gate.2.1], by linarith [gate.1], ?_, ?_⟩
  · intro hx
    rw [gate.2.2.2 (by linarith)]
    ring
  · intro hx
    rw [gate.2.2.1 (by linarith)]
    ring

/-- Reflection converts a strictly leftward characteristic into a strictly
rightward one with the complementary gate and reversed side velocities. -/
theorem minus_gate_on {l r X G : ℝ → ℝ}
    (sol : Characteristic (fun t => -l t) (fun t => -r t) X G)
    (hl : Continuous l) (hr : Continuous r) {T : ℝ} (lp : ∀ t∈Icc 0 T, 0<l t) (rp : ∀ t∈Icc 0 T, 0<r t)
    {t : ℝ} (ht : 0≤t) (hT : t≤T) (gate : GateAt (X t) (G t))
    (hz : X 0 ≠ ∫ u in (0:ℝ)..t, r u) :
    G t = crossMinus (∫ u in (0:ℝ)..t, r u) (X 0) := by
  have mirror : Characteristic r l (fun u => -X u) (fun u => 1-G u) := by
    constructor
    · intro a b ha hab
      exact (sol.ac a b ha hab).neg
    · intro a b ha hab
      filter_upwards [sol.ode a b ha hab] with u hu
      refine ⟨reflected_gate hu.1,?_⟩
      have hd := hu.2.neg
      convert hd using 1
      unfold normalVelocity
      ring
  have g := plus_gate_on mirror hr hl rp lp ht hT (reflected_gate gate)
    (show - X 0 ≠ -(∫ u in (0:ℝ)..t, r u) from fun h => hz (neg_injective h))
  change 1-G t=crossPlus (∫ u in (0:ℝ)..t, r u) (-X 0) at g
  unfold crossMinus crossPlus at *
  split_ifs at * <;> linarith

theorem plus_gate {l r X G : ℝ → ℝ} (sol : Characteristic l r X G)
    (hl : Continuous l) (hr : Continuous r) (lp : ∀ t≥0, 0<l t) (rp : ∀ t≥0, 0<r t)
    {t : ℝ} (ht : 0≤t) (gate : GateAt (X t) (G t))
    (hz : X 0 ≠ -(∫ u in (0:ℝ)..t, l u)) :
    G t = crossPlus (∫ u in (0:ℝ)..t, l u) (X 0)  :=
  plus_gate_on sol hl hr (T:=t) (fun u hu => lp u hu.1) (fun u hu => rp u hu.1) ht le_rfl gate hz

theorem minus_gate {l r X G : ℝ → ℝ}
    (sol : Characteristic (fun t => -l t) (fun t => -r t) X G)
    (hl : Continuous l) (hr : Continuous r) (lp : ∀ t≥0, 0<l t) (rp : ∀ t≥0, 0<r t)
    {t : ℝ} (ht : 0≤t) (gate : GateAt (X t) (G t))
    (hz : X 0 ≠ ∫ u in (0:ℝ)..t, r u) :
    G t = crossMinus (∫ u in (0:ℝ)..t, r u) (X 0)  :=
  minus_gate_on sol hl hr (T:=t) (fun u hu => lp u hu.1) (fun u hu => rp u hu.1) ht le_rfl gate hz

end CircleThroughSelection
