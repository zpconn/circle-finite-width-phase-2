module
public import ClarkeKink
import all ClarkeKink
import Mathlib.Tactic

/-! A nonzero initial normal label on a repelling Clarke face keeps its
strict sign throughout a time interval, for every absolutely continuous
solution and measurable choice of velocity. -/
public section
noncomputable section
open Set MeasureTheory
namespace CircleKink

private theorem repeller_square {a b : ℝ} (hab : a≤b) {X G l r : ℝ → ℝ}
    (hX : AbsolutelyContinuousOnInterval X a b)
    (he : ∀ᵐ t ∂volume.restrict (Ioc a b),
      l t≤0 ∧ 0≤r t ∧ SolvesAt (l t) (r t) X G t) : (X a)^2 ≤ (X b)^2 := by
  let Z := fun x => X x*X x
  have hZ : AbsolutelyContinuousOnInterval Z a b := hX.fun_mul hX
  have h : 0 ≤ ∫ t in a..b, deriv Z t := by
    rw [intervalIntegral.integral_of_le hab]
    apply integral_nonneg_of_ae
    filter_upwards [he] with t ht
    obtain ⟨hl,hr,hg,hd⟩ := ht
    have hD := hd.mul hd
    change 0 ≤ deriv (X*X) t
    rw [hD.deriv]
    rcases lt_trichotomy (X t) 0 with hn | hz | hp
    · rw [hg.2.2.1 hn]
      simp only [normalVelocity,sub_zero,one_mul,zero_mul,add_zero]
      exact add_nonneg (mul_nonneg_of_nonpos_of_nonpos hl hn.le) (mul_nonneg_of_nonpos_of_nonpos hn.le hl)
    · simp [hz]
    · rw [hg.2.2.2 hp]
      simp only [normalVelocity,sub_self,zero_mul,one_mul,zero_add]
      exact add_nonneg (mul_nonneg hr hp.le) (mul_nonneg hp.le hr)
  rw [hZ.integral_deriv_eq_sub] at h
  simpa [Z,pow_two] using sub_nonneg.mp h

/-- A repelling face cannot capture even one nonzero initial label, for any
absolutely continuous solution of opposing outward one-sided velocities. -/
theorem repeller_preserves {a b : ℝ} (hab : a≤b) {X G l r : ℝ → ℝ}
    (hX : AbsolutelyContinuousOnInterval X a b)
    (he : ∀ᵐ t ∂volume.restrict (Ioc a b),
      l t≤0 ∧ 0≤r t ∧ SolvesAt (l t) (r t) X G t) :
    (X a<0 → X b<0) ∧ (0<X a → 0<X b) := by
  have hc : ContinuousOn X (Icc a b) := by simpa [uIcc_of_le hab] using hX.continuousOn
  have avoid (hn : X a≠0) : 0∉X '' Icc a b := by
    rintro ⟨t,ht,hz⟩
    have sub : Ioc a t ⊆ Ioc a b := Ioc_subset_Ioc_right ht.2
    have hx : AbsolutelyContinuousOnInterval X a t := hX.mono (by
      rw [uIcc_of_le ht.1,uIcc_of_le hab];exact Icc_subset_Icc_right ht.2)
    have hs := repeller_square ht.1 hx (ae_mono (Measure.restrict_mono_set volume sub) he)
    rw [hz] at hs
    nlinarith [sq_pos_of_ne_zero hn]
  constructor
  · intro hn
    by_contra! hb
    exact avoid hn.ne (intermediate_value_Icc hab hc ⟨hn.le,hb⟩)
  · intro hp
    by_contra! hb
    exact avoid hp.ne' (intermediate_value_Icc' hab hc ⟨hb,hp.le⟩)

end CircleKink
