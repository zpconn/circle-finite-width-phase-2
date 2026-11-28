module
public import Mathlib
import Mathlib.Tactic

/-! The signed first and squared fractional-gate defects for a pair of scalar characteristics. -/
public section
noncomputable section
open MeasureTheory Set
namespace CircleKappaGate

@[expose] def initGate (z : ℝ) : ℝ := if 0 < z then 1 else 0

@[expose] def traceDensity (p : ℕ) (gp gm : ℝ → ℝ) (z : ℝ) : ℝ :=
  gp z ^ p + gm z ^ p - 2 * initGate z

@[expose] def D (p : ℕ) (gp gm : ℝ → ℝ) : ℝ := ∫ z, traceDensity p gp gm z

@[expose] def projected (U s : ℝ) (gp gm : ℝ → ℝ) : ℝ :=
  -U*D 1 gp gm + s*(D 1 gp gm-D 2 gp gm)

structure Tube (W : ℝ) (gp gm : ℝ → ℝ) : Prop where
  nonneg : 0 ≤ W
  plus_measurable : Measurable gp
  minus_measurable : Measurable gm
  plus_range : ∀ z, gp z ∈ Icc (0:ℝ) 1
  minus_range : ∀ z, gm z ∈ Icc (0:ℝ) 1
  outside : ∀ z ∉ Icc (-W) W, gp z = initGate z ∧ gm z = initGate z

/-- The time-integrated speed bound for an absolutely continuous true characteristic. -/
theorem displacement_le {path V : ℝ → ℝ} {t W : ℝ} (ht : 0≤t)
    (hac : AbsolutelyContinuousOnInterval path 0 t) (hV : IntervalIntegrable V volume 0 t)
    (hd : ∀ᵐ u ∂volume.restrict (Icc 0 t), |deriv path u| ≤ V u)
    (hW : (∫ u in (0:ℝ)..t, V u) ≤ W) : |path t-path 0| ≤ W := by
  rw [← hac.integral_deriv_eq_sub]
  apply (intervalIntegral.abs_integral_le_integral_abs ht).trans
  apply le_trans _ hW
  apply intervalIntegral.integral_mono_ae_restrict ht _ hV hd
  simpa only [Real.norm_eq_abs] using hac.intervalIntegrable_deriv.norm

/-- Strict signs off the face identify the endpoint gate outside any displacement tube. -/
theorem gate_unchanged {z p g W : ℝ} (hW : 0≤W) (ho : z ∉ Icc (-W) W)
    (hm : |p-z| ≤ W) (hn : p<0 → g=0) (hp : 0<p → g=1) : g=initGate z := by
  rw [initGate]
  have hh := abs_le.mp hm
  by_cases hz : 0<z
  · rw [ite_eq_left hz]; apply hp
    have hh' : W<z := lt_of_not_ge (fun h => ho ⟨by linarith,h⟩)
    linarith [hh.1]
  · rw [ite_eq_right hz]; apply hn
    have hh' : z< -W := lt_of_not_ge (fun h => ho ⟨h,by linarith⟩)
    linarith [hh.2]

/-- Two measurable endpoint gate selections of absolutely continuous paths with a
common speed envelope give precisely the spatial trace hypothesis. -/
theorem tube_of_paths {t W : ℝ} {V gp gm : ℝ → ℝ} (ht : 0≤t) (hW : 0≤W)
    (xp xm : ℝ → ℝ → ℝ) (hp0 : ∀ z, xp z 0=z) (hm0 : ∀ z, xm z 0=z)
    (hpac : ∀ z, AbsolutelyContinuousOnInterval (xp z) 0 t)
    (hmac : ∀ z, AbsolutelyContinuousOnInterval (xm z) 0 t)
    (hV : IntervalIntegrable V volume 0 t) (hVW : (∫ u in (0:ℝ)..t, V u)≤W)
    (hpv : ∀ z, ∀ᵐ u ∂volume.restrict (Icc 0 t), |deriv (xp z) u|≤V u)
    (hmv : ∀ z, ∀ᵐ u ∂volume.restrict (Icc 0 t), |deriv (xm z) u|≤V u)
    (hgp : Measurable gp) (hgm : Measurable gm)
    (hrp : ∀ z, gp z ∈ Icc (0:ℝ) 1) (hrm : ∀ z, gm z ∈ Icc (0:ℝ) 1)
    (hsp : ∀ z, (xp z t<0 → gp z=0) ∧ (0<xp z t → gp z=1))
    (hsm : ∀ z, (xm z t<0 → gm z=0) ∧ (0<xm z t → gm z=1)) : Tube W gp gm := by
  refine ⟨hW,hgp,hgm,hrp,hrm,fun z hz => ?_⟩
  have hp := displacement_le ht (hpac z) hV (hpv z) hVW
  have hm := displacement_le ht (hmac z) hV (hmv z) hVW
  rw [hp0] at hp
  rw [hm0] at hm
  exact ⟨gate_unchanged hW hz hp (hsp z).1 (hsp z).2,
    gate_unchanged hW hz hm (hsm z).1 (hsm z).2⟩

private theorem tube_integral {W C : ℝ} (hW : 0 ≤ W) {f : ℝ → ℝ}
    (hm : Measurable f) (habs : ∀ x, |f x| ≤ C) (ho : ∀ x ∉ Icc (-W) W, f x=0) :
    Integrable f ∧ |∫ x, f x| ≤ 2*W*C := by
  let b := (Icc (-W) W).indicator (fun _ : ℝ => C)
  have hb : Integrable b := (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const isCompact_Icc.measure_ne_top)
  have hfb (x : ℝ) : ‖f x‖ ≤ b x := by
    by_cases hx : x ∈ Icc (-W) W
    · simpa [b, hx, Real.norm_eq_abs] using habs x
    · simp [b, hx, ho x hx]
  have hf := hb.mono' hm.aestronglyMeasurable (ae_of_all _ hfb)
  refine ⟨hf, ?_⟩
  calc
    |∫ x, f x| ≤ ∫ x, ‖f x‖ := by
      simpa only [Real.norm_eq_abs] using (norm_integral_le_integral_norm (μ:=volume) f)
    _ ≤ ∫ x, b x := integral_mono hf.norm hb hfb
    _ = 2*W*C := by
      rw [show (∫ x, b x) = ∫ x in Icc (-W) W, C from integral_indicator measurableSet_Icc,
        setIntegral_const, Real.volume_real_Icc_of_le (by linarith), smul_eq_mul]
      ring

private theorem init_measurable : Measurable initGate := by
  unfold initGate
  exact Measurable.ite measurableSet_Ioi measurable_const measurable_const

private theorem measurable_density {W : ℝ} {gp gm : ℝ → ℝ} (h : Tube W gp gm) (p : ℕ) :
    Measurable (traceDensity p gp gm) :=
  ((h.plus_measurable.pow_const p).add (h.minus_measurable.pow_const p)).sub
    (measurable_const.mul init_measurable)

private theorem density_envelope {W : ℝ} {gp gm : ℝ → ℝ} (h : Tube W gp gm) {p : ℕ}
    (hp : 0 < p) : Integrable (traceDensity p gp gm) ∧ |D p gp gm| ≤ 4*W := by
  have hd := tube_integral (C:=2) h.nonneg (measurable_density h p)
    (fun z => by
      have u := h.plus_range z
      have v := h.minus_range z
      have hgp := pow_le_one₀ u.1 u.2 (n:=p)
      have hgm := pow_le_one₀ v.1 v.2 (n:=p)
      have hgp0 := pow_nonneg u.1 p
      have hgm0 := pow_nonneg v.1 p
      unfold traceDensity initGate
      split <;> apply abs_le.mpr <;> constructor <;> linarith)
    (fun z hz => by
      obtain ⟨ha,hb⟩ := h.outside z hz
      simp only [traceDensity, ha, hb]
      unfold initGate
      split <;> norm_num [Nat.ne_of_gt hp])
  exact ⟨hd.1, by unfold D; linarith [hd.2]⟩

theorem traces_bounds {W : ℝ} {gp gm : ℝ → ℝ} (h : Tube W gp gm) :
    |D 1 gp gm| ≤ 4*W ∧ 0 ≤ D 1 gp gm - D 2 gp gm ∧ D 1 gp gm - D 2 gp gm ≤ W := by
  have h1 := density_envelope (p:=1) h (by decide)
  have h2 := density_envelope (p:=2) h (by decide)
  let f (z : ℝ) := traceDensity 1 gp gm z - traceDensity 2 gp gm z
  have hf (z : ℝ) : 0 ≤ f z ∧ f z ≤ 1/2 := by
    obtain ⟨hp0,hp1⟩ := h.plus_range z
    obtain ⟨hm0,hm1⟩ := h.minus_range z
    simp only [f,traceDensity,pow_one]
    constructor
    · nlinarith [mul_nonneg hp0 (sub_nonneg.mpr hp1), mul_nonneg hm0 (sub_nonneg.mpr hm1)]
    · nlinarith [sq_nonneg (gp z-1/2),sq_nonneg (gm z-1/2)]
  have hcalc : D 1 gp gm - D 2 gp gm = ∫ z, f z := (integral_sub h1.1 h2.1).symm
  have hb := tube_integral (C:=1/2) h.nonneg
    ((measurable_density h 1).sub (measurable_density h 2))
    (fun z => by change |f z| ≤ 1/2; rw [abs_of_nonneg (hf z).1]; exact (hf z).2)
    (fun z hz => by
      obtain ⟨ha,hb⟩ := h.outside z hz
      simp only [Pi.sub_apply,traceDensity, ha, hb, pow_one]
      unfold initGate
      split <;> norm_num)
  rw [hcalc]
  refine ⟨h1.2, integral_nonneg (fun z => (hf z).1), ?_⟩
  have hle := (le_abs_self (∫ z, f z)).trans hb.2
  linarith

theorem projected_bound {W U s : ℝ} {gp gm : ℝ → ℝ} (h : Tube W gp gm) :
    |projected U s gp gm| ≤ (4*|U|+|s|)*W := by
  obtain ⟨ha,hb,hc⟩ := traces_bounds h
  calc
    _ ≤ |-U*D 1 gp gm|+|s*(D 1 gp gm-D 2 gp gm)| := abs_add_le _ _
    _ ≤ |U| *(4*W)+|s| *W := by
      rw [abs_mul, abs_neg,abs_mul,abs_of_nonneg hb]
      exact add_le_add (mul_le_mul_of_nonneg_left ha (abs_nonneg _))
        (mul_le_mul_of_nonneg_left hc (abs_nonneg _))
    _ = _ := by ring

end CircleKappaGate
