import CounterRadial
import CounterPrior

noncomputable section
open MeasureTheory Set Real Filter
open scoped Topology ContDiff
namespace CircleFiniteWidth.CounterRadialDrop
open CircleFiniteWidth.CounterRadial CircleFiniteWidth.ActivationBands CircleFiniteWidth.CounterPrior

/-- The half-circle formula coincides with integration against uniform angular probability. -/
theorem radial_eq_full_circle {h : ℝ → ℝ} (hc : Continuous h) (r : ℝ) :
    radial h r = (∫ θ in 0..2*π, h (r*cos θ)) / (2*π) := by
  let f := fun θ : ℝ => h (r*cos θ)
  have hf : Continuous f := hc.comp (continuous_const.mul Real.continuous_cos)
  have reflect := intervalIntegral.integral_comp_sub_left (a:=0) (b:=π) f (2*π)
  simp only [show 2*π-π=π by ring, sub_zero] at reflect
  have eq : (∫ θ in 0..π, f θ) = ∫ θ in π..2*π, f θ := by
    simpa only [f, Real.cos_two_pi_sub] using reflect
  have cat := intervalIntegral.integral_add_adjacent_intervals (μ:=volume) (hf.intervalIntegrable 0 π)
    (hf.intervalIntegrable π (2*π))
  change (∫ θ in 0..π, f θ) / π = (∫ θ in 0..2*π, f θ) / (2*π)
  rw [← cat, ← eq]; ring

/-- A global derivative bound transfers unchanged to the radial angular average. -/
theorem radial_lipschitz {f : ℝ → ℝ} {B : ℝ} (hB : 0 ≤ B) (hf : Differentiable ℝ f)
    (hb : ∀ x, |deriv f x| ≤ B) {r s : ℝ} (hrs : r ≤ s) :
    |radial f s - radial f r| ≤ B*(s-r) := by
  let g := fun t : ℝ => fun θ : ℝ => f (t * cos θ)
  have hg (t : ℝ) : Continuous (g t) := hf.continuous.comp (continuous_const.mul Real.continuous_cos)
  have point (θ : ℝ) : |g s θ - g r θ| ≤ B*(s-r) := by
    have h := Convex.norm_image_sub_le_of_norm_deriv_le (s:=Set.univ) (f:=f)
        (C:=B) (fun x _ => hf x) (fun x _ => by simpa using hb x)
        convex_univ (Set.mem_univ (r*cos θ)) (Set.mem_univ (s*cos θ))
    simp only [Real.norm_eq_abs, ← sub_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr hrs)] at h
    calc
      _ ≤ B * ((s-r) * |cos θ|) := h
      _ ≤ B * ((s-r) * 1) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (Real.abs_cos_le_one θ) (sub_nonneg.mpr hrs)) hB
      _ = _ := by ring
  change |(∫ θ in 0..π, g s θ)/π - (∫ θ in 0..π, g r θ)/π| ≤ _
  rw [← sub_div, abs_div, abs_of_pos pi_pos, ← intervalIntegral.integral_sub
    ((hg s).intervalIntegrable _ _) ((hg r).intervalIntegrable _ _), div_le_iff₀ pi_pos]
  calc
    _ ≤ ∫ θ in 0..π, |g s θ - g r θ| := intervalIntegral.abs_integral_le_integral_abs pi_pos.le
    _ ≤ ∫ _ in 0..π, B*(s-r) := intervalIntegral.integral_mono_on pi_pos.le
      (((hg s).sub (hg r)).abs.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _)
      (fun θ _ => point θ)
    _ = _ := by simp; ring

theorem radial_decomp (k : ℕ) {s : ℝ} (hs : 0 ≤ s) (hupper : s ≤ bandCenter k+2) :
    radial sigma s = radial (prior k) s + radial (band k) s := by
  have cont : Continuous (fun θ : ℝ => s*cos θ) := continuous_const.mul Real.continuous_cos
  have hp : IntervalIntegrable (fun θ => prior k (s*cos θ)) volume 0 π :=
    ((prior_continuous k).comp cont).intervalIntegrable _ _
  have hb : IntervalIntegrable (fun θ => band k (s*cos θ)) volume 0 π :=
    ((band_smooth (n:=1) k).continuous.comp cont).intervalIntegrable _ _
  unfold radial
  rw [← add_div, ← intervalIntegral.integral_add hp hb]
  congr 1
  apply intervalIntegral.integral_congr
  intro θ _
  have hx : |s*cos θ| ≤ s := by
    rw [abs_mul,abs_of_nonneg hs]
    simpa using mul_le_mul_of_nonneg_left (Real.abs_cos_le_one θ) hs
  exact sigma_eq_prior_add_current k hx hupper

/-- The rate-independent radial decrease of the actual smooth activation on all late bands. -/
theorem sigma_radial_drop : ∀ᶠ k : ℕ in atTop, ∀ r s : ℝ,
    bandCenter k - 2 ≤ r → r ≤ s → s ≤ bandCenter k + 2 →
    (s-r)/(8*π*(bandCenter k)^2) ≤ radial sigma r - radial sigma s := by
  obtain ⟨C,hC,hderiv⟩ := current_derivative_bound
  have tends := (tendsto_const_nhds (x:=8*π*C)).mul height_times_sq_tendsto
  simp only [mul_zero] at tends
  filter_upwards [tends.eventually_lt_const (by norm_num : (0:ℝ)<1)] with k hsmall
  intro r s hr hrs hu
  have Rpos : 0 < bandCenter k := lt_of_lt_of_le (by norm_num) (thousand_le_center k)
  have rp : 0 < r := by linarith [thousand_le_center k]
  have sp := rp.trans_le hrs
  have Dpos : 0 < 8*π*(bandCenter k)^2 := by positivity
  have hlip := radial_lipschitz (mul_nonneg hC (height_pos k).le)
    ((band_smooth (n:=1) k).differentiable (by norm_num)) (hderiv k) hrs
  have hprior := prior_radial_drop k hr hrs
  rw [radial_decomp k rp.le (hrs.trans hu), radial_decomp k sp.le hu]
  have bound : C*bandHeight k ≤ 1/(8*π*(bandCenter k)^2) := by
    apply (le_div_iff₀ Dpos).2
    change 8*π*C*(bandHeight k*(bandCenter k)^2)<1 at hsmall
    linarith only [show C*bandHeight k*(8*π*(bandCenter k)^2) < 1 by convert hsmall using 1; ring]
  have hsR : s ≤ 2*bandCenter k := by linarith [thousand_le_center k]
  have hsq : π*s^2 ≤ 4*π*(bandCenter k)^2 := by
    have q := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ sp.le hsR 2) pi_pos.le
    nlinarith only [q]
  have priorBound : (s-r)/(4*π*(bandCenter k)^2) ≤ (s-r)/(π*s^2) :=
    div_le_div_of_nonneg_left (sub_nonneg.mpr hrs) (by positivity) hsq
  have corr := mul_le_mul_of_nonneg_right bound (sub_nonneg.mpr hrs)
  have current := (abs_le.mp hlip).2
  have eq : (s-r)/(4*π*(bandCenter k)^2) = 2*((s-r)/(8*π*(bandCenter k)^2)) := by ring
  rw [eq] at priorBound
  have eq' : 1/(8*π*(bandCenter k)^2)*(s-r) = (s-r)/(8*π*(bandCenter k)^2) := by ring
  rw [eq'] at corr
  linarith

end CircleFiniteWidth.CounterRadialDrop
