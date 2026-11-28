import Mathlib

/-! The smooth activation used in the three-node endpoint counterexample.
Every point has a neighborhood seeing at most one translated band or the
fixed central bump. This also transfers all derivative estimates locally. -/

noncomputable section
open Filter Set
open scoped Topology ContDiff

namespace CircleFiniteWidth.ActivationBands

def bandCenter (k : ℕ) : ℝ := 1000 * (10 : ℝ)^k

def bandHeight (k : ℕ) : ℝ := Real.exp (-(bandCenter k)^4)

def central : ContDiffBump (0 : ℝ) := ⟨1/2, 1, by norm_num, by norm_num⟩

def cutoff : ContDiffBump (0 : ℝ) := ⟨2, 4, by norm_num, by norm_num⟩

def wing (u : ℝ) : ℝ := u * cutoff u

def shape (k : ℕ) (u : ℝ) : ℝ :=
  bandHeight k * cutoff u + (bandHeight k)^3 * wing u

def band (k : ℕ) (x : ℝ) : ℝ := shape k (x - bandCenter k)

def sigma (x : ℝ) : ℝ := central x + ∑' k : ℕ, band k x

theorem thousand_le_center (k : ℕ) : 1000 ≤ bandCenter k := by
  have h := one_le_pow₀ (show (1 : ℝ) ≤ 10 by norm_num) (n := k)
  unfold bandCenter
  linarith

theorem center_succ (k : ℕ) : bandCenter (k+1) = 10 * bandCenter k := by
  simp [bandCenter, pow_succ]; ring

theorem center_strictMono : StrictMono bandCenter := by
  refine strictMono_nat_of_lt_succ fun k => ?_
  rw [center_succ]
  linarith [thousand_le_center k]

theorem center_gap {k j : ℕ} (h : k < j) : bandCenter k + 100 ≤ bandCenter j := by
  calc
    bandCenter k + 100 ≤ bandCenter (k+1) := by rw [center_succ]; linarith [thousand_le_center k]
    _ ≤ bandCenter j := center_strictMono.monotone h

theorem height_pos (k : ℕ) : 0 < bandHeight k := Real.exp_pos _

theorem height_le_quarter (k : ℕ) : bandHeight k ≤ 1/4 := by
  have hc := thousand_le_center k
  have h4 : 4 ≤ (bandCenter k)^4 := calc
    (4:ℝ) ≤ (1000:ℝ)^4 := by norm_num
    _ ≤ _ := pow_le_pow_left₀ (by norm_num) hc 4
  rw [bandHeight, Real.exp_neg, one_div]
  exact (inv_le_inv₀ (Real.exp_pos _) (by norm_num : 0 < (4:ℝ))).2
    (by linarith [Real.add_one_le_exp ((bandCenter k)^4)])

theorem center_zero {x : ℝ} (h : 1 ≤ |x|) : central x = 0 :=
  central.zero_of_le_dist (by simpa [central, Real.dist_eq] using h)

theorem cutoff_zero {u : ℝ} (h : 4 ≤ |u|) : cutoff u = 0 :=
  cutoff.zero_of_le_dist (by simpa [cutoff, Real.dist_eq] using h)

theorem cutoff_one {u : ℝ} (h : |u| ≤ 2) : cutoff u = 1 :=
  cutoff.one_of_mem_closedBall (by simpa [cutoff, Metric.mem_closedBall, Real.dist_eq] using h)

theorem band_zero (k : ℕ) {x : ℝ} (h : 4 ≤ |x - bandCenter k|) : band k x = 0 := by
  simp [band, shape, wing, cutoff_zero h]

theorem band_eq_affine (k : ℕ) {x : ℝ} (h : |x - bandCenter k| ≤ 2) :
    band k x = bandHeight k + (bandHeight k)^3 * (x - bandCenter k) := by
  simp [band, shape, wing, cutoff_one h]

private theorem other_far (k : ℕ) {x : ℝ} (h : |x-bandCenter k| ≤ 10)
    {j : ℕ} (hj : j ≠ k) : 4 ≤ |x-bandCenter j| := by
  rcases abs_le.mp h with ⟨hl, hu⟩
  rcases lt_or_gt_of_ne hj with h' | h'
  · have := center_gap h'
    exact le_trans (by linarith) (le_abs_self _)
  · have := center_gap h'
    exact le_trans (by linarith) (neg_le_abs _)

theorem sigma_eq_near (k : ℕ) {x : ℝ} (h : |x-bandCenter k| ≤ 10) : sigma x = band k x := by
  have hc : 1 ≤ |x| := le_trans (by linarith [(abs_le.mp h).1, thousand_le_center k]) (le_abs_self x)
  rw [sigma, center_zero hc, zero_add, tsum_eq_single k]
  exact fun j hj => band_zero j (other_far k h hj)

theorem sigma_eq_band {k : ℕ} {x : ℝ} (h : |x - bandCenter k| ≤ 2) :
    sigma x = bandHeight k + (bandHeight k)^3 * (x - bandCenter k) :=
  (sigma_eq_near k (h.trans (by norm_num))).trans (band_eq_affine k h)

theorem sigma_eq_central {x : ℝ} (h : ∀ k, 4 ≤ |x-bandCenter k|) : sigma x = central x := by
  simp [sigma, fun k => band_zero k (h k)]

theorem sigma_eq_zero {x : ℝ} (h : x < -1) : sigma x = 0 := by
  rw [sigma_eq_central, center_zero]
  · exact le_trans (by linarith) (neg_le_abs _)
  · intro k
    exact le_trans (by linarith [thousand_le_center k]) (neg_le_abs _)

theorem sigma_one_near_origin {x : ℝ} (h : |x| ≤ 1/2) : sigma x = 1 := by
  rw [sigma_eq_central]
  · exact central.one_of_mem_closedBall (by simpa [central, Metric.mem_closedBall, Real.dist_eq] using h)
  · intro k
    exact le_trans (by linarith [(abs_le.mp h).2, thousand_le_center k]) (neg_le_abs _)

theorem local_pieces (x : ℝ) :
    (sigma =ᶠ[𝓝 x] central) ∨ ∃ k, sigma =ᶠ[𝓝 x] band k := by
  by_cases h : ∃ k, |x-bandCenter k| ≤ 6
  · obtain ⟨k,hk⟩ := h
    right; refine ⟨k, ?_⟩
    filter_upwards [Metric.ball_mem_nhds x (by norm_num : (0:ℝ) < 1)] with y hy
    apply sigma_eq_near k
    have ht := abs_sub_le y x (bandCenter k)
    rw [Metric.mem_ball, Real.dist_eq] at hy
    linarith
  · left
    filter_upwards [Metric.ball_mem_nhds x (by norm_num : (0:ℝ) < 1)] with y hy
    apply sigma_eq_central
    intro k
    have hn : ¬|x-bandCenter k| ≤ 6 := fun hk => h ⟨k,hk⟩
    have ht := abs_sub_le x y (bandCenter k)
    rw [Metric.mem_ball, Real.dist_eq, abs_sub_comm] at hy
    linarith

theorem wing_smooth {n : ℕ∞} : ContDiff ℝ n wing := contDiff_id.mul cutoff.contDiff

theorem shape_smooth (k : ℕ) {n : ℕ∞} : ContDiff ℝ n (shape k) :=
  (contDiff_const.mul cutoff.contDiff).add (contDiff_const.mul wing_smooth)

theorem band_smooth (k : ℕ) {n : ℕ∞} : ContDiff ℝ n (band k) :=
  (shape_smooth k).comp (contDiff_id.sub contDiff_const)

theorem sigma_smooth {n : ℕ∞} : ContDiff ℝ n sigma := by
  rw [contDiff_iff_contDiffAt]
  intro x
  rcases local_pieces x with h | ⟨k,h⟩
  · exact central.contDiffAt.congr_of_eventuallyEq h
  · exact (band_smooth k).contDiffAt.congr_of_eventuallyEq h

theorem deriv_sigma_zero {x : ℝ} (h : x < -1) : deriv sigma x = 0 := by
  have he : sigma =ᶠ[𝓝 x] (fun _ => 0) := by
    filter_upwards [gt_mem_nhds h] with y hy using sigma_eq_zero hy
  simpa using he.deriv_eq

theorem deriv_sigma_band {k : ℕ} {x : ℝ} (h : |x-bandCenter k| < 2) :
    deriv sigma x = (bandHeight k)^3 := by
  have he : sigma =ᶠ[𝓝 x] (fun y => bandHeight k + (bandHeight k)^3 * (y-bandCenter k)) := by
    filter_upwards [(continuous_abs.comp (continuous_id.sub continuous_const)).continuousAt.eventually_lt
      (g := fun _ => (2:ℝ)) continuousAt_const h] with y hy using sigma_eq_band hy.le
  rw [he.deriv_eq]
  simp

theorem band_nonneg (k : ℕ) (x : ℝ) : 0 ≤ band k x := by
  by_cases hx : 4 ≤ |x-bandCenter k|
  · rw [band_zero k hx]
  · have hx' := (abs_lt.mp (lt_of_not_ge hx)).1
    have hp := height_pos k
    have hc := height_le_quarter k
    have hd : (bandHeight k)^2 ≤ (1/4 : ℝ)^2 :=
      pow_le_pow_left₀ hp.le hc 2
    have hf : 0 ≤ bandHeight k + (bandHeight k)^3 * (x-bandCenter k) := by
      nlinarith [mul_nonneg (show 0 ≤ x-bandCenter k+4 by linarith)
        (pow_nonneg hp.le 3), mul_le_mul_of_nonneg_right hd hp.le]
    have hfun : band k x = cutoff (x-bandCenter k) *
        (bandHeight k + (bandHeight k)^3 * (x-bandCenter k)) := by
      unfold band shape wing
      ring
    rw [hfun]
    exact mul_nonneg cutoff.nonneg hf

theorem sigma_nonneg (x : ℝ) : 0 ≤ sigma x := by
  rcases local_pieces x with h | ⟨k,h⟩
  · rw [h.eq_of_nhds]; exact central.nonneg
  · rw [h.eq_of_nhds]; exact band_nonneg k x

private theorem compact_derivatives {f : ℝ → ℝ} (hf : HasCompactSupport f) (n : ℕ) :
    HasCompactSupport (iteratedDeriv n f) := by
  induction n with
  | zero => simpa using hf
  | succ n ih => rw [iteratedDeriv_succ]; exact ih.deriv

private theorem compact_derivative_bound {f : ℝ → ℝ} (n : ℕ)
    (hs : ContDiff ℝ n f) (hc : HasCompactSupport f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |iteratedDeriv n f x| ≤ C := by
  obtain ⟨C,hC⟩ := (compact_derivatives hc n).exists_bound_of_continuous (hs.continuous_iteratedDeriv' n)
  simp only [Real.norm_eq_abs] at hC
  exact ⟨C,(abs_nonneg _).trans (hC 0),hC⟩

theorem band_derivative_bound (n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (k : ℕ) (x : ℝ), |iteratedDeriv n (band k) x| ≤ C * bandHeight k := by
  obtain ⟨A,hA,hA'⟩ := compact_derivative_bound n cutoff.contDiff cutoff.hasCompactSupport
  have hw : HasCompactSupport wing :=
    HasCompactSupport.mul_left (f := id) cutoff.hasCompactSupport
  obtain ⟨B,hB,hB'⟩ := compact_derivative_bound n wing_smooth hw
  refine ⟨A+B, add_nonneg hA hB, fun k x => ?_⟩
  unfold band
  rw [iteratedDeriv_comp_sub_const]
  change |iteratedDeriv n (fun u => bandHeight k * cutoff u + (bandHeight k)^3 * wing u)
    (x-bandCenter k)| ≤ _
  rw [iteratedDeriv_fun_add ((contDiff_const.mul cutoff.contDiff).contDiffAt)
    ((contDiff_const.mul wing_smooth).contDiffAt)]
  simp only [iteratedDeriv_const_mul_field]
  have hp := (height_pos k).le
  have hd : (bandHeight k)^3 ≤ bandHeight k := by
    calc
      (bandHeight k)^3 = bandHeight k * (bandHeight k)^2 := by ring
      _ ≤ bandHeight k * 1 := mul_le_mul_of_nonneg_left
        (pow_le_one₀ hp (le_trans (height_le_quarter k) (by norm_num))) hp
      _ = _ := mul_one _
  calc
    _ ≤ |bandHeight k * iteratedDeriv n (⇑cutoff) (x-bandCenter k)|
        + |(bandHeight k)^3 * iteratedDeriv n wing (x-bandCenter k)| := abs_add_le _ _
    _ ≤ bandHeight k * A + (bandHeight k)^3 * B := by
      simp only [abs_mul, abs_of_nonneg hp, abs_of_nonneg (pow_nonneg hp 3)]
      exact add_le_add (mul_le_mul_of_nonneg_left (hA' _) hp)
        (mul_le_mul_of_nonneg_left (hB' _) (pow_nonneg hp 3))
    _ ≤ (A+B)*bandHeight k := by nlinarith [mul_le_mul_of_nonneg_right hd hB]

theorem sigma_derivatives_bounded (n : ℕ) :
    ∃ C : ℝ, ∀ x, |iteratedDeriv n sigma x| ≤ C := by
  obtain ⟨A,hA,hA'⟩ := compact_derivative_bound n central.contDiff central.hasCompactSupport
  obtain ⟨B,hB,hB'⟩ := band_derivative_bound n
  refine ⟨A+B, fun x => ?_⟩
  rcases local_pieces x with h | ⟨k,h⟩
  · rw [h.iteratedDeriv_eq n]; linarith [hA' x]
  · rw [h.iteratedDeriv_eq n]
    nlinarith [hB' k x, mul_le_mul_of_nonneg_left (height_le_quarter k) hB]

theorem sigma_bounded : ∃ C : ℝ, ∀ x, |sigma x| ≤ C := by
  simpa using sigma_derivatives_bounded 0

theorem prior_support_inside {j k : ℕ} (hjk : j < k) {s r : ℝ}
    (hs : band j s ≠ 0) (hr : bandCenter k - 2 ≤ r) : |s| < r := by
  have hx : |s - bandCenter j| < 4 := lt_of_not_ge (fun h => hs (band_zero j h))
  have hg := center_gap hjk
  have hc := thousand_le_center j
  rcases abs_lt.mp hx with ⟨hl,hu⟩
  exact abs_lt.mpr ⟨by linarith,by linarith⟩

theorem later_band_vanishes {k j : ℕ} (hkj : k < j) {s r : ℝ}
    (hs : |s| ≤ r) (hr : r ≤ bandCenter k + 2) : band j s = 0 := by
  apply band_zero
  exact le_trans (by linarith [(abs_le.mp hs).2, center_gap hkj]) (neg_le_abs _)

/-- Finite identity inside the largest radius used at level k. -/
theorem sigma_finite_sum (k : ℕ) {s r : ℝ} (hs : |s| ≤ r) (hr : r ≤ bandCenter k + 2) :
    sigma s = central s + ∑ j ∈ Finset.range (k+1), band j s := by
  unfold sigma
  congr 1
  apply tsum_eq_sum
  intro j hj
  exact later_band_vanishes (by simpa [Finset.mem_range] using hj) hs hr

theorem sigma_eq_zero_middle {x : ℝ} (hx : 1 ≤ |x|) (hupper : x ≤ 996) : sigma x = 0 := by
  rw [sigma_eq_central, center_zero hx]
  intro k
  exact le_trans (by linarith [thousand_le_center k]) (neg_le_abs _)

theorem central_nonneg (s : ℝ) : 0 ≤ central s := central.nonneg

theorem central_one {s : ℝ} (hs : |s| ≤ 1/2) : central s = 1 :=
  central.one_of_mem_closedBall (by simpa [central, Metric.mem_closedBall, Real.dist_eq] using hs)

theorem central_core_integral : (∫ s : ℝ in -(1/2)..(1/2), central s) = 1 := by
  calc
    _ = ∫ _s : ℝ in -(1/2)..(1/2), (1 : ℝ) := by
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le (by norm_num : -(1/2:ℝ) ≤ 1/2)] at hs
      exact central_one (abs_le.mpr hs)
    _ = _ := by norm_num

theorem current_derivative_bound : ∃ C : ℝ, 0 ≤ C ∧
    ∀ k x, |deriv (band k) x| ≤ C * bandHeight k := by
  simpa only [iteratedDeriv_one] using band_derivative_bound 1

theorem center_tendsto : Tendsto bandCenter atTop atTop :=
  Tendsto.const_mul_atTop (by norm_num : (0:ℝ) < 1000)
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 10))

theorem height_le_inv_fourth (k : ℕ) : bandHeight k ≤ ((bandCenter k)^4)⁻¹ := by
  have hc : 0 < bandCenter k := by linarith [thousand_le_center k]
  rw [bandHeight, Real.exp_neg, inv_le_inv₀ (Real.exp_pos _) (pow_pos hc 4)]
  linarith [Real.add_one_le_exp ((bandCenter k)^4)]

theorem height_times_sq_tendsto :
    Tendsto (fun k => bandHeight k * (bandCenter k)^2) atTop (𝓝 0) := by
  refine squeeze_zero (g := fun k => ((bandCenter k)^2)⁻¹) (fun k => mul_nonneg (height_pos k).le (sq_nonneg _)) (fun k => ?_) ?_
  · calc
      _ ≤ ((bandCenter k)^4)⁻¹ * (bandCenter k)^2 :=
        mul_le_mul_of_nonneg_right (height_le_inv_fourth k) (sq_nonneg _)
      _ = ((bandCenter k)^2)⁻¹ := by
        have hc : bandCenter k ≠ 0 := by linarith [thousand_le_center k]
        field_simp
  · exact ((Filter.tendsto_pow_atTop (α := ℝ) (by decide : 2 ≠ 0)).comp center_tendsto).inv_tendsto_atTop

end CircleFiniteWidth.ActivationBands
