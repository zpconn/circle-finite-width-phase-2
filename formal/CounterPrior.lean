import ActivationBands
import CounterRadial

/-! Radial decrease of the central bump together with every preceding band. -/
noncomputable section
open Set MeasureTheory Real
open scoped Interval
namespace CircleFiniteWidth.CounterPrior

open ActivationBands CounterRadial

def prior (k : ℕ) (x : ℝ) : ℝ := central x + ∑ j ∈ Finset.range k, band j x

theorem prior_continuous (k : ℕ) : Continuous (prior k) := by
  unfold prior
  exact central.continuous.add (continuous_finsetSum _ (fun j _ => (band_smooth (n := 1) j).continuous))

theorem prior_nonneg (k : ℕ) (x : ℝ) : 0 ≤ prior k x :=
  add_nonneg (central_nonneg x) (Finset.sum_nonneg (fun j _ => band_nonneg j x))

theorem prior_one_le (k : ℕ) {x : ℝ} (h : |x| ≤ 1/2) : 1 ≤ prior k x := by
  unfold prior
  rw [central_one h]
  linarith [Finset.sum_nonneg (s := Finset.range k) (fun j _ => band_nonneg j x)]

theorem prior_zero (k : ℕ) {x : ℝ} (hx : bandCenter k - 20 ≤ |x|) : prior k x = 0 := by
  have hc := thousand_le_center k
  unfold prior
  rw [center_zero (by linarith : 1 ≤ |x|), zero_add]
  apply Finset.sum_eq_zero
  intro j hj
  by_contra hn
  have hnear : |x-bandCenter j| < 4 := lt_of_not_ge (fun h => hn (band_zero j h))
  have hgap := center_gap (Finset.mem_range.mp hj)
  have hjc := thousand_le_center j
  have habs := abs_lt.mp hnear
  rw [abs_of_pos (by linarith : 0 < x)] at hx
  linarith

theorem sigma_eq_prior_add_current (k : ℕ) {x s : ℝ} (hx : |x| ≤ s)
    (hs : s ≤ bandCenter k + 2) : sigma x = prior k x + band k x := by
  rw [sigma_finite_sum k hx hs, Finset.sum_range_succ, prior, add_assoc]

private theorem crop_integral (h g : ℝ → ℝ) {A r : ℝ} (hA : 0 ≤ A) (hAr : A ≤ r)
    (hsupp : ∀ x, A ≤ |x| → h x = 0) :
    (∫ x in -r..r, h x * g x) = ∫ x in -A..A, h x * g x := by
  rw [intervalIntegral.integral_of_le (by linarith),
      intervalIntegral.integral_of_le (by linarith)]
  apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioc
    (Ioc_subset_Ioc (by linarith) hAr)
  intro x hx
  have hn := hx.2
  have hab : A ≤ |x| := by
    by_contra! hh
    exact hn ⟨(abs_lt.mp hh).1,(abs_lt.mp hh).2.le⟩
  simp [hsupp x hab]

private theorem density_integrable (h : ℝ → ℝ) (hc : Continuous h) {A r : ℝ}
    (hA : 0 ≤ A) (hAr : A < r) :
    IntervalIntegrable (fun x => h x * density r x) volume (-A) A := by
  apply ContinuousOn.intervalIntegrable_of_Icc (by linarith)
  apply hc.continuousOn.mul
  unfold density
  apply ContinuousOn.inv₀
  · fun_prop
  · intro x hx
    apply ne_of_gt (Real.sqrt_pos.2 _)
    have hab : |x| ≤ A := abs_le.mpr hx
    have hab' : |x| < r := hab.trans_lt hAr
    nlinarith [sq_abs x, mul_pos (sub_pos.mpr hab') (show 0 < r+|x| by linarith [abs_nonneg x])]

/-- The core has unit mass. Every nonnegative outer part on the common
interior decreases under the same arcsine weight. -/
theorem radial_compact_drop (h : ℝ → ℝ) {A r s : ℝ} (hc : Continuous h)
    (hn : ∀ x, 0 ≤ h x) (hzero : ∀ x, A ≤ |x| → h x = 0)
    (hcore : ∀ x, |x| ≤ 1/2 → 1 ≤ h x) (hA : 1 ≤ A) (hAr : A < r) (hrs : r ≤ s) :
    (s-r)/(π*s^2) ≤ radial h r - radial h s := by
  have hAA : -A ≤ A := by linarith
  have hA0 : 0 ≤ A := by linarith
  have hAs := hAr.trans_le hrs
  have hfi := density_integrable h hc hA0 hAr
  have hgi := density_integrable h hc hA0 hAs
  have hmass : 1 ≤ ∫ x in -A..A, h x := by
    calc
      (1:ℝ) = ∫ _x : ℝ in -(1/2)..(1/2), (1:ℝ) := by norm_num
      _ ≤ ∫ x in -(1/2)..(1/2), h x := by
        apply intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const (hc.intervalIntegrable _ _)
        exact fun x hx => hcore x (abs_le.mpr hx)
      _ ≤ _ := intervalIntegral.integral_mono_interval (by linarith) (by norm_num) (by linarith)
        (Filter.Eventually.of_forall hn) (hc.intervalIntegrable _ _)
  let c := (s-r)/s^2
  have hc0 : 0 ≤ c := div_nonneg (sub_nonneg.mpr hrs) (sq_nonneg _)
  have hcint : c ≤ (∫ x in -A..A, h x * density r x) - (∫ x in -A..A, h x * density s x) := by
    calc
      c ≤ (∫ x in -A..A, h x) * c := by nlinarith [mul_nonneg (sub_nonneg.mpr hmass) hc0]
      _ = ∫ x in -A..A, h x*c := (intervalIntegral.integral_mul_const c h).symm
      _ ≤ ∫ x in -A..A, (h x*density r x-h x*density s x) := by
        apply intervalIntegral.integral_mono_on hAA ((hc.mul continuous_const).intervalIntegrable _ _) (hfi.sub hgi)
        intro x hx
        have hd := density_drop ((abs_le.mpr hx).trans_lt hAr) hrs
        dsimp [c]
        nlinarith [mul_le_mul_of_nonneg_left hd (hn x)]
      _ = _ := intervalIntegral.integral_sub hfi hgi
  rw [radial_eq_arcsine h (by linarith : 0 < r), radial_eq_arcsine h (by linarith : 0 < s),
    crop_integral h (density r) hA0 hAr.le hzero, crop_integral h (density s) hA0 hAs.le hzero,
    ← sub_div, div_mul_eq_div_mul_one_div]
  dsimp [c] at hcint
  convert div_le_div_of_nonneg_right hcint Real.pi_pos.le using 1
  ring

theorem prior_radial_drop (k : ℕ) {r s : ℝ} (hr : bandCenter k - 2 ≤ r)
    (hrs : r ≤ s) : (s-r)/(π*s^2) ≤ radial (prior k) r - radial (prior k) s :=
  radial_compact_drop (prior k) (prior_continuous k) (prior_nonneg k)
    (fun _ hx => prior_zero k hx) (fun _ hx => prior_one_le k hx)
    (by linarith [thousand_le_center k]) (by linarith) hrs

end CircleFiniteWidth.CounterPrior
