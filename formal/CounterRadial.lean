import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Orthogonality
import Mathlib.Tactic

noncomputable section
open MeasureTheory Set Real
open scoped Interval
namespace CircleFiniteWidth.CounterRadial

/-- The normalized angular average of a feature at radius `r`. -/
def radial (h : ℝ → ℝ) (r : ℝ) : ℝ := (∫ θ in 0..π, h (r * cos θ)) / π

def density (r x : ℝ) : ℝ := (sqrt (r^2 - x^2))⁻¹

theorem radial_eq_arcsine (h : ℝ → ℝ) {r : ℝ} (hr : 0 < r) :
    radial h r = (∫ x in -r..r, h x * density r x) / π := by
  unfold radial
  rw [← Polynomial.Chebyshev.integral_measureT_eq_integral_cos (f := fun x => h (r*x)),
    Polynomial.Chebyshev.integral_measureT]
  congr 1
  have aux := intervalIntegral.smul_integral_comp_mul_left (a := (-1:ℝ)) (b := 1)
    (fun x => h x * density r x) r
  simp only [smul_eq_mul, mul_neg, mul_one] at aux
  rw [← aux, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro x _
  dsimp only [density]
  rw [show r^2-(r*x)^2 = r^2*(1-x^2) by ring, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq hr.le, mul_inv_rev]
  field_simp
  simp [Real.sqrt_inv, div_eq_mul_inv]

/-- Uniform change of the arcsine density on the common interior. -/
theorem density_drop {r s x : ℝ} (hx : |x| < r) (hrs : r ≤ s) :
    (s-r)/s^2 ≤ density r x - density s x := by
  have hr : 0 < r := lt_of_le_of_lt (abs_nonneg _) hx
  have hs := hr.trans_le hrs
  have hx2 : x^2 < r^2 := by nlinarith [sq_abs x, sq_lt_sq' (by linarith [abs_lt.mp hx]) (abs_lt.mp hx).2]
  let a := sqrt (r^2-x^2)
  let b := sqrt (s^2-x^2)
  have ha2 : a^2=r^2-x^2 := Real.sq_sqrt (by linarith)
  have hb2 : b^2=s^2-x^2 := Real.sq_sqrt (by nlinarith [sq_nonneg (s-r)])
  have ha : 0<a := Real.sqrt_pos.2 (by linarith)
  have hb : 0<b := Real.sqrt_pos.2 (by nlinarith [sq_nonneg (s-r)])
  have har : a ≤ r := by nlinarith [sq_nonneg x]
  have hbs : b ≤ s := by nlinarith [sq_nonneg x]
  have hdiff : s-r ≤ b-a := by
    by_contra! h
    have h' := mul_lt_mul_of_pos_right h (show 0 < b+a by positivity)
    have h'' := mul_le_mul_of_nonneg_left (add_le_add hbs har) (sub_nonneg.mpr hrs)
    nlinarith
  change (s-r)/s^2 ≤ a⁻¹-b⁻¹
  rw [show a⁻¹-b⁻¹=(b-a)/(a*b) by field_simp]
  apply (div_le_div_iff₀ (sq_pos_of_pos hs) (mul_pos ha hb)).2
  calc
    (s-r)*(a*b) ≤ (s-r)*s^2 := mul_le_mul_of_nonneg_left
      (by simpa [pow_two] using mul_le_mul (har.trans hrs) hbs hb.le hs.le) (sub_nonneg.mpr hrs)
    _ ≤ (b-a)*s^2 := mul_le_mul_of_nonneg_right hdiff (sq_nonneg _)


end CircleFiniteWidth.CounterRadial
