module

public import CircleGridSpectrum
import all CircleGridSpectrum
import all CircleAngularGeometry
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic

/-! Uniform polygon quadrature for the absolute cosine and its signed first moment. -/
@[expose] public section
noncomputable section
open Real Filter MeasureTheory
open scoped Topology
namespace CircleFiniteWidth.GridAngularLimit

/-- The kernel grid convention, including its normalization by the number of nodes. -/
def mean (f : ℝ → ℝ) (N : ℕ) : ℝ :=
  (∑ i : Fin N, f (CircleGridSpectrum.physicalAngle i))/(N:ℝ)

/-- The mesh width times the Lipschitz constant bounds the normalized quadrature error. -/
theorem quadrature_bound (f : ℝ → ℝ) (hc : Continuous f) {K : ℝ} (hK : 0 ≤ K)
    (hL : ∀ x y, |f x-f y| ≤ K*|x-y|) {N : ℕ} (hN : 0 < N) :
    |mean f N - (∫ x in 0..2*π, f x)/(2*π)| ≤ (K*(2*π))/(N:ℝ) := by
  have hn : (0:ℝ) < N := by exact_mod_cast hN
  have hp : (0:ℝ) < 2*π := by positivity
  let h := 2*π/(N:ℝ)
  let a (i : ℕ) := h*(i:ℝ)
  have hpos : 0<h := by dsimp [h]; positivity
  have hdiff (i : ℕ) : a (i+1)-a i = h := by simp [a,mul_add]
  have hlast : a N = 2*π := by simp [a,h,hn.ne']
  have cell (i : ℕ) :
      |(∫ x in a i..a (i+1), f x)-h*f (a i)| ≤ K*h*h := by
    have hi : a i ≤ a (i+1) := by linarith [hdiff i]
    have le (x : ℝ) (hx : x ∈ Set.uIoc (a i) (a (i+1))) : ‖f x-f (a i)‖ ≤ K*h := by
      rw [Set.uIoc_of_le hi] at hx
      rw [Real.norm_eq_abs]
      refine (hL _ _).trans (mul_le_mul_of_nonneg_left ?_ hK)
      rw [abs_of_nonneg (sub_nonneg.mpr hx.1.le)]
      linarith [hx.2,hdiff i]
    have bound := intervalIntegral.norm_integral_le_of_norm_le_const le
    simpa [intervalIntegral.integral_sub (hc.intervalIntegrable _ _) intervalIntegrable_const,
      intervalIntegral.integral_const, hdiff i, smul_eq_mul, Real.norm_eq_abs, abs_of_pos hpos]
      using bound
  have joined := intervalIntegral.sum_integral_adjacent_intervals
    (μ:=volume) (n:=N) (fun i _ => hc.intervalIntegrable (a i) (a (i+1)))
  have area : |(∫ x in 0..2*π, f x) - h*(∑ i ∈ Finset.range N, f (a i))| ≤
      (N:ℝ)*(K*h*h) := by
    calc
      _ = |∑ i ∈ Finset.range N, ((∫ x in a i..a (i+1), f x)-h*f (a i))| := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, joined, hlast,show a 0=0 by simp [a]]
      _ ≤ ∑ i ∈ Finset.range N, |(∫ x in a i..a (i+1), f x)-h*f (a i)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ Finset.range N, K*h*h := Finset.sum_le_sum (fun i _ => cell i)
      _ = _ := by simp
  have repr : mean f N = (∑ i ∈ Finset.range N, f (a i))/(N:ℝ) := by
    unfold mean
    rw [← Fin.sum_univ_eq_sum_range (fun i => f (a i)) N]
    rfl
  rw [repr,show (∑ i ∈ Finset.range N, f (a i))/(N:ℝ) - (∫ x in 0..2*π, f x)/(2*π) =
    -(((∫ x in 0..2*π, f x)-h*(∑ i ∈ Finset.range N, f (a i)))/(2*π)) by
      dsimp [h]; field_simp; ring,abs_neg,abs_div,abs_of_pos hp,div_le_iff₀ hp]
  calc
    _ ≤ _ := area
    _ = _ := by dsimp [h]; field_simp

theorem mean_limit (f : ℝ → ℝ) (hc : Continuous f) {K : ℝ} (hK : 0 ≤ K)
    (hL : ∀ x y, |f x-f y| ≤ K*|x-y|) :
    Tendsto (mean f) atTop (𝓝 ((∫ x in 0..2*π, f x)/(2*π))) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [eventually_gt_atTop 0,
    (tendsto_const_div_atTop_nhds_zero_nat (K*(2*π))).eventually_lt_const hε] with N hn hbound
  rw [Real.dist_eq]
  exact (quadrature_bound f hc hK hL hn).trans_lt hbound

theorem integral_abs_cos : (∫ t in 0..2*π, |cos t|) = 4 := by
  have eq : (fun t => |cos t|) = (fun t => 2*CircleAngularGeometry.halfWave t-cos t) := by
    funext t
    rcases le_total 0 (cos t) with ht|ht
    · simp [abs_of_nonneg ht,CircleAngularGeometry.halfWave,max_eq_left ht];ring
    · simp [abs_of_nonpos ht,CircleAngularGeometry.halfWave,max_eq_right ht]
  have hc : Continuous CircleAngularGeometry.halfWave := continuous_cos.max continuous_const
  change intervalIntegral (fun t => |cos t|) 0 (2*π) volume = _
  rw [eq,intervalIntegral.integral_sub (f:=fun t => 2*CircleAngularGeometry.halfWave t) ((continuous_const.mul hc).intervalIntegrable _ _)
    (continuous_cos.intervalIntegrable _ _),intervalIntegral.integral_const_mul, integral_cos]
  have hh : (∫ t in 0..2*π, CircleAngularGeometry.halfWave t) = 2 := by
    simpa using CircleAngularGeometry.integral_half 0
  rw [hh]; norm_num

theorem integral_abs_cos_cos : (∫ t in 0..2*π, |cos t| *cos t) = 0 := by
  let f (t : ℝ) := |cos t| *cos t
  have hc : Continuous f := continuous_cos.abs.mul continuous_cos
  have shift : (∫ t in π..2*π, f t) = -(∫ t in 0..π, f t) := by
    have hx : (fun t => f (t+π)) = fun t => -(f t) := by
      funext t; simp [f,Real.cos_add_pi]
    have ht := intervalIntegral.integral_comp_add_right (a:=0) (b:=π) f π
    rw [hx,intervalIntegral.integral_neg] at ht
    simpa [two_mul] using ht.symm
  change (∫ t in 0..2*π, f t) = _
  rw [←intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 π)
    (hc.intervalIntegrable π (2*π)),shift,add_neg_cancel]

theorem abs_cos_limit : Tendsto (mean (fun x => |cos x|)) atTop (𝓝 (2/π)) := by
  have hl (x y : ℝ) : abs (|cos x| - |cos y|) ≤ 1*|x-y| := by
    simpa using (abs_abs_sub_abs_le_abs_sub _ _).trans (abs_cos_sub_cos_le x y)
  have ht := mean_limit _ continuous_cos.abs (by norm_num) hl
  rw [integral_abs_cos,show (4:ℝ)/(2*π)=2/π by ring] at ht
  exact ht

theorem abs_cos_cos_limit : Tendsto (mean (fun x => |cos x| *cos x)) atTop (𝓝 0) := by
  have hl (x y : ℝ) : |(|cos x| *cos x)-(|cos y| *cos y)| ≤ 2*|x-y| := by
    have h1 := abs_cos_sub_cos_le x y
    have h2 := (abs_abs_sub_abs_le_abs_sub _ _).trans h1
    rw [show |cos x| *cos x-|cos y| *cos y =
      |cos x| *(cos x-cos y)+(|cos x| - |cos y|)*cos y by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_abs]
    have p := mul_le_mul (abs_cos_le_one x) h1 (abs_nonneg _) zero_le_one
    have q := mul_le_mul h2 (abs_cos_le_one y) (abs_nonneg _) (abs_nonneg _)
    linarith
  have ht := mean_limit (fun x => |cos x| * cos x) (continuous_cos.abs.mul continuous_cos) (by norm_num) hl
  simpa [integral_abs_cos_cos] using ht

end CircleFiniteWidth.GridAngularLimit
