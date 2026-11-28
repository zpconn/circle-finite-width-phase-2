module

public import CircleSpectrum
import all CircleSpectrum
public import ClarkeKink
import all ClarkeKink
public import CircleFiniteCoefficient
import all CircleFiniteCoefficient
public import CircleKernelIdentification
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

/-! Exact evaluation of the angular and time integrals for the continuum regular-face
coefficient for `1 + cos`. The finite-grid limit and the nonlinear network limit are
separate statements. -/
public section
noncomputable section
open Real MeasureTheory Set
namespace CircleKappa

/-- Constant and first harmonic rates of the circle population kernel. -/
def zeroRate (τ : ℝ) := CircleSpectrum.k0 τ
def firstRate (τ : ℝ) := CircleKernelIdentification.kernelCoeff (CircleKernelIdentification.polarNTK τ) 1

theorem firstRate_eq (τ : ℝ) : firstRate τ = (1+τ)/8 :=
  CircleKernelIdentification.tangent_one τ

/-- Residual mode and its time primitive starting at zero. -/
def decay (rate t : ℝ) := exp (-rate*t)
def kick (rate t : ℝ) := (1 - decay rate t)/rate

/-- Continuum limit of the regular-face flux, before angular/time integration;
`c` is the first harmonic at the face, and `|c|/4` is its ambient speed. -/
def regularFlux (a b c t : ℝ) := |c|/4 * decay b t * (kick a t + c * kick b t)

/-- Full-circle integral split into its two antipodal half-circles. -/
def circleFlux (a b t : ℝ) := (1/(2*π)) * ∫ θ in -(π/2)..(π/2),
  (regularFlux a b (cos θ) t + regularFlux a b (-cos θ) t)

/-- Gaussian-weighted continuum regular-face coefficient in units of κ/N. -/
def continuumCoeff (τ : ℝ) := τ^2/π * ∫ t in Ioi (0:ℝ), circleFlux (zeroRate τ) (firstRate τ) t

/-- Signed contrast of the two rates, before evaluating any integral. -/
def continuumPaired := continuumCoeff 2 - continuumCoeff (1/2)

theorem circleFlux_eq (a b t : ℝ) : circleFlux a b t = (1/(2*π)) * (decay b t * kick a t) := by
  unfold circleFlux
  congr 1
  calc
    _ = ∫ θ in -(π/2)..(π/2), (decay b t * kick a t / 2) * cos θ := by
      apply intervalIntegral.integral_congr
      intro θ hθ
      rw [Set.uIcc_of_le (by linarith [pi_pos] : -(π/2) ≤ π/2)] at hθ
      have hc : 0 ≤ cos θ := cos_nonneg_of_mem_Icc (by simpa [neg_div] using hθ)
      dsimp only [regularFlux]
      rw [abs_neg, abs_of_nonneg hc]
      ring
    _ = _ := by rw [intervalIntegral.integral_const_mul, integral_cos]; simp; ring

private theorem decay_integrable {a : ℝ} (ha : 0 < a) : IntegrableOn (decay a) (Ioi 0) :=
  integrableOn_exp_mul_Ioi (neg_neg_of_pos ha) 0

private theorem decay_integral {a : ℝ} (ha : 0 < a) : (∫ t in Ioi (0:ℝ), decay a t) = 1/a := by
  unfold decay
  rw [integral_exp_mul_Ioi (neg_neg_of_pos ha)]
  simp

/-- Integral of the first-mode residual against the constant-mode accumulated kick. -/
theorem propagated_kick_integral {a b : ℝ} (ha : 0<a) (hb : 0<b) :
    (∫ t in Ioi (0:ℝ), decay b t * kick a t) = 1/(b*(a+b)) := by
  have hab : 0<a+b := add_pos ha hb
  have heq (t : ℝ) : decay b t * kick a t = (decay b t - decay (a+b) t) / a := by
    unfold kick decay
    rw [show -(a+b)*t = -b*t + -a*t by ring, Real.exp_add]
    ring
  simp_rw [heq]
  rw [integral_div, integral_sub (decay_integrable hb) (decay_integrable hab),
    decay_integral hb, decay_integral hab]
  field_simp
  ring

theorem continuumCoeff_eq {τ : ℝ} (hτ : 0≤τ) : continuumCoeff τ =
    τ^2/(2*π^2*firstRate τ*(zeroRate τ + firstRate τ)) := by
  have h0 : 0<zeroRate τ := by unfold zeroRate CircleSpectrum.k0; positivity
  have h1 : 0<firstRate τ := by rw [firstRate_eq]; positivity
  unfold continuumCoeff
  simp_rw [circleFlux_eq]
  rw [integral_const_mul, propagated_kick_integral h0 h1]
  field_simp [Real.pi_ne_zero, h1.ne', (add_pos h0 h1).ne']

private theorem paired_rational : continuumPaired =
    128/(96+9*π^2) - 32/(120+9*π^2) := by
  unfold continuumPaired
  rw [continuumCoeff_eq (by norm_num : (0:ℝ) ≤ 2), continuumCoeff_eq (by norm_num : (0:ℝ) ≤ 1/2)]
  unfold zeroRate CircleSpectrum.k0
  simp_rw [firstRate_eq]
  field_simp [Real.pi_ne_zero]
  ring

/-- Certified interval for the integral itself. All decimal endpoints are exact rationals. -/
theorem continuumPaired_enclosure :
    0.53930430860 < continuumPaired ∧ continuumPaired < 0.53930430862 := by
  rw [paired_rational]
  have hlo : (3.14159265358979323846 : ℝ)^2 < π^2 := by
    apply sq_lt_sq' <;> linarith [Real.pi_gt_d20,Real.pi_pos]
  have hhi : π^2 < (3.14159265358979323847 : ℝ)^2 := by
    apply sq_lt_sq' <;> linarith [Real.pi_lt_d20,Real.pi_pos]
  have h₁ : 0.692541609686 < 128/(96+9*π^2) := by
    apply (lt_div_iff₀ (by positivity)).2; nlinarith only [hhi]
  have h₂ : 128/(96+9*π^2) < 0.692541609689 := by
    apply (div_lt_iff₀ (by positivity)).2; nlinarith only [hlo]
  have h₃ : 0.153237301079 < 32/(120+9*π^2) := by
    apply (lt_div_iff₀ (by positivity)).2; nlinarith only [hhi]
  have h₄ : 32/(120+9*π^2) < 0.153237301082 := by
    apply (div_lt_iff₀ (by positivity)).2; nlinarith only [hlo]
  constructor <;> linarith

open CircleSpectrum CircleFiniteCoefficient

/-- Predecessor indexing: `n` enumerates a physical grid of size `n + 1`.
The even-frequency alias series is the exact constant eigenvalue for odd grids. -/
def gridRate (τ : ℝ) (n : ℕ) := k0 τ + U τ n

def gridConstantCoeff (τ : ℝ) (n : ℕ) :=
  CircleKink.constantCoeff τ (weight τ n) (gridRate τ n)

private theorem gridRate_pos {τ : ℝ} (h : 0 ≤ τ) (n : ℕ) : 0 < gridRate τ n := by
  obtain ha := aliasA_nonneg n
  obtain hb := aliasB_pos n
  unfold gridRate k0
  rw [tangent_alias_split]
  positivity

private theorem gridRate_ratio (n : ℕ) : gridRate 2 n ≤ (5/2)*gridRate (1/2) n := by
  have hs : HasSum (rp 2) (π^2/6) := by
    change HasSum (fun j : ℕ => 1/((j:ℝ)+1)^2) _
    simpa using (hasSum_nat_add_iff' 1).mpr hasSum_zeta_two
  have hu : aliasB n ≤ π^2/6 := by
    rw [← hs.tsum_eq]
    exact (aliasB_summable n).tsum_le_tsum (fun j => (aliasBTerm_bounds n j).2) hs.summable
  have hπ : π^2 < 16 := by nlinarith [Real.pi_lt_four,Real.pi_pos,sq_nonneg (4-π),sq_lt_sq' (by linarith [pi_pos] : -(4:ℝ)<π) pi_lt_four]
  have ha := aliasA_nonneg n
  unfold gridRate k0
  rw [tangent_alias_split,tangent_alias_split]
  field_simp [Real.pi_ne_zero]
  linarith

private theorem gridConstant_eq {τ : ℝ} (h : 0 ≤ τ) (n : ℕ) : gridConstantCoeff τ n =
    τ^2*k0 τ/(8*π*(gridRate τ n)^3) := by
  unfold gridConstantCoeff CircleKink.constantCoeff
  change τ^2*(k0 τ/gridRate τ n)/(8*π*gridRate τ n^2) = _
  field_simp [(gridRate_pos h n).ne',pi_ne_zero]

/-- The actual constant-label microscopic coefficient is strictly positive on every
odd grid of at least three points, with no large-grid approximation. Algebraically
the strict inequality holds for the entire predecessor alias family. -/
theorem constant_target_paired_pos (n : ℕ) : 0 < gridConstantCoeff 2 n - gridConstantCoeff (1/2) n := by
  rw [gridConstant_eq (by norm_num), gridConstant_eq (by norm_num)]
  have hs := gridRate_pos (by norm_num : (0:ℝ) ≤ 1/2) n
  have hf := gridRate_pos (by norm_num : (0:ℝ) ≤ 2) n
  have hr := pow_le_pow_left₀ hf.le (gridRate_ratio n) 3
  rw [sub_pos,div_lt_div_iff₀ (by positivity) (by positivity)]
  unfold k0
  field_simp [pi_ne_zero]
  nlinarith only [hr, pow_pos hs 3]

end CircleKappa
