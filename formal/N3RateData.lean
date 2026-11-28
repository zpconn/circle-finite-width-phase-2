module
public import CircleKernelIdentification
import all CircleKernelIdentification
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

public section
noncomputable section
open Real CircleKernelIdentification
namespace CircleFiniteWidth.N3RateData

def rate0 (τ : ℝ) := (1+τ)/9 + sqrt 3/(6*π)
def rate1 (τ : ℝ) := 7*(1+τ)/36 - sqrt 3/(12*π)
def rowFactor (τ : ℝ) := (2+τ)/(π^2*rate0 τ)

/-- Training Gram action in the normalized three-node inner product. -/
def gridAction (τ : ℝ) (v : Fin 3 → ℝ) (i : Fin 3) :=
  (∑ j, (if i=j then polarNTK τ 0 else polarNTK τ (2*π/3))*v j)/3

theorem diagonal (τ : ℝ) : polarNTK τ 0 = (1+τ)/2 := by
  rw [angular_tangent τ 0 (by norm_num) pi_pos.le]; simp; field_simp

theorem offdiag (τ : ℝ) : polarNTK τ (2*π/3) = sqrt 3/(4*π) - (1+τ)/12 := by
  rw [angular_tangent τ _ (by positivity) (by linarith [pi_pos])]
  have angle : 2*π/3 = π - π/3 := by ring
  rw [angle,Real.sin_pi_sub,Real.cos_pi_sub,Real.sin_pi_div_three,Real.cos_pi_div_three]
  field_simp; ring

theorem mode_decomposition (τ : ℝ) (v : Fin 3 → ℝ) (i : Fin 3) :
    gridAction τ v i = rate1 τ * v i + (rate0 τ - rate1 τ)*(∑ j, v j)/3 := by
  fin_cases i <;> simp [gridAction,Fin.sum_univ_three,diagonal,offdiag,rate0,rate1] <;> ring

theorem constant_mode (τ c : ℝ) (i : Fin 3) : gridAction τ (fun _ => c) i = rate0 τ*c := by
  rw [mode_decomposition]; simp; ring

theorem mean_zero_modes (τ : ℝ) {v : Fin 3 → ℝ} (hv : ∑ i, v i = 0) (i : Fin 3) :
    gridAction τ v i = rate1 τ * v i := by simp [mode_decomposition,hv]

theorem row_normalization (τ : ℝ) : rowFactor τ = CircleSpectrum.k0 τ/rate0 τ := by
  unfold rowFactor CircleSpectrum.k0; ring

/-- The numerator of the projected row is the Fourier zero coefficient of the actual polar kernel. -/
theorem row_from_polar (τ : ℝ) :
    rowFactor τ = kernelCoeff (polarNTK τ) 0 / rate0 τ := by
  have hz : kernelCoeff (polarNTK τ) 0 = CircleSpectrum.k0 τ := by
    simpa [CircleSpectrum.ntkEven, CircleSpectrum.k0] using tangent_even τ 0
  rw [hz, row_normalization]

private theorem sqrtpi : (0.551:ℝ) < sqrt 3/π ∧ sqrt 3/π < 0.552 := by
  constructor
  · apply (lt_div_iff₀ pi_pos).2
    have h : (1.732:ℝ)<sqrt 3 := Real.lt_sqrt_of_sq_lt (by norm_num)
    linarith [pi_lt_d4]
  · apply (div_lt_iff₀ pi_pos).2
    have h : sqrt 3 < (1.733:ℝ) := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
    linarith [pi_gt_d4]

private theorem ratio_forms (τ : ℝ) : rate0 τ=(1+τ)/9+(sqrt 3/π)/6 ∧
    rate1 τ=7*(1+τ)/36-(sqrt 3/π)/12 := by
  constructor
  · unfold rate0; ring
  · unfold rate1; ring

private theorem slow_rates : 0.258<rate0 (1/2) ∧ rate0 (1/2)<0.259 ∧
    0.245<rate1 (1/2) ∧ rate1 (1/2)<0.246 := by
  rcases sqrtpi with ⟨h1,h2⟩
  rw [(ratio_forms _).1,(ratio_forms _).2]; constructor <;> (repeat' constructor) <;> linarith

private theorem fast_rates : 0.425<rate0 2 ∧ rate0 2<0.426 ∧ 0.537<rate1 2 ∧ rate1 2<0.538 := by
  rcases sqrtpi with ⟨h1,h2⟩
  rw [(ratio_forms _).1,(ratio_forms _).2]; constructor <;> (repeat' constructor) <;> linarith

private theorem denom_bounds {a lo hi : ℝ} (hlo : 0 < lo) (ha : lo<a) (hb : a<hi) :
    9.8*lo < π^2*a ∧ π^2*a < 10*hi := by
  have hpi : 9.8 < π^2 := by nlinarith [pi_gt_d4,sq_nonneg (π-3.1415)]
  have hpi' : π^2 < 10 := by nlinarith [sq_lt_sq' (by linarith [pi_pos] : -(3.1416:ℝ) < π) pi_lt_d4]
  constructor
  · exact (mul_lt_mul_of_pos_right hpi hlo).trans (mul_lt_mul_of_pos_left ha (sq_pos_of_pos pi_pos))
  · exact (mul_lt_mul_of_pos_right hpi' (hlo.trans ha)).trans (mul_lt_mul_of_pos_left hb (by norm_num))

theorem slow_row_bounds : 0.9 < rowFactor (1/2) ∧ rowFactor (1/2)<1.01 := by
  rcases slow_rates with ⟨ha,hb,_,_⟩
  rcases denom_bounds (by norm_num : (0:ℝ)<0.258) ha hb with ⟨hl,hh⟩
  have hp : 0<π^2*rate0 (1/2) := by linarith
  unfold rowFactor; rw [lt_div_iff₀ hp,div_lt_iff₀ hp]; constructor <;> linarith

theorem fast_row_bounds : 0.9 < rowFactor 2 ∧ rowFactor 2<1.01 := by
  rcases fast_rates with ⟨ha,hb,_,_⟩
  rcases denom_bounds (by norm_num : (0:ℝ)<0.425) ha hb with ⟨hl,hh⟩
  have hp : 0<π^2*rate0 2 := by linarith
  unfold rowFactor; rw [lt_div_iff₀ hp,div_lt_iff₀ hp]; constructor <;> linarith

theorem slow_bounds : 0.258<rate0 (1/2) ∧ rate0 (1/2)<0.259 ∧ 0.245<rate1 (1/2) ∧
    rate1 (1/2)<0.246 ∧ rowFactor (1/2)<1.01 :=
  ⟨slow_rates.1,slow_rates.2.1,slow_rates.2.2.1,slow_rates.2.2.2,slow_row_bounds.2⟩

theorem fast_bounds : 0.425<rate0 2 ∧ rate0 2<0.426 ∧ 0.537<rate1 2 ∧ rate1 2<0.538 ∧
    0.9<rowFactor 2 := ⟨fast_rates.1,fast_rates.2.1,fast_rates.2.2.1,fast_rates.2.2.2,fast_row_bounds.1⟩

end CircleFiniteWidth.N3RateData
