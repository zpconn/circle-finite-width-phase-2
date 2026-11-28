module
public import KappaLargeGrid
public import KappaSpectrumLimit
public import CircleFirstCosineReference
import all CircleGridSpectrum
import all CircleFirstCosineReference
import all CircleKernelIdentification
import Mathlib.Tactic

/-! Exact two-mode and face data for the finite-grid transport certificate.
The folded row is the actual Gaussian polar tangent kernel on the training grid. -/
public section
noncomputable section
open Real Finset CircleGridSpectrum CircleFirstCosineReference CircleKernelIdentification
open CircleKappaLargeGrid CircleKappaSpectrumLimit
namespace CircleFiniteMesh

@[expose] def angle (n i : ℕ) : ℝ := (2*π/n)*i
@[expose] def distance (n i : ℕ) : ℝ := angle n (min i (n-i))
@[expose] def row (n : ℕ) (τ : ℝ) (i : ℕ) : ℝ := polarNTK τ (distance n i)
@[expose] def rate0 (n : ℕ) (τ : ℝ) : ℝ := (∑ i ∈ range n, row n τ i)/n
@[expose] def rate1 (n : ℕ) (τ : ℝ) : ℝ := (∑ i ∈ range n, row n τ i*cos (angle n i))/n
@[expose] def speed (n i : ℕ) (d : Bool) : ℝ :=
  (cos (angle n i)+(if d then 1 else -1)*sin (angle n i)*tan (π/n)/n)/4
abbrev Trace (n : ℕ) (τ : ℝ) := (i : Fin n) → (d : Bool) →
  FaceTrace n (rate0 n τ) (rate1 n τ) (cos (angle n i)) (speed n i d)
@[expose] def coefficient {n : ℕ} {τ : ℝ} (f : Trace n τ) : ℝ :=
  (((2+τ)/(π*π*rate0 n τ))*τ*τ/(2*π*n)) *
    ∑ i, ((f i false).value+(f i true).value)

theorem angle_range {n i : ℕ} (hi : i<n) : 0 ≤ angle n i ∧ angle n i ≤ 2*π := by
  have hn : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have hj : (i:ℝ) ≤ n := by exact_mod_cast hi.le
  unfold angle
  constructor
  · positivity
  · calc _ ≤ (2*π/n)*n := mul_le_mul_of_nonneg_left hj (by positivity)
         _ = 2*π := div_mul_cancel₀ _ hn.ne'

theorem distance_range {n i : ℕ} (hi : i<n) : 0 ≤ distance n i ∧ distance n i ≤ π := by
  have hn : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have hj : (2:ℝ)*(min i (n-i):ℕ)≤n := by exact_mod_cast (show 2*min i (n-i)≤n by omega)
  unfold distance angle
  constructor
  · positivity
  · calc (2*π/n)*(min i (n-i):ℕ) = (π*(2*(min i (n-i):ℕ)))/n := by ring
         _ ≤ π := (div_le_iff₀ hn).2 (mul_le_mul_of_nonneg_left hj pi_pos.le)

theorem row_formula {n i : ℕ} (hi : i<n) (τ : ℝ) : row n τ i =
    (sin (distance n i)+(1+τ)*(π-distance n i)*cos (distance n i))/(2*π) := by
  rw [row,angular_tangent _ _ (distance_range hi).1 (distance_range hi).2]

theorem folded_trig {n i : ℕ} (hi : i<n) :
    cos (angle n i)=cos (distance n i) ∧
    sin (angle n i)=(if i ≤ n-i then sin (distance n i) else -sin (distance n i)) := by
  by_cases h : i ≤ n-i
  · simp [distance,h]
  · have hn : (n:ℝ)≠0 := by exact_mod_cast (show n≠0 by omega)
    have hd : distance n i=2*π-angle n i := by
      rw [distance, min_eq_right (by omega), angle, angle, Nat.cast_sub hi.le]
      field_simp
    rw [hd, Real.cos_two_pi_sub, Real.sin_two_pi_sub]
    simp [h]

end CircleFiniteMesh
