module
public import GridMixedSign
import all GridMixedSign
public import KappaFaceBounds
public import NGridIdentification
import all CircleFirstCosineReference
import all CircleGridSpectrum
import all KappaSpectrumLimit
import Mathlib.Tactic

/-! Effective positivity of the physical two-rate, two-orientation coefficient
at every grid size from 99 upward for admissible sign-stable transport. -/
public section
noncomputable section
open Real Finset CircleKappaLargeGrid CircleKappaUniformRate CircleKappaSpectrumLimit
open CircleFirstCosineReference CircleGridSpectrum
namespace CircleFiniteMesh

theorem large_mixed_positive {n : ℕ} (hn : 99≤n) (f : Trace n 2) (s : Trace n (1/2)) :
    0 < coefficient f - coefficient s := by
  have npos : 0<n := by omega
  have np : (0:ℝ)<n := by exact_mod_cast npos
  let rf := (2+(2:ℝ))/(π*π*rate0 n 2)
  let rs := (2+(1/2:ℝ))/(π*π*rate0 n (1/2))
  let af := rate0 n 2
  let bf := rate1 n 2
  let a := rate0 n (1/2)
  let b := rate1 n (1/2)
  let A := constAmplitude af bf a b rf rs
  let B := cosAmplitude bf b rf rs
  have data : WeightBounds af bf a b rf rs ∧ 10≤A ∧ 0≤B ∧ B≤12 := by
    dsimp [A,B,af,bf,a,b,rf,rs]
    rw [row_factor_alias npos (by norm_num : (0:ℝ)≤2) (by norm_num),
      row_factor_alias npos (by norm_num : (0:ℝ)≤1/2) (by norm_num),
      rate0_alias npos (by norm_num : (0:ℝ)≤2) (by norm_num),
      rate1_alias npos (by norm_num : (0:ℝ)≤2) (by norm_num),
      rate0_alias npos (by norm_num : (0:ℝ)≤1/2) (by norm_num),
      rate1_alias npos (by norm_num : (0:ℝ)≤1/2) (by norm_num)]
    exact grid_weight_bounds hn
  have orient (d : Bool) : 0 < ∑ i, (4*rf*(f i d).value-rs*(s i d).value/4) := by
    apply CircleGridMixed.sum_positive hn data.2.1 data.2.2.1 data.2.2.2
    intro i
    have hc : |cos (angle n i)|≤1 := abs_le.mpr ⟨neg_one_le_cos _,cos_le_one _⟩
    have hC : |speed n i d - cos (angle n i)/4|≤1/(4*(n:ℝ)) := by
      simpa [speed,angle,physicalAngle,cosine,CircleGridMixed.faceSpeed] using
        CircleGridMixed.faceSpeed_close hn d i
    have step := weighted_face_lower (f i d) (s i d) data.1 (by exact_mod_cast hn) hc hC
    exact step
  have p := add_pos (orient false) (orient true)
  have eqn : coefficient f - coefficient s =
      ((∑ i, (4*rf*(f i false).value-rs*(s i false).value/4))+
       (∑ i, (4*rf*(f i true).value-rs*(s i true).value/4)))/(2*π*n) := by
    simp only [coefficient,sum_add_distrib,sum_sub_distrib,← sum_div,← mul_sum]
    dsimp [rf,rs]
    ring
  rw [eqn]
  exact div_pos p (by positivity)

end CircleFiniteMesh
