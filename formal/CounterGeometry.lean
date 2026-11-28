import CircleFlowPath
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Tactic

/-! The three-node grid, its orthonormal neuron coordinates, and the circle
readout estimates used on the rare events of the smooth counterexample. -/
noncomputable section
open Real

namespace CircleFiniteWidth.CounterGeometry

def node (i : Fin 3) : ℝ × ℝ :=
  ![(1,0), (-(1:ℝ)/2, Real.sqrt 3/2), (-(1:ℝ)/2, -Real.sqrt 3/2)] i

def dot (u v : ℝ × ℝ) : ℝ := u.1*v.1 + u.2*v.2

/-- Coordinates in the orthonormal frame with first axis pointing at node i. -/
def frame (i : Fin 3) (z t : ℝ) : ℝ × ℝ :=
  (z*(node i).1 - t*(node i).2, z*(node i).2 + t*(node i).1)

def radius (z t : ℝ) : ℝ := √(z^2 + t^2)

theorem node_unit (i : Fin 3) : dot (node i) (node i) = 1 := by
  fin_cases i <;> norm_num [node, dot] <;> ring_nf <;> norm_num

theorem frame_norm (i : Fin 3) (z t : ℝ) :
    dot (frame i z t) (frame i z t) = z^2 + t^2 := by
  fin_cases i <;> norm_num [frame, dot, node] <;> ring_nf <;> norm_num <;> ring

theorem at_own_node (i : Fin 3) (z t : ℝ) : dot (frame i z t) (node i) = z := by
  fin_cases i <;> norm_num [frame, dot, node] <;> ring_nf <;> norm_num <;> ring

theorem at_other_node {i j : Fin 3} (hij : i ≠ j) (z t : ℝ) :
    dot (frame i z t) (node j) = -z/2+t*√3/2 ∨
      dot (frame i z t) (node j) = -z/2-t*√3/2 := by
  fin_cases i <;> fin_cases j <;> norm_num [frame, node, dot] at *
  all_goals ring_nf
  all_goals norm_num
  all_goals ring_nf
  all_goals simp

theorem other_projection_neg {i j : Fin 3} (hij : i ≠ j)
    {R z t : ℝ} (hR : 10 ≤ R) (hz : |z-R| ≤ 2) (ht : |t| ≤ 1/10) :
    dot (frame i z t) (node j) < -1 := by
  have hh := abs_le.mp hz
  have hroot : √(3:ℝ) ≤ 2 := by nlinarith [Real.sq_sqrt (show 0 ≤ (3:ℝ) by norm_num)]
  have hv : |t*√3| ≤ 1/5 := calc
    |t*√3| = |t| * √3 := by rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    _ ≤ (1/10)*2 := mul_le_mul ht hroot (Real.sqrt_nonneg _) (by norm_num)
    _ = _ := by norm_num
  rcases at_other_node hij z t with h|h <;> rw [h] <;> rcases abs_le.mp hv with ⟨_,_⟩ <;> linarith

/-- Radius growth with fixed perpendicular coordinate. -/
theorem radius_gap {z₁ z₂ t : ℝ} (h₁ : 1 ≤ z₁) (h₂ : z₁ ≤ z₂) (ht : |t| ≤ 1) :
    (z₂-z₁)/2 ≤ radius z₂ t - radius z₁ t := by
  have rad_sq (z : ℝ) : (radius z t)^2 = z^2+t^2 :=
    Real.sq_sqrt (by positivity)
  have rad_nn (z : ℝ) : 0 ≤ radius z t := Real.sqrt_nonneg _
  have ht2 : t^2 ≤ 1 := by simpa [sq_abs] using
    (pow_le_pow_left₀ (abs_nonneg t) ht 2)
  have rad_le (z : ℝ) (hz : 1 ≤ z) : radius z t ≤ 2*z := by
    nlinarith [rad_sq z, sq_nonneg (z-1), rad_nn z]
  have rad_pos (z : ℝ) (hz : 1 ≤ z) : 0 < radius z t := by
    nlinarith [rad_sq z, rad_nn z, sq_nonneg t, sq_nonneg (z-1)]
  have hs : 0 < radius z₂ t + radius z₁ t := by linarith [rad_pos z₁ h₁, rad_nn z₂]
  apply le_of_mul_le_mul_right _ hs
  have hprod := mul_le_mul_of_nonneg_left
    (add_le_add (rad_le z₂ (by linarith)) (rad_le z₁ h₁)) (sub_nonneg.mpr h₂)
  nlinarith [rad_sq z₁,rad_sq z₂]

theorem radius_near {z R t : ℝ} (hR : 10 ≤ R) (hz : |z-R| ≤ 8/5)
    (ht : |t| ≤ 1/10) : R-2 ≤ radius z t ∧ radius z t ≤ R+2 := by
  have h := abs_le.mp hz
  have hn : 0 ≤ radius z t := Real.sqrt_nonneg _
  have hs : (radius z t)^2 = z^2+t^2 := Real.sq_sqrt (by positivity)
  have hz0 : 0 ≤ z := by linarith
  have hlow : z ≤ radius z t := by nlinarith [sq_nonneg t]
  have hu : radius z t ≤ z+|t| := by
    nlinarith [mul_nonneg hz0 (abs_nonneg t),sq_abs t,abs_nonneg t]
  constructor <;> linarith

/-- Actual angular average of one planar neuron's activated preactivation. -/
def circleFeature (σ : ℝ → ℝ) (w : ℝ × ℝ) : ℝ :=
  (∫ θ in (0:ℝ)..2*π, σ (w.1*cos θ + w.2*sin θ))/(2*π)

def radialFeature (σ : ℝ → ℝ) (r : ℝ) : ℝ :=
  (∫ θ in (0:ℝ)..2*π, σ (r*cos θ))/(2*π)

theorem circleFeature_eq_radial (σ : ℝ → ℝ) (w : ℝ × ℝ) :
    circleFeature σ w = radialFeature σ (radius w.1 w.2) := by
  let c : ℂ := ⟨w.1,w.2⟩
  have hc : ‖c‖ = radius w.1 w.2 := Complex.norm_eq_sqrt_sq_add_sq c
  have hp (θ : ℝ) : w.1*cos θ + w.2*sin θ = ‖c‖*cos (θ-c.arg) := by
    rw [Real.cos_sub, mul_add]
    have hr := Complex.norm_mul_cos_arg c
    have hi := Complex.norm_mul_sin_arg c
    change ‖c‖*cos c.arg=w.1 at hr
    change ‖c‖*sin c.arg=w.2 at hi
    rw [←hr, ←hi]
    ring
  unfold circleFeature radialFeature
  simp_rw [hp]
  rw [←hc]
  let f := fun θ : ℝ => σ (‖c‖*cos θ)
  have per : Function.Periodic f (2*π) := fun θ => by simp [f, Real.cos_add_two_pi]
  have h := per.intervalIntegral_add_eq (-c.arg) 0
  change (∫ θ in (0:ℝ)..2*π, f (θ-c.arg))/(2*π) = _
  rw [intervalIntegral.integral_comp_sub_right]
  congr 1
  simpa [sub_eq_add_neg, add_comm] using h

theorem circleFeature_frame (σ : ℝ → ℝ) (i : Fin 3) (z t : ℝ) :
    circleFeature σ (frame i z t) = radialFeature σ (radius z t) := by
  rw [circleFeature_eq_radial]
  congr 1
  unfold radius
  congr 1
  simpa [dot, sq] using frame_norm i z t

/-- The population circle mean of a finite network, in Cartesian coordinates. -/
def population {J : Type*} [Fintype J] (σ : ℝ → ℝ) (scale : ℝ)
    (a : J → ℝ) (w : J → ℝ × ℝ) : ℝ :=
  (∫ θ in (0:ℝ)..2*π, scale * ∑ j, a j * σ ((w j).1*cos θ+(w j).2*sin θ))/(2*π)

theorem population_eq_sum {J : Type*} [Fintype J] (σ : ℝ → ℝ) (hσ : Continuous σ)
    (scale : ℝ) (a : J → ℝ) (w : J → ℝ × ℝ) :
    population σ scale a w = scale * ∑ j, a j * circleFeature σ (w j) := by
  unfold population circleFeature
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum]
  · simp_rw [intervalIntegral.integral_const_mul, div_eq_mul_inv]
    rw [mul_assoc, Finset.sum_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    ring
  · intro j _
    apply Continuous.intervalIntegrable
    fun_prop

theorem circleFeature_continuous {σ : ℝ → ℝ} (hσ : Continuous σ) :
    Continuous (circleFeature σ) := by
  let f := fun (w : ℝ × ℝ) (θ : ℝ) => σ (w.1*cos θ+w.2*sin θ)
  have hf : Continuous f.uncurry := by unfold f Function.uncurry; fun_prop
  have h := continuous_parametric_integral_of_continuous (μ:=MeasureTheory.volume) hf
    (isCompact_Icc (a:=(0:ℝ)) (b:=2*π))
  have eq (w : ℝ × ℝ) : circleFeature σ w =
      (∫ θ in Set.Icc (0:ℝ) (2*π), f w θ)/(2*π) := by
    unfold circleFeature f
    rw [intervalIntegral.integral_of_le (by positivity : (0:ℝ) ≤ 2*π), MeasureTheory.integral_Icc_eq_integral_Ioc]
  simp_rw [funext eq]
  exact h.div_const _

theorem population_tendsto {J : Type*} [Fintype J] {σ : ℝ → ℝ} (hσ : Continuous σ)
    (scale : ℝ) {a : ℝ → J → ℝ} {w : ℝ → J → ℝ × ℝ}
    {a₀ : J → ℝ} {w₀ : J → ℝ × ℝ}
    (ha : ∀ j, Filter.Tendsto (fun t => a t j) Filter.atTop (nhds (a₀ j)))
    (hw : ∀ j, Filter.Tendsto (fun t => w t j) Filter.atTop (nhds (w₀ j))) :
    Filter.Tendsto (fun t => population σ scale (a t) (w t)) Filter.atTop
      (nhds (population σ scale a₀ w₀)) := by
  simp_rw [population_eq_sum σ hσ]
  apply Filter.Tendsto.const_mul
  apply tendsto_finsetSum
  intro j _
  exact (ha j).mul (((circleFeature_continuous hσ).tendsto (w₀ j)).comp (hw j))

/-- A pointwise comparison that retains the paired readout cancellation. -/
theorem signed_contribution {a₁ a₂ F₁ F₂ A g E B : ℝ}
    (hA : A ≤ a₁) (hA0 : 0 ≤ A) (hg : g ≤ F₁-F₂) (hg0 : 0 ≤ g)
    (he : |a₁-a₂| ≤ E) (hb : |F₂| ≤ B) :
    A*g-E*B ≤ a₁*F₁-a₂*F₂ := by
  have hmain := mul_le_mul hA hg hg0 (by linarith)
  have herr : |(a₁-a₂)*F₂| ≤ E*B := by
    rw [abs_mul]
    exact mul_le_mul he hb (abs_nonneg _) (by linarith [abs_nonneg (a₁-a₂)])
  have hrest := (abs_le.mp herr).1
  nlinarith

end CircleFiniteWidth.CounterGeometry
