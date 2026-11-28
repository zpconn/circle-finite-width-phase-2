import CounterRadialDrop
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

/-! Differentiation under the angular integral for the constructed activation. -/
noncomputable section
open Set MeasureTheory Real Filter
open scoped Topology
namespace CircleFiniteWidth.CounterRadialDerivative
open CounterRadial ActivationBands CounterRadialDrop

set_option backward.isDefEq.respectTransparency false in
theorem radial_hasDerivAt (r : ℝ) :
    HasDerivAt (radial sigma)
      ((∫ θ in 0..π, deriv sigma (r*cos θ)*cos θ)/π) r := by
  let F := fun t θ : ℝ => sigma (t*cos θ)
  let D := fun t θ : ℝ => deriv sigma (t*cos θ)*cos θ
  have hσ := sigma_smooth (n := 1)
  have hf (t : ℝ) : Continuous (F t) :=
    hσ.continuous.comp (continuous_const.mul Real.continuous_cos)
  have hσd : Continuous (deriv sigma) := hσ.continuous_deriv_one
  have hd (t : ℝ) : Continuous (D t) :=
    (hσd.comp (continuous_const.mul Real.continuous_cos)).mul Real.continuous_cos
  obtain ⟨C,hC⟩ := sigma_derivatives_bounded 1
  simp only [iteratedDeriv_one] at hC
  have h := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := D) (x₀ := r) (a := 0) (b := π) (μ := volume)
    (bound := fun _ => C) (s := Set.univ) univ_mem
    (Eventually.of_forall fun t => (hf t).aestronglyMeasurable) ((hf r).intervalIntegrable _ _)
    (hd r).aestronglyMeasurable (Eventually.of_forall fun θ _ t _ => show ‖D t θ‖ ≤ C by
      simp only [D, Real.norm_eq_abs, abs_mul]
      exact (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one θ) (abs_nonneg _)).trans
        (by simpa using hC (t*cos θ))) intervalIntegrable_const
    (Eventually.of_forall fun θ _ t _ => show HasDerivAt (fun t => F t θ) (D t θ) t by
      simpa [F, D, Function.comp_def] using ((hσ.differentiable (by norm_num) (t*cos θ)).hasDerivAt.comp t
        ((hasDerivAt_id t).mul_const (cos θ))))
  exact h.2.div_const π

set_option backward.isDefEq.respectTransparency false in
theorem radial_derivative_negative : ∀ᶠ k : ℕ in atTop, ∀ r ∈
    Icc (bandCenter k - 2) (bandCenter k + 2),
    deriv (radial sigma) r ≤ -(8*π*(bandCenter k)^2)⁻¹ := by
  filter_upwards [sigma_radial_drop] with k hk
  let c := (8*π*(bandCenter k)^2)⁻¹
  let I := Icc (bandCenter k - 2) (bandCenter k + 2)
  let f := fun t : ℝ => radial sigma t + c*t
  have hm : AntitoneOn f I := by
    intro x hx y hy hxy
    have hh := hk x y hx.1 hxy hy.2
    change radial sigma y+c*y ≤ radial sigma x+c*x
    simp only [div_eq_mul_inv] at hh
    dsimp [c]
    nlinarith only [hh]
  intro r hr
  have hD : HasDerivAt f (deriv (radial sigma) r+c) r := by
    have hc : HasDerivAt (fun t : ℝ => c*t) c r := by
      simpa using (hasDerivAt_id r).const_mul c
    change HasDerivAt ((radial sigma) + fun t : ℝ => c*t) _ _
    exact (radial_hasDerivAt r).differentiableAt.hasDerivAt.add hc
  have hbound := hm.derivWithin_nonpos (x := r)
  rw [hD.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc (by linarith) r hr)] at hbound
  change deriv (radial sigma) r ≤ -c
  linarith

theorem full_circle_derivative_negative : ∀ᶠ k : ℕ in atTop, ∀ r ∈
    Icc (bandCenter k - 2) (bandCenter k + 2),
    deriv (fun t : ℝ => (∫ θ in 0..2*π, sigma (t*cos θ))/(2*π)) r ≤
      -(8*π*(bandCenter k)^2)⁻¹ := by
  have he := funext (radial_eq_full_circle (sigma_smooth (n := 1)).continuous)
  rw [← he]
  exact radial_derivative_negative

end CircleFiniteWidth.CounterRadialDerivative
