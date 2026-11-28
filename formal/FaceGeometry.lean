module
public import Mathlib

/-! Sums over the open half-grid seen by a neuron tangent to a training node.
They identify the oriented ambient velocity for the mixed target. -/
public section
noncomputable section
open Real Finset
namespace CircleFaceGeometry

def offset (u : ℝ) (j : ℕ) := 2*((j:ℝ)+1)*u

private theorem telescope (k : ℕ) (u : ℝ) :
    2*sin u * (∑ j ∈ range k, cos (offset u j)) = sin ((2*(k:ℝ)+1)*u)-sin u ∧
    2*sin u * (∑ j ∈ range k, sin (offset u j)) = cos u-cos ((2*(k:ℝ)+1)*u) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h₁ := two_mul_sin_mul_cos u (offset u k)
    have h₂ := two_mul_sin_mul_sin u (offset u k)
    rw [show u-offset u k = -((2*(k:ℝ)+1)*u) by unfold offset; ring,
        show u+offset u k = (2*((k:ℝ)+1)+1)*u by unfold offset; ring, sin_neg] at h₁
    rw [show u-offset u k = -((2*(k:ℝ)+1)*u) by unfold offset; ring,
        show u+offset u k = (2*((k:ℝ)+1)+1)*u by unfold offset; ring, cos_neg] at h₂
    simp only [sum_range_succ, Nat.cast_succ, mul_add]
    simp only [mul_add] at h₁ h₂
    constructor <;> linarith [ih.1,ih.2]

theorem half_sums {k : ℕ} {h : ℝ} (hp : 0<h) (hu : h<π/2) (period : (2*(k:ℝ)+1)*h=π) :
    (∑ j ∈ range k, cos (offset h j)) = -1/2 ∧
    (∑ j ∈ range k, cos (offset h j)^2) = (2*(k:ℝ)-1)/4 ∧
    (∑ j ∈ range k, cos (offset h j)*sin (offset h j)) = -tan h/4 := by
  have hs := sin_pos_of_pos_of_lt_pi hp (by linarith [pi_pos])
  have hds := sin_pos_of_pos_of_lt_pi (by linarith : 0<2*h) (by linarith)
  have hc := cos_pos_of_mem_Ioo (show h ∈ Set.Ioo (-(π/2)) (π/2) from ⟨by linarith [pi_pos],hu⟩)
  obtain ⟨h₁,_⟩ := telescope k h
  rw [period,sin_pi] at h₁
  obtain ⟨h₂,h₃⟩ := telescope k (2*h)
  rw [show (2*(k:ℝ)+1)*(2*h)=2*π by linarith [congrArg (fun x : ℝ => 2*x) period],
    sin_two_pi] at h₂
  rw [show (2*(k:ℝ)+1)*(2*h)=2*π by linarith [congrArg (fun x : ℝ => 2*x) period],
    cos_two_pi] at h₃
  have eq₁ : (∑ j ∈ range k, cos (offset h j)) = -1/2 := by
    apply (mul_left_cancel₀ (show 2*sin h≠0 by positivity))
    linarith
  have eq₂ : (∑ j ∈ range k, cos (offset (2*h) j)) = -1/2 := by
    apply (mul_left_cancel₀ (show 2*sin (2*h)≠0 by positivity))
    linarith
  have eq₃ : (∑ j ∈ range k, sin (offset (2*h) j)) = -tan h/2 := by
    apply (mul_left_cancel₀ (show 2*sin (2*h)≠0 by positivity))
    rw [h₃, tan_eq_sin_div_cos, sin_two_mul, cos_two_mul]
    field_simp
    nlinarith [sin_sq_add_cos_sq h]
  refine ⟨eq₁,?_,?_⟩
  · have point (j : ℕ) : cos (offset h j)^2 = (cos (offset (2*h) j)+1)/2 := by
      rw [show offset (2*h) j=2*offset h j by unfold offset; ring, cos_two_mul]
      ring
    simp_rw [point]
    rw [← sum_div, sum_add_distrib, eq₂]
    simp
    ring
  · have point (j : ℕ) : cos (offset h j)*sin (offset h j)=sin (offset (2*h) j)/2 := by
      rw [show offset (2*h) j=2*offset h j by unfold offset; ring, sin_two_mul]; ring
    simp_rw [point]
    rw [← sum_div,eq₃]
    ring

/-- Sum of the active neighbours and half the self-kick, written in the
training-node angle x and either orientation of its tangent. -/
def ambient (k : ℕ) (h x A B : ℝ) (d : Bool) :=
  ((∑ j ∈ range k, (A+B*cos (x+(if d then 1 else -1)*offset h j))*cos (offset h j)) +
    (A+B*cos x)/2)/(2*(k:ℝ)+1)

theorem ambient_eq {k : ℕ} {h : ℝ} (hp : 0<h) (hu : h<π/2)
    (period : (2*(k:ℝ)+1)*h=π) (x A B : ℝ) (d : Bool) :
    ambient k h x A B d =
      B*(cos x + (if d then 1 else -1)*sin x*tan h/(2*(k:ℝ)+1))/4 := by
  obtain ⟨s₁,s₂,s₃⟩ := half_sums hp hu period
  let e : ℝ := if d then 1 else -1
  have angle (y : ℝ) : cos (x+e*y)=cos x*cos y - e*sin x*sin y := by
    cases d <;> simp [e,cos_add]
  have term (j : ℕ) : (A+B*cos (x+e*offset h j))*cos (offset h j) =
      A*cos (offset h j) + (B*cos x)*cos (offset h j)^2 -
        (e*B*sin x)*(cos (offset h j)*sin (offset h j)) := by rw [angle];ring
  unfold ambient
  change ((∑ j ∈ range k, (A+B*cos (x+e*offset h j))*cos (offset h j)) + _)/_ = _
  simp_rw [term]
  rw [sum_sub_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,s₁,s₂,s₃]
  dsimp [e]
  field_simp
  ring

end CircleFaceGeometry
