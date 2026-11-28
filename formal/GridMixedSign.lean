module
public import CircleFirstCosineReference
import all CircleFirstCosineReference
public import FaceGeometry
public import Mathlib

/-! The signed first harmonic on the physical grid. The lower bound uses
the exact first and second cosine sums at the actual training angles. -/
public section
noncomputable section
open Real Finset CircleFirstCosineReference CircleGridSpectrum
namespace CircleGridMixed

def faceSpeed {N : ℕ} (d : Bool) (i : Fin N) : ℝ :=
  (cosine i + (if d then (1:ℝ) else -1) * sin (physicalAngle i) * tan (π/N)/N)/4

/-- On each odd grid the coefficient in the gate velocity is exactly the
sum of all active-neighbour projections, including the self contribution. -/
theorem ambient_speed {N : ℕ} (hn : 3≤N) (ho : Odd N) (i : Fin N) (A B : ℝ) (d : Bool) :
    CircleFaceGeometry.ambient (N/2) (π/N) (physicalAngle i) A B d = B*faceSpeed d i := by
  obtain ⟨k,rfl⟩ := ho
  have kpos : 0<k := by omega
  have kd : (2*k+1)/2=k := by omega
  rw [kd]
  have nn : (0:ℝ)<2*(k:ℝ)+1 := by positivity
  push_cast
  have period : (2*(k:ℝ)+1)*(π/(2*(k:ℝ)+1))=π := by field_simp
  have small : π/(2*(k:ℝ)+1)<π/2 := (div_lt_div_iff₀ nn (by norm_num)).2 (by
    have kp : (1:ℝ)≤k := by exact_mod_cast kpos
    nlinarith [mul_nonneg (sub_nonneg.mpr kp) pi_pos.le, pi_pos])
  rw [CircleFaceGeometry.ambient_eq (by positivity) small period]
  unfold faceSpeed cosine
  push_cast
  ring

theorem faceSpeed_close {N : ℕ} (hn : 99 ≤ N) (d : Bool) (i : Fin N) :
    |faceSpeed d i - cosine i / 4| ≤ 1/(4*(N:ℝ)) := by
  have n : (99:ℝ) ≤ N := by exact_mod_cast hn
  have p : (0:ℝ) < N := by linarith
  have hp : 0 ≤ π/(N:ℝ) := by positivity
  have hx : π/(N:ℝ) < π/4 := (div_lt_div_iff₀ p (by norm_num)).2
    (by nlinarith [mul_nonneg (sub_nonneg.mpr n) pi_pos.le, pi_pos])
  have ht := Real.tan_lt_tan_of_nonneg_of_lt_pi_div_two hp (by linarith [pi_pos] : π/4 < π/2) hx
  rw [tan_pi_div_four] at ht
  have ht0 := tan_nonneg_of_nonneg_of_le_pi_div_two hp (by linarith [pi_pos] : π/(N:ℝ) ≤ π/2)
  have hs : |sin (physicalAngle i)| ≤ 1 := abs_le.mpr ⟨neg_one_le_sin _,sin_le_one _⟩
  have hsign : |if d then (1:ℝ) else -1|=1 := by cases d <;> norm_num
  rw [show faceSpeed d i - cosine i / 4 =
      (if d then (1:ℝ) else -1)*sin (physicalAngle i)*tan (π/N)/(4*N) by
    unfold faceSpeed; ring, abs_div, abs_mul, abs_mul, hsign, one_mul,
    abs_of_nonneg ht0, abs_of_pos (by positivity : (0:ℝ)<4*N)]
  exact div_le_div_of_nonneg_right ((mul_le_mul hs ht.le ht0 (by norm_num)).trans_eq (one_mul _)) (by positivity)

private theorem baseline {A B x : ℝ} (ha : 10 ≤ A) (hb : 0 ≤ B) (hb' : B ≤ 12)
    (hx : |x| ≤ 1) : 10*x^2+B*x-3 ≤ |x| *(A+B*x) := by
  have xx : x^2 ≤ |x| := by
    rw [← sq_abs x]
    nlinarith [mul_nonneg (abs_nonneg x) (sub_nonneg.mpr hx)]
  have sg : x-1/4 ≤ |x| *x := by
    by_cases h : 0 ≤ x
    · rw [abs_of_nonneg h]; nlinarith [sq_nonneg (x-1/2)]
    · rw [abs_of_nonpos (le_of_not_ge h)]
      have low := (abs_le.mp hx).1
      nlinarith [mul_nonneg (show 0≤ -x by linarith) (show 0≤1+x by linarith)]
  nlinarith only [mul_le_mul_of_nonneg_right ha (abs_nonneg x), xx,
    mul_le_mul_of_nonneg_left sg hb, hb']

/-- The error per node may be charged to the complementary squared sine.
Its exact mean on the physical grid is one half. All terms use one orientation. -/
theorem sum_positive {N : ℕ} (hn : 99 ≤ N) {A B : ℝ} (ha : 10 ≤ A)
    (hb : 0 ≤ B) (hb' : B ≤ 12) (v : Fin N → ℝ)
    (hv : ∀ i, |cosine i|/4*(A+B*cosine i) -
        (80*(1-(cosine i)^2)+7)/N ≤ v i) : 0 < ∑ i, v i := by
  have nr : (99:ℝ) ≤ N := by exact_mod_cast hn
  have np : (0:ℝ) < N := by linarith
  have hcs := cosine_sums (show 3 ≤ N by omega)
  have node (i : Fin N) : (10*(cosine i)^2+B*cosine i-3)/4 -
      (80*(1-(cosine i)^2)+7)/N ≤ v i := by
    have h := baseline ha hb hb' (x:=cosine i)
      (abs_le.mpr ⟨neg_one_le_cos _, cos_le_one _⟩)
    linarith [hv i]
  have bound := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => node i)
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_div,
    ← Finset.mul_sum, hcs.1, hcs.2, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, mul_zero, add_zero] at bound
  have e : (80*(N-N/2)+N*7)/(N:ℝ)=47 := by field_simp; ring
  rw [e] at bound
  linarith

end CircleGridMixed
