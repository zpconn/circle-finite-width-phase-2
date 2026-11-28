module

public import CircleKernelIdentification
import all CircleKernelIdentification
import all CircleSpectrum
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

/-! Exact five-node tangent kernel row, face orientations, and outward rate bounds. -/
@[expose] public section
noncomputable section
open Real CircleKernelIdentification
namespace CircleFiniteWidth.N5RateData

def angle (i : Fin 5) : ℝ := 2*π*(i.val:ℝ)/5
def c (i : Fin 5) : ℝ := cos (angle i)
def faceC (i : Fin 5) : ℝ := (c i + sin (angle i)*tan (π/5)/5)/4
def reverseFaceC (i : Fin 5) : ℝ := (c i - sin (angle i)*tan (π/5)/5)/4

private def P : ℝ := (1+sqrt 5)/4
private def Q : ℝ := (sqrt 5-1)/4
private def U : ℝ := sin (π/5)
private def X : ℝ := U/π

private theorem sq5 : (sqrt 5)^2=5 := Real.sq_sqrt (by norm_num)
theorem sqrt5_bounds : 2.236067 < sqrt 5 ∧ sqrt 5 < 2.236069 :=
  ⟨Real.lt_sqrt_of_sq_lt (by norm_num),(Real.sqrt_lt' (by norm_num)).2 (by norm_num)⟩

private theorem trig_cos2 : cos (2*π/5) = Q := by
  rw [show 2*π/5=2*(π/5) by ring, Real.cos_two_mul, Real.cos_pi_div_five]
  unfold Q
  nlinarith [sq5]

private theorem trig_sin2 : sin (2*π/5) = 2*U*P := by
  rw [show 2*π/5=2*(π/5) by ring, Real.sin_two_mul,Real.cos_pi_div_five]
  rfl

private theorem trig_cos4 : cos (4*π/5) = -P := by
  rw [show 4*π/5=π-π/5 by ring, Real.cos_pi_sub,Real.cos_pi_div_five]
  rfl

private theorem trig_sin4 : sin (4*π/5) = U := by
  rw [show 4*π/5=π-π/5 by ring,Real.sin_pi_sub];rfl

private theorem csTable (i : Fin 5) :
    c i = ![1,Q,-P,-P,Q] i ∧ sin (angle i) = ![0,2*U*P,U,-U,-(2*U*P)] i := by
  fin_cases i
  · norm_num [c,angle]
  · simpa [c,angle] using And.intro trig_cos2 trig_sin2
  · simpa [c,angle,show 2*π*2/5=4*π/5 by ring] using And.intro trig_cos4 trig_sin4
  · have ha : (angle 3) = 2*π-4*π/5 := by norm_num [angle];ring
    simp [c,ha,Real.cos_two_pi_sub,Real.sin_two_pi_sub,trig_cos4,trig_sin4]
  · have ha : (angle 4) = 2*π-2*π/5 := by norm_num [angle];ring
    simp [c,ha,Real.cos_two_pi_sub,Real.sin_two_pi_sub,trig_cos2,trig_sin2]

theorem c_eq (i : Fin 5) : c i =
    ![1,(sqrt 5-1)/4,-((1+sqrt 5)/4),-((1+sqrt 5)/4),(sqrt 5-1)/4] i := (csTable i).1

theorem c_neg (i : Fin 5) : c (-i) = c i := by
  rw [c_eq, c_eq]
  fin_cases i <;> norm_num

private theorem Psq : P^2=(3+sqrt 5)/8 := by unfold P;nlinarith [sq5]
private theorem Usq : U^2=(5-sqrt 5)/8 := by
  have h := Real.sin_sq_add_cos_sq (π/5)
  rw [Real.cos_pi_div_five] at h
  change U^2+P^2=1 at h
  linarith [Psq]

private theorem tanProducts :
    (2*U*P)*tan (π/5)=(5-sqrt 5)/4 ∧
    U*tan (π/5)=(3*sqrt 5-5)/4 := by
  have hP : P ≠ 0 := by unfold P;positivity
  rw [Real.tan_eq_sin_div_cos,Real.cos_pi_div_five]
  change _ * (U/P) = _ ∧ _ * (U/P) = _
  constructor
  · field_simp [hP]
    nlinarith [Usq]
  · field_simp [hP]
    unfold P
    nlinarith [sq5,Usq]

theorem faceC_eq (i : Fin 5) : faceC i =
    ![1/4,sqrt 5/20,-((5+sqrt 5)/40),-(sqrt 5/10),(3*sqrt 5-5)/40] i := by
  have h := tanProducts
  unfold faceC
  rw [(csTable i).1,(csTable i).2]
  fin_cases i <;> simp [P,Q] at * <;> nlinarith

theorem reverseFaceC_eq (i : Fin 5) : reverseFaceC i = faceC (-i) := by
  unfold reverseFaceC faceC
  rw [(csTable i).1,(csTable i).2,(csTable (-i)).1,(csTable (-i)).2]
  fin_cases i <;> norm_num <;> ring

def cLo : Fin 5 → ℝ := ![1,0.30901,-0.80902,-0.80902,0.30901]
def cHi : Fin 5 → ℝ := ![1,0.30902,-0.80901,-0.80901,0.30902]
def faceLo : Fin 5 → ℝ := ![1/4,0.11180,-0.18091,-0.22361,0.04270]
def faceHi : Fin 5 → ℝ := ![1/4,0.11181,-0.18090,-0.22360,0.04271]

theorem face_bounds (i : Fin 5) :
    cLo i ≤ c i ∧ c i ≤ cHi i ∧ faceLo i ≤ faceC i ∧ faceC i ≤ faceHi i := by
  rw [c_eq,faceC_eq]
  have hs := sqrt5_bounds
  fin_cases i <;> norm_num [cLo,cHi,faceLo,faceHi] <;> (repeat' constructor) <;> linarith

/-- Cosine coefficients of the actual sampled polar kernel row. -/
def rate0 (τ : ℝ) : ℝ := (polarNTK τ 0+2*polarNTK τ (2*π/5)+2*polarNTK τ (4*π/5))/5
def rate1 (τ : ℝ) : ℝ :=
  (polarNTK τ 0+2*cos (2*π/5)*polarNTK τ (2*π/5)+2*cos (4*π/5)*polarNTK τ (4*π/5))/5
def rowFactor (τ : ℝ) : ℝ := CircleSpectrum.k0 τ/rate0 τ

theorem row_from_polar (τ : ℝ) : rowFactor τ = kernelCoeff (polarNTK τ) 0/rate0 τ := by
  have hz : kernelCoeff (polarNTK τ) 0 = CircleSpectrum.k0 τ := by
    simpa [CircleSpectrum.ntkEven, CircleSpectrum.k0] using tangent_even τ 0
  rw [hz];rfl

private theorem entries (τ : ℝ) : polarNTK τ 0=(1+τ)/2 ∧
    polarNTK τ (2*π/5)=X*P+3*(1+τ)*Q/10 ∧
    polarNTK τ (4*π/5)=X/2-(1+τ)*P/10 := by
  rw [angular_tangent τ 0 (by norm_num) pi_pos.le,
      angular_tangent τ _ (by positivity) (by linarith [pi_pos] : 2*π/5 ≤ π),
      angular_tangent τ _ (by positivity) (by linarith [pi_pos] : 4*π/5 ≤ π)]
  rw [trig_cos2,trig_sin2,trig_cos4,trig_sin4]
  unfold X
  simp only [Real.sin_zero,Real.cos_zero,sub_zero,mul_one,zero_add]
  constructor
  · field_simp
  constructor <;> field_simp <;> ring

private theorem exact_rates (τ : ℝ) :
    rate0 τ=(3+sqrt 5)*((1+τ)/50+X/10) ∧
    rate1 τ=(1+τ)*(16-sqrt 5)/100-(sqrt 5-1)*X/20 := by
  obtain ⟨ha,hb,hc⟩ := entries τ
  simp only [rate0,rate1,ha,hb,hc,trig_cos2,trig_cos4,P,Q]
  constructor
  · ring
  · ring_nf
    rw [sq5]
    ring

private theorem X_bounds : 0.187096 < X ∧ X < 0.187100 := by
  have hU : 0 < U := Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [pi_pos])
  obtain ⟨hl,hu⟩ := sqrt5_bounds
  have hlo : 0.587784 < U := by
    by_contra! h
    nlinarith [(sq_le_sq₀ hU.le (by norm_num : (0:ℝ)≤0.587784)).2 h,Usq]
  have hhi : U < 0.587787 := by
    by_contra! h
    nlinarith [(sq_le_sq₀ (by norm_num : (0:ℝ)≤0.587787) hU.le).2 h,Usq]
  unfold X
  rw [lt_div_iff₀ pi_pos, div_lt_iff₀ pi_pos]
  constructor <;> linarith [pi_gt_d6,pi_lt_d6]

private theorem products :
    2.236067*0.187096 ≤ sqrt 5*X ∧ sqrt 5*X ≤ 2.236069*0.187100 := by
  obtain ⟨zl,zh⟩ := sqrt5_bounds
  obtain ⟨xl,xh⟩ := X_bounds
  exact ⟨mul_le_mul zl.le xl.le (by norm_num) (sqrt_nonneg _),
    mul_le_mul zh.le xh.le (by linarith) (by norm_num)⟩

theorem slow_rates : 0.25504 < rate0 (1/2) ∧ rate0 (1/2) < 0.25506 ∧
    0.19489 < rate1 (1/2) ∧ rate1 (1/2) < 0.19491 := by
  rw [(exact_rates _).1,(exact_rates _).2]
  obtain ⟨zl,zh⟩ := sqrt5_bounds
  obtain ⟨xl,xh⟩ := X_bounds
  obtain ⟨pl,ph⟩ := products
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith

theorem fast_rates : 0.41212 < rate0 2 ∧ rate0 2 < 0.41214 ∧
    0.40134 < rate1 2 ∧ rate1 2 < 0.40137 := by
  rw [(exact_rates _).1,(exact_rates _).2]
  obtain ⟨zl,zh⟩ := sqrt5_bounds
  obtain ⟨xl,xh⟩ := X_bounds
  obtain ⟨pl,ph⟩ := products
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith

private theorem den_bounds {a lo hi : ℝ} (hpos : 0 < lo) (hl : lo < a) (hh : a < hi) :
    9.8695*lo < π^2*a ∧ π^2*a < 9.8697*hi := by
  have hlp : 9.8695 < π^2 := by
    nlinarith [(sq_lt_sq₀ (by norm_num : (0:ℝ)≤3.141592) pi_pos.le).2 pi_gt_d6]
  have hhp : π^2 < 9.8697 := by
    nlinarith [(sq_lt_sq₀ pi_pos.le (by norm_num : (0:ℝ)≤3.141593)).2 pi_lt_d6]
  exact ⟨(mul_lt_mul_of_pos_right hlp hpos).trans (mul_lt_mul_of_pos_left hl (sq_pos_of_pos pi_pos)),
    (mul_lt_mul_of_pos_right hhp (hpos.trans hl)).trans (mul_lt_mul_of_pos_left hh (by norm_num))⟩

theorem slow_row_bounds : 0.9931 < rowFactor (1/2) ∧ rowFactor (1/2) < 0.9933 := by
  obtain ⟨a,b,_,_⟩ := slow_rates
  obtain ⟨hl,hh⟩ := den_bounds (by norm_num) a b
  have hd : 0 < π^2*rate0 (1/2) := by linarith
  rw [rowFactor,CircleSpectrum.k0,div_div,lt_div_iff₀ hd,div_lt_iff₀ hd]
  constructor <;> linarith

theorem fast_row_bounds : 0.9832 < rowFactor 2 ∧ rowFactor 2 < 0.9836 := by
  obtain ⟨a,b,_,_⟩ := fast_rates
  obtain ⟨hl,hh⟩ := den_bounds (by norm_num) a b
  have hd : 0 < π^2*rate0 2 := by linarith
  rw [rowFactor,CircleSpectrum.k0,div_div,lt_div_iff₀ hd,div_lt_iff₀ hd]
  constructor <;> linarith

theorem slow_bounds : 0.25504 < rate0 (1/2) ∧ rate0 (1/2) < 0.25506 ∧
    0.19489 < rate1 (1/2) ∧ rate1 (1/2) < 0.19491 ∧ rowFactor (1/2) < 1 :=
  ⟨slow_rates.1,slow_rates.2.1,slow_rates.2.2.1,slow_rates.2.2.2,by linarith [slow_row_bounds.2]⟩

theorem fast_bounds : 0.41212 < rate0 2 ∧ rate0 2 < 0.41214 ∧
    0.40134 < rate1 2 ∧ rate1 2 < 0.40137 ∧ 0.97 < rowFactor 2 :=
  ⟨fast_rates.1,fast_rates.2.1,fast_rates.2.2.1,fast_rates.2.2.2,by linarith [fast_row_bounds.1]⟩

/-- A concrete circulant training kernel with the true angular separations. -/
def foldedAngle : Fin 5 → ℝ := ![0,2*π/5,4*π/5,4*π/5,2*π/5]
def gridAction (τ : ℝ) (v : Fin 5 → ℝ) (i : Fin 5) : ℝ :=
  (∑ j : Fin 5, polarNTK τ (foldedAngle (j-i))*v j)/5

theorem constant_mode (τ : ℝ) (i : Fin 5) :
    gridAction τ (fun _ => 1) i = rate0 τ := by
  fin_cases i <;> norm_num [gridAction,foldedAngle,Fin.sum_univ_succ,rate0] <;> ring

theorem first_cosine_mode (τ : ℝ) (i : Fin 5) :
    gridAction τ c i = rate1 τ * c i := by
  simp only [gridAction, c_eq,rate1,trig_cos2,trig_cos4,P,Q]
  fin_cases i <;> norm_num [foldedAngle,Fin.sum_univ_succ] <;> ring_nf <;>
    simp <;> ring

end CircleFiniteWidth.N5RateData
