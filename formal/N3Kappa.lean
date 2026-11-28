module
public import N3KappaTransport
import all N3KappaTransport
import all N3KappaEnvelope
import all KappaPositive
import all ClarkeKink
public import N3RateData
import Mathlib.Tactic

/-! Three-point cosine-target certificate. On sign-stable intervals the gate
moments are Lebesgue integrals of the time-dependent contact and through-flow
label maps. All remaining epochs retain the actual two gate traces. -/
public section
noncomputable section
open Real Set MeasureTheory CircleKappa CircleKappaThree CircleFiniteWidth.N3RateData
namespace CircleKappaThree

/-- Lebesgue gate moments for the attracting branch. Its mirrored repelling
partner preserves all initial signs, up to the null label zero. -/
def inwardRaw (a b c C t : ℝ) :=
  let s := self a b c t; let Q := cumSelf a b c t
  let U := C*decay b t; let V := C*kick b t
  let d := CircleKink.moment (Q/2-V) (Q/2+V) (1/2-U/s)
  CircleKink.projectedFace (U-s/2) s (d 0) (d 1)

/-- Both label histories for negative through-flow. The plus particle imports
from the right's lost strip; swapping the two branch names leaves their sum. -/
def crossingMoment (L R : ℝ) (p : ℕ) := ∫ z : ℝ,
  (CircleKink.crossPlus L z ^ (p+1) - CircleKink.initialGate z ^ (p+1)) +
  (CircleKink.crossMinus R z ^ (p+1) - CircleKink.initialGate z ^ (p+1))

def throughRaw (a b c C t : ℝ) :=
  let s := self a b c t; let Q := cumSelf a b c t
  let U := C*decay b t; let V := C*kick b t
  let d := crossingMoment (-V+Q/2) (-V-Q/2)
  CircleKink.projectedFace (U-s/2) s (d 0) (d 1)

private theorem raw_inward {a b c C t : ℝ} (hs : 0 < self a b c t)
    (hL : 0≤cumSelf a b c t/2-C*kick b t) (hR : 0≤cumSelf a b c t/2+C*kick b t) :
    inwardRaw a b c C t = inward a b c C t :=
  CircleKink.inward_projection _ _ _ _ hs hL hR

private theorem raw_through {a b c C t : ℝ} (hL : 0≤-(C*kick b t)+cumSelf a b c t/2)
    (hR : 0≤-(C*kick b t)-cumSelf a b c t/2) : throughRaw a b c C t = throughNeg a b c C t := by
  have f (p:ℕ) : crossingMoment (-(C*kick b t)+cumSelf a b c t/2) (-(C*kick b t)-cumSelf a b c t/2) p = cumSelf a b c t := by
    unfold crossingMoment
    rw [CircleKink.through_moment _ _ hL hR];ring
  dsimp only [throughRaw]
  rw [f,f]
  exact CircleKink.through_negative_projection _ _ _

private theorem decay_ratio (a b t : ℝ) (hh : (a-b)*t < log 2) : decay b t < 2*decay a t := by
  have v : exp ((a-b)*t)<2 := by exact (Real.lt_log_iff_exp_lt (by norm_num)).mp hh
  have z := mul_lt_mul_of_pos_right v (exp_pos (-a*t))
  rw [← Real.exp_add,show (a-b)*t+-a*t=-b*t by ring] at z
  exact z

private theorem kick_ratio {a b t : ℝ} (pa : 0<a) (pb : 0<b) (ht : 0≤t)
    (r : ∀ x∈Icc 0 t, decay b x<2*decay a x) : kick b t ≤ 2*kick a t := by
  rw [← integrated_decay pa,← integrated_decay pb,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on ht (by unfold decay; apply Continuous.intervalIntegrable;fun_prop)
    (by unfold decay; apply Continuous.intervalIntegrable;fun_prop)
  exact fun x h => (r x h).le

/-- These two inequalities assert strict inward-directed velocities of the
attracting branch at both inward faces, including the centered face. -/
private theorem inward_faces {a b t : ℝ} (pa : 0<a) (pb : 0<b) (ht : 0≤t)
    (r : ∀ x∈Icc 0 t, decay b x<2*decay a x) :
    inwardRaw a b 1 (1/4) t = inward a b 1 (1/4) t ∧
    inwardRaw a b (-1/2) 0 t = inward a b (-1/2) 0 t := by
  have dk := kick_ratio pa pb ht r
  have dr := r t ⟨ht,le_rfl⟩
  have ka := kick_nonneg pa ht
  have kb := kick_nonneg pb ht
  have ea : 0<decay a t := exp_pos _
  have eb : 0<decay b t := exp_pos _
  constructor <;> apply raw_inward <;> simp only [self,cumSelf] <;> linarith

private theorem through_face {a b t : ℝ} (pa : 0<a) (pb : 0<b) (ht : 0≤t)
    (r : ∀ x∈Icc 0 t, decay a x<2*decay b x) :
    throughRaw a b (-1/2) (-1/4) t = throughNeg a b (-1/2) (-1/4) t := by
  have dk := kick_ratio pb pa ht r
  have ka := kick_nonneg pa ht
  have kb := kick_nonneg pb ht
  apply raw_through <;> unfold cumSelf <;> linarith

/-- The actual three sign-stable face histories, followed by unrestricted
in-tube continuations on the faces whose one-sided velocities can reverse. -/
def fastRaw (a b : ℝ) (g : FaceTail a b (-1/2) (-1/4)) (t : ℝ) :=
  inwardRaw a b 1 (1/4) t + inwardRaw a b (-1/2) 0 t +
    if t ≤ 5 then throughRaw a b (-1/2) (-1/4) t else tailFlux g t

def slowRaw (a b : ℝ) (g : FaceTail a b 1 (1/4)) (h : FaceTail a b (-1/2) 0) (t : ℝ) :=
  (if t ≤ 20 then inwardRaw a b 1 (1/4) t + inwardRaw a b (-1/2) 0 t else tailFlux g t + tailFlux h t) +
    throughRaw a b (-1/2) (-1/4) t

private theorem fast_raw_eq {a b : ℝ} (ha : 0.425<a) (hA : a<0.426) (hb : 0.537<b) (hB : b<0.538)
    (g : FaceTail a b (-1/2) (-1/4)) {t : ℝ} (ht : 0≤t) : fastRaw a b g t=fastFlux a b g t := by
  have pa : 0<a := by linarith
  have pb : 0<b := by linarith
  have r (x : ℝ) (hx : x∈Icc 0 t) : decay b x < 2*decay a x := by
    apply lt_of_le_of_lt (decay_mono (by linarith : a≤b) hx.1)
    exact lt_two_mul_self (show 0<decay a x from exp_pos _)
  obtain ⟨i,j⟩ := inward_faces pa pb ht r
  unfold fastRaw fastFlux
  rw [i,j]
  split_ifs with he
  · have p (x : ℝ) (hx : x∈Icc 0 t) : decay a x < 2*decay b x := by
      apply decay_ratio
      have d : b-a < 0.113 := by linarith
      have v := mul_le_mul_of_nonneg_right d.le hx.1
      linarith [hx.2,Real.log_two_gt_d9]
    rw [through_face pa pb ht p]
  · rfl

private theorem slow_raw_eq {a b : ℝ} (ha : 0.258<a) (hA : a<0.259) (hb : 0.245<b) (hB : b<0.246)
    (g : FaceTail a b 1 (1/4)) (h : FaceTail a b (-1/2) 0) {t : ℝ} (ht : 0≤t) :
    slowRaw a b g h t=slowFlux a b g h t := by
  have pa : 0<a := by linarith
  have pb : 0<b := by linarith
  have r (x : ℝ) (hx : x∈Icc 0 t) : decay a x < 2*decay b x := by
    apply lt_of_le_of_lt (decay_mono (by linarith : b≤a) hx.1)
    exact lt_two_mul_self (show 0<decay b x from exp_pos _)
  unfold slowRaw slowFlux
  rw [through_face pa pb ht r]
  split_ifs with he
  · have p (x : ℝ) (hx : x∈Icc 0 t) : decay b x < 2*decay a x := by
      apply decay_ratio
      have d : a-b < 0.014 := by linarith
      have v := mul_le_mul_of_nonneg_right d.le hx.1
      linarith [hx.2,Real.log_two_gt_d9]
    obtain ⟨i,j⟩ := inward_faces pa pb ht p
    rw [i,j]
  · rfl

/-- One representative from each reflected pair of face orientations. -/
structure ThreeTails where
  slowMain : FaceTail (rate0 (1/2)) (rate1 (1/2)) 1 (1/4)
  slowCenter : FaceTail (rate0 (1/2)) (rate1 (1/2)) (-1/2) 0
  fastOblique : FaceTail (rate0 2) (rate1 2) (-1/2) (-1/4)

def orientationCoefficient (t : ThreeTails) :=
  (3/π)*(4*rowFactor 2*(∫ x, fastRaw _ _ t.fastOblique x ∂μ) -
    (rowFactor (1/2)/4)*(∫ x, slowRaw _ _ t.slowMain t.slowCenter x ∂μ))

theorem orientation_lower (t : ThreeTails) : 0.02 < orientationCoefficient t := by
  rcases slow_bounds with ⟨sa,sA,sb,sB,sW⟩
  rcases fast_bounds with ⟨fa,fA,fb,fB,fw⟩
  have ef : (∫ x, fastRaw _ _ t.fastOblique x ∂μ) = ∫ x, fastFlux _ _ t.fastOblique x ∂μ := by
    apply integral_congr_ae
    exact ae_restrict_of_forall_mem measurableSet_Ioi (fun x hx => fast_raw_eq fa fA fb fB _ hx.le)
  have es : (∫ x, slowRaw _ _ t.slowMain t.slowCenter x ∂μ) = ∫ x, slowFlux _ _ t.slowMain t.slowCenter x ∂μ := by
    apply integral_congr_ae
    exact ae_restrict_of_forall_mem measurableSet_Ioi (fun x hx => slow_raw_eq sa sA sb sB _ _ hx.le)
  unfold orientationCoefficient
  rw [ef,es]
  exact pairedThree_lower sa sb (by linarith) fa fA fb fB (by linarith [slow_row_bounds.1]) sW fw _ _ _

/-- Average over both tangential orientations, permitting different late
Clarke selections even on reflected trajectories. -/
def mixedThree (left right : ThreeTails) := (orientationCoefficient left+orientationCoefficient right)/2

theorem mixedThree_positive (left right : ThreeTails) : 0.02 < mixedThree left right := by
  unfold mixedThree
  linarith [orientation_lower left,orientation_lower right]

end CircleKappaThree
