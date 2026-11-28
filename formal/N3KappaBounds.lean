module
public import N3KappaPhysical
import all N3KappaPhysical
import all N3KappaPaths
import all N3KappaTransport
import all N3KappaEnvelope
import all KappaPositive
import all KappaGateEnvelope
import Mathlib.Tactic

/-! A two-sided finite enclosure of the three-node physical coefficient. The
upper endpoint uses only the integrated absolute displacement envelope. -/
public section
noncomputable section
open Real Set MeasureTheory CircleKappa CircleKappaGate CircleKappaLargeGrid CircleFiniteWidth.N3RateData
namespace CircleKappaThree

private def mass (a b c C : ℝ) :=
  ((|C| + |c|/6)/b + 1/(6*a)) * ((1/3)/a + (4*|C| + |c|/3)/b)

private theorem mass_bound {a b c C : ℝ} (f : PathFamily 3 a b c C) (pa : 0<a) (pb : 0<b) :
    |∫ t, faceFlux f t ∂μ| ≤ mass a b c C := by
  let w := travel a b c C
  let A := w / 3
  let B := w * (4*|C| + |c|/3)
  have env : Integrable (fun t => A*decay a t + B*decay b t) μ :=
    ((decay_integrable pa).const_mul A).add ((decay_integrable pb).const_mul B)
  have bound : ∀ᵐ t ∂μ, |faceFlux f t| ≤ A*decay a t + B*decay b t := by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t ht
    have h := ((fromPhysical f).toFaceTail pa pb).tube t ht.le
    have F := projected_bound (U:=C*decay b t) (s:=self a b c t) h
    change |faceFlux f t| ≤ _ at F
    have ha : 0≤decay a t := (exp_pos _).le
    have hb : 0≤decay b t := (exp_pos _).le
    rw [abs_mul,abs_of_nonneg hb] at F
    have s : |self a b c t|≤(decay a t+|c| *decay b t)/3 := by
      unfold self;rw [abs_div,abs_of_nonneg (by norm_num : (0:ℝ)≤3)]
      gcongr
      simpa [abs_mul,abs_of_nonneg ha,abs_of_nonneg hb] using abs_add_le (decay a t) (c*decay b t)
    refine F.trans ?_
    calc
      _ ≤ (4*(|C| * decay b t)+(decay a t+|c| *decay b t)/3)*w :=
        mul_le_mul_of_nonneg_right (by linarith only [s]) h.nonneg
      _ = _ := by dsimp [A,B];ring
  calc
    _ ≤ ∫ t, |faceFlux f t| ∂μ := by simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ:=μ) (faceFlux f)
    _ ≤ ∫ t, A*decay a t + B*decay b t ∂μ := integral_mono_ae (faceFlux_integrable f pa pb).abs env bound
    _ = _ := by
      rw [integral_add ((decay_integrable pa).const_mul _) ((decay_integrable pb).const_mul _),integral_const_mul,
        integral_const_mul, decay_integral pa, decay_integral pb]
      unfold A B w travel mass
      ring

private theorem mass_le {a b x y : ℝ} (px : 0<x) (py : 0<y) (ha : x≤a) (hb : y≤b) (c C : ℝ) :
    mass a b c C ≤ mass x y c C := by
  have : 0<a := px.trans_le ha
  have : 0<b := py.trans_le hb
  unfold mass
  gcongr

private theorem total_mass {τ x y : ℝ} (f : ThreeFaces τ) (px : 0<x) (py : 0<y)
    (hx : x≤rate0 τ) (hy : y≤rate1 τ) :
    |∫ t, threeFlux f t ∂μ| ≤ mass x y 1 (1/4)+mass x y (-1/2) 0+mass x y (-1/2) (-1/4) := by
  have pa := px.trans_le hx
  have pb := py.trans_le hy
  have bound {c C : ℝ} (F : PathFamily 3 (rate0 τ) (rate1 τ) c C) :=
    (mass_bound F pa pb).trans (mass_le px py hx hy c C)
  have two : Integrable (fun t => faceFlux f.main t + faceFlux f.center t) μ :=
    (faceFlux_integrable f.main pa pb).add (faceFlux_integrable f.center pa pb)
  unfold threeFlux
  rw [integral_add two
    (faceFlux_integrable f.oblique pa pb),integral_add (faceFlux_integrable f.main pa pb) (faceFlux_integrable f.center pa pb)]
  exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add (bound f.main) (bound f.center))) (bound f.oblique))

private theorem orientation_upper (s : ThreeFaces (1/2)) (f : ThreeFaces 2) : physicalOrientation s f < 36 := by
  have F := total_mass f (by norm_num : (0:ℝ)<0.425) (by norm_num : (0:ℝ)<0.537) fast_bounds.1.le fast_bounds.2.2.1.le
  have S := total_mass s (by norm_num : (0:ℝ)<0.258) (by norm_num : (0:ℝ)<0.245) slow_bounds.1.le slow_bounds.2.2.1.le
  have f1 : (∫ t, threeFlux f t ∂μ) < 7.411 := (le_abs_self _).trans_lt (F.trans_lt (by norm_num [mass]))
  have s1 : - (∫ t, threeFlux s t ∂μ) < 29.9 := (neg_le_abs _).trans_lt (S.trans_lt (by norm_num [mass]))
  have w := mul_lt_mul_of_pos_left f1 (show 0<rowFactor 2 by linarith [fast_row_bounds.1])
  have v := mul_lt_mul_of_pos_left s1 (show 0<rowFactor (1/2) by linarith [slow_row_bounds.1])
  unfold physicalOrientation
  rw [div_mul_eq_mul_div,div_lt_iff₀ pi_pos]
  linarith [fast_row_bounds.2,slow_row_bounds.2,pi_gt_d4]

/-- Explicit, conservative, two-sided interval for the physical signed
contrast, uniform over measurable Clarke selections. -/
theorem physicalThree_bounds (s : Bool → ThreeFaces (1/2)) (f : Bool → ThreeFaces 2) :
    0.02 < physicalThree s f ∧ physicalThree s f < 36 := by
  refine ⟨physicalThree_positive s f,?_⟩
  unfold physicalThree
  linarith [orientation_upper (s false) (f false),orientation_upper (s true) (f true)]

end CircleKappaThree
