module
public import N3KappaEnvelope
import all N3KappaEnvelope
import all KappaPositive
public import KappaGateEnvelope
import Mathlib.Tactic

/-! The three-node mixed-target transport. The finite-face expression is
resolved into its inward and through-flow intervals; arbitrary measurable
fractional-gate continuations are allowed on the remaining tails. -/
public section
noncomputable section
open Real Set MeasureTheory CircleKappa CircleKappaThree CircleKappaGate
namespace CircleKappaThree

def travel (a b c C : ℝ) := (|C|+|c|/6)/b+1/(6*a)

/-- Both fractional gates on a face. The bound on their support is uniform
in time. The measurable time projection and Gaussian travel tube are the
only information about the unresolved later releases used for the estimate. -/
structure FaceTail (a b c C : ℝ) where
  plus : ℝ → ℝ → ℝ
  minus : ℝ → ℝ → ℝ
  tube : ∀ t≥0, Tube (travel a b c C) (plus t) (minus t)
  measurable : AEStronglyMeasurable (fun t => projected (C*decay b t) (self a b c t) (plus t) (minus t)) μ

def tailFlux {a b c C : ℝ} (g : FaceTail a b c C) (t : ℝ) :=
  projected (C*decay b t) (self a b c t) (g.plus t) (g.minus t)

def fastFlux (a b : ℝ) (g : FaceTail a b (-1/2) (-1/4)) (t : ℝ) :=
  inward a b 1 (1/4) t + inward a b (-1/2) 0 t +
    if t ≤ 5 then throughNeg a b (-1/2) (-1/4) t else tailFlux g t

def slowFlux (a b : ℝ) (g : FaceTail a b 1 (1/4)) (h : FaceTail a b (-1/2) 0) (t : ℝ) :=
  (if t ≤ 20 then inward a b 1 (1/4) t + inward a b (-1/2) 0 t else tailFlux g t + tailFlux h t) +
    throughNeg a b (-1/2) (-1/4) t

private theorem decay_nonneg (a t : ℝ) : 0 ≤ decay a t := (exp_pos _).le
private theorem kick_nonneg {a t : ℝ} (ha : 0<a) (ht : 0≤t) : 0≤kick a t := by
  unfold kick decay
  apply div_nonneg _ ha.le
  exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith only [mul_nonneg ha.le ht]))

private theorem decay_mono {a b t : ℝ} (hab : a≤b) (ht : 0≤t) : decay b t≤decay a t := by
  unfold decay;apply exp_le_exp.mpr; nlinarith only [mul_nonneg (sub_nonneg.mpr hab) ht]

private theorem integrated_decay {a t : ℝ} (ha : 0<a) : (∫ x in (0:ℝ)..t, decay a x) = kick a t := by
  unfold kick decay
  simp_rw [show ∀ x : ℝ, -a*x=x*(-a) by intro x;ring]
  rw [intervalIntegral.integral_comp_mul_right Real.exp (neg_ne_zero.mpr ha.ne'), integral_exp]
  simp
  ring

private theorem kick_mono {a b t : ℝ} (ha : 0<a) (hab : a≤b) (ht : 0≤t) : kick b t≤kick a t := by
  rw [← integrated_decay ha, ← integrated_decay (ha.trans_le hab)]
  apply intervalIntegral.integral_mono_on ht (by unfold decay; apply Continuous.intervalIntegrable;fun_prop)
    (by unfold decay; apply Continuous.intervalIntegrable;fun_prop)
  exact fun x hx => decay_mono hab hx.1

private theorem through_upper (a b t : ℝ) (pb : 0<b) (ht : 0≤t) :
    throughNeg a b (-1/2) (-1/4) t ≤ throughNeg a b 0 (-1/4) t := by
  unfold throughNeg cumSelf
  nlinarith only [mul_nonneg (decay_nonneg b t) (kick_nonneg pb ht)]

private theorem inward_upper (a b t : ℝ) (pa : 0<a) (pb : 0<b) (ht : 0≤t) :
    inward a b (-1/2) 0 t ≤ inward a b (1/2) 0 t := by
  unfold inward self cumSelf
  nlinarith only [mul_nonneg (decay_nonneg a t) (kick_nonneg pb ht), mul_nonneg (decay_nonneg b t) (kick_nonneg pa ht)]

private theorem slow_pointwise {a b : ℝ} (ha : 0.258<a) (hb : 0.245<b) (hab : b≤a)
    (g : FaceTail a b 1 (1/4)) (h : FaceTail a b (-1/2) 0) {t : ℝ} (ht : 0≤t) :
    slowFlux a b g h t ≤ slowUpper a b t := by
  have pa : 0<a := by linarith
  have pb : 0<b := by linarith
  have h3 := through_upper a b t pb ht
  unfold slowFlux slowUpper
  split_ifs with he
  · simp [late,show t ∉ Ioi 20 from not_lt_of_ge he]
    linarith [inward_upper a b t pa pb ht]
  · have hT : t∈Ioi 20 := lt_of_not_ge he
    have h1 := projected_bound (U:=1/4*decay b t) (s:=self a b 1 t) (g.tube t ht)
    have h2 := projected_bound (U:=0*decay b t) (s:=self a b (-1/2) t) (h.tube t ht)
    change |tailFlux g t| ≤ _ at h1
    change |tailFlux h t| ≤ _ at h2
    have db := decay_nonneg b t
    have da := decay_nonneg a t
    have dab := decay_mono hab ht
    have s1 : |self a b 1 t|≤(2/3)*decay b t := by unfold self;rw [abs_of_nonneg (by positivity)]; linarith
    have s2 : |self a b (-1/2) t|≤(1/2)*decay b t := by unfold self; apply abs_le.mpr; constructor <;> linarith
    have w1 : travel a b 1 (1/4) ≤ 2.36 := by
      change (|1/4|+|1|/6)/b+1/(6*a)≤_
      rw [show |(1/4:ℝ)|+|1|/6=5/12 by norm_num]
      calc _ ≤ (5/12:ℝ)/0.245+1/(6*0.258) := by gcongr
           _ ≤ _ := by norm_num
    have w2 : travel a b (-1/2) 0 ≤ 1 := by
      change (|0|+|-1/2|/6)/b+1/(6*a)≤_
      rw [show |(0:ℝ)|+|-1/2|/6=1/12 by norm_num]
      calc _ ≤ (1/12:ℝ)/0.245+1/(6*0.258) := by gcongr
           _ ≤ _ := by norm_num
    have u1 : |1/4*decay b t|=1/4*decay b t := abs_of_nonneg (by positivity)
    rw [u1] at h1
    simp only [zero_mul,abs_zero,mul_zero,zero_add] at h2
    have b1 := mul_le_mul (show 4*(1/4*decay b t)+|self a b 1 t| ≤ (5/3)*decay b t by linarith)
      w1 (g.tube t ht).nonneg (by positivity)
    have b2 := mul_le_mul s2 w2 (h.tube t ht).nonneg (by positivity)
    have pos (c : ℝ) (C : ℝ) (hc : 0≤c) : 0≤ inward a b c C t := by
      dsimp [inward,self,cumSelf]
      have := kick_nonneg pa ht
      have := kick_nonneg pb ht
      rw [show C*decay b t*(C*kick b t)=C^2*decay b t*kick b t by ring]
      positivity
    simp only [late,indicator_of_mem hT]
    linarith only [le_abs_self (tailFlux g t),le_abs_self (tailFlux h t),h1.trans b1,h2.trans b2,h3,db,pos 1 (1/4) (by norm_num),pos (1/2) 0 (by norm_num)]

private theorem fast_pointwise {a b : ℝ} (ha : 0.425<a) (hb : 0.537<b) (hab : a≤b)
    (g : FaceTail a b (-1/2) (-1/4)) {t : ℝ} (ht : 0≤t) : fastLower a b t ≤ fastFlux a b g t := by
  have pa : 0<a := by linarith
  have pb : 0<b := by linarith
  have db := decay_nonneg b t
  have kb := kick_nonneg pb ht
  have sp : 0≤ self a b (-1/2) t := by unfold self; linarith [decay_mono hab ht]
  have qp : 0≤ cumSelf a b (-1/2) t := by unfold cumSelf; linarith [kick_mono pa hab ht]
  have ip : 0≤ inward a b (-1/2) 0 t := by unfold inward; simpa using (div_nonneg (mul_nonneg sp qp) (by norm_num : (0:ℝ)≤4))
  unfold fastLower fastFlux
  split_ifs with he
  · have hx : t ∉ Ioi 5 := not_lt_of_ge he
    simp [late,hx]
    have : 0≤ throughNeg a b (-1/2) (-1/4) t := by
      unfold throughNeg
      exact mul_nonneg (by linarith) qp
    linarith
  · have hT : t∈Ioi 5 := lt_of_not_ge he
    have w : travel a b (-1/2) (-1/4) ≤ 21/20 := by
      change (|-1/4|+|-1/2|/6)/b+1/(6*a)≤_
      rw [show |(-1/4:ℝ)|+|-1/2|/6=1/3 by norm_num]
      calc _ ≤ (1/3:ℝ)/0.537+1/(6*0.425) := by gcongr
           _ ≤ _ := by norm_num
    obtain ⟨hd,hd2,_⟩ := traces_bounds (g.tube t ht)
    have dl := (abs_le.mp hd).1
    have dl' := mul_le_mul_of_nonneg_left dl db
    have w' := mul_le_mul_of_nonneg_left w db
    have yz := mul_nonneg sp hd2
    simp only [late,indicator_of_mem hT]
    unfold tailFlux projected
    linarith only [dl',w',yz,ip]

private theorem itail {a b c C : ℝ} (pa : 0<a) (pb : 0<b) (g : FaceTail a b c C) : Integrable (tailFlux g) μ := by
  have major : Integrable (fun t => (travel a b c C / 3)*decay a t +
      (travel a b c C*(4*|C|+|c|/3))*decay b t) μ :=
    ((decay_integrable pa).const_mul _).add ((decay_integrable pb).const_mul _)
  apply major.mono' g.measurable
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t ht
  have db := decay_nonneg b t
  have da := decay_nonneg a t
  have h := projected_bound (U:=C*decay b t) (s:=self a b c t) (g.tube t ht.le)
  rw [abs_mul,abs_of_nonneg db] at h
  have su : |self a b c t| ≤ (decay a t + |c| * decay b t)/3 := by
    unfold self;rw [abs_div,abs_of_nonneg (by norm_num : (0:ℝ)≤3)]
    gcongr
    simpa [abs_mul,abs_of_nonneg da,abs_of_nonneg db] using abs_add_le (decay a t) (c*decay b t)
  rw [Real.norm_eq_abs]
  refine h.trans ?_
  calc
    _ ≤ (4*(|C| * decay b t) + (decay a t+|c| * decay b t)/3)*travel a b c C :=
      mul_le_mul_of_nonneg_right (by linarith only [su]) (g.tube t ht.le).nonneg
    _ = _ := by ring

private theorem ite_time {T : ℝ} {f g : ℝ → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) :
    Integrable (fun t => if t≤T then f t else g t) μ :=
  Integrable.piecewise (s:=Iic T) measurableSet_Iic.nullMeasurableSet hf.integrableOn hg.integrableOn

private theorem ifast {a b : ℝ} (ha : 0<a) (hb : 0<b) (g : FaceTail a b (-1/2) (-1/4)) :
    Integrable (fastFlux a b g) μ :=
  ((inward_integrable ha hb _ _).add (inward_integrable ha hb _ _)).add
    (ite_time (ithrough ha hb _ _) (itail ha hb g))

private theorem islow {a b : ℝ} (ha : 0<a) (hb : 0<b) (g : FaceTail a b 1 (1/4)) (h : FaceTail a b (-1/2) 0) :
    Integrable (slowFlux a b g h) μ :=
  (ite_time ((inward_integrable ha hb _ _).add (inward_integrable ha hb _ _))
    ((itail ha hb g).add (itail ha hb h))).add (ithrough ha hb _ _)

/-- One copy at each rate, without discarding the contributions on the unresolved tails. -/
def pairedThree (aslow bslow afast bfast ws wf : ℝ) (g : FaceTail aslow bslow 1 (1/4))
    (h : FaceTail aslow bslow (-1/2) 0) (j : FaceTail afast bfast (-1/2) (-1/4)) :=
  (3/π)*(4*wf*(∫ t, fastFlux afast bfast j t ∂μ) - (ws/4)*(∫ t, slowFlux aslow bslow g h t ∂μ))

/-- Strict lower bound for the three face classes, including all in-tube tails. -/
theorem pairedThree_lower {aslow bslow afast bfast ws wf : ℝ} (sa : 0.258<aslow) (sb : 0.245<bslow)
    (sorder : bslow≤aslow) (fa : 0.425<afast) (fA : afast<0.426) (fb : 0.537<bfast) (fB : bfast<0.538)
    (hsw : 0<ws) (hSw : ws<1.01) (hfw : 0.9<wf)
    (g : FaceTail aslow bslow 1 (1/4)) (h : FaceTail aslow bslow (-1/2) 0) (j : FaceTail afast bfast (-1/2) (-1/4)) :
    0.02 < pairedThree aslow bslow afast bfast ws wf g h j := by
  have ps : 0<aslow := by linarith
  have qs : 0<bslow := by linarith
  have pf : 0<afast := by linarith
  have qf : 0<bfast := by linarith
  have fmono := integral_mono_ae (fastLower_integrable pf qf) (ifast pf qf j)
    (ae_restrict_of_forall_mem measurableSet_Ioi (fun t ht => fast_pointwise fa fb (by linarith) j ht.le))
  have smono := integral_mono_ae (islow ps qs g h) (slowUpper_integrable ps qs)
    (ae_restrict_of_forall_mem measurableSet_Ioi (fun t ht => slow_pointwise sa sb sorder g h ht.le))
  have fs := (fastLower_integral fa fA fb fB).trans_le fmono
  have ss := smono.trans_lt (slowUpper_integral sa sb)
  have lhs := mul_lt_mul_of_pos_left fs (by linarith : 0 < wf)
  have rhs := mul_lt_mul_of_pos_left ss hsw
  unfold pairedThree
  rw [div_mul_eq_mul_div,lt_div_iff₀ pi_pos]
  nlinarith only [lhs,rhs,hSw,hfw,Real.pi_lt_d2]

end CircleKappaThree
