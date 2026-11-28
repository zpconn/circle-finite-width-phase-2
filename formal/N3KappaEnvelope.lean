module
public import KappaPositive
import all KappaPositive
public import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-! Exact integrals and one-sided bounds used in the three-node mixed-target
transport certificate. Rates `a,b` are the constant and first Fourier eigenvalues. -/
public section
noncomputable section
open Real Set MeasureTheory CircleKappa
namespace CircleKappaThree

/-- Instantaneous self-kick and accumulated self-kick on a three-node face. -/
def self (a b c t : ℝ) := (decay a t + c * decay b t)/3
def cumSelf (a b c t : ℝ) := (kick a t + c * kick b t)/3

def inward (a b c C t : ℝ) := (C * decay b t) * (C * kick b t) + self a b c t * cumSelf a b c t / 4
def throughNeg (a b c C t : ℝ) := -(C * decay b t) * cumSelf a b c t

abbrev μ := (volume : Measure ℝ).restrict (Ioi 0)
private def prod (a b t : ℝ) := decay b t * kick a t

private theorem iprod {a b : ℝ} (ha : 0<a) (hb : 0<b) : Integrable (prod a b) μ := by
  have f (t : ℝ) : prod a b t = (decay b t - decay (a+b) t)/a := by
    unfold prod kick decay
    rw [show -(a+b)*t=-b*t + -a*t by ring, Real.exp_add]
    ring
  simp_rw [show prod a b = (fun t => (decay b t - decay (a+b) t)/a) from funext f]
  exact ((decay_integrable hb).sub (decay_integrable (add_pos ha hb))).div_const a

private theorem int_prod {a b : ℝ} (ha : 0<a) (hb : 0<b) :
    (∫ t, prod a b t ∂μ) = 1/(b*(a+b)) := propagated_kick_integral ha hb

private theorem inward_expansion (a b c C t : ℝ) : inward a b c C t =
    C^2 * prod b b t + (1/36) * prod a a t + (c/36) * prod b a t +
    (c/36) * prod a b t + (c^2/36) * prod b b t := by
  unfold inward self cumSelf prod
  ring

private theorem inward_integrable {a b : ℝ} (ha : 0<a) (hb : 0<b) (c C : ℝ) :
    Integrable (inward a b c C) μ := by
  have h₁ := (iprod hb hb).const_mul (C^2)
  have h₂ := (iprod ha ha).const_mul (1/36:ℝ)
  have h₃ := (iprod hb ha).const_mul (c/36)
  have h₄ := (iprod ha hb).const_mul (c/36)
  have h₅ := (iprod hb hb).const_mul (c^2/36)
  convert (((h₁.add h₂).add h₃).add h₄).add h₅ using 1
  ext t
  exact inward_expansion a b c C t

theorem inward_integral {a b : ℝ} (ha : 0<a) (hb : 0<b) (c C : ℝ) :
    (∫ t, inward a b c C t ∂μ) = C^2/(2*b^2)+(1/a+c/b)^2/72 := by
  simp_rw [inward_expansion]
  have h₁ := (iprod hb hb).const_mul (C^2)
  have h₂ := (iprod ha ha).const_mul (1/36:ℝ)
  have h₃ := (iprod hb ha).const_mul (c/36)
  have h₄ := (iprod ha hb).const_mul (c/36)
  have h₅ := (iprod hb hb).const_mul (c^2/36)
  have h12 : Integrable (fun t => C^2*prod b b t + 1/36*prod a a t) μ := h₁.add h₂
  have h123 : Integrable (fun t => C^2*prod b b t + 1/36*prod a a t + c/36*prod b a t) μ := h12.add h₃
  have h1234 : Integrable (fun t => C^2*prod b b t + 1/36*prod a a t + c/36*prod b a t + c/36*prod a b t) μ := h123.add h₄
  rw [integral_add h1234 h₅, integral_add h123 h₄, integral_add h12 h₃, integral_add h₁ h₂]
  simp_rw [integral_const_mul]
  rw [int_prod hb hb, int_prod ha ha, int_prod hb ha, int_prod ha hb]
  field_simp [ha.ne',hb.ne',(add_pos ha hb).ne',(add_pos hb ha).ne']
  ring

private theorem through_expansion (a b c C t : ℝ) : throughNeg a b c C t =
    (-C/3)*prod a b t+(-C*c/3)*prod b b t := by unfold throughNeg cumSelf prod;ring

theorem through_integral {a b : ℝ} (ha : 0<a) (hb : 0<b) (c C : ℝ) :
    (∫ t, throughNeg a b c C t ∂μ) = (-C/3)*(1/(b*(a+b))+c/(2*b^2)) := by
  simp_rw [through_expansion]
  rw [integral_add ((iprod ha hb).const_mul _) ((iprod hb hb).const_mul _)]
  simp_rw [integral_const_mul]
  rw [int_prod ha hb,int_prod hb hb]
  field_simp [hb.ne',(add_pos ha hb).ne']
  ring

/-- Truncating a decaying residual at a later clock time. -/
def late (b T t : ℝ) := (Ioi T).indicator (decay b) t

private theorem late_integrable {b : ℝ} (hb : 0<b) (T : ℝ) : Integrable (late b T) μ :=
  (decay_integrable hb).indicator measurableSet_Ioi

theorem late_integral {b T : ℝ} (hb : 0<b) (hT : 0≤T) :
    (∫ t, late b T t ∂μ) = exp (-b*T)/b := by
  unfold late
  rw [integral_indicator measurableSet_Ioi]
  change (∫ x in Ioi T, decay b x ∂volume.restrict (Ioi 0)) = _
  rw [Measure.restrict_restrict measurableSet_Ioi, inter_eq_left.mpr (Ioi_subset_Ioi hT)]
  unfold decay
  rw [integral_exp_mul_Ioi (neg_neg_of_pos hb)]
  ring

private theorem exp_tail_fast {b : ℝ} (h : 0.537 < b) : exp (-b*5) < 1/14 := by
  have low := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ)≤2.685) 12
  norm_num [Finset.sum_range_succ, Nat.factorial] at low
  have de : 14 < exp (5*b) := lt_of_lt_of_le (by linarith : 14<exp 2.685) (exp_le_exp.mpr (by linarith))
  rw [show -b*5=-(5*b) by ring,Real.exp_neg]
  simpa [one_div] using (inv_lt_inv₀ (Real.exp_pos _) (by norm_num : (0:ℝ)<14)).2 de

private theorem exp_tail_slow {b : ℝ} (h : 0.245 < b) : exp (-b*20) < 1/125 := by
  have low := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ)≤4.9) 16
  norm_num [Finset.sum_range_succ, Nat.factorial] at low
  have de : 125 < exp (20*b) := lt_of_lt_of_le (by linarith : 125<exp 4.9) (exp_le_exp.mpr (by linarith))
  rw [show -b*20=-(20*b) by ring,Real.exp_neg]
  simpa [one_div] using (inv_lt_inv₀ (Real.exp_pos _) (by norm_num : (0:ℝ)<125)).2 de

/-- The two unconditional time envelopes for the three reflected face types,
prior to the common positive Gaussian and rate factors. -/
def fastLower (a b t : ℝ) := inward a b 1 (1/4) t - (21/20)*late b 5 t

def slowUpper (a b t : ℝ) := inward a b 1 (1/4) t + inward a b (1/2) 0 t +
  throughNeg a b 0 (-1/4) t + (9/2)*late b 20 t

private theorem ithrough {a b : ℝ} (ha : 0<a) (hb : 0<b) (c C : ℝ) :
    Integrable (throughNeg a b c C) μ := by
  have h := ((iprod ha hb).const_mul (-C/3)).add ((iprod hb hb).const_mul (-C*c/3))
  convert h using 1
  ext t
  exact through_expansion a b c C t

theorem fastLower_integrable {a b : ℝ} (ha : 0<a) (hb : 0<b) : Integrable (fastLower a b) μ :=
  (inward_integrable ha hb _ _).sub ((late_integrable hb 5).const_mul _)

theorem slowUpper_integrable {a b : ℝ} (ha : 0<a) (hb : 0<b) : Integrable (slowUpper a b) μ :=
  (((inward_integrable ha hb _ _).add (inward_integrable ha hb _ _)).add (ithrough ha hb _ _)).add
    ((late_integrable hb 20).const_mul _)

theorem fastLower_integral {a b : ℝ} (ha : 0.425<a) (hA : a<0.426)
    (hb : 0.537<b) (hB : b<0.538) : 0.2 < ∫ t, fastLower a b t ∂μ := by
  have pa : 0<a := by linarith
  have pb : 0<b := by linarith
  unfold fastLower
  rw [integral_sub (inward_integrable pa pb _ _) ((late_integrable pb 5).const_mul _),
    inward_integral pa pb, integral_const_mul, late_integral pb (by norm_num)]
  have ia : 1/(0.426:ℝ) ≤ 1/a := one_div_le_one_div_of_le pa hA.le
  have ib : 1/(0.538:ℝ) ≤ 1/b := one_div_le_one_div_of_le pb hB.le
  have s : (1/(0.426:ℝ)+1/0.538)^2 ≤ (1/a+1/b)^2 :=
    pow_le_pow_left₀ (by norm_num) (add_le_add ia ib) 2
  have s2 : (1/4:ℝ)^2/(2*0.538^2) ≤ (1/4:ℝ)^2/(2*b^2) := by
    gcongr
  have tail : exp (-b*5)/b ≤ (1/14:ℝ)/0.537 := by
    gcongr
    exact (exp_tail_fast hb).le
  norm_num at s s2 tail ⊢
  linarith

theorem slowUpper_integral {a b : ℝ} (ha : 0.258<a) (hb : 0.245<b) :
    (∫ t, slowUpper a b t ∂μ) < 2.76 := by
  have pa : 0<a := by linarith
  have pb : 0<b := by linarith
  have i1 := inward_integrable pa pb 1 (1/4)
  have i2 := inward_integrable pa pb (1/2) 0
  have i3 := ithrough pa pb 0 (-1/4)
  have i12 : Integrable (fun t => inward a b 1 (1/4) t + inward a b (1/2) 0 t) μ := i1.add i2
  have i123 : Integrable (fun t => inward a b 1 (1/4) t + inward a b (1/2) 0 t + throughNeg a b 0 (-1/4) t) μ := i12.add i3
  unfold slowUpper
  rw [integral_add i123 ((late_integrable pb 20).const_mul _), integral_add i12 i3,
    integral_add i1 i2, inward_integral pa pb, inward_integral pa pb, through_integral pa pb,
    integral_const_mul, late_integral pb (by norm_num)]
  have x1 : 1/a ≤ 1/(0.258:ℝ) := one_div_le_one_div_of_le (by norm_num) ha.le
  have x2 : 1/b ≤ 1/(0.245:ℝ) := one_div_le_one_div_of_le (by norm_num) hb.le
  have s1 : (1/a+1/b)^2 ≤ (1/(0.258:ℝ)+1/0.245)^2 := pow_le_pow_left₀ (by positivity) (add_le_add x1 x2) 2
  have s2 : (1/a+(1/2)/b)^2 ≤ (1/(0.258:ℝ)+(1/2)/0.245)^2 := by gcongr
  have s3 : (1/4:ℝ)^2/(2*b^2) ≤ (1/4:ℝ)^2/(2*0.245^2) := by gcongr
  have s4 : 1/(b*(a+b)) ≤ 1/(0.245*(0.258+0.245):ℝ) := by gcongr
  have s5 : exp (-b*20)/b ≤ (1/125:ℝ)/0.245 := by
    gcongr
    exact (exp_tail_slow hb).le
  norm_num at s1 s2 s3 s4 s5 ⊢
  linarith only [s1,s2,s3,s4,s5]

end CircleKappaThree
