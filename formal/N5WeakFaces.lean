module
public import KappaLargeGrid
import all KappaLargeGrid
public import N3KappaEnvelope
import all N3KappaEnvelope
import all ClarkeKink
import Mathlib.Tactic

/-! The weak positive-cosine faces on the five-node grid. During the
certified inward interval the attracted copy uses its fractional Clarke gate;
other continuations need only satisfy the displacement tube. -/
public section
noncomputable section
open Real Set MeasureTheory CircleKappa CircleKappaGate CircleKappaLargeGrid
namespace CircleKappaFive

/-- Endpoint gates of the repelling and attracting copies are specified from
label histories. Changes on spatially null sets, including edge labels, are harmless. -/
def Captures {a b c C : ℝ} (f : FaceTrace 5 a b c C) := ∀ᵐ t ∂volume.restrict (Ioc (0:ℝ) 12),
    ∀ᵐ z : ℝ, f.plus t z=CircleKink.initialGate z ∧
      f.minus t z=CircleKink.contactGate
        (selfKick 5 a b c t/2-C*kick b t) (selfKick 5 a b c t/2+C*kick b t)
        (1/2-C*decay b t/selfVelocity 5 a b c t) z

private theorem capture_moment {gp gm : ℝ→ℝ} {L R g : ℝ}
    (hz : ∀ᵐ z : ℝ, gp z=CircleKink.initialGate z ∧ gm z=CircleKink.contactGate L R g z)
    (p : ℕ) : D (p+1) gp gm=CircleKink.moment L R g p := by
  unfold D CircleKink.moment
  apply integral_congr_ae
  filter_upwards [hz] with z h
  rw [traceDensity,h.1,h.2]
  unfold initGate CircleKink.initialGate
  split
  · simp
    ring
  · simp

theorem early_sign {a b c C t : ℝ}
    (haa : a≤0.41214) (hbb : 0.40134≤b) (hc : 0.309≤c) (hC : |C|≤0.112) (ht : 0≤t) (hT : t≤12) :
    |C*decay b t| < selfVelocity 5 a b c t/2 := by
  have hB : 0<decay b t := exp_pos _
  have he : 0.87 ≤ exp (-(a-b)*t) := by
    have h := Real.add_one_le_exp (-(a-b)*t)
    nlinarith only [h,mul_nonneg (show 0≤0.0108-(a-b) by linarith) ht,hT]
  have eq : decay a t=exp (-(a-b)*t)*decay b t := by unfold decay;rw [←exp_add];congr 1;ring
  rw [abs_mul,abs_of_pos hB];unfold selfVelocity;rw [eq]
  nlinarith only [mul_le_mul_of_nonneg_right he hB.le, mul_le_mul_of_nonneg_right hc hB.le,
                  mul_le_mul_of_nonneg_right hC hB.le,hB]

private theorem kick_lo {a b t : ℝ} (ha : 0<a) (hb : 0<b) (hba : b≤a) (ht : 0≤t) :
    (b/a)*kick b t ≤ kick a t := by
  have hAB : decay a t≤decay b t := exp_le_exp.mpr (by nlinarith only [mul_nonneg (sub_nonneg.mpr hba) ht])
  unfold kick;rw [show b/a*((1-decay b t)/b)=(1-decay b t)/a by field_simp]
  exact div_le_div_of_nonneg_right (by linarith) ha.le

private theorem early_projected {a b c C t : ℝ} (f : FaceTrace 5 a b c C)
    (ha : a≤0.41214) (hb : 0.40134≤b) (hba : b≤a) (hc : 0.309≤c) (hC : |C|≤0.112)
    (ht : 0<t) (hT : t≤12)
    (hm : ∀ᵐ z : ℝ, f.plus t z=CircleKink.initialGate z ∧
      f.minus t z=CircleKink.contactGate (selfKick 5 a b c t/2-C*kick b t)
      (selfKick 5 a b c t/2+C*kick b t) (1/2-C*decay b t/selfVelocity 5 a b c t) z) :
    0 ≤ projected (C*decay b t) (selfVelocity 5 a b c t) (f.plus t) (f.minus t) := by
  let s := selfVelocity 5 a b c t; let U := C*decay b t
  let Q := selfKick 5 a b c t; let V := C*kick b t
  have hsign : ∀ u∈Icc 0 t, |C*decay b u|<selfVelocity 5 a b c u/2 :=
    fun u hu => early_sign ha hb hc hC hu.1 (hu.2.trans hT)
  have hs0 := hsign t ⟨ht.le,le_rfl⟩
  have sp : 0<s := by dsimp [s];linarith [abs_nonneg (C*decay b t)]
  have bk : 0≤kick b t := by unfold kick decay;apply div_nonneg _ (by linarith);exact sub_nonneg.mpr (exp_le_one_iff.mpr (by nlinarith only [mul_nonneg (by linarith : 0≤b) ht.le]))
  have ratio : 0.9 ≤ b/a := (le_div_iff₀ (by linarith : 0<a)).2 (by linarith)
  have low := kick_lo (by linarith : 0<a) (by linarith : 0<b) hba ht.le
  have bounds : 0≤Q/2-V ∧ 0≤Q/2+V := by
    dsimp [Q,V,selfKick];rcases abs_le.mp hC with ⟨cc,cc'⟩
    constructor <;> nlinarith only [low,mul_le_mul_of_nonneg_right ratio bk,mul_le_mul_of_nonneg_right hc bk,
      mul_le_mul_of_nonneg_right cc bk,mul_le_mul_of_nonneg_right cc' bk,bk]
  have eq := CircleKink.inward_projection U s Q V sp bounds.1 bounds.2
  change 0≤projected U s (f.plus t) (f.minus t)
  unfold projected;rw [capture_moment hm 0,capture_moment hm 1]
  change 0 ≤ -U*CircleKink.moment (Q/2-V) (Q/2+V) (1/2-U/s) 0+
    s*(CircleKink.moment (Q/2-V) (Q/2+V) (1/2-U/s) 0-CircleKink.moment (Q/2-V) (Q/2+V) (1/2-U/s) 1)
  have qu : 0≤Q := by linarith [bounds.1,bounds.2]
  have uv : 0≤U*V := by dsimp [U,V];nlinarith only [mul_nonneg (sq_nonneg C) (mul_nonneg (show 0≤decay b t from (exp_pos _).le) bk)]
  unfold CircleKink.projectedFace at eq
  linarith only [eq,uv,mul_nonneg sp.le qu]

private theorem alltime_bound {a b c C t : ℝ} (f : FaceTrace 5 a b c C) (hb : 0<b) (hba : b≤a)
    (hc : mag c≤1.31) (hC : |C|≤0.112) (ht : 0<t) :
    |5*projected (C*decay b t) (selfVelocity 5 a b c t) (f.plus t) (f.minus t)| ≤ b⁻¹*decay b t := by
  have hB : 0<decay b t := exp_pos _
  have hA : 0<decay a t := exp_pos _
  have hAB : decay a t ≤ decay b t := exp_le_exp.mpr (by nlinarith only [mul_nonneg (sub_nonneg.mpr hba) ht.le])
  have hm : 0 ≤ mag c := (abs_nonneg _).trans (le_max_left _ _)
  have hs : |selfVelocity 5 a b c t|≤1.31*decay b t/5 := by
    unfold selfVelocity;rw [abs_div];norm_num
    linarith only [(affine_envelope hA.le hAB c).trans (mul_le_mul_of_nonneg_right hc hB.le)]
  have reach_le : reach 5 c C≤0.243 := by unfold reach;linarith
  have reach_nonneg : 0≤reach 5 c C := by unfold reach;positivity
  have k : kick b t ≤ b⁻¹ := by unfold kick;rw [← one_div];apply div_le_div_of_nonneg_right _ hb.le;linarith
  have kn : 0≤kick b t := by unfold kick decay;apply div_nonneg _ hb.le;exact sub_nonneg.mpr (exp_le_one_iff.mpr (by nlinarith only [mul_nonneg hb.le ht.le]))
  have raw := projected_bound (U:=C*decay b t) (s:=selfVelocity 5 a b c t) (f.tube t ht)
  rw [abs_mul, abs_of_pos hB] at raw
  have W : 0≤reach 5 c C*kick b t := mul_nonneg reach_nonneg kn
  calc
    _ = 5*|projected (C*decay b t) (selfVelocity 5 a b c t) (f.plus t) (f.minus t)| := by rw [abs_mul];norm_num
    _ ≤ 5*((4*(0.112*decay b t)+1.31*decay b t/5)*(0.243*b⁻¹)) := by
      apply mul_le_mul_of_nonneg_left (raw.trans _) (by norm_num)
      apply mul_le_mul _ _ W (by positivity)
      · gcongr
      · exact mul_le_mul reach_le k kn (by norm_num)
    _ ≤ _ := by nlinarith only [mul_nonneg (inv_nonneg.mpr hb.le) hB.le]

private theorem small_tail {b : ℝ} (hb : 0.40134≤b) : exp (-b*12)<1/100 := by
  have low := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ)≤4.8) 12
  norm_num [Finset.sum_range_succ,Nat.factorial] at low
  have h : 100 < exp (b*12) := lt_of_lt_of_le (by linarith : 100<exp 4.8) (exp_le_exp.mpr (by linarith))
  rw [show -b*12=-(b*12) by ring,Real.exp_neg,one_div]
  exact (inv_lt_inv₀ (exp_pos _) (by norm_num)).2 h

/-- The unrestricted late releases cost less than 1/16 in the unnormalized
integral of an individual weak fast face. The estimate integrates only t>12. -/
theorem weak_fast_lower {a b c C : ℝ} (f : FaceTrace 5 a b c C) (hist : Captures f)
    (ha : a≤0.41214) (hb : 0.40134≤b) (hba : b≤a)
    (hc : 0.309≤c) (hm : mag c≤1.31) (hC : |C|≤0.112) : -(1/16:ℝ) ≤ f.value := by
  let F := fun t => 5*projected (C*decay b t) (selfVelocity 5 a b c t) (f.plus t) (f.minus t)
  let G := fun t => (-b⁻¹)*CircleKappaThree.late b 12 t
  have pb : 0<b := by linarith
  have expint : IntegrableOn (decay b) (Ioi 0) := integrableOn_exp_mul_Ioi (neg_neg_of_pos pb) 0
  have gInt : IntegrableOn G (Ioi 0) := (expint.indicator measurableSet_Ioi).const_mul _
  have gi : (∫ t in Ioi (0:ℝ),G t) = (-b⁻¹)*(exp (-b*12)/b) := by
    dsimp [G];rw [integral_const_mul,CircleKappaThree.late_integral pb (by norm_num)]
  have tail : -(1/16:ℝ) ≤ (-b⁻¹)*(exp (-b*12)/b) := by
    rw [show (-b⁻¹)*(exp (-b*12)/b) = -exp (-b*12)/b^2 by ring]
    apply (le_div_iff₀ (sq_pos_of_pos pb)).2
    have hpow := (sq_le_sq₀ (by norm_num : (0:ℝ)≤0.40134) pb.le).2 hb
    nlinarith only [small_tail hb,hpow]
  change -(1/16:ℝ) ≤ ∫ t in Ioi (0:ℝ), F t
  by_cases hf : IntegrableOn F (Ioi 0)
  · apply tail.trans;rw [←gi];apply integral_mono_ae gInt hf
    have he := (ae_restrict_iff' measurableSet_Ioc).1 hist
    filter_upwards [ae_restrict_of_ae he, ae_restrict_mem measurableSet_Ioi] with t hcatch ht
    by_cases hT : t≤12
    · have hn : t∉Ioi (12:ℝ) := not_lt_of_ge hT
      simp only [G,CircleKappaThree.late,indicator_of_notMem hn,mul_zero]
      exact mul_nonneg (by norm_num) (early_projected f ha hb hba hc hC ht hT (hcatch ⟨ht,hT⟩))
    · have hT' : t∈Ioi (12:ℝ) := lt_of_not_ge hT
      simp only [G,CircleKappaThree.late,indicator_of_mem hT',neg_mul]
      exact (abs_le.mp (alltime_bound f pb hba hm hC ht)).1
  · rw [integral_undef hf];norm_num

end CircleKappaFive
