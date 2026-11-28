module
public import KappaPositive
import all KappaPositive
public import KappaGateEnvelope
import all ClarkeKink
public import CircleFirstCosineReference
import all CircleFirstCosineReference
public import Mathlib
import Mathlib.Tactic

/-! Actual spatial gate moments in a sign-stable mixed-target face and the uniform
near-tangency envelope. The exact time integral uses both population residual modes. -/

public section
noncomputable section
open Real MeasureTheory Set Filter
open scoped BigOperators Topology
open CircleKappa CircleKappaGate
namespace CircleKappaLargeGrid

@[expose] def H (a b : ℝ) := 1 / (b*(a+b))
@[expose] def J (b : ℝ) := 1 / (2*b^2)
@[expose] def mag (c : ℝ) := max |c| |1+c|
@[expose] def selfVelocity (N a b c t : ℝ) := (decay a t + c*decay b t)/N
@[expose] def selfKick (N a b c t : ℝ) := (kick a t + c*kick b t)/N
@[expose] def faceTime (N a b c C : ℝ) (gp gm : ℝ → ℝ → ℝ) :=
  ∫ t in Ioi (0:ℝ), N*projected (C*decay b t) (selfVelocity N a b c t) (gp t) (gm t)

theorem kick_int {a : ℝ} (ha : 0<a) (t : ℝ) :
    (∫ s in (0:ℝ)..t, decay a s) = kick a t := by
  have der (x : ℝ) : HasDerivAt (kick a) (decay a x) x := by
    have h := (((((hasDerivAt_id x).const_mul (-a)).exp).const_sub 1).div_const a)
    convert h using 1
    · rfl
    · dsimp [decay]
      field_simp
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => der x)
    (show IntervalIntegrable (decay a) volume 0 t from (by unfold decay; fun_prop : Continuous (decay a)).intervalIntegrable _ _)
  simpa [kick, decay] using h

theorem kick_nonneg {a t : ℝ} (ha : 0<a) (ht : 0≤t) : 0≤kick a t := by
  rw [← kick_int ha]
  exact intervalIntegral.integral_nonneg_of_forall ht fun _ => (exp_pos _).le

private theorem kick_mono {a b t : ℝ} (hb : 0<b) (hba : b≤a) (ht : 0≤t) : kick a t ≤ kick b t := by
  rw [← kick_int (hb.trans_le hba), ← kick_int hb]
  apply intervalIntegral.integral_mono_on ht
  · exact (by unfold decay; fun_prop : Continuous (decay a)).intervalIntegrable _ _
  · exact (by unfold decay; fun_prop : Continuous (decay b)).intervalIntegrable _ _
  · intro x hx
    exact exp_le_exp.mpr (by nlinarith [mul_nonneg (sub_nonneg.mpr hba) hx.1])

theorem affine_envelope {A B : ℝ} (hA : 0≤A) (hAB : A≤B) (c : ℝ) :
    |A+c*B| ≤ mag c * B := by
  have hB := hA.trans hAB
  have hlo : -mag c ≤ c := by
    have := le_max_left |c| |1+c|
    unfold mag
    linarith [neg_abs_le c]
  have hhi : 1+c ≤ mag c := (le_abs_self _).trans (le_max_right _ _)
  apply abs_le.mpr
  constructor
  · linarith [mul_le_mul_of_nonneg_right hlo hB]
  · nlinarith [mul_le_mul_of_nonneg_right hhi hB]

theorem abs_selfKick {N a b c t : ℝ} (hn : 0<N) (hb : 0<b) (hba : b≤a)
    (ht : 0≤t) : |selfKick N a b c t| ≤ (mag c/(2*N)*kick b t)*2 := by
  unfold selfKick
  rw [abs_div,abs_of_pos hn]
  calc
    _ ≤ mag c*kick b t/N := div_le_div_of_nonneg_right
      (affine_envelope (kick_nonneg (hb.trans_le hba) ht) (kick_mono hb hba ht) c) hn.le
    _ = _ := by ring

/-- On a sign-stable face the two moving interfaces are cumulative one-sided
velocities. Swapping the readout branches does not affect their summed spatial trace. -/
@[expose] def crossingGates (N a b c C t : ℝ) : (ℝ → ℝ) × (ℝ → ℝ) :=
  let Q := selfKick N a b c t
  if 0 ≤ C then
    (CircleKink.crossPlus (C*kick b t-Q/2), CircleKink.crossMinus (C*kick b t+Q/2))
  else
    (CircleKink.crossMinus (-C*kick b t-Q/2), CircleKink.crossPlus (-C*kick b t+Q/2))

private theorem D_cross {L R : ℝ} (hl : 0≤L) (hr : 0≤R) (p : ℕ) :
    D (p+1) (CircleKink.crossPlus L) (CircleKink.crossMinus R) = L-R := by
  rw [← CircleKink.through_moment L R hl hr p]
  apply integral_congr_ae
  apply ae_of_all
  intro z
  change CircleKink.crossPlus L z^(p+1)+CircleKink.crossMinus R z^(p+1)-2*initGate z = _
  have hpow : CircleKink.initialGate z^(p+1)=initGate z := by
    simp only [initGate,CircleKink.initialGate]; split <;> simp
  dsimp only
  rw [hpow]
  ring

private theorem D_swap (p : ℕ) (f g : ℝ → ℝ) : D p f g=D p g f := by
  unfold D traceDensity
  congr 1
  funext z
  ring

theorem crossing_projected {N a b c C t : ℝ} (hn : 0<N) (hb : 0<b) (hba : b≤a)
    (ht : 0≤t) (reg : mag c/(2*N) ≤ |C|) :
    N*projected (C*decay b t) (selfVelocity N a b c t)
      (crossingGates N a b c C t).1 (crossingGates N a b c C t).2 =
      |C| *(decay b t*(kick a t+c*kick b t)) := by
  have hq := abs_le.mp (abs_selfKick (c:=c) hn hb hba ht)
  have hV := mul_le_mul_of_nonneg_right reg (kick_nonneg hb ht)
  by_cases h : 0≤C
  · rw [abs_of_nonneg h] at *
    have hL : 0≤C*kick b t - selfKick N a b c t/2 := by linarith [hq.1,hq.2]
    have hR : 0≤C*kick b t + selfKick N a b c t/2 := by linarith [hq.1,hq.2]
    simp only [crossingGates,ite_eq_left h,projected,D_cross hL hR 0,D_cross hL hR 1]
    unfold selfKick
    field_simp
    ring
  · rw [abs_of_neg (lt_of_not_ge h)] at *
    have hL : 0≤ -C*kick b t + selfKick N a b c t/2 := by linarith [hq.1,hq.2]
    have hR : 0≤ -C*kick b t - selfKick N a b c t/2 := by linarith [hq.1,hq.2]
    simp only [crossingGates,ite_eq_right h,projected]
    rw [D_swap 1,D_swap 2,D_cross hL hR 0,D_cross hL hR 1]
    unfold selfKick
    field_simp
    ring

theorem product_integrable {a b : ℝ} (ha : 0<a) (hb : 0<b) :
    IntegrableOn (fun t => decay b t*kick a t) (Ioi (0:ℝ)) := by
  have h (t : ℝ) : decay b t*kick a t = (decay b t-decay (a+b) t)/a := by
    unfold kick decay; rw [show -(a+b)*t = -b*t + -a*t by ring,exp_add]; ring
  simp_rw [h]
  apply Integrable.div_const
  apply Integrable.sub
  · exact integrableOn_exp_mul_Ioi (neg_neg_of_pos hb) 0
  · exact integrableOn_exp_mul_Ioi (neg_neg_of_pos (add_pos ha hb)) 0

theorem crossing_time_sharp {N a b c C : ℝ} (hn : 0<N) (hb : 0<b) (hba : b≤a)
    (reg : mag c/(2*N) ≤ |C|) :
    faceTime N a b c C (fun t => (crossingGates N a b c C t).1)
      (fun t => (crossingGates N a b c C t).2) = |C| *(H a b+c*J b) := by
  unfold faceTime
  rw [setIntegral_congr_fun measurableSet_Ioi (g:=fun t => |C| *(decay b t*kick a t+c*(decay b t*kick b t)))
    (fun t ht => by rw [crossing_projected hn hb hba (le_of_lt ht) reg]; ring)]
  rw [integral_const_mul,integral_add (product_integrable (hb.trans_le hba) hb)
    ((product_integrable hb hb).const_mul c), integral_const_mul,propagated_kick_integral (hb.trans_le hba) hb,
    propagated_kick_integral hb hb]
  unfold H J
  ring

@[expose] def reach (N c C : ℝ) := |C| + mag c/(2*N)
@[expose] def weakCost (N b c C : ℝ) := (4*N*|C| + mag c)*reach N c C*J b

theorem face_integrand_bound {N a b c C t : ℝ} (hn : 0<N) (hb : 0<b) (hba : b≤a)
    {gp gm : ℝ → ℝ} (ht : 0<t) (tube : Tube (reach N c C*kick b t) gp gm) :
    ‖N*projected (C*decay b t) (selfVelocity N a b c t) gp gm‖ ≤
      (4*N*|C| + mag c)*reach N c C*(decay b t*kick b t) := by
  have hM : 0 ≤ mag c := (abs_nonneg _).trans (le_max_left _ _)
  have hv : 0 ≤ reach N c C := add_nonneg (abs_nonneg _) (div_nonneg hM (by positivity))
  have hB : 0 < decay b t := Real.exp_pos _
  have hA : 0 < decay a t := Real.exp_pos _
  have hAB : decay a t ≤ decay b t := exp_le_exp.mpr (by nlinarith [mul_nonneg (sub_nonneg.mpr hba) ht.le])
  have hs : |selfVelocity N a b c t| ≤ mag c*decay b t/N := by
    unfold selfVelocity
    rw [abs_div,abs_of_pos hn]
    exact div_le_div_of_nonneg_right (affine_envelope hA.le hAB _) hn.le
  have hh := projected_bound (U:=C*decay b t) (s:=selfVelocity N a b c t) tube
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos hn]
  apply le_trans (mul_le_mul_of_nonneg_left hh hn.le)
  rw [abs_mul,abs_of_pos hB]
  calc
    _ ≤ N*((4*(|C| * decay b t)+mag c*decay b t/N)*(reach N c C*kick b t)) := by
      gcongr
      exact mul_nonneg hv (kick_nonneg hb ht.le)
    _ = _ := by field_simp

/-- Integrated two-gate envelope, also valid if exact crossing is undecided. -/
theorem weak_time {N a b c C : ℝ} (hn : 0<N) (hb : 0<b) (hba : b≤a)
    {gp gm : ℝ → ℝ → ℝ} (h : ∀ t>0, Tube (reach N c C*kick b t) (gp t) (gm t)) :
    |faceTime N a b c C gp gm| ≤ weakCost N b c C := by
  have hM : 0 ≤ mag c := (abs_nonneg _).trans (le_max_left _ _)
  have hv : 0 ≤ reach N c C := add_nonneg (abs_nonneg _) (div_nonneg hM (by positivity))
  let k := (4*N*|C| + mag c)*reach N c C
  have hk : 0 ≤ k := mul_nonneg (add_nonneg (by positivity) hM) hv
  let f (t : ℝ) := N*projected (C*decay b t) (selfVelocity N a b c t) (gp t) (gm t)
  have hbnd (t : ℝ) (ht : 0<t) : ‖f t‖ ≤ k*(decay b t*kick b t) := by
    exact face_integrand_bound hn hb hba ht (h t ht)
  have hy := (product_integrable hb hb).const_mul k
  have hyint : (∫ t in Ioi (0:ℝ), k*(decay b t*kick b t)) = weakCost N b c C := by
    rw [integral_const_mul,propagated_kick_integral hb hb]
    unfold weakCost J
    dsimp [k]
    ring
  by_cases hf : IntegrableOn f (Ioi 0)
  · change |∫ t in Ioi (0:ℝ), f t| ≤ _
    calc
      _ ≤ ∫ t in Ioi (0:ℝ), ‖f t‖ := by
        simpa only [Real.norm_eq_abs] using (norm_integral_le_integral_norm (μ:=volume.restrict (Ioi 0)) f)
      _ ≤ _ := hyint ▸ integral_mono_ae hf.norm hy
        ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun t ht => hbnd t ht))
  · change |∫ t in Ioi (0:ℝ), f t| ≤ _
    rw [integral_undef hf,abs_zero]
    change 0 ≤ k * (1/(2*b^2))
    positivity

/-- An oriented finite-grid face is given by its two actual label gates. The
hypotheses specify the reachable tube and the sign-stable crossing characteristics.
They do not impose the value of any label or time integral. -/
structure FaceTrace (N a b c C : ℝ) where
  plus : ℝ → ℝ → ℝ
  minus : ℝ → ℝ → ℝ
  tube : ∀ t>0, Tube (reach N c C*kick b t) (plus t) (minus t)
  through : mag c/(2*N) < |C| → ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)),
    ∀ᵐ z ∂volume, plus t z=(crossingGates N a b c C t).1 z ∧
      minus t z=(crossingGates N a b c C t).2 z

/-- Changing gates on null time slices or null sets of labels preserves the endpoint. -/
theorem faceTime_congr_ae {N a b c C : ℝ} {fp fm gp gm : ℝ → ℝ → ℝ}
    (h : ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)),
      ∀ᵐ z ∂volume, fp t z=gp t z ∧ fm t z=gm t z) :
    faceTime N a b c C fp fm = faceTime N a b c C gp gm := by
  unfold faceTime
  apply integral_congr_ae
  filter_upwards [h] with t ht
  have spectral (k : ℕ) : D k (fp t) (fm t)=D k (gp t) (gm t) := by
    apply integral_congr_ae
    filter_upwards [ht] with z hz
    simp only [traceDensity,hz.1,hz.2]
  simp only [projected,spectral]

@[expose] def FaceTrace.value {N a b c C : ℝ} (f : FaceTrace N a b c C) :=
  faceTime N a b c C f.plus f.minus

theorem FaceTrace.regular {N a b c C : ℝ} (f : FaceTrace N a b c C) (hn : 0<N)
    (hb : 0<b) (hba : b≤a) (hr : mag c/(2*N) < |C|) :
    f.value=|C| *(H a b+c*J b) := by
  rw [← crossing_time_sharp hn hb hba hr.le]
  exact faceTime_congr_ae (f.through hr)

theorem FaceTrace.bounded {N a b c C : ℝ} (f : FaceTrace N a b c C)
    (hn : 0<N) (hb : 0<b) (hba : b≤a) : |f.value| ≤ weakCost N b c C :=
  weak_time hn hb hba f.tube

end CircleKappaLargeGrid
