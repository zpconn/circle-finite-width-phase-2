module

public import CircleEscape
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic

/-! The one-dimensional Clarke inclusion with constant one-sided velocities, in the
normal coordinate of an oriented regular face. The explicit absolutely continuous
characteristics solve the integral equation, and inward solutions contract. Label
integration distinguishes the first and second moments of the fractional sliding
gate. The shrinking physical strip gives the cubic readout weight in a continuous
normal density, with an exactly integrated standard Gaussian normalization.
The final constant-mode result integrates the actual exponentially decaying residual
over the infinite physical horizon. -/

public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology

namespace CircleKink

/-- Graph of the Clarke derivative of ReLU. -/
def GateAt (z g : ℝ) : Prop :=
  0 ≤ g ∧ g ≤ 1 ∧ (z < 0 → g = 0) ∧ (0 < z → g = 1)

def normalVelocity (l r g : ℝ) : ℝ := (1 - g) * l + g * r

def SolvesAt (l r : ℝ) (z gate : ℝ → ℝ) (t : ℝ) : Prop :=
  GateAt (z t) (gate t) ∧ HasDerivAt z (normalVelocity l r (gate t)) t

/-- A continuous two-segment characteristic that hits zero at time h. -/
def phasePath (before after h t : ℝ) : ℝ :=
  before * min (t-h) 0 + after * max (t-h) 0

def phaseGate (before after h t : ℝ) : ℝ := if t < h then before else after

theorem phasePath_continuous (l r h : ℝ) : Continuous (phasePath l r h) := by
  unfold phasePath
  fun_prop

@[simp] theorem phasePath_hit (l r h : ℝ) : phasePath l r h h = 0 := by
  simp [phasePath]

theorem phasePath_left (l r : ℝ) {h t : ℝ} (ht : t ≤ h) : phasePath l r h t = l*(t-h) := by
  simp [phasePath, min_eq_left (sub_nonpos.mpr ht), max_eq_right (sub_nonpos.mpr ht)]

theorem phasePath_right (l r : ℝ) {h t : ℝ} (ht : h ≤ t) : phasePath l r h t = r*(t-h) := by
  simp [phasePath, min_eq_right (sub_nonneg.mpr ht), max_eq_left (sub_nonneg.mpr ht)]

theorem phaseDeriv_left (l r : ℝ) {h t : ℝ} (ht : t < h) :
    HasDerivAt (phasePath l r h) l t := by
  have hd : HasDerivAt (fun x : ℝ => l*(x-h)) l t := by
    simpa using (((hasDerivAt_id t).sub_const h).const_mul l)
  apply hd.congr_of_eventuallyEq
  filter_upwards [gt_mem_nhds ht] with x hx using phasePath_left l r hx.le

theorem phaseDeriv_right (l r : ℝ) {h t : ℝ} (ht : h < t) :
    HasDerivAt (phasePath l r h) r t := by
  have hd : HasDerivAt (fun x : ℝ => r*(x-h)) r t := by
    simpa using (((hasDerivAt_id t).sub_const h).const_mul r)
  apply hd.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds ht] with x hx using phasePath_right l r hx.le

private theorem gate_neg {z : ℝ} (hz : z < 0) : GateAt z 0 := by
  exact ⟨le_rfl, zero_le_one, fun _ => rfl, fun h => False.elim (lt_asymm h hz)⟩

private theorem gate_pos {z : ℝ} (hz : 0 < z) : GateAt z 1 := by
  exact ⟨zero_le_one, le_rfl, fun h => False.elim (lt_asymm h hz), fun _ => rfl⟩

private theorem gate_zero {g : ℝ} (hg : g ∈ Icc (0:ℝ) 1) : GateAt 0 g := by
  exact ⟨hg.1, hg.2, fun h => False.elim ((lt_irrefl _) h), fun h => False.elim ((lt_irrefl _) h)⟩

/-- Through-flow left to right, including the change of velocity after crossing. -/
theorem crossing (l r h t : ℝ) (hl : 0 < l) (hr : 0 < r) (ht : t ≠ h) :
    SolvesAt l r (phasePath l r h) (phaseGate 0 1 h) t := by
  rcases lt_or_gt_of_ne ht with hb | ha
  · refine ⟨?_, ?_⟩
    · rw [phasePath_left _ _ hb.le, phaseGate, ite_eq_left hb]
      exact gate_neg (mul_neg_of_pos_of_neg hl (sub_neg.mpr hb))
    · simpa [phaseGate, hb, normalVelocity] using phaseDeriv_left l r hb
  · refine ⟨?_, ?_⟩
    · rw [phasePath_right _ _ ha.le, phaseGate, ite_eq_right ha.not_gt]
      exact gate_pos (mul_pos hr (sub_pos.mpr ha))
    · simpa [phaseGate, ha.not_gt, normalVelocity] using phaseDeriv_right l r ha

/-- Through-flow on the opposite-readout branch crosses from right to left. -/
theorem crossing_reverse (l r h t : ℝ) (hl : 0 < l) (hr : 0 < r) (ht : t ≠ h) :
    SolvesAt (-l) (-r) (phasePath (-r) (-l) h) (phaseGate 1 0 h) t := by
  rcases lt_or_gt_of_ne ht with hb | ha
  · refine ⟨?_, ?_⟩
    · rw [phasePath_left _ _ hb.le, phaseGate, ite_eq_left hb]
      exact gate_pos (mul_pos_of_neg_of_neg (neg_neg_of_pos hr) (sub_neg.mpr hb))
    · simpa [phaseGate, hb, normalVelocity] using phaseDeriv_left (-r) (-l) hb
  · refine ⟨?_, ?_⟩
    · rw [phasePath_right _ _ ha.le, phaseGate, ite_eq_right ha.not_gt]
      exact gate_neg (mul_neg_of_neg_of_pos (neg_neg_of_pos hl) (sub_pos.mpr ha))
    · simpa [phaseGate, ha.not_gt, normalVelocity] using phaseDeriv_right (-r) (-l) ha

/-- The fractional gate forced by sticking between inward velocities. -/
def slideGate (l r : ℝ) : ℝ := l / (l-r)

theorem slideGate_mem {l r : ℝ} (hl : 0 < l) (hr : r < 0) : slideGate l r ∈ Ioo (0:ℝ) 1 := by
  have hd : 0 < l-r := by linarith
  exact ⟨div_pos hl hd, (div_lt_one hd).2 (by linarith)⟩

theorem slideGate_velocity {l r : ℝ} (hl : 0 < l) (hr : r < 0) :
    normalVelocity l r (slideGate l r) = 0 := by
  unfold normalVelocity slideGate
  field_simp [ne_of_gt (show 0 < l-r by linarith)]
  ring

theorem unique_slideGate {l r g : ℝ} (hl : 0 < l) (hr : r < 0)
    (h : normalVelocity l r g = 0) : g = slideGate l r := by
  apply (eq_div_iff (ne_of_gt (show 0 < l-r by linarith))).2
  unfold normalVelocity at h
  linarith

/-- Either side reaches zero at h and remains there with the interior Clarke gate. -/
theorem sliding_left (l r h t : ℝ) (hl : 0 < l) (hr : r < 0) (ht : t ≠ h) :
    SolvesAt l r (phasePath l 0 h) (phaseGate 0 (slideGate l r) h) t := by
  rcases lt_or_gt_of_ne ht with hb | ha
  · refine ⟨?_, ?_⟩
    · rw [phasePath_left _ _ hb.le, phaseGate, ite_eq_left hb]
      exact gate_neg (mul_neg_of_pos_of_neg hl (sub_neg.mpr hb))
    · simpa [phaseGate, hb, normalVelocity] using phaseDeriv_left l 0 hb
  · have hg := slideGate_mem hl hr
    refine ⟨?_, ?_⟩
    · simpa [phasePath_right _ _ ha.le, phaseGate, ha.not_gt] using
        gate_zero (g := slideGate l r) ⟨hg.1.le, hg.2.le⟩
    · simpa [phaseGate, ha.not_gt, slideGate_velocity hl hr] using phaseDeriv_right l 0 ha

theorem sliding_right (l r h t : ℝ) (hl : 0 < l) (hr : r < 0) (ht : t ≠ h) :
    SolvesAt l r (phasePath r 0 h) (phaseGate 1 (slideGate l r) h) t := by
  rcases lt_or_gt_of_ne ht with hb | ha
  · refine ⟨?_, ?_⟩
    · rw [phasePath_left _ _ hb.le, phaseGate, ite_eq_left hb]
      exact gate_pos (mul_pos_of_neg_of_neg hr (sub_neg.mpr hb))
    · simpa [phaseGate, hb, normalVelocity] using phaseDeriv_left r 0 hb
  · have hg := slideGate_mem hl hr
    refine ⟨?_, ?_⟩
    · simpa [phasePath_right _ _ ha.le, phaseGate, ha.not_gt] using
        gate_zero (g := slideGate l r) ⟨hg.1.le, hg.2.le⟩
    · simpa [phaseGate, ha.not_gt, slideGate_velocity hl hr] using phaseDeriv_right r 0 ha

def initialGate (z : ℝ) : ℝ := if 0 < z then 1 else 0

/-- At time t the left recruited width is L=l*t, the right recruited width R=-r*t. -/
def contactGate (L R g z : ℝ) : ℝ :=
  if z ≤ 0 then (if -L ≤ z then g else 0) else (if z ≤ R then g else 1)

theorem contactGate_left {l r z t : ℝ} (hl : 0 < l) (hz : z ≤ 0) :
    contactGate (l*t) (-r*t) (slideGate l r) z = phaseGate 0 (slideGate l r) (-z/l) t := by
  have hit : t < -z/l ↔ z < -(l*t) := by rw [lt_div_iff₀ hl]; constructor <;> intro ht <;> nlinarith
  simp only [contactGate, ite_eq_left hz, phaseGate, hit]
  split_ifs <;> grind

theorem contactGate_right {l r z t : ℝ} (hr : r < 0) (hz : 0 < z) :
    contactGate (l*t) (-r*t) (slideGate l r) z = phaseGate 1 (slideGate l r) (-z/r) t := by
  have hit : t < -z/r ↔ -r*t < z := by rw [lt_div_iff_of_neg hr]; constructor <;> intro ht <;> nlinarith
  simp only [contactGate, ite_eq_right hz.not_ge, phaseGate, hit]
  split_ifs <;> grind

def moment (L R g : ℝ) (p : ℕ) : ℝ :=
  ∫ z : ℝ, (contactGate L R g z)^(p+1) - (initialGate z)^(p+1)

private theorem int_strip {A B c : ℝ} (hab : A ≤ B) :
    (∫ x : ℝ, (Ioc A B).indicator (fun _ => c) x) = (B-A)*c := by
  rw [integral_indicator_const _ measurableSet_Ioc, Real.volume_real_Ioc_of_le hab]
  rfl

/-- Lebesgue moments of the actual changed gate over initial labels; p=0,1
give the linear and squared gate. Endpoints of the strips are null. -/
theorem moment_eq (L R g : ℝ) (hL : 0 ≤ L) (hR : 0 ≤ R) (p : ℕ) :
    moment L R g p = L*g^(p+1) + R*(g^(p+1)-1) := by
  let a := (Icc (-L) 0).indicator (fun _ : ℝ => g^(p+1))
  let b := (Ioc 0 R).indicator (fun _ : ℝ => g^(p+1)-1)
  have eq : (fun z : ℝ => contactGate L R g z ^ (p+1) - initialGate z ^ (p+1)) =
      fun z => a z + b z := by
    funext z
    by_cases hz : z ≤ 0
    · have hn : ¬ 0 < z := not_lt.mpr hz
      by_cases hl : -L ≤ z <;> simp [contactGate, initialGate, a, b,
        Set.mem_Icc, Set.mem_Ioc, hz, hn, hl]
    · have hp : 0 < z := lt_of_not_ge hz
      by_cases hr : z ≤ R <;> simp [contactGate, initialGate, a, b,
        Set.mem_Icc, Set.mem_Ioc, hz, hp, hr]
  have ia : Integrable a := (integrableOn_const (s := Icc (-L) 0) (μ := volume) (by simp)).integrable_indicator measurableSet_Icc
  have ib : Integrable b := (integrableOn_const (s := Ioc 0 R) (μ := volume) (by simp)).integrable_indicator measurableSet_Ioc
  unfold moment
  rw [eq, integral_add ia ib]
  dsimp [a,b]
  rw [integral_indicator_const _ measurableSet_Icc, Real.volume_real_Icc_of_le (by linarith),
      int_strip hR]
  simp

def projectedFace (u s d₁ d₂ : ℝ) : ℝ := (s/2-u)*d₁-s*d₂

def constantFaceFlux (s Q : ℝ) : ℝ := s*Q/4

def constantCoeff (τ b lam : ℝ) : ℝ := τ^2*b/(8*Real.pi*lam^2)

/-- The initially opposite branch under inward velocities is repelled from the
face. The label zero uses immediate departure to the negative side. -/
def repellingPath (l r z t : ℝ) : ℝ := if z ≤ 0 then z-l*t else z-r*t

theorem repelling (l r z t : ℝ) (hl : 0 < l) (hr : r < 0) (ht : 0 < t) :
    SolvesAt (-l) (-r) (repellingPath l r z) (fun _ => initialGate z) t := by
  by_cases hz : z ≤ 0
  · have hn : ¬ 0 < z := not_lt.mpr hz
    refine ⟨?_, ?_⟩
    · simpa [repellingPath, initialGate, hz, hn] using
        gate_neg (sub_neg.mpr (lt_of_le_of_lt hz (mul_pos hl ht)))
    · change HasDerivAt (fun x => repellingPath l r z x) _ t
      simpa [repellingPath, initialGate, hz, hn, normalVelocity] using
        (((hasDerivAt_id t).const_mul l).const_sub z)
  · have hp : 0 < z := lt_of_not_ge hz
    refine ⟨?_, ?_⟩
    · simpa [repellingPath, initialGate, hz, hp] using
        gate_pos (sub_pos.mpr (lt_trans (mul_neg_of_neg_of_pos hr ht) hp))
    · change HasDerivAt (fun x => repellingPath l r z x) _ t
      simpa [repellingPath, initialGate, hz, hp, normalVelocity] using
        (((hasDerivAt_id t).const_mul r).const_sub z)

theorem sliding_ae (l r h : ℝ) (hl : 0 < l) (hr : r < 0) :
    ∀ᵐ t : ℝ, SolvesAt l r (phasePath l 0 h) (phaseGate 0 (slideGate l r) h) t ∧
      SolvesAt l r (phasePath r 0 h) (phaseGate 1 (slideGate l r) h) t := by
  filter_upwards [volume.ae_ne h] with t ht
  exact ⟨sliding_left _ _ _ _ hl hr ht, sliding_right _ _ _ _ hl hr ht⟩

/-- The through-flow gates as functions of the initial label for the positive
and negative readout branches respectively. -/
def crossPlus (L z : ℝ) : ℝ := if -L ≤ z then 1 else 0
def crossMinus (R z : ℝ) : ℝ := if R < z then 1 else 0

theorem crossPlus_characteristic {l z t : ℝ} (hl : 0 < l) :
    crossPlus (l*t) z = phaseGate 0 1 (-z/l) t := by
  have hit : t < -z/l ↔ z < -(l*t) := by
    rw [lt_div_iff₀ hl]; constructor <;> intro h <;> nlinarith
  simp only [crossPlus, phaseGate, hit]
  split_ifs <;> grind

theorem crossMinus_characteristic {r z t : ℝ} (hr : 0 < r) :
    crossMinus (r*t) z = phaseGate 1 0 (z/r) t := by
  simp [crossMinus, phaseGate, lt_div_iff₀ hr, mul_comm]

/-- Through-flow changes the two gate moments equally. -/
theorem through_moment (L R : ℝ) (hL : 0 ≤ L) (hR : 0 ≤ R) (p : ℕ) :
    (∫ z : ℝ, (crossPlus L z ^ (p+1) - initialGate z ^ (p+1)) +
              (crossMinus R z ^ (p+1) - initialGate z ^ (p+1))) = L-R := by
  let a := (Icc (-L) 0).indicator (fun _ : ℝ => (1 : ℝ))
  let b := (Ioc 0 R).indicator (fun _ : ℝ => (-1 : ℝ))
  have eq : (fun z => (crossPlus L z ^ (p+1) - initialGate z ^ (p+1)) +
      (crossMinus R z ^ (p+1) - initialGate z ^ (p+1))) = fun z => a z+b z := by
    funext z
    by_cases hz : z ≤ 0
    · have hn : ¬ 0 < z := not_lt.mpr hz
      have hzR : ¬ R < z := not_lt.mpr (hz.trans hR)
      by_cases hl : -L ≤ z <;> simp [crossPlus, crossMinus, initialGate, a, b,
        Set.mem_Icc, Set.mem_Ioc, hz, hn, hzR, hl]
    · have hp : 0 < z := lt_of_not_ge hz
      have hl : -L ≤ z := by linarith
      by_cases hr : z ≤ R
      · simp [crossPlus, crossMinus, initialGate, a, b, Set.mem_Icc, Set.mem_Ioc, hz, hp, hl, hr, not_lt.mpr hr]
      · simp [crossPlus, crossMinus, initialGate, a, b, Set.mem_Icc, Set.mem_Ioc, hz, hp, hl, hr, lt_of_not_ge hr]
  have ia : Integrable a := (integrableOn_const (s := Icc (-L) 0) (μ := volume) (by simp)).integrable_indicator measurableSet_Icc
  have ib : Integrable b := (integrableOn_const (s := Ioc 0 R) (μ := volume) (by simp)).integrable_indicator measurableSet_Ioc
  rw [eq, integral_add ia ib]
  dsimp [a,b]
  rw [integral_indicator_const _ measurableSet_Icc, Real.volume_real_Icc_of_le (by linarith), int_strip hR]
  simp [sub_eq_add_neg]

/-- The deficit from squaring the sliding gate equals the captured label
mass times the Bernoulli variance at its fractional gate. The repelling
branch has zero defect by 'repelling'. -/
theorem sliding_moments {l r t : ℝ} (hl : 0 < l) (hr : r < 0) (ht : 0 ≤ t) :
    moment (l*t) (-r*t) (slideGate l r) 0 = t*(l+r) ∧
    moment (l*t) (-r*t) (slideGate l r) 0 - moment (l*t) (-r*t) (slideGate l r) 1 =
      t*(l-r)*slideGate l r*(1-slideGate l r) := by
  have hL := mul_nonneg hl.le ht
  have hR := mul_nonneg (neg_nonneg.mpr hr.le) ht
  rw [moment_eq _ _ _ hL hR 0, moment_eq _ _ _ hL hR 1]
  constructor
  · dsimp [slideGate]
    field_simp [ne_of_gt (show 0 < l-r by linarith)]
    ring
  · ring

theorem sliding_defect_pos {l r t : ℝ} (hl : 0 < l) (hr : r < 0) (ht : 0 < t) :
    0 < moment (l*t) (-r*t) (slideGate l r) 0 - moment (l*t) (-r*t) (slideGate l r) 1 := by
  rw [(sliding_moments hl hr ht.le).2]
  have hg := slideGate_mem hl hr
  exact mul_pos (mul_pos (mul_pos ht (by linarith)) hg.1) (sub_pos.mpr hg.2)

/-- Normal displacement scales with |a|, while the hidden kernel contributes a².
The readout sign has therefore disappeared from the cubic weight. -/
theorem boundary_weight (eps rate a : ℝ) :
    (eps*rate*|a|)*(rate*a^2) = eps*rate^2*|a|^3 := by
  conv_lhs => rw [← sq_abs a]
  ring

theorem constant_moments {Q : ℝ} (hQ : 0 ≤ Q) :
    moment (Q/2) (Q/2) (1/2) 0 = 0 ∧ moment (Q/2) (Q/2) (1/2) 1 = -Q/4 := by
  rw [moment_eq _ _ _ (by positivity) (by positivity), moment_eq _ _ _ (by positivity) (by positivity)]
  constructor <;> ring

theorem half_gate {v : ℝ} (hv : 0 < v) : slideGate v (-v) = 1/2 := by
  unfold slideGate
  field_simp [ne_of_gt hv, ne_of_gt (show 0 < v- -v by linarith)]
  ring

theorem constant_projection {Q s : ℝ} (hQ : 0 ≤ Q) :
    projectedFace (-s/2) s (moment (Q/2) (Q/2) (1/2) 0) (moment (Q/2) (Q/2) (1/2) 1) =
      constantFaceFlux s Q := by
  rw [(constant_moments hQ).1, (constant_moments hQ).2]
  unfold projectedFace constantFaceFlux
  ring

theorem constant_clock_integral (Q : ℝ) :
    (∫ x in (0:ℝ)..Q, constantFaceFlux 1 x) = Q^2/8 := by
  simp [constantFaceFlux, div_eq_mul_inv, intervalIntegral.integral_mul_const]
  ring

/-- The physical-time version allows any continuous accumulated residual with
derivative s and integrable flux, including a decaying exponential. -/
theorem constant_physical_integral {a b : ℝ} {s Q : ℝ → ℝ}
    (hQ : ∀ t ∈ uIcc a b, HasDerivAt Q (s t) t)
    (hi : IntervalIntegrable (fun t => constantFaceFlux (s t) (Q t)) volume a b) :
    (∫ t in a..b, constantFaceFlux (s t) (Q t)) = Q b^2/8 - Q a^2/8 := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ hi
  intro t ht
  convert (((hQ t ht).pow 2).div_const 8) using 1
  dsimp [constantFaceFlux]
  ring

/-- The residual clock tends to 1/(N*lam) for an exponentially decaying
constant mode. Its face integral, summed over two orientations per node,
is exactly the constant-target coefficient. -/
theorem constant_face_sum (N rate b lam : ℝ) (hN : 0 < N) (hl : 0 < lam) :
    rate^2*b*N/(2*Real.pi)*(2*N)*
      (∫ x in (0:ℝ)..(1/(N*lam)), constantFaceFlux 1 x) = constantCoeff rate b lam := by
  rw [constant_clock_integral]
  unfold constantCoeff
  field_simp [hN.ne', hl.ne', Real.pi_ne_zero]

theorem constantCoeff_pos {rate b lam : ℝ} (hr : 0 < rate) (hb : 0 < b) (hl : 0 < lam) :
    0 < constantCoeff rate b lam := by unfold constantCoeff; positivity

/-- The integrated strip moment is homogeneous in both lengths. -/
theorem moment_scale {k L R : ℝ} (hk : 0 ≤ k) (hL : 0 ≤ L) (hR : 0 ≤ R) (g : ℝ) (p : ℕ) :
    moment (k*L) (k*R) g p = k*moment L R g p := by
  rw [moment_eq _ _ _ (mul_nonneg hk hL) (mul_nonneg hk hR),
      moment_eq _ _ _ hL hR]
  ring

/-- The physical width of the thin strip is eps*rate*|a| times its normalized
width. Integrating the actual changed kernel yields the cubic readout factor. -/
theorem physical_kink_moment {eps rate L R : ℝ} (he : 0 ≤ eps) (ht : 0 ≤ rate)
    (hL : 0 ≤ L) (hR : 0 ≤ R) (a g : ℝ) (p : ℕ) :
    (rate*a^2)*moment ((eps*rate*|a|)*L) ((eps*rate*|a|)*R) g p =
      eps*rate^2*|a|^3*moment L R g p := by
  rw [moment_scale (mul_nonneg (mul_nonneg he ht) (abs_nonneg a)) hL hR, ← boundary_weight eps rate a]
  ring

/-- For the attracted constant-mode branch even the unscaled, signed diagonal
defect is strictly negative for each nonzero readout. -/
theorem physical_diagonal_negative {eps rate Q a : ℝ}
    (he : 0 < eps) (ht : 0 < rate) (hQ : 0 < Q) (ha : a ≠ 0) :
    (rate*a^2)*moment ((eps*rate*|a|)*(Q/2)) ((eps*rate*|a|)*(Q/2)) (1/2) 1 < 0 := by
  rw [physical_kink_moment he.le ht.le (by positivity) (by positivity), (constant_moments hQ.le).2]
  exact mul_neg_of_pos_of_neg (by positivity) (by linarith)

/-- The half-line integral of the cubic readout against the unnormalized
standard Gaussian density. Use y=x² and the ordinary Gamma integral. -/
theorem gaussian_half_third :
    (∫ x : ℝ in Ioi 0, x^3 * Real.exp (-(x^2)/2)) = 2 := by
  have hg : (∫ y : ℝ in Ioi 0, y*Real.exp (-(1/2*y))) = 4 := by
    have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 2) (r := 1/2) (by norm_num) (by norm_num)
    have hΓ : Real.Gamma 2 = 1 := by simp
    norm_num [hΓ] at h
    exact h
  have h := integral_comp_rpow_Ioi_of_pos (g := fun y : ℝ => y*Real.exp (-(1/2*y))) (p := 2) (by norm_num)
  rw [hg] at h
  have eq : (∫ x : ℝ in Ioi 0, ((2:ℝ)*x^((2:ℝ)-1)) • (x^(2:ℝ)*Real.exp (-(1/2*x^(2:ℝ))))) =
      2 * (∫ x : ℝ in Ioi 0, x^3 * Real.exp (-(x^2)/2)) := by
    rw [← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x _
    norm_num [smul_eq_mul]
    ring_nf
  linarith [eq]

/-- Expectation of |a|³ under the standard normal density, together with the
density at zero and the two independent factors 1/2 for pairing and orientation. -/
theorem oriented_gaussian_weight (rate : ℝ) :
    (rate^2/(4*Real.sqrt (2*Real.pi))) *
        ((1/Real.sqrt (2*Real.pi)) *
          ∫ x : ℝ, |x|^3*Real.exp (-(|x|^2)/2)) = rate^2/(2*Real.pi) := by
  rw [integral_comp_abs (f := fun x : ℝ => x^3*Real.exp (-(x^2)/2)), gaussian_half_third]
  have hs := Real.sq_sqrt (show 0 ≤ 2*Real.pi by positivity)
  field_simp [Real.pi_ne_zero, ne_of_gt (Real.sqrt_pos.2 (show 0 < 2*Real.pi by positivity))]
  nlinarith only [congrArg (fun x : ℝ => rate^2*x) hs]

/-- On a sign-stable attracting face the entering transport on each side
is translated by its corresponding cumulative velocity until contact. -/
def caughtLeft (z : ℝ) (L : ℝ → ℝ) (t : ℝ) : ℝ := min (z+L t) 0
def caughtRight (z : ℝ) (R : ℝ → ℝ) (t : ℝ) : ℝ := max (z-R t) 0

theorem caughtLeft_solves {l r : ℝ → ℝ} {L R : ℝ → ℝ} {z t : ℝ}
    (hz : z ≤ 0) (hl : 0 < l t) (hr : r t < 0) (hL : HasDerivAt L (l t) t)
    (away : z + L t ≠ 0) :
    SolvesAt (l t) (r t) (caughtLeft z L)
      (fun v => contactGate (L v) (R v) (slideGate (l v) (r v)) z) t := by
  rcases lt_or_gt_of_ne away with hn | hp
  · have hz' : ¬ -(L t) ≤ z := by linarith
    have near := ((continuousAt_const.add hL.continuousAt).eventually_lt continuousAt_const hn)
    refine ⟨?_, ?_⟩
    · simpa [caughtLeft, min_eq_left hn.le, contactGate, hz, hz'] using gate_neg hn
    · simp only [contactGate, ite_eq_left hz, ite_eq_right hz', normalVelocity, sub_zero, one_mul, zero_mul, add_zero]
      apply (hL.const_add z).congr_of_eventuallyEq
      filter_upwards [near] with x hx using min_eq_left hx.le
  · have hz' : -(L t) ≤ z := by linarith
    have near := (continuousAt_const.eventually_lt (continuousAt_const.add hL.continuousAt) hp)
    have hg := slideGate_mem hl hr
    refine ⟨?_, ?_⟩
    · simpa [caughtLeft, min_eq_right hp.le, contactGate, hz, hz'] using gate_zero ⟨hg.1.le, hg.2.le⟩
    · simp only [contactGate, ite_eq_left hz, ite_eq_left hz', slideGate_velocity hl hr]
      apply (hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq
      filter_upwards [near] with x hx using min_eq_right hx.le

theorem caughtRight_solves {l r : ℝ → ℝ} {L R : ℝ → ℝ} {z t : ℝ}
    (hz : 0 < z) (hl : 0 < l t) (hr : r t < 0) (hR : HasDerivAt R (-r t) t)
    (away : z - R t ≠ 0) :
    SolvesAt (l t) (r t) (caughtRight z R)
      (fun v => contactGate (L v) (R v) (slideGate (l v) (r v)) z) t := by
  rcases lt_or_gt_of_ne away with hn | hp
  · have hz' : z ≤ R t := by linarith
    have near := ((continuousAt_const.sub hR.continuousAt).eventually_lt continuousAt_const hn)
    have hg := slideGate_mem hl hr
    refine ⟨?_, ?_⟩
    · simpa [caughtRight, max_eq_right hn.le, contactGate, hz.not_ge, hz'] using gate_zero ⟨hg.1.le, hg.2.le⟩
    · simp only [contactGate, ite_eq_right hz.not_ge, ite_eq_left hz', slideGate_velocity hl hr]
      apply (hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq
      filter_upwards [near] with x hx using max_eq_right hx.le
  · have hz' : ¬ z ≤ R t := by linarith
    have near := (continuousAt_const.eventually_lt (continuousAt_const.sub hR.continuousAt) hp)
    refine ⟨?_, ?_⟩
    · simpa [caughtRight, max_eq_left hp.le, contactGate, hz.not_ge, hz'] using gate_pos hp
    · simp only [contactGate, ite_eq_right hz.not_ge, ite_eq_right hz', normalVelocity, sub_self, zero_mul, one_mul, zero_add]
      have hd : HasDerivAt (fun v => z-R v) (r t) t := by simpa using hR.const_sub z
      apply hd.congr_of_eventuallyEq
      filter_upwards [near] with x hx using max_eq_left hx.le

/-- Positive through-flow. The incoming/outgoing displacements use their
own primitives and the actual shared hitting time h. -/
def transit (A B : ℝ → ℝ) (h t : ℝ) : ℝ :=
  if t < h then A t-A h else B t-B h

theorem transit_solves_on {A B : ℝ → ℝ} {l r h t : ℝ}
    {S : Set ℝ} (hh : h ∈ S) (hpos : t ∈ S)
    (ha : StrictMonoOn A S) (hb : StrictMonoOn B S)
    (hA : HasDerivAt A l t) (hB : HasDerivAt B r t) (ht : t ≠ h) :
    SolvesAt l r (transit A B h) (phaseGate 0 1 h) t := by
  rcases lt_or_gt_of_ne ht with hn | hp
  · refine ⟨?_, ?_⟩
    · simpa [transit, phaseGate, hn] using gate_neg (sub_neg.mpr (ha hpos hh hn))
    · simp only [phaseGate, ite_eq_left hn, normalVelocity, sub_zero, one_mul, zero_mul, add_zero]
      apply (hA.sub_const (A h)).congr_of_eventuallyEq
      filter_upwards [gt_mem_nhds hn] with x hx
      simp [transit, hx]
  · refine ⟨?_, ?_⟩
    · simpa [transit, phaseGate, hp.not_gt] using gate_pos (sub_pos.mpr (hb hh hpos hp))
    · simp only [phaseGate, ite_eq_right hp.not_gt, normalVelocity, sub_self, zero_mul, one_mul, zero_add]
      apply (hB.sub_const (B h)).congr_of_eventuallyEq
      filter_upwards [lt_mem_nhds hp] with x hx
      simp [transit, hx.not_gt]

theorem transit_solves {A B : ℝ → ℝ} {l r h t : ℝ}
    (ha : StrictMono A) (hb : StrictMono B)
    (hA : HasDerivAt A l t) (hB : HasDerivAt B r t) (ht : t ≠ h) :
    SolvesAt l r (transit A B h) (phaseGate 0 1 h) t :=
  transit_solves_on (S := Set.univ) (Set.mem_univ _) (Set.mem_univ _)
    (ha.strictMonoOn Set.univ) (hb.strictMonoOn Set.univ) hA hB ht

/-- Exact projected integrand on a sign-stable attracting sector when the
symmetric and antisymmetric cumulative displacements are Q and V. -/
theorem inward_projection (U s Q V : ℝ) (hs : 0 < s)
    (hL : 0 ≤ Q/2-V) (hR : 0 ≤ Q/2+V) :
    projectedFace (U-s/2) s
      (moment (Q/2-V) (Q/2+V) (1/2-U/s) 0)
      (moment (Q/2-V) (Q/2+V) (1/2-U/s) 1) = U*V+s*Q/4 := by
  rw [moment_eq _ _ _ hL hR 0, moment_eq _ _ _ hL hR 1]
  unfold projectedFace
  dsimp
  field_simp [hs.ne']
  ring

theorem through_projection (U s Q : ℝ) :
    projectedFace (U-s/2) s (-Q) (-Q) = U*Q := by unfold projectedFace; ring

theorem through_negative_projection (U s Q : ℝ) :
    projectedFace (U-s/2) s Q Q = -U*Q := by unfold projectedFace; ring

/-- Signed label integral in a continuous normal density. For nonnegative e, L
and R, the two oriented intervals are precisely the left and right portions
of the physically recruited strip. The primitive form extends it across e=0. -/
def densityMoment (ρ : ℝ → ℝ) (L R g : ℝ) (p : ℕ) (e : ℝ) : ℝ :=
  -(g^(p+1))*(∫ x in (0:ℝ)..(-L*e), ρ x) +
    (g^(p+1)-1)*(∫ x in (0:ℝ)..(R*e), ρ x)

theorem densityMoment_deriv {ρ : ℝ → ℝ} (hc : Continuous ρ)
    {L R : ℝ} (hL : 0 ≤ L) (hR : 0 ≤ R) (g : ℝ) (p : ℕ) :
    HasDerivAt (densityMoment ρ L R g p) (ρ 0*moment L R g p) 0 := by
  have hline (v : ℝ) : HasDerivAt (fun e : ℝ => ∫ x in (0:ℝ)..(v*e), ρ x) (ρ 0*v) 0 := by
    have hp := intervalIntegral.integral_hasDerivAt_right (a := (0:ℝ)) (b := v*0)
      (hc.intervalIntegrable _ _) hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
    simpa [Function.comp_def] using hp.comp 0 ((hasDerivAt_id 0).const_mul v)
  convert (((hline (-L)).const_mul (-(g^(p+1)))).add ((hline R).const_mul (g^(p+1)-1))) using 1
  · rfl
  · rw [moment_eq _ _ _ hL hR]
    ring

/-- A shrinking switch tube sees the density at zero. No distributional
replacement of an occupied face is made inside its gate-square moment. -/
theorem occurrence_limit {ρ : ℝ → ℝ} (hc : Continuous ρ)
    {L R : ℝ} (hL : 0 ≤ L) (hR : 0 ≤ R) (g : ℝ) (p : ℕ) :
    Tendsto (fun e => densityMoment ρ L R g p e/e) (𝓝[≠] 0) (𝓝 (ρ 0*moment L R g p)) := by
  have h0 : densityMoment ρ L R g p 0 = 0 := by simp [densityMoment]
  have hs := (densityMoment_deriv hc hL hR g p).tendsto_slope
  change Tendsto (fun e => slope (densityMoment ρ L R g p) 0 e) _ _ at hs
  simpa [slope_def_field, h0] using hs

/-- Leading signed kernel contribution for one fixed readout in a genuinely
continuous face-normal density. Its derivative at zero width is exact. -/
theorem cubic_occurrence {ρ : ℝ → ℝ} (hc : Continuous ρ)
    {L R rate : ℝ} (hL : 0 ≤ L) (hR : 0 ≤ R) (hr : 0 ≤ rate) (a g : ℝ) (p : ℕ) :
    HasDerivAt (fun e => rate*a^2*densityMoment ρ (rate*|a| *L) (rate*|a| *R) g p e)
      (ρ 0*rate^2*|a|^3*moment L R g p) 0 := by
  have hn := mul_nonneg hr (abs_nonneg a)
  convert (densityMoment_deriv hc (mul_nonneg hn hL) (mul_nonneg hn hR) g p).const_mul (rate*a^2) using 1
  rw [moment_scale hn hL hR]
  conv_rhs => rw [← sq_abs a]
  ring

def constantResidual (N lam t : ℝ) : ℝ := Real.exp (-(lam*t))/N
def constantClock (N lam t : ℝ) : ℝ := (1-Real.exp (-(lam*t)))/(N*lam)

theorem constantClock_deriv {N lam : ℝ} (hN : 0 < N) (hl : 0 < lam) (t : ℝ) :
    HasDerivAt (constantClock N lam) (constantResidual N lam t) t := by
  have h := (((((hasDerivAt_id t).const_mul lam).neg.exp).const_sub 1).div_const (N*lam))
  convert h using 1
  · rfl
  · dsimp [constantResidual]
    field_simp

theorem constantClock_nonneg {N lam t : ℝ} (hN : 0 < N) (hl : 0 < lam) (ht : 0 ≤ t) :
    0 ≤ constantClock N lam t := by
  unfold constantClock
  exact div_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hl.le ht))))
    (mul_nonneg hN.le hl.le)

theorem constantClock_tendsto {N lam : ℝ} (hl : 0 < lam) :
    Tendsto (constantClock N lam) atTop (𝓝 (1/(N*lam))) := by
  have ht : Tendsto (fun x : ℝ => lam*x) atTop atTop := (tendsto_const_mul_atTop_of_pos hl).2 tendsto_id
  have he := Real.tendsto_exp_neg_atTop_nhds_zero.comp ht
  have hs := (tendsto_const_nhds (x := (1:ℝ))).sub he
  change Tendsto (fun x => constantClock N lam x) _ _
  simpa [constantClock, Function.comp_def] using hs.div_const (N*lam)

/-- Actual improper integral of the diagonal kink flux along the decaying
constant residual. Positivity of the derivative supplies integrability. -/
theorem constant_flux_infinite {N lam : ℝ} (hN : 0 < N) (hl : 0 < lam) :
    (∫ t : ℝ in Ioi 0, constantFaceFlux (constantResidual N lam t) (constantClock N lam t)) =
      (1/(N*lam))^2/8 := by
  have hd (t : ℝ) : HasDerivAt (fun x => constantClock N lam x ^ 2/8)
      (constantFaceFlux (constantResidual N lam t) (constantClock N lam t)) t := by
    convert (((constantClock_deriv hN hl t).pow 2).div_const 8) using 1
    dsimp [constantFaceFlux]
    ring
  have hp (x : ℝ) (hx : x ∈ Ioi 0) : 0 ≤ constantFaceFlux (constantResidual N lam x) (constantClock N lam x) := by
    have hq := constantClock_nonneg hN hl hx.le
    unfold constantFaceFlux constantResidual
    positivity
  have hlim := ((constantClock_tendsto (N := N) hl).pow 2).div_const 8
  have h := integral_Ioi_of_hasDerivAt_of_nonneg (hd 0).continuousAt.continuousWithinAt
    (fun x _ => hd x) hp hlim
  simpa [constantClock] using h

theorem constant_coefficient_integral {N lam : ℝ} (hN : 0 < N) (hl : 0 < lam) (rate b : ℝ) :
    rate^2*b*N/(2*Real.pi)*(2*N)*
      (∫ t : ℝ in Ioi 0, projectedFace (-(constantResidual N lam t)/2) (constantResidual N lam t)
        (moment (constantClock N lam t/2) (constantClock N lam t/2) (1/2) 0)
        (moment (constantClock N lam t/2) (constantClock N lam t/2) (1/2) 1)) = constantCoeff rate b lam := by
  have hi := setIntegral_congr_fun (μ := volume) measurableSet_Ioi (fun t (ht : t ∈ Ioi (0:ℝ)) =>
    constant_projection (s := constantResidual N lam t) (constantClock_nonneg hN hl ht.le))
  rw [hi, constant_flux_infinite hN hl, ← constant_clock_integral]
  exact constant_face_sum N rate b lam hN hl

/-- The density integral in 'occurrence_limit' is exactly the actual weighted
gate-moment change for every physical tube thickness e≥0. -/
theorem densityMoment_integral {ρ : ℝ → ℝ} (hc : Continuous ρ)
    {e L R : ℝ} (he : 0 ≤ e) (hL : 0 ≤ L) (hR : 0 ≤ R) (g : ℝ) (p : ℕ) :
    (∫ z : ℝ, ρ z*(contactGate (L*e) (R*e) g z^(p+1)-initialGate z^(p+1))) =
      densityMoment ρ L R g p e := by
  let a := (Icc (-(L*e)) 0).indicator (fun z : ℝ => ρ z*g^(p+1))
  let b := (Ioc 0 (R*e)).indicator (fun z : ℝ => ρ z*(g^(p+1)-1))
  have eq : (fun z => ρ z*(contactGate (L*e) (R*e) g z^(p+1)-initialGate z^(p+1))) =
      fun z => a z+b z := by
    funext z
    by_cases hz : z ≤ 0
    · have hn : ¬ 0 < z := not_lt.mpr hz
      by_cases hl : -(L*e) ≤ z <;> simp [a,b,contactGate,initialGate,Set.mem_Icc,Set.mem_Ioc,hz,hn,hl]
    · have hp : 0 < z := lt_of_not_ge hz
      by_cases hr : z ≤ R*e <;> simp [a,b,contactGate,initialGate,Set.mem_Icc,Set.mem_Ioc,hz,hp,hr]
  have ia : Integrable a :=
    (hc.mul continuous_const).integrableOn_Icc.integrable_indicator measurableSet_Icc
  have ib : Integrable b :=
    (hc.mul continuous_const).integrableOn_Ioc.integrable_indicator measurableSet_Ioc
  have left : -(L*e) ≤ 0 := neg_nonpos.mpr (mul_nonneg hL he)
  rw [eq, integral_add ia ib]
  dsimp [a,b]
  rw [integral_indicator measurableSet_Icc, integral_indicator measurableSet_Ioc,
      integral_Icc_eq_integral_Ioc, integral_mul_const, integral_mul_const,
      ← intervalIntegral.integral_of_le left, ← intervalIntegral.integral_of_le (mul_nonneg hR he)]
  unfold densityMoment
  rw [neg_mul, intervalIntegral.integral_symm (a := 0) (b := -(L*e))]
  simp [mul_comm]

/-- An actual incoming crossing label is determined by the integrated
velocity, even when the velocity varies in time. -/
theorem through_positive_label {A : ℝ → ℝ} (hm : StrictMono A) (h t : ℝ) :
    crossPlus (A t) (-(A h)) = phaseGate 0 1 h t := by
  by_cases ht : t < h
  · simp [crossPlus, phaseGate, ht, not_le.mpr (hm ht)]
  · simp [crossPlus, phaseGate, ht, hm.monotone (le_of_not_gt ht)]

theorem through_negative_label {B : ℝ → ℝ} (hm : StrictMono B) (h t : ℝ) :
    crossMinus (B t) (B h) = phaseGate 1 0 h t := by
  simp [crossMinus, phaseGate, hm.lt_iff_lt]

/-- All of the labels in a reached strip have a hitting time. Its uniqueness
on the interval follows from strict monotonicity of accumulated transport. -/
theorem strip_hit_exists {F : ℝ → ℝ} {t z : ℝ} (ht : 0 ≤ t) (hm : StrictMono F)
    (hc : ContinuousOn F (Icc 0 t)) (h0 : F 0 = 0) (hz : z ∈ Icc 0 (F t)) :
    ∃! h, h ∈ Icc 0 t ∧ F h = z := by
  obtain ⟨h, hh, he⟩ := intermediate_value_Icc ht hc (h0 ▸ hz)
  exact ⟨h, ⟨hh,he⟩, fun x hx => hm.injective (hx.2.trans he.symm)⟩

def transitBack (A B : ℝ → ℝ) (h t : ℝ) : ℝ :=
  if t<h then B h-B t else A h-A t

theorem transitBack_solves_on {A B : ℝ → ℝ} {l r h t : ℝ}
    {S : Set ℝ} (hh : h ∈ S) (hpos : t ∈ S)
    (ha : StrictMonoOn A S) (hb : StrictMonoOn B S)
    (hA : HasDerivAt A l t) (hB : HasDerivAt B r t) (ht : t ≠ h) :
    SolvesAt (-l) (-r) (transitBack A B h) (phaseGate 1 0 h) t := by
  rcases lt_or_gt_of_ne ht with hn | hp
  · refine ⟨?_, ?_⟩
    · simpa [transitBack, phaseGate, hn] using gate_pos (sub_pos.mpr (hb hpos hh hn))
    · simp only [phaseGate, ite_eq_left hn, normalVelocity, sub_self, zero_mul, one_mul, zero_add]
      apply (hB.const_sub (B h)).congr_of_eventuallyEq
      filter_upwards [gt_mem_nhds hn] with x hx
      simp [transitBack,hx]
  · refine ⟨?_, ?_⟩
    · simpa [transitBack, phaseGate, hp.not_gt] using gate_neg (sub_neg.mpr (ha hh hpos hp))
    · simp only [phaseGate, ite_eq_right hp.not_gt, normalVelocity, sub_zero, one_mul, zero_mul, add_zero]
      apply (hA.const_sub (A h)).congr_of_eventuallyEq
      filter_upwards [lt_mem_nhds hp] with x hx
      simp [transitBack,hx.not_gt]

theorem transitBack_solves {A B : ℝ → ℝ} {l r h t : ℝ}
    (ha : StrictMono A) (hb : StrictMono B)
    (hA : HasDerivAt A l t) (hB : HasDerivAt B r t) (ht : t ≠ h) :
    SolvesAt (-l) (-r) (transitBack A B h) (phaseGate 1 0 h) t :=
  transitBack_solves_on (S := Set.univ) (Set.mem_univ _) (Set.mem_univ _)
    (ha.strictMonoOn Set.univ) (hb.strictMonoOn Set.univ) hA hB ht

theorem phasePath_ac (l r h a b : ℝ) : AbsolutelyContinuousOnInterval (phasePath l r h) a b := by
  have hsub : LipschitzWith 1 (fun x : ℝ => x-h) := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    simp [Real.dist_eq]
  have hm := (lipschitzWith_smul (β := ℝ) l).comp (hsub.min_const 0)
  have hp := (lipschitzWith_smul (β := ℝ) r).comp (hsub.max_const 0)
  exact (hm.add hp).lipschitzOnWith.absolutelyContinuousOnInterval

/-- The pointwise-away-from-contact formulation implies the full integral
equation on every compact time interval for an absolutely continuous path. -/
theorem path_integral {z gate : ℝ → ℝ} {l r a b : ℝ}
    (hc : AbsolutelyContinuousOnInterval z a b) (he : ∀ᵐ t : ℝ, SolvesAt l r z gate t) :
    (∫ t in a..b, normalVelocity l r (gate t)) = z b-z a := by
  rw [← hc.integral_deriv_eq_sub]
  apply intervalIntegral.integral_congr_ae
  filter_upwards [he] with t ht _
  exact ht.2.deriv.symm

theorem sliding_integral (l r h a b : ℝ) (hl : 0 < l) (hr : r < 0) :
    (∫ t in a..b, normalVelocity l r (phaseGate 0 (slideGate l r) h t)) =
        phasePath l 0 h b-phasePath l 0 h a ∧
    (∫ t in a..b, normalVelocity l r (phaseGate 1 (slideGate l r) h t)) =
        phasePath r 0 h b-phasePath r 0 h a := by
  have he := sliding_ae l r h hl hr
  exact ⟨path_integral (phasePath_ac _ _ _ _ _) (he.mono fun _ h => h.1),
         path_integral (phasePath_ac _ _ _ _ _) (he.mono fun _ h => h.2)⟩

def repelPrimitive (L R : ℝ → ℝ) (z t : ℝ) : ℝ := if z ≤ 0 then z-L t else z+R t

theorem repelPrimitive_solves {l r : ℝ} {L R : ℝ → ℝ} {z t : ℝ}
    (hL : HasDerivAt L l t) (hR : HasDerivAt R (-r) t) (hLp : 0 ≤ L t) (hRp : 0 ≤ R t) :
    SolvesAt (-l) (-r) (repelPrimitive L R z) (fun _ => initialGate z) t := by
  by_cases hz : z ≤ 0
  · have hneg := not_lt.mpr hz
    have hzL : z-L t ≤ 0 := by linarith
    refine ⟨?_, ?_⟩
    · simp only [repelPrimitive, ite_eq_left hz, initialGate, ite_eq_right hneg]
      exact ⟨le_rfl, zero_le_one, fun _ => rfl, fun h => False.elim (not_lt.mpr hzL h)⟩
    · change HasDerivAt (fun x => repelPrimitive L R z x) _ t
      simpa [repelPrimitive, initialGate, hz, hneg, normalVelocity] using hL.const_sub z
  · have hp := lt_of_not_ge hz
    refine ⟨?_, ?_⟩
    · simpa [repelPrimitive, initialGate, hz, hp] using gate_pos (add_pos_of_pos_of_nonneg hp hRp)
    · change HasDerivAt (fun x => repelPrimitive L R z x) _ t
      simpa [repelPrimitive, initialGate, hz, hp, normalVelocity] using hR.const_add z

theorem normalVelocity_residual (u s g : ℝ) :
    normalVelocity u (u+s) g = u+s*g := by unfold normalVelocity; ring

theorem normalVelocity_mirror (u s g : ℝ) :
    normalVelocity (-u) (-(u+s)) g = -(u+s*g) := by unfold normalVelocity; ring

/-- The physical normal integral itself, taken in the genuine sampling
density and divided by positive tube thickness, has the cubic coefficient. -/
theorem physical_occurrence_limit {ρ : ℝ → ℝ} (hc : Continuous ρ)
    {L R rate : ℝ} (hL : 0 ≤ L) (hR : 0 ≤ R) (hr : 0 ≤ rate) (a g : ℝ) (p : ℕ) :
    Tendsto (fun e => (rate*a^2/e)*
      (∫ z : ℝ, ρ z*(contactGate ((rate*|a| *L)*e) ((rate*|a| *R)*e) g z^(p+1)-initialGate z^(p+1))))
      (𝓝[>] 0) (𝓝 (ρ 0*rate^2*|a|^3*moment L R g p)) := by
  let F := fun e => rate*a^2*densityMoment ρ (rate*|a| *L) (rate*|a| *R) g p e
  have hd : HasDerivAt F (ρ 0*rate^2*|a|^3*moment L R g p) 0 := cubic_occurrence hc hL hR hr a g p
  have h0 : F 0 = 0 := by simp [F,densityMoment]
  have ht : 𝓝[>] (0:ℝ) ≤ 𝓝[≠] 0 := nhdsWithin_mono _ (fun _ (hx : 0 < _) =>
    Set.mem_compl_singleton_iff.mpr hx.ne')
  apply (hd.tendsto_slope.mono_left ht).congr'
  filter_upwards [self_mem_nhdsWithin] with e (he : 0 < e)
  have hn := mul_nonneg hr (abs_nonneg a)
  rw [densityMoment_integral hc he.le (mul_nonneg hn hL) (mul_nonneg hn hR), slope_def_field, h0]
  simp [F,div_eq_mul_inv]
  ring

/-- The ReLU Clarke graph is monotone, including the whole vertical interval
over zero. -/
theorem gate_order {x y g h : ℝ} (hx : GateAt x g) (hy : GateAt y h) (hxy : x < y) : g ≤ h := by
  by_cases hn : x < 0
  · rw [hx.2.2.1 hn]
    exact hy.1
  · rw [hy.2.2.2 (lt_of_le_of_lt (le_of_not_gt hn) hxy)]
    exact hx.2.1

theorem inward_dissipation {l r x y g h : ℝ} (hr : r ≤ l)
    (hx : GateAt x g) (hy : GateAt y h) :
    (x-y)*(normalVelocity l r g-normalVelocity l r h) ≤ 0 := by
  have hmono : 0 ≤ (x-y)*(g-h) := by
    rcases lt_trichotomy x y with hb | he | ha
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hb.le) (sub_nonpos.mpr (gate_order hx hy hb))
    · simp [he]
    · exact mul_nonneg (sub_nonneg.mpr ha.le) (sub_nonneg.mpr (gate_order hy hx ha))
  calc
    _ = ((x-y)*(g-h))*(r-l) := by unfold normalVelocity; ring
    _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hmono (sub_nonpos.mpr hr)

/-- On any time interval with nonincreasing velocity across the face, every
pair of absolutely continuous Clarke solutions contracts. The coefficients
can vary in time and the selections at zero can be arbitrary. -/
theorem inward_contraction {a b : ℝ} (hab : a ≤ b) {X Y G H l r : ℝ → ℝ}
    (hX : AbsolutelyContinuousOnInterval X a b) (hY : AbsolutelyContinuousOnInterval Y a b)
    (he : ∀ᵐ t ∂volume.restrict (Ioc a b), r t ≤ l t ∧ SolvesAt (l t) (r t) X G t ∧ SolvesAt (l t) (r t) Y H t) :
    (X b-Y b)^2 ≤ (X a-Y a)^2 := by
  let Z := fun t => (X t-Y t)*(X t-Y t)
  have hZ : AbsolutelyContinuousOnInterval Z a b := (hX.fun_sub hY).fun_mul (hX.fun_sub hY)
  have hi : (∫ t in a..b, deriv Z t) ≤ 0 := by
    rw [intervalIntegral.integral_of_le hab]
    apply integral_nonpos_of_ae
    filter_upwards [he] with t ht
    have hd := ht.2.1.2.sub ht.2.2.2
    have hder : HasDerivAt Z
        ((normalVelocity (l t) (r t) (G t)-normalVelocity (l t) (r t) (H t))*(X t-Y t) +
        (X t-Y t)*(normalVelocity (l t) (r t) (G t)-normalVelocity (l t) (r t) (H t))) t := hd.mul hd
    rw [hder.deriv]
    have hn := inward_dissipation ht.1 ht.2.1.1 ht.2.2.1
    rw [mul_comm (normalVelocity (l t) (r t) (G t)-normalVelocity (l t) (r t) (H t))]
    exact add_nonpos hn hn
  rw [hZ.integral_deriv_eq_sub] at hi
  simpa [Z,pow_two] using sub_nonpos.mp hi

theorem inward_unique {a b : ℝ} (hab : a ≤ b) {X Y G H l r : ℝ → ℝ}
    (hX : AbsolutelyContinuousOnInterval X a b) (hY : AbsolutelyContinuousOnInterval Y a b)
    (he : ∀ᵐ t ∂volume.restrict (Ioc a b), r t ≤ l t ∧ SolvesAt (l t) (r t) X G t ∧ SolvesAt (l t) (r t) Y H t)
    (h0 : X a = Y a) : X b = Y b := by
  have h := inward_contraction hab hX hY he
  rw [h0, sub_self] at h
  nlinarith [sq_nonneg (X b-Y b)]

/-- Local versions for one sign-stable window of a piecewise flow. -/
theorem through_positive_label_on {A : ℝ → ℝ} {S : Set ℝ} {h t : ℝ}
    (hm : StrictMonoOn A S) (hh : h ∈ S) (htm : t ∈ S) :
    crossPlus (A t) (-(A h)) = phaseGate 0 1 h t := by
  by_cases ht : t < h
  · simp [crossPlus, phaseGate, ht, not_le.mpr (hm htm hh ht)]
  · simp [crossPlus, phaseGate, ht, hm.monotoneOn hh htm (le_of_not_gt ht)]

theorem through_negative_label_on {B : ℝ → ℝ} {S : Set ℝ} {h t : ℝ}
    (hm : StrictMonoOn B S) (hh : h ∈ S) (htm : t ∈ S) :
    crossMinus (B t) (B h) = phaseGate 1 0 h t := by
  by_cases ht : t < h
  · simp [crossMinus, phaseGate, ht, hm htm hh ht]
  · simp [crossMinus, phaseGate, ht, not_lt.mpr (hm.monotoneOn hh htm (le_of_not_gt ht))]

theorem strip_hit_exists_on {F : ℝ → ℝ} {t z : ℝ} (ht : 0 ≤ t)
    (hm : StrictMonoOn F (Icc 0 t)) (hc : ContinuousOn F (Icc 0 t))
    (h0 : F 0 = 0) (hz : z ∈ Icc 0 (F t)) :
    ∃! h, h ∈ Icc 0 t ∧ F h = z := by
  obtain ⟨h, hh, he⟩ := intermediate_value_Icc ht hc (h0 ▸ hz)
  exact ⟨h, ⟨hh,he⟩, fun x hx => hm.injOn hx.1 hh (hx.2.trans he.symm)⟩

end CircleKink
