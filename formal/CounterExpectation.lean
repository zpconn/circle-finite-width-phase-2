import Mathlib

/-! Gaussian probabilities for the rare training events in the smooth endpoint example. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace CircleFiniteWidth.CounterExpectation

/-- One independent Gaussian triple per mirrored pair. Hidden coordinates are parallel and
perpendicular to that pair's assigned grid direction; the second neuron negates its readout. -/
abbrev Sample (P : Type*) := P × Fin 3 → ℝ

noncomputable def gaussianLaw (P : Type*) [Fintype P] : Measure (Sample P) :=
  Measure.pi fun _ => gaussianReal 0 1

def center (R : ℝ) (j : Fin 3) : ℝ := if j = 1 then R else 0

def box (P : Type*) (R : ℝ) : Set (Sample P) :=
  Set.univ.pi (fun j => Icc (center R j.2 - 1/40) (center R j.2 + 1/40))

theorem mem_box_iff {P : Type*} {R : ℝ} {w : Sample P} :
    w ∈ box P R ↔ ∀ j, |w j - center R j.2| ≤ 1/40 := by
  simp only [box, Set.mem_univ_pi, Set.mem_Icc, abs_le]
  constructor <;> intro h j <;> specialize h j <;> constructor <;> linarith [h.1,h.2]

theorem measurableSet_box (P : Type*) [Fintype P] (R : ℝ) : MeasurableSet (box P R) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Icc

noncomputable def massFactor : ℝ := (1/20) * (Real.sqrt (2*Real.pi))⁻¹

theorem massFactor_pos : 0 < massFactor := by unfold massFactor; positivity

private theorem interval_mass {c R : ℝ} (hR : 1 ≤ R) (hc : |c| ≤ R) :
    ENNReal.ofReal (massFactor * Real.exp (-2 * R^2)) ≤
      gaussianReal 0 1 (Icc (c - 1/40) (c + 1/40)) := by
  let q := (Real.sqrt (2*Real.pi))⁻¹ * Real.exp (-2 * R^2)
  have hq : 0 ≤ q := by dsimp [q]; positivity
  rw [gaussianReal_apply 0 (by norm_num : (1:NNReal) ≠ 0)]
  calc
    ENNReal.ofReal (massFactor * Real.exp (-2*R^2)) =
        ENNReal.ofReal q * volume (Icc (c-1/40) (c+1/40)) := by
      rw [Real.volume_Icc, ← ENNReal.ofReal_mul hq]
      congr 1
      dsimp [q,massFactor]
      ring
    _ = ∫⁻ _ in Icc (c-1/40) (c+1/40), ENNReal.ofReal q := (setLIntegral_const _ _).symm
    _ ≤ _ := by
      apply setLIntegral_mono' measurableSet_Icc
      intro x hx
      apply ENNReal.ofReal_le_ofReal
      simp only [gaussianPDFReal,NNReal.coe_one, mul_one,sub_zero]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.exp_le_exp.mpr
      have hc' := abs_le.mp hc
      obtain ⟨hl,hu⟩ := hx
      have hv : |x| ≤ 2*R := abs_le.mpr ⟨by linarith [hc'.1], by linarith [hc'.2]⟩
      have := sq_le_sq' (abs_le.mp hv).1 (abs_le.mp hv).2
      nlinarith

/-- Explicit lower bound for the independent Gaussian mirrored training event. -/
theorem box_probability (P : Type*) [Fintype P] {R : ℝ} (hR : 1 ≤ R) :
    ENNReal.ofReal (massFactor^(Fintype.card P*3) * Real.exp (-(2*(Fintype.card P*3:ℕ):ℝ)*R^2)) ≤
      gaussianLaw P (box P R) := by
  classical
  rw [gaussianLaw, box, Measure.pi_pi]
  let s := ENNReal.ofReal (massFactor * Real.exp (-2*R^2))
  have h (j : P × Fin 3) : s ≤ _ := interval_mass (c := center R j.2) hR
    (by
      have hpos : 0 ≤ R := by linarith
      unfold center
      split
      · simp [abs_of_nonneg hpos]
      · simpa using hpos)
  calc
    _ = ∏ _j : P × Fin 3, s := by
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, s]
      rw [← ENNReal.ofReal_pow (mul_nonneg massFactor_pos.le (Real.exp_pos _).le), mul_pow,
        ← Real.exp_nat_mul]
      congr 1
      congr 1
      congr 1
      push_cast
      ring
    _ ≤ _ := Finset.prod_le_prod fun j _ => h j

/-- For any specified pair the parallel coordinate separates boxes with distant centers. -/
theorem box_disjoint (P : Type*) [Nonempty P] {R S : ℝ} (h : 1/20 < |R-S|) :
    Disjoint (box P R) (box P S) := by
  classical
  apply Set.disjoint_left.mpr
  intro w hw hv
  let p : P := Classical.choice ‹Nonempty P›
  have hr := abs_le.mp (mem_box_iff.mp hw (p,1))
  have hs := abs_le.mp (mem_box_iff.mp hv (p,1))
  simp [center] at hr hs
  have : |R-S| ≤ 1/20 := abs_le.mpr ⟨by linarith [hr.1,hs.2], by linarith [hr.2,hs.1]⟩
  exact (not_lt_of_ge this) h

/-- Independently sampled coefficients give the isotropic Gaussian in *any*
orthonormal frame, including a different hidden-plane frame for every pair. -/
theorem gaussianLaw_map_basis (P : Type*) [Fintype P]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (b : OrthonormalBasis (P × Fin 3) ℝ E) :
    (gaussianLaw P).map (fun x => ∑ i, x i • b i) = stdGaussian E :=
  (stdGaussian_eq_map_pi_orthonormalBasis b).symm

private theorem grows_past_quadratic {R c a D : ℝ} (hR : 0 < R) (hc : 0 < c) (ha : 0 < a) :
    c*a*(R^2-D) ≤ (c/(Real.exp (-R^4)*R^2))*(a*Real.exp (-D*R^2)) := by
  calc
    c*a*(R^2-D) ≤ c*a * (Real.exp (R^4-D*R^2) / R^2) := by
      apply mul_le_mul_of_nonneg_left _ (mul_pos hc ha).le
      apply (le_div_iff₀ (sq_pos_of_pos hR)).mpr
      nlinarith [Real.add_one_le_exp (R^4-D*R^2)]
    _ = _ := by
      rw [Real.exp_sub, Real.exp_neg, neg_mul, Real.exp_neg]
      field_simp

/-- Restricted event values force an infinite positive-part expectation under the actual
product Gaussian law. No assumptions on the assignment outside the rare boxes are needed. -/
theorem positive_expectation_top (P : Type*) [Fintype P] (R : ℕ → ℝ)
    (hR : Tendsto R atTop atTop) (F : Sample P → ℝ) {c : ℝ} (hc : 0 < c)
    (hF : ∀ᶠ k in atTop, ∀ w ∈ box P (R k),
      c / (Real.exp (-(R k)^4) * (R k)^2) ≤ F w) :
    ∫⁻ w, ENNReal.ofReal (F w) ∂gaussianLaw P = ⊤ := by
  let a := massFactor^(Fintype.card P*3)
  let D : ℝ := 2*(Fintype.card P*3 : ℕ)
  have ha : 0 < a := pow_pos massFactor_pos _
  have hg : Tendsto (fun k => c*a*((R k)^2-D)) atTop atTop :=
    (((tendsto_pow_atTop (by norm_num : (2:ℕ) ≠ 0)).comp hR).atTop_add
      (tendsto_const_nhds (x := -D))).const_mul_atTop (mul_pos hc ha)
  apply top_unique
  apply le_of_tendsto_of_tendsto (ENNReal.tendsto_ofReal_atTop.comp hg) tendsto_const_nhds
  filter_upwards [hR.eventually_ge_atTop 1, hF] with k hk hFk
  let h := c / (Real.exp (-(R k)^4) * (R k)^2)
  have hh : 0 ≤ h := by dsimp [h]; positivity
  calc
    _ ≤ ENNReal.ofReal (h*(a*Real.exp (-D*(R k)^2))) :=
      ENNReal.ofReal_le_ofReal (grows_past_quadratic (D:=D) (by linarith : 0 < R k) hc ha)
    _ = ENNReal.ofReal h * ENNReal.ofReal (a*Real.exp (-D*(R k)^2)) := ENNReal.ofReal_mul hh
    _ ≤ ENNReal.ofReal h * gaussianLaw P (box P (R k)) :=
      mul_le_mul_right (box_probability P hk) _
    _ = ∫⁻ _ in box P (R k), ENNReal.ofReal h ∂gaussianLaw P := (setLIntegral_const _ _).symm
    _ ≤ ∫⁻ w in box P (R k), ENNReal.ofReal (F w) ∂gaussianLaw P :=
      setLIntegral_mono' (measurableSet_box _ _) fun w hw => ENNReal.ofReal_le_ofReal (hFk w hw)
    _ ≤ _ := setLIntegral_le_lintegral _ _

/-- The sequence of band centers used by the smooth activation. -/
theorem band_centers_tendsto : Tendsto (fun k : ℕ => (1000:ℝ)*10^k) atTop atTop :=
  (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 10)).const_mul_atTop (by norm_num)

theorem not_integrable_of_positive_expectation_top (P : Type*) [Fintype P]
    {F : Sample P → ℝ} (h : ∫⁻ w, ENNReal.ofReal (F w) ∂gaussianLaw P = ⊤) :
    ¬ Integrable F (gaussianLaw P) := by
  intro hi
  have hle := lintegral_mono (μ := gaussianLaw P) fun w => Real.ofReal_le_enorm (F w)
  exact (not_lt_of_ge (h ▸ hle)) hi.hasFiniteIntegral

end CircleFiniteWidth.CounterExpectation
