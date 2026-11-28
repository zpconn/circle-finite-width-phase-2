import Counterexample

/-! A measurable zero extension of the actual paired endpoint on the disjoint rare boxes.
No endpoint is required to exist away from these boxes. -/
noncomputable section
open Real Filter MeasureTheory Set
open scoped Topology BigOperators ENNReal
namespace CircleFiniteWidth.CounterMeasurable
open CounterGeometry CounterModel CounterFlow CounterExpectation ActivationBands Counterexample

/-- Continuous radical expression on the positive-coercivity domain. -/
def radical (τ δ κ q : ℝ) : ℝ :=
  (κ/q)/√((1+√(1+4*(τ*δ^2)*(κ/q)^2))/2)

theorem endV_eq_radical {τ δ κ q : ℝ} (ht : 0≤τ) (hk : 0≤κ) (hq : 0<q) :
    endV τ δ κ q = radical τ δ κ q := by
  let v := endV τ δ κ q;let C := factor τ δ v;let p := τ*δ^2;let x := κ/q
  obtain ⟨_,root⟩ := endV_spec (δ:=δ) ht hk hq
  have ce : 1≤C := factor_ge_one ht
  have cp : C≠0 := by linarith
  have r : v*C=x := (eq_div_iff hq.ne').2 (by change (endV τ δ κ q * factor τ δ (endV τ δ κ q)) * q = κ;linear_combination root)
  have cs : C^2=1+p*v^2 := factor_sq ht
  have eq : (2*C^2-1)^2=1+4*p*x^2 := by rw [←r];linear_combination 4*C^2*cs
  have sqr : √(1+4*p*x^2)=2*C^2-1 := by rw [←eq,Real.sqrt_sq (by nlinarith [sq_nonneg (C-1)])]
  change v=x/√((1+√(1+4*p*x^2))/2)
  rw [sqr,show (1+(2*C^2-1))/2=C^2 by ring,Real.sqrt_sq (by linarith : 0≤C)]
  exact (eq_div_iff cp).2 r

private def explicitV {b : ℕ} (s : Seed b) (k : ℕ) (τ : ℝ) (i : Fin 3) :=
  radical τ (bandHeight k) (kick b i) (groupQ s k τ i)

private def explicitY {b : ℕ} (s : Seed b) (k : ℕ) (τ : ℝ) :=
  population sigma (rootWidth b)⁻¹ (readout s k τ (explicitV s k τ)) (weight s k τ (explicitV s k τ))

private theorem explicitY_measurable (b k : ℕ) (τ : ℝ) :
    Measurable (fun s : Seed b => explicitY s k τ) := by
  classical
  have hv (i : Fin 3) : Measurable (fun s : Seed b => explicitV s k τ i) := by
    unfold explicitV radical groupQ avgQ offset;fun_prop
  have ha (n : Neuron b) : Measurable (fun s : Seed b => baseA s n) := by
    unfold baseA signRead;split <;> fun_prop
  have hw (n : Neuron b) : Measurable (fun s : Seed b => weight s k τ (explicitV s k τ) n) := by
    unfold weight frame position shift factor offset;fun_prop
  have hr (n : Neuron b) : Measurable (fun s : Seed b => readout s k τ (explicitV s k τ) n) := by
    unfold readout amp factor offset;fun_prop
  simp_rw [explicitY,population_eq_sum sigma (sigma_smooth (n:=1)).continuous]
  have hc := (circleFeature_continuous (sigma_smooth (n:=1)).continuous).measurable
  fun_prop

private theorem height_small (k : ℕ) : bandHeight k≤1/100 := by
  apply (height_le_inv_fourth k).trans
  have h : 100 ≤ (bandCenter k)^4 := by nlinarith [thousand_le_center k, sq_nonneg (bandCenter k - 1),sq_nonneg ((bandCenter k)^2-1)]
  rw [inv_eq_one_div];exact one_div_le_one_div_of_le (by norm_num) h

private theorem explicitY_eq {b k : ℕ} {s : Seed b} {τ : ℝ} (hb : 8≤b)
    (hs : s∈box (Pair b) (bandCenter k)) (hp : 0<τ) (hτ : τ≤2) : explicitY s k τ=endY s k τ := by
  have clocks : explicitV s k τ=endClock s k τ := by
    funext i
    have qq := (abs_le.mp (group_bounds hb hs hp hτ (height_small k) i)).1
    have hd2 := (sq_le_sq₀ (height_pos k).le (by norm_num : (0:ℝ)≤1/100)).2 (height_small k)
    exact (endV_eq_radical hp.le ((minKick_pos (by omega : 0<b)).le.trans (kick_range hb i).1) (by nlinarith)).symm
  simp [explicitY,endY,endRead,clocks]

open scoped Classical in
def extension (b K : ℕ) (s : Seed b) : ℝ := ∑' k : ℕ, (box (Pair b) (bandCenter k)).indicator
  (fun s => if K≤k then explicitY s k (1/2)-explicitY s k 2 else 0) s

theorem extension_measurable (b K : ℕ) : Measurable (extension b K) := by
  classical
  unfold extension
  apply Measurable.tsum
  intro k
  apply Measurable.indicator _ (measurableSet_box _ _)
  by_cases h : K≤k
  · simpa only [ite_eq_left h,Pi.sub_def] using (explicitY_measurable b k (1/2)).sub (explicitY_measurable b k 2)
  · simp [h]

private theorem different_box {b k j : ℕ} (hb : 0<b) (hne : j≠k) {s : Seed b}
    (h : s∈box (Pair b) (bandCenter k)) : s∉box (Pair b) (bandCenter j) := by
  intro h'
  let p : Pair b := (0,⟨0,hb⟩)
  have f := abs_le.mp ((mem_box_iff.mp h) (p,1));have g := abs_le.mp ((mem_box_iff.mp h') (p,1))
  simp only [CounterExpectation.center,ite_true] at f g
  rcases lt_or_gt_of_ne hne with l|l
  · linarith [center_gap l,f.1,f.2,g.1,g.2]
  · linarith [center_gap l,f.1,f.2,g.1,g.2]

theorem extension_on_box {b K k : ℕ} (hb : 8≤b) (hk : K≤k) {s : Seed b}
    (hs : s∈box (Pair b) (bandCenter k)) : extension b K s=endY s k (1/2)-endY s k 2 := by
  classical
  rw [extension,tsum_eq_single k]
  · rw [Set.indicator_of_mem hs,ite_eq_left hk,explicitY_eq hb hs (by norm_num : (0:ℝ)<1/2) (by norm_num),
      explicitY_eq hb hs (by norm_num : (0:ℝ)<2) (by norm_num)]
  · intro j hj;exact Set.indicator_of_notMem (different_box (by omega) hj hs) _

theorem extension_off_boxes {b K : ℕ} {s : Seed b} (h : ∀ k, K≤k → s∉box (Pair b) (bandCenter k)) :
    extension b K s=0 := by
  classical
  unfold extension
  calc
    _ = ∑' _k : ℕ, (0:ℝ) := by
      apply tsum_congr
      intro k
      by_cases hk : K≤k
      · exact Set.indicator_of_notMem (h k hk) _
      · simp [hk]
    _ = 0 := tsum_zero

theorem measurable_nonintegrable_extension {b : ℕ} (hb : 8≤b) (K : ℕ) :
    Measurable (extension b K) ∧ (∫⁻ s, ENNReal.ofReal (extension b K s) ∂gaussianLaw (Pair b))=⊤ ∧
      ¬ Integrable (extension b K) (gaussianLaw (Pair b)) := by
  have agree : ∀ᶠ k in atTop, ∀ s∈box (Pair b) (bandCenter k), extension b K s=endY s k (1/2)-endY s k 2 := by
    filter_upwards [eventually_ge_atTop K] with k hk s hs using extension_on_box hb hk hs
  exact ⟨extension_measurable b K,endpoint_positive_infinite hb _ agree,endpoint_not_integrable hb _ agree⟩

end CircleFiniteWidth.CounterMeasurable
