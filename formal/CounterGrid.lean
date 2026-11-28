import CounterModel

/-! The actual normalized network on the three training nodes. -/
noncomputable section
open scoped BigOperators
namespace CircleFiniteWidth.CounterGrid
open ActivationBands CounterModel CounterGeometry CounterExpectation CounterFlow

def gridOutput {b : ℕ} (a : Neuron b → ℝ) (w : Neuron b → ℝ × ℝ) (i : Fin 3) : ℝ :=
  (∑ n, a n * sigma (dot (w n) (node i))) / rootWidth b

private theorem off_node {b k : ℕ} {s : Seed b} {τ : ℝ} (hb : 8 ≤ b)
    (hs : s ∈ box (Pair b) (bandCenter k)) (hp : 0 < τ) (hτ : τ ≤ 2)
    (hδ : bandHeight k ≤ 1/100) (v : Fin 3 → ℝ) (hv : ∀ i, 0 ≤ v i ∧ v i ≤ endClock s k τ i)
    (n : Neuron b) (i : Fin 3) (hi : n.1.1 ≠ i) : dot (weight s k τ v n) (node i) < -1 := by
  exact other_projection_neg hi (by linarith [thousand_le_center k] : 10 ≤ bandCenter k)
    (by linarith [positions_in_band hb hs hp hτ hδ v hv n])
    (by linarith [(sample_bounds hs n.1).2.2])

theorem signal_node {b k : ℕ} {s : Seed b} {τ : ℝ} (hb : 8 ≤ b)
    (hs : s ∈ box (Pair b) (bandCenter k)) (hp : 0 < τ) (hτ : τ ≤ 2)
    (hδ : bandHeight k ≤ 1/100) (v : Fin 3 → ℝ) (hv : ∀ i, 0 ≤ v i ∧ v i ≤ endClock s k τ i)
    (n : Neuron b) (i : Fin 3) :
    sigma (dot (weight s k τ v n) (node i)) =
      if n.1.1 = i then signal τ (bandHeight k) (baseA s n) (offset s (bandCenter k) n.1)
        (v n.1.1) else 0 := by
  by_cases hi : n.1.1 = i
  · subst i
    rw [ite_eq_left rfl, weight, at_own_node,
      sigma_eq_band (by linarith [positions_in_band hb hs hp hτ hδ v hv n] :
        |position s k τ v n - bandCenter k| ≤ 2)]
    unfold position signal offset
    ring
  · rw [ite_eq_right hi]
    exact sigma_eq_zero (off_node hb hs hp hτ hδ v hv n i hi)

theorem deriv_node {b k : ℕ} {s : Seed b} {τ : ℝ} (hb : 8 ≤ b)
    (hs : s ∈ box (Pair b) (bandCenter k)) (hp : 0 < τ) (hτ : τ ≤ 2)
    (hδ : bandHeight k ≤ 1/100) (v : Fin 3 → ℝ) (hv : ∀ i, 0 ≤ v i ∧ v i ≤ endClock s k τ i)
    (n : Neuron b) (i : Fin 3) :
    deriv sigma (dot (weight s k τ v n) (node i)) =
      if n.1.1 = i then (bandHeight k)^3 else 0 := by
  by_cases hi : n.1.1 = i
  · subst i
    rw [ite_eq_left rfl, weight, at_own_node]
    exact deriv_sigma_band (by linarith [positions_in_band hb hs hp hτ hδ v hv n])
  · rw [ite_eq_right hi]
    exact deriv_sigma_zero (off_node hb hs hp hτ hδ v hv n i hi)

theorem gridOutput_eq {b k : ℕ} {s : Seed b} {τ : ℝ} (hb : 8 ≤ b)
    (hs : s ∈ box (Pair b) (bandCenter k)) (hp : 0 < τ) (hτ : τ ≤ 2)
    (hδ : bandHeight k ≤ 1/100) (v : Fin 3 → ℝ) (hv : ∀ i, 0 ≤ v i ∧ v i ≤ endClock s k τ i)
    (i : Fin 3) :
    gridOutput (readout s k τ v) (weight s k τ v) i =
      (2*(b:ℝ)/rootWidth b) * groupQ s k τ i * v i * factor τ (bandHeight k) (v i) := by
  classical
  unfold gridOutput
  simp_rw [signal_node hb hs hp hτ hδ v hv, mul_ite, mul_zero]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, readout, baseA, signRead, Bool.false_eq_true,
    ↓reduceIte]
  simp_rw [← ite_add_zero, ← Finset.ite_sum_zero]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have h := group_output (by omega : 0<b) hp.le (height_pos k).ne'
    (v := v i) (fun j => s ((i,j),0)) (fun j => offset s (bandCenter k) (i,j))
  convert congrArg (fun x : ℝ => x / rootWidth b) h using 1
  · congr 1
    apply Finset.sum_congr rfl
    intro j _
    ring
  · unfold groupQ
    ring

end CircleFiniteWidth.CounterGrid
