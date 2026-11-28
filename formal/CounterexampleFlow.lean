import Counterexample
import CounterUniqueness

/-! A signed endpoint defined by the physical gradient flows on the three-node
training problem has infinite Gaussian positive-part integral. The argument
also applies to any extension of the endpoint away from convergent trajectories. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology ENNReal
namespace CircleFiniteWidth.Counterexample
open ActivationBands CounterGeometry CounterModel CounterTraining CounterExpectation

def pairedReadout {b : ℕ} (A₁ A₂ : ℝ → Neuron b → ℝ)
    (W₁ W₂ : ℝ → Neuron b → ℝ × ℝ) (t : ℝ) : ℝ :=
  population sigma (rootWidth b)⁻¹ (A₁ t) (W₁ t) -
  population sigma (rootWidth b)⁻¹ (A₂ t) (W₂ t)

/-- An endpoint assignment respects every convergent signed population
readout of the actual slow and fast gradient solutions from the same seed. -/
def AgreesWithFlows {b : ℕ} (F : Seed b → ℝ) : Prop :=
  ∀ s A₁ A₂ W₁ W₂ v, Solves s (1/2) A₁ W₁ → Solves s 2 A₂ W₂ →
    Tendsto (pairedReadout A₁ A₂ W₁ W₂) atTop (𝓝 v) → F s = v

theorem height_le_hundredth (k : ℕ) : bandHeight k ≤ 1/100 := by
  have h : (100:ℝ) ≤ (bandCenter k)^4 := calc
    (100:ℝ) ≤ (1000:ℝ)^4 := by norm_num
    _ ≤ (bandCenter k)^4 := pow_le_pow_left₀ (by norm_num) (thousand_le_center k) 4
  rw [one_div]
  exact (height_le_inv_fourth k).trans (inv_anti₀ (by norm_num) h)

/-- Under the mirrored Gaussian law, at all widths 6b with b ≥ 8, the
physical paired endpoint cannot have an integrable first moment. -/
theorem actual_endpoint_infinite {b : ℕ} (hb : 8 ≤ b) (F : Seed b → ℝ)
    (hF : AgreesWithFlows F) :
    (∫⁻ s, ENNReal.ofReal (F s) ∂gaussianLaw (Pair b)) = ⊤ ∧
    ¬ Integrable F (gaussianLaw (Pair b)) := by
  have agree : ∀ k (s : Seed b), s ∈ box (Pair b) (bandCenter k) →
      F s = endY s k (1/2) - endY s k 2 := by
    intro k s hs
    have hδ := height_le_hundredth k
    obtain ⟨A₁,W₁,H₁,_⟩ := trains_on_box hb hs (by norm_num : (0:ℝ) < 1/2) (by norm_num) hδ
    obtain ⟨A₂,W₂,H₂,_⟩ := trains_on_box hb hs (by norm_num : (0:ℝ) < 2) (by norm_num) hδ
    exact hF s A₁ A₂ W₁ W₂ _ H₁ H₂
      ((actual_population_limit hb hs (by norm_num) (by norm_num) hδ H₁).sub
        (actual_population_limit hb hs (by norm_num) (by norm_num) hδ H₂))
  exact ⟨endpoint_positive_infinite hb F (Eventually.of_forall agree),
    endpoint_not_integrable hb F (Eventually.of_forall agree)⟩

end CircleFiniteWidth.Counterexample
