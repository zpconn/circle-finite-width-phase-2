import CounterLower
import CounterRadialDrop
import CounterPopulationGram

/-! The explicit Gaussian exceptional sets and the signed circle endpoint
of the actual smooth activation. -/
noncomputable section
open Real Filter MeasureTheory
open scoped Topology ENNReal
namespace CircleFiniteWidth.Counterexample
open ActivationBands CounterModel CounterGeometry CounterLower CounterExpectation CounterRadialDrop

theorem actual_drop : ∀ᶠ k in atTop, DropAt k := by
  filter_upwards [sigma_radial_drop] with k hk
  intro r u hr hu hupper
  simpa only [radial_eq_full_circle (sigma_smooth (n:=1)).continuous, radialFeature] using
    hk r u hr hu hupper

/-- Every assignment agreeing with the interpolating rare-event endpoints
has nonintegrable positive part under the true mirrored product Gaussian. -/
theorem endpoint_positive_infinite {b : ℕ} (hb : 8 ≤ b) (F : Seed b → ℝ)
    (agree : ∀ᶠ k in atTop, ∀ s ∈ box (Pair b) (bandCenter k),
      F s = endY s k (1/2) - endY s k 2) :
    ∫⁻ w, ENNReal.ofReal (F w) ∂gaussianLaw (Pair b) = ⊤ := by
  obtain ⟨c,hc,hbound⟩ := endpoint_envelope hb actual_drop
  apply positive_expectation_top (Pair b) bandCenter center_tendsto F hc
  filter_upwards [agree,hbound] with k he hbnd
  intro s hs
  rw [he s hs]
  exact hbnd s hs

theorem endpoint_not_integrable {b : ℕ} (hb : 8 ≤ b) (F : Seed b → ℝ)
    (agree : ∀ᶠ k in atTop, ∀ s ∈ box (Pair b) (bandCenter k),
      F s = endY s k (1/2) - endY s k 2) : ¬Integrable F (gaussianLaw (Pair b)) :=
  not_integrable_of_positive_expectation_top (Pair b) (endpoint_positive_infinite hb F agree)

end CircleFiniteWidth.Counterexample
