module
public import KappaLargeGrid
public import NGridIdentification
public import KappaFaceBounds
public import KappaGridLimit
import all KappaLargeGrid
import all ClarkeKink
import all KappaPositive
import Mathlib.Tactic

/-! Nonemptiness of the large-grid trace envelope. This witness uses the
initial gates on weak faces; its purpose is to populate the envelope, which
contains the independently verified physical path traces. -/
public section
noncomputable section
open Real Set MeasureTheory CircleKappa CircleKappaGate CircleKink
namespace CircleKappaLargeGrid

private theorem threshold_tube {L R W : ℝ} (hW : 0≤W) (hL : |L|≤W) (hR : |R|≤W) :
    Tube W (crossPlus L) (crossMinus R) := by
  have hl := abs_le.mp hL
  have hr := abs_le.mp hR
  refine ⟨hW,Measurable.ite measurableSet_Ici measurable_const measurable_const,
    Measurable.ite measurableSet_Ioi measurable_const measurable_const,?_,?_,?_⟩
  · intro z; unfold crossPlus; split <;> norm_num
  · intro z; unfold crossMinus; split <;> norm_num
  · intro z hz
    have hh : z< -W ∨ W<z := by simpa only [Set.mem_Icc,not_and_or,not_le] using hz
    unfold crossPlus crossMinus initGate
    rcases hh with h|h
    · simp only [ite_eq_right (show ¬ -L≤z by linarith [hl.2]),
        ite_eq_right (show ¬ R<z by linarith [hr.1]),ite_eq_right (show ¬ 0<z by linarith),and_self]
    · simp only [ite_eq_left (show -L≤z by linarith [hl.1]),ite_eq_left (show R<z by linarith [hr.2]),
        ite_eq_left (show 0<z by linarith),and_self]

private theorem tube_swap {W : ℝ} {gp gm : ℝ → ℝ} (h : Tube W gp gm) : Tube W gm gp :=
  ⟨h.nonneg,h.minus_measurable,h.plus_measurable,h.minus_range,h.plus_range,
    fun z hz => (h.outside z hz).symm⟩

private theorem initial_tube {W : ℝ} (hW : 0≤W) : Tube W initGate initGate := by
  have hm : Measurable initGate := Measurable.ite measurableSet_Ioi measurable_const measurable_const
  have hr (z : ℝ) : initGate z∈Icc (0:ℝ) 1 := by unfold initGate;split <;> norm_num
  exact ⟨hW,hm,hm,hr,hr,fun _ _ => ⟨rfl,rfl⟩⟩

private theorem cross_tube {N a b c C t : ℝ} (hn : 0<N) (hb : 0<b) (hba : b≤a) (ht : 0≤t) :
    Tube (reach N c C*kick b t) (crossingGates N a b c C t).1 (crossingGates N a b c C t).2 := by
  let W := reach N c C*kick b t
  let K := kick b t
  let Q := selfKick N a b c t
  have hk : 0≤K := kick_nonneg hb ht
  have hM : 0 ≤ mag c := (abs_nonneg _).trans (le_max_left _ _)
  have hr : 0≤reach N c C := add_nonneg (abs_nonneg _) (div_nonneg hM (by positivity))
  have hW : 0≤W := mul_nonneg hr hk
  have le (x : ℝ) (hx : |x|=|C|) : |x*K-Q/2|≤W ∧ |x*K+Q/2|≤W := by
    have hq := abs_selfKick (c:=c) hn hb hba ht
    change |Q| ≤ mag c/(2*N)*K*2 at hq
    have s := abs_sub (x*K) (Q/2)
    have p := abs_add_le (x*K) (Q/2)
    rw [abs_mul,hx,abs_of_nonneg hk,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)] at s p
    change _ ≤ (|C|+mag c/(2*N))*K ∧ _ ≤ (|C|+mag c/(2*N))*K
    constructor <;> nlinarith
  by_cases hc : 0≤C
  · simpa only [crossingGates,ite_eq_left hc] using
      threshold_tube hW (le C rfl).1 (le C rfl).2
  · simpa only [crossingGates,ite_eq_right hc] using
      tube_swap (threshold_tube hW (le (-C) (abs_neg C)).2 (le (-C) (abs_neg C)).1)

/-- A concrete witness for the trace class, using stationary initial gates on
weak faces. Solvability of physical histories uses the separate Clarke equations. -/
@[expose] def envelopeWitness {N a b : ℝ} (c C : ℝ) (hn : 0<N) (hb : 0<b) (hba : b≤a) :
    FaceTrace N a b c C where
  plus := fun t => if mag c/(2*N)< |C| then (crossingGates N a b c C t).1 else initGate
  minus := fun t => if mag c/(2*N)< |C| then (crossingGates N a b c C t).2 else initGate
  tube := by
    intro t ht
    split
    · exact cross_tube hn hb hba ht.le
    · have hM : 0 ≤ mag c := (abs_nonneg _).trans (le_max_left _ _)
      have hr : 0≤reach N c C := add_nonneg (abs_nonneg _) (div_nonneg hM (by positivity))
      exact initial_tube (mul_nonneg hr (kick_nonneg hb ht.le))
  through := fun h => ae_of_all _ fun _ => ae_of_all _ fun _ => by simp only [ite_eq_left h,and_self]

/-- The witness has jointly measurable gates in time and initial label. -/
theorem envelopeWitness_measurable {N a b : ℝ} (c C : ℝ) (hn : 0<N) (hb : 0<b) (hba : b≤a) :
    Measurable (Function.uncurry (envelopeWitness c C hn hb hba).plus) ∧
    Measurable (Function.uncurry (envelopeWitness c C hn hb hba).minus) := by
  have p {g : ℝ → ℝ} (hg : Continuous g) : Measurable (fun v : ℝ×ℝ => crossPlus (g v.1) v.2) :=
    Measurable.ite (measurableSet_le (hg.measurable.comp measurable_fst).neg measurable_snd)
      measurable_const measurable_const
  have m {g : ℝ → ℝ} (hg : Continuous g) : Measurable (fun v : ℝ×ℝ => crossMinus (g v.1) v.2) :=
    Measurable.ite (measurableSet_lt (hg.measurable.comp measurable_fst) measurable_snd)
      measurable_const measurable_const
  have hm : Measurable initGate := Measurable.ite measurableSet_Ioi measurable_const measurable_const
  by_cases h : mag c/(2*N)< |C|
  · simp only [envelopeWitness,ite_eq_left h,crossingGates]
    by_cases hC : 0≤C
    · simp only [ite_eq_left hC]
      exact ⟨p (g:=fun t => C*kick b t-selfKick N a b c t/2) (by unfold selfKick kick decay; fun_prop),
        m (g:=fun t => C*kick b t+selfKick N a b c t/2) (by unfold selfKick kick decay; fun_prop)⟩
    · simp only [ite_eq_right hC]
      exact ⟨m (g:=fun t => -C*kick b t-selfKick N a b c t/2) (by unfold selfKick kick decay; fun_prop),
        p (g:=fun t => -C*kick b t+selfKick N a b c t/2) (by unfold selfKick kick decay; fun_prop)⟩
  · simp only [envelopeWitness,ite_eq_right h]
    exact ⟨hm.comp measurable_snd,hm.comp measurable_snd⟩

end CircleKappaLargeGrid

namespace CircleFiniteMesh
open CircleKappaLargeGrid

/-- On every large grid the envelope class at both actual population rates contains
a specified family of jointly measurable label gates. -/
theorem large_envelopes_inhabited {n : ℕ} (hn : 99≤n) :
    ∀ τ ∈ ({(1/2:ℝ),2}:Set ℝ), ∃ f : Trace n τ, ∀ i d,
      Measurable (Function.uncurry (f i d).plus) ∧ Measurable (Function.uncurry (f i d).minus) := by
  intro τ hτ
  have hN : 0<n := by omega
  have hN' : (0:ℝ)<n := by exact_mod_cast hN
  have data := (grid_weight_bounds hn).1
  have hb : 0<rate1 n τ ∧ rate1 n τ≤rate0 n τ := by
    rcases hτ with hs | hf
    · rw [hs,rate1_alias hN (by norm_num) (by norm_num),rate0_alias hN (by norm_num) (by norm_num)]
      exact ⟨data.slow_pos,data.slow_order⟩
    · have h : τ=2 := hf
      rw [h,rate1_alias hN (by norm_num) (by norm_num),rate0_alias hN (by norm_num) (by norm_num)]
      exact ⟨data.fast_pos,data.fast_order⟩
  exact ⟨fun i d => envelopeWitness _ _ hN' hb.1 hb.2,
    fun i d => envelopeWitness_measurable (cos (angle n i)) (speed n i d) hN' hb.1 hb.2⟩

/-- Every neighborhood of the continuum coefficient eventually contains a paired
value attained by jointly measurable members of the large-grid trace envelope. -/
theorem large_envelope_values_approach (ε : ℝ) (hε : 0<ε) :
    ∀ᶠ n : ℕ in Filter.atTop, ∃ (f : Trace n 2) (s : Trace n (1/2)),
      |coefficient f-coefficient s-CircleKappa.continuumPaired| < ε ∧
      (∀ i d, Measurable (Function.uncurry (f i d).plus) ∧ Measurable (Function.uncurry (f i d).minus)) ∧
      (∀ i d, Measurable (Function.uncurry (s i d).plus) ∧ Measurable (Function.uncurry (s i d).minus)) := by
  filter_upwards [Filter.eventually_ge_atTop 99,uniform_coefficient_limit ε hε] with n hn he
  obtain ⟨f,hf⟩ := large_envelopes_inhabited hn 2 (by simp)
  obtain ⟨s,hs⟩ := large_envelopes_inhabited hn (1/2) (by simp)
  exact ⟨f,s,he f s,hf,hs⟩

end CircleFiniteMesh
