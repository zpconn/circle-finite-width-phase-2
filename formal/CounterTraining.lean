import CounterTrajectory
import CounterGrid
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! Actual continuous-time gradient dynamics on the three training nodes. -/
noncomputable section
open Filter Set
open scoped Topology BigOperators
namespace CircleFiniteWidth.CounterTraining
open CounterModel CounterGeometry ActivationBands CounterFlow CounterExpectation CounterGrid

def residualScale {b : ℕ} (A : Neuron b → ℝ) (W : Neuron b → ℝ × ℝ) (i : Fin 3) : ℝ :=
  (target i-gridOutput A W i)/(3*rootWidth b)

/-- Gradient of the empirical squared loss, with fixed layer rates and NTK width factor.
The local frame maps the two independent Gaussian hidden coordinates to Cartesian coordinates. -/
structure Solves {b : ℕ} (s : Seed b) (τ : ℝ) (A : ℝ → Neuron b → ℝ)
    (W : ℝ → Neuron b → ℝ × ℝ) : Prop where
  initRead : ∀ n, A 0 n=baseA s n
  initWeight : ∀ n, W 0 n=frame n.1.1 (s (n.1,1)) (s (n.1,2))
  readGradient : ∀ (t : ℝ), 0≤t → ∀ n, HasDerivAt (fun u => A u n)
    (∑ i, residualScale (A t) (W t) i * sigma (dot (W t n) (node i))) t
  hiddenGradient : ∀ (t : ℝ), 0≤t → ∀ n, HasDerivAt (fun u => W u n)
    (∑ i, (residualScale (A t) (W t) i * τ * A t n * deriv sigma (dot (W t n) (node i))) • node i) t

private theorem frame_deriv {f : ℝ → ℝ} {v t : ℝ} (i : Fin 3) (z : ℝ) (h : HasDerivAt f v t) :
    HasDerivAt (fun u => frame i (f u) z) (v • node i) t := by
  exact ((h.mul_const (node i).1).sub_const (z*(node i).2)).prodMk
          ((h.mul_const (node i).2).add_const (z*(node i).1))

theorem trains_on_box {b k : ℕ} {s : Seed b} {τ : ℝ} (hb : 8≤b)
    (hs : s∈box (Pair b) (bandCenter k)) (hp : 0<τ) (hτ : τ≤2) (hδ : bandHeight k≤1/100) :
    ∃ A : ℝ → Neuron b → ℝ, ∃ W : ℝ → Neuron b → ℝ × ℝ, Solves s τ A W ∧
      (∀ n, Tendsto (fun t => A t n) atTop (𝓝 (endRead s k τ n))) ∧
      (∀ n, Tendsto (fun t => W t n) atTop (𝓝 (weight s k τ (endClock s k τ) n))) ∧
      (∀ i, gridOutput (endRead s k τ) (weight s k τ (endClock s k τ)) i=target i) := by
  let δ := bandHeight k;let q := groupQ s k τ;let κ := kick b
  let g : ℝ := 2*(b:ℝ)/(3*(rootWidth b)^2)
  have bpos : 0<(b:ℝ) := by exact_mod_cast (show 0<b by omega)
  have rp := root_pos (by omega : 0<b)
  have dp : 0<δ := height_pos k
  have kg (i) : 0<κ i := (minKick_pos (by omega : 0<b)).trans_le (kick_range hb i).1
  have qp (i) : 0<q i := by
    have qq := (abs_le.mp (group_bounds hb hs hp hτ hδ i)).1
    have hd2 := (sq_le_sq₀ dp.le (by norm_num : (0:ℝ)≤1/100)).2 hδ
    change -(5*δ^2) ≤ q i-1 at qq;nlinarith
  have gp : 0<g := by dsimp [g];positivity
  choose v v0 vlim vder using fun i => physical_clock hp dp (kg i) (qp i) gp
  let V := fun t i => v i t
  let A := fun t => readout s k τ (V t);let W := fun t => weight s k τ (V t)
  have range (t : ℝ) (ht : 0≤t) (i : Fin 3) : 0≤V t i ∧ V t i≤endClock s k τ i :=
    ⟨(vder i t ht).1,(vder i t ht).2.1⟩
  let force := fun t i => κ i-q i*(V t i)*factor τ δ (V t i)
  have resid (t : ℝ) (ht : 0≤t) (i : Fin 3) : residualScale (A t) (W t) i = g*force t i := by
    unfold residualScale;change (target i-gridOutput (readout s k τ _) (weight s k τ _) i)/(3*rootWidth b) = _
    rw [gridOutput_eq hb hs hp hτ hδ (V t) (range t ht)]
    dsimp only [g,force,κ,kick,q,δ];field_simp [rp.ne',bpos.ne']
  have step (t : ℝ) (ht : 0≤t) (n : Neuron b) := local_derivatives
    (a:=baseA s n) (d:=offset s (bandCenter k) n.1) hp dp (vder n.1.1 t ht).2.2
  refine ⟨A,W,?_,?_,?_,?_⟩
  · constructor
    · intro n;simp [A,V,readout,amp,factor,v0]
    · intro n;simp [W,V,weight,position,shift,factor,v0]
    · intro t ht n
      have H := (step t ht n).1
      change HasDerivAt (fun u => A u n) (g*force t n.1.1*signal τ δ (baseA s n) (offset s (bandCenter k) n.1) (V t n.1.1)) t at H
      convert H using 1
      change ∑ i, residualScale (A t) (W t) i * sigma (dot (weight s k τ (V t) n) (node i))= _
      simp_rw [signal_node hb hs hp hτ hδ (V t) (range t ht),mul_ite,mul_zero]
      simp [resid t ht,δ]
    · intro t ht n
      have h := ((step t ht n).2).const_add (s (n.1,1))
      have Hz : HasDerivAt (fun u => position s k τ (V u) n)
          (g*force t n.1.1*τ*δ^3*A t n) t := h
      have H := frame_deriv n.1.1 (s (n.1,2)) Hz
      change HasDerivAt (fun u => W u n) ((g*force t n.1.1*τ*δ^3*A t n) • node n.1.1) t at H
      convert H using 1
      change ∑ i, (residualScale (A t) (W t) i * τ * A t n * deriv sigma (dot (weight s k τ (V t) n) (node i))) • node i = _
      simp_rw [deriv_node hb hs hp hτ hδ (V t) (range t ht),mul_ite,mul_zero,ite_smul,zero_smul]
      simp [resid t ht,δ,mul_comm,mul_assoc,mul_left_comm]
  · intro n; exact (amp_continuous τ δ (baseA s n) (offset s (bandCenter k) n.1)).continuousAt.tendsto.comp (vlim n.1.1)
  · intro n
    have h := (shift_continuous δ (baseA s n) (offset s (bandCenter k) n.1) hp.le).continuousAt.tendsto.comp (vlim n.1.1)
    have zz : Tendsto (fun t => position s k τ (V t) n) atTop (𝓝 (endPos s k τ n)) := tendsto_const_nhds.add h
    exact ((zz.mul_const (node n.1.1).1).sub_const _).prodMk_nhds ((zz.mul_const (node n.1.1).2).add_const _)
  · intro i
    change gridOutput (readout s k τ (endClock s k τ)) _ _ = _
    rw [gridOutput_eq hb hs hp hτ hδ _ (fun j => ⟨endClock_nonneg hb hs hp hτ hδ j,le_rfl⟩)]
    have he := (endV_spec (δ:=δ) hp.le (kg i).le (qp i)).2
    change q i*endClock s k τ i*factor τ δ (endClock s k τ i)=κ i at he
    change (2*(b:ℝ)/rootWidth b)*q i*endClock s k τ i*factor τ δ (endClock s k τ i) = target i
    rw [show (2*(b:ℝ)/rootWidth b)*q i*endClock s k τ i*factor τ δ (endClock s k τ i) =
        (2*(b:ℝ)/rootWidth b)*(q i*endClock s k τ i*factor τ δ (endClock s k τ i)) by ring,he]
    dsimp [κ,kick];field_simp

end CircleFiniteWidth.CounterTraining
