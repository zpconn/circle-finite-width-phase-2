import ActivationBands
import CounterExpectation
import CounterFlow
import CounterGeometry

noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology BigOperators
namespace CircleFiniteWidth.CounterModel
open CounterGeometry CounterFlow ActivationBands CounterExpectation

abbrev Pair (b : ℕ) := Fin 3 × Fin b
abbrev Neuron (b : ℕ) := Pair b × Bool
abbrev Seed (b : ℕ) := Sample (Pair b)

def target (i : Fin 3) : ℝ := 1+(node i).1
def rootWidth (b : ℕ) : ℝ := √(6*(b:ℝ))
def minKick (b : ℕ) : ℝ := rootWidth b/(4*(b:ℝ))
def kick (b : ℕ) (i : Fin 3) : ℝ := rootWidth b*target i/(2*(b:ℝ))
def signRead (flag : Bool) (a : ℝ) : ℝ := if flag then -a else a

def baseA {b : ℕ} (s : Seed b) (n : Neuron b) := signRead n.2 (s (n.1,0))
def offset {b : ℕ} (s : Seed b) (R : ℝ) (p : Pair b) := s (p,1)-R
def groupQ {b : ℕ} (s : Seed b) (k : ℕ) (τ : ℝ) (i : Fin 3) :=
  avgQ τ (bandHeight k) (fun j => s ((i,j),0)) (fun j => offset s (bandCenter k) (i,j))
def endClock {b : ℕ} (s : Seed b) (k : ℕ) (τ : ℝ) (i : Fin 3) :=
  endV τ (bandHeight k) (kick b i) (groupQ s k τ i)
def readout {b : ℕ} (s : Seed b) (k : ℕ) (τ : ℝ) (v : Fin 3 → ℝ) (n : Neuron b) :=
  amp τ (bandHeight k) (baseA s n) (offset s (bandCenter k) n.1) (v n.1.1)
def position {b : ℕ} (s : Seed b) (k : ℕ) (τ : ℝ) (v : Fin 3 → ℝ) (n : Neuron b) :=
  s (n.1,1) + shift τ (bandHeight k) (baseA s n) (offset s (bandCenter k) n.1) (v n.1.1)
def weight {b : ℕ} (s : Seed b) (k : ℕ) (τ : ℝ) (v : Fin 3 → ℝ) (n : Neuron b) :=
  frame n.1.1 (position s k τ v n) (s (n.1,2))
def endRead {b : ℕ} (s : Seed b) (k : ℕ) (τ : ℝ) := readout s k τ (endClock s k τ)
def endPos {b : ℕ} (s : Seed b) (k : ℕ) (τ : ℝ) := position s k τ (endClock s k τ)
def endY {b : ℕ} (s : Seed b) (k : ℕ) (τ : ℝ) :=
  population sigma (rootWidth b)⁻¹ (endRead s k τ) (weight s k τ (endClock s k τ))

theorem root_pos {b : ℕ} (hb : 0 < b) : 0 < rootWidth b := by unfold rootWidth; positivity
theorem target_range (i : Fin 3) : 1/2 ≤ target i ∧ target i ≤ 2 := by
  fin_cases i <;> norm_num [target,node]
theorem minKick_pos {b : ℕ} (hb : 0 < b) : 0 < minKick b := by
  unfold minKick
  exact div_pos (root_pos hb) (by positivity)
theorem kick_range {b : ℕ} (hb : 8 ≤ b) (i : Fin 3) :
    minKick b ≤ kick b i ∧ kick b i ≤ 1 := by
  have hb' : (8:ℝ) ≤ b := by exact_mod_cast hb
  have bpos : (0:ℝ) < b := by linarith
  have nn : 0 ≤ rootWidth b := Real.sqrt_nonneg _
  have sqr : (rootWidth b)^2 = 6*(b:ℝ) := Real.sq_sqrt (by positivity)
  have small : rootWidth b ≤ b := by nlinarith [mul_nonneg bpos.le (show 0≤(b:ℝ)-6 by linarith)]
  obtain ⟨hl,hu⟩ := target_range i
  constructor
  · unfold kick minKick
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    nlinarith [mul_nonneg (mul_nonneg nn bpos.le) (sub_nonneg.mpr hl)]
  · unfold kick
    apply (div_le_iff₀ (by positivity)).2
    nlinarith [mul_nonneg nn (sub_nonneg.mpr hu)]

theorem sample_bounds {b k : ℕ} {s : Seed b} (hs : s ∈ box (Pair b) (bandCenter k))
    (p : Pair b) : |s (p,0)| ≤ 1/40 ∧ |offset s (bandCenter k) p| ≤ 1/40 ∧
      |s (p,2)| ≤ 1/40 := by
  have h := mem_box_iff.mp hs
  exact ⟨by simpa [CounterExpectation.center] using h (p,0),by simpa [offset,CounterExpectation.center] using h (p,1),
    by simpa [CounterExpectation.center] using h (p,2)⟩

theorem sample_read_bound {b k : ℕ} {s : Seed b} (hs : s ∈ box (Pair b) (bandCenter k))
    (n : Neuron b) : |baseA s n| ≤ 1 := by
  have h := (sample_bounds hs n.1).1
  unfold baseA signRead
  split <;> simp_all <;> linarith

theorem group_bounds {b k : ℕ} (hb : 8 ≤ b) {s : Seed b} (hs : s ∈ box (Pair b) (bandCenter k))
    {τ : ℝ} (hp : 0 < τ) (hτ : τ ≤ 2) (hδ : bandHeight k ≤ 1/100) (i : Fin 3) :
    |groupQ s k τ i - 1| ≤ 5*(bandHeight k)^2 := by
  apply avgQ_bound (by omega) hp hτ (height_pos k) hδ
  · intro j; linarith [(sample_bounds hs (i,j)).1]
  · intro j; linarith [(sample_bounds hs (i,j)).2.1]

theorem profile_bounds {b k : ℕ} (hb : 8 ≤ b) {s : Seed b} (hs : s ∈ box (Pair b) (bandCenter k))
    {τ : ℝ} (hp : 0 < τ) (hτ : τ ≤ 2) (hδ : bandHeight k ≤ 1/100) (n : Neuron b) :
    |endRead s k τ n - (baseA s n+kick b n.1.1/bandHeight k)| ≤ 50*bandHeight k ∧
    |(endPos s k τ n - s (n.1,1))-τ*(kick b n.1.1)^2/2| ≤ 160*bandHeight k := by
  have hK := kick_range hb n.1.1
  have hKp : 0 < kick b n.1.1 := (minKick_pos (by omega : 0<b)).trans_le hK.1
  have h := endpoint_bounds (height_pos k) hδ hp hτ hKp hK.2 (group_bounds hb hs hp hτ hδ n.1.1)
    (sample_read_bound hs n) (by linarith [(sample_bounds hs n.1).2.1] : |offset s (bandCenter k) n.1| ≤ 1)
  simpa [endRead,endPos,readout,position,endClock] using h

theorem endClock_nonneg {b k : ℕ} (hb : 8 ≤ b) {s : Seed b} (hs : s ∈ box (Pair b) (bandCenter k))
    {τ : ℝ} (hp : 0 < τ) (hτ : τ ≤ 2) (hδ : bandHeight k ≤ 1/100) (i : Fin 3) :
    0 ≤ endClock s k τ i := by
  have hr := (abs_le.mp (group_bounds hb hs hp hτ hδ i)).1
  have hk := (minKick_pos (by omega : 0<b)).trans_le (kick_range hb i).1
  have hs2 := (sq_le_sq₀ (height_pos k).le (by norm_num : (0:ℝ)≤1/100)).2 hδ
  exact (endV_spec hp.le hk.le (by nlinarith : 0<groupQ s k τ i)).1

theorem positions_in_band {b k : ℕ} (hb : 8 ≤ b) {s : Seed b} (hs : s ∈ box (Pair b) (bandCenter k))
    {τ : ℝ} (hp : 0 < τ) (hτ : τ ≤ 2) (hδ : bandHeight k ≤ 1/100) (v : Fin 3 → ℝ)
    (hv : ∀ i, 0 ≤ v i ∧ v i ≤ endClock s k τ i) (n : Neuron b) :
    |position s k τ v n - bandCenter k| ≤ 8/5 := by
  have hk := (minKick_pos (by omega : 0<b)).trans_le (kick_range hb n.1.1).1
  obtain ⟨_,hd,_⟩ := sample_bounds hs n.1
  have hsh := stays_in_band (height_pos k) hδ hp hτ hk (kick_range hb n.1.1).2
    (group_bounds hb hs hp hτ hδ n.1.1) (sample_read_bound hs n) (by linarith : |offset s (bandCenter k) n.1|≤1)
    (hv n.1.1).1 (hv n.1.1).2
  unfold position
  rw [show s (n.1,1)+_ - bandCenter k=offset s (bandCenter k) n.1+
    shift τ (bandHeight k) (baseA s n) (offset s (bandCenter k) n.1) (v n.1.1) by unfold offset;ring]
  exact (abs_add_le ..).trans (by linarith)

theorem endY_eq_sum {b : ℕ} (s : Seed b) (k : ℕ) (τ : ℝ) :
    endY s k τ = (rootWidth b)⁻¹ * ∑ n : Neuron b,
      endRead s k τ n * radialFeature sigma (radius (endPos s k τ n) (s (n.1,2))) := by
  unfold endY
  rw [population_eq_sum sigma (sigma_smooth (n := 1)).continuous]
  simp only [weight,circleFeature_frame,endPos]

end CircleFiniteWidth.CounterModel
