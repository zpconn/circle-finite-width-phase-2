module
public import FiniteKappaMesh
public import FiniteKappaNumbers
import all FiniteKappaNumbers
import all FiniteKappaMesh
import all KappaLargeGrid
import all CircleInterval
import Mathlib.Tactic

/-! A compositional enclosure of the actual paired material-face integral.
Each strict positive test is over outward-rounded rational endpoints. The
fallback treats both signs of the whole weak-face contribution. -/
public section
open Real Finset CircleInterval CircleKappaLargeGrid CircleFiniteMesh
namespace CircleFiniteCertificate
open Box

theorem sum_contains {f : ℕ → Box} {g : ℕ → ℝ} (n : ℕ)
    (h : ∀ i<n, (f i).Contains (g i)) :
    (sumBox f n).Contains (∑ i ∈ range n,g i) := by
  induction n with
  | zero => simp [sumBox,ofNat,ofRat,Contains]
  | succ n ih =>
    rw [sum_range_succ]
    exact add_contains (ih (fun i hi => h i (by omega))) (h n (by omega))

private theorem one_c : (ofNat 1).Contains (1:ℝ) := by simpa using ofNat_contains 1
private theorem two_c : (ofNat 2).Contains (2:ℝ) := by simpa using ofNat_contains 2
private theorem four_c : (ofNat 4).Contains (4:ℝ) := by simpa using ofNat_contains 4

local macro "enclose_values" : tactic => `(tactic|
  solve_by_elim (maxDepth := 25) only [*, one_c, two_c, four_c, ofNat_contains, piBox_contains,
    add_contains, sub_contains, mul_contains, div_contains, abs_contains, max_contains,
    neg_contains])

theorem angle_contains (n i : ℕ) : (angleBox n i).Contains (angle n i) := by
  unfold angleBox angle
  enclose_values

structure Correct (n i : ℕ) (x : Node) : Prop where
  delta : x.delta.Contains (distance n i)
  sd : x.sd.Contains (sin (distance n i))
  cd : x.c.Contains (cos (distance n i))
  c : x.c.Contains (cos (angle n i))
  s : x.s.Contains (sin (angle n i))

theorem node_correct {n i : ℕ} (hi : i<n) : Correct n i (node n i) := by
  have ha := angle_contains n (min i (n-i))
  have h := distance_range hi
  have h' : distance n i ≤ 2*π := by linarith [h.2,pi_pos]
  have hs := sin_contains ha h.1 h'
  have hc := cos_contains ha h.1 h'
  have ht := folded_trig hi
  refine ⟨ha,hs,hc,ht.1 ▸ hc,?_⟩
  change Box.Contains (if i ≤ n-i then _ else _) _
  rw [ht.2]
  split
  · exact hs
  · exact neg_contains hs

theorem tan_contains {n : ℕ} (hn : 0<n) : (tanBox n).Contains (tan (π/n)) := by
  have hr : (1:ℝ)≤n := by exact_mod_cast hn
  have h := div_contains piBox_contains (ofNat_contains n)
  have hl : (0:ℝ) ≤ π/n := by positivity
  have hu : π/(n:ℝ) ≤ 2*π := (div_le_iff₀ (by positivity)).2
    (by nlinarith [mul_nonneg pi_pos.le (sub_nonneg.mpr hr),pi_pos])
  rw [Real.tan_eq_sin_div_cos]
  exact div_contains (sin_contains h hl hu) (cos_contains h hl hu)

theorem row_contains {n i : ℕ} (hi : i<n) {x : Node} (hx : Correct n i x) {t : Box} {τ : ℝ}
    (ht : t.Contains τ) : (rowBox t x).Contains (row n τ i) := by
  rw [row_formula hi]
  unfold rowBox
  obtain ⟨_,_,_,_,_⟩ := hx
  enclose_values

theorem spectrum_correct {n : ℕ} {g : ℕ → Node} (hg : ∀ i<n, Correct n i (g i))
    {t : Box} {τ : ℝ} (ht : t.Contains τ) :
    (spectrum n g t).1.Contains (rate0 n τ) ∧ (spectrum n g t).2.Contains (rate1 n τ) := by
  constructor
  · exact div_contains (sum_contains n fun i hi => row_contains hi (hg i hi) ht) (ofNat_contains n)
  · exact div_contains (sum_contains n (fun i hi =>
        mul_contains (row_contains hi (hg i hi) ht) (hg i hi).c)) (ofNat_contains n)

theorem speed_contains {n i : ℕ} {x : Node} (hx : Correct n i x) {t : Box}
    (ht : t.Contains (tan (π/n))) (d : Bool) : (speedBox n x t d).Contains (speed n i d) := by
  obtain ⟨_,_,_,_,_⟩ := hx
  cases d <;> simp only [speedBox,speed,Bool.false_eq_true,↓reduceIte,one_mul,neg_one_mul] <;>
    enclose_values

theorem face_contains {n : ℕ} (hn : 0<n) {a b c v : ℝ} (hb : 0<b) (hba : b≤a)
    {hB jB cB vB : Box} (hh : hB.Contains (H a b)) (hj : jB.Contains (J b))
    (hc : cB.Contains c) (hv : vB.Contains v) (f : FaceTrace n a b c v) :
    (faceBox n hB jB cB vB).Contains f.value := by
  have hr : (0:ℝ)<n := by exact_mod_cast hn
  have hm : (magBox cB).Contains (mag c) := by unfold magBox mag; enclose_values
  have hth : ((magBox cB).div ((ofNat 2).mul (ofNat n))).Contains (mag c/(2*n)) := by enclose_values
  unfold faceBox
  dsimp only
  split
  next he =>
    rw [f.regular hr hb hba (lt_of_lt hth (abs_contains hv) he)]
    enclose_values
  next =>
    apply hull_abs_contains _ (f.bounded hr hb hba)
    unfold weakCost reach
    enclose_values

theorem copy_contains {n : ℕ} (hn : 0<n) {g : ℕ → Node} (hg : ∀ i<n,Correct n i (g i))
    {t u : Box} {τ : ℝ} (ht : t.Contains τ) (hu : u.Contains (tan (π/n))) (f : Trace n τ) :
    (copyBox n g t u).Contains (coefficient f) := by
  obtain ⟨ha,hb⟩ := spectrum_correct hg ht
  unfold copyBox
  dsimp only
  split
  next yes =>
    obtain ⟨hp,hlt⟩ := Bool.and_eq_true_iff.mp yes
    have bp := pos_of_positive hb hp
    have ba := (lt_of_lt hb ha hlt).le
    have hh : (HBox (spectrum n g t).1 (spectrum n g t).2).Contains (H (rate0 n τ) (rate1 n τ)) := by
      unfold HBox H; enclose_values
    have hj : (JBox (spectrum n g t).2).Contains (J (rate1 n τ)) := by
      unfold JBox J; rw [sq]; enclose_values
    unfold coefficient
    apply mul_contains
    · unfold factorBox
      enclose_values
    · let z : ℕ → ℝ := fun i => if hi : i<n then (f ⟨i,hi⟩ false).value + (f ⟨i,hi⟩ true).value else 0
      have eqsum : ∑ i : Fin n, ((f i false).value + (f i true).value) = ∑ i ∈ range n,z i := by
        rw [← Fin.sum_univ_eq_sum_range z]
        exact Finset.sum_congr rfl fun i _ => by simp [z,i.isLt]
      rw [eqsum]
      apply sum_contains
      intro i hi
      simp only [z, dite_eq_left hi]
      apply add_contains <;> exact face_contains hn bp ba hh hj (hg i hi).c (speed_contains (hg i hi) hu _) _
  next => trivial

private theorem order_of_copy {n : ℕ} {t : Box} {τ : ℝ} (ht : t.Contains τ)
    (hc : copyBox n (node n) t (tanBox n) ≠ .whole) :
    0 < rate1 n τ ∧ rate1 n τ ≤ rate0 n τ := by
  obtain ⟨ha,hb⟩ := spectrum_correct (fun _ h => node_correct h) ht (n:=n)
  unfold copyBox at hc
  dsimp only at hc
  split at hc
  next hy =>
    obtain ⟨bp,ba⟩ := Bool.and_eq_true_iff.mp hy
    exact ⟨pos_of_positive hb bp,(lt_of_lt hb ha ba).le⟩
  next => contradiction

theorem passes_rate_order {n : ℕ} (h : passes n = true) :
    (0 < rate1 n (1/2) ∧ rate1 n (1/2) ≤ rate0 n (1/2)) ∧
    (0 < rate1 n 2 ∧ rate1 n 2 ≤ rate0 n 2) := by
  have t : (ofRat (1/2)).Contains (1/2:ℝ) := by simpa using ofRat_contains (1/2:ℚ)
  unfold passes at h
  dsimp only at h
  constructor
  · apply order_of_copy t
    intro eq
    rw [eq] at h
    contradiction
  · apply order_of_copy two_c
    intro eq
    rw [eq] at h
    have allFalse (v : Box) : v.lt .whole = false := by cases v <;> rfl
    rw [allFalse] at h
    contradiction

theorem certified_margin {n : ℕ} (hn : 0<n) (h : passes n = true)
    (slow : Trace n (1/2)) (fast : Trace n 2) : coefficient slow + 0.11684 < coefficient fast := by
  have t : (ofRat (1/2)).Contains (1/2:ℝ) := by simpa using ofRat_contains (1/2:ℚ)
  have hm : (ofRat (11684/100000)).Contains (0.11684:ℝ) := by
    convert ofRat_contains (11684/100000:ℚ) using 1; norm_num
  exact lt_of_lt (add_contains (copy_contains hn (fun _ hi => node_correct hi) t (tan_contains hn) slow) hm)
    (copy_contains hn (fun _ hi => node_correct hi) two_c (tan_contains hn) fast) h

theorem certified {n : ℕ} (hn : 0<n) (h : passes n = true)
    (slow : Trace n (1/2)) (fast : Trace n 2) : coefficient slow < coefficient fast := by
  linarith [certified_margin hn h slow fast]

end CircleFiniteCertificate
