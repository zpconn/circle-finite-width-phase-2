module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Data.Rat.Floor
import Mathlib.Tactic

/-! Executable outward-rounded rational intervals for the finite circle grids.
An unbounded result propagates through arithmetic, including division across zero. -/

public section
namespace CircleInterval
inductive Box where
  | whole
  | finite (lo hi : ℚ)
  deriving Repr, DecidableEq

namespace Box
def scale : ℚ := 1099511627776

def down (q : ℚ) : ℚ := (⌊q*scale⌋ : ℤ) / scale
def up (q : ℚ) : ℚ := -down (-q)
def enclose (l h : ℚ) : Box := .finite (down l) (up h)

def Contains : Box → ℝ → Prop
  | .whole, _ => True
  | .finite l h, x => (l : ℝ) ≤ x ∧ x ≤ (h : ℝ)

theorem down_le (q : ℚ) : down q ≤ q := by
  exact (div_le_iff₀ (by norm_num [scale] : 0 < scale)).2 (Int.floor_le _)
theorem le_up (q : ℚ) : q ≤ up q := by
  have := down_le (-q)
  unfold up
  linarith

theorem enclose_contains {l h : ℚ} {x : ℝ} (hl : (l : ℝ) ≤ x) (hh : x ≤ (h : ℝ)) :
    (enclose l h).Contains x := by
  exact ⟨le_trans (by exact_mod_cast down_le l) hl,
         le_trans hh (by exact_mod_cast le_up h)⟩

def ofRat (q : ℚ) : Box := .finite q q
def ofNat (n : ℕ) : Box := ofRat n
def ofInt (n : ℤ) : Box := ofRat n

@[simp] theorem ofRat_contains (q : ℚ) : (ofRat q).Contains (q : ℝ) := ⟨le_rfl,le_rfl⟩
@[simp] theorem ofNat_contains (n : ℕ) : (ofNat n).Contains (n : ℝ) := by
  simpa [ofNat] using ofRat_contains (n : ℚ)
@[simp] theorem ofInt_contains (n : ℤ) : (ofInt n).Contains (n : ℝ) := by
  simpa [ofInt] using ofRat_contains (n : ℚ)

def piBox : Box := enclose (314159265358979323846 / 10^20) (314159265358979323847 / 10^20)
theorem piBox_contains : piBox.Contains Real.pi := by
  apply enclose_contains
  · norm_num
    linarith [Real.pi_gt_d20]
  · norm_num
    linarith [Real.pi_lt_d20]

def add : Box → Box → Box
  | .finite l h,.finite k j => .finite (l+k) (h+j)
  | _,_ => .whole

def neg : Box → Box
  | .finite l h => .finite (-h) (-l)
  | .whole => .whole

def sub (a b : Box) : Box := a.add b.neg

def mul : Box → Box → Box
  | .finite l h,.finite k j =>
    enclose (min (min (l*k) (l*j)) (min (h*k) (h*j)))
            (max (max (l*k) (l*j)) (max (h*k) (h*j)))
  | _,_ => .whole

def reciprocal : Box → Box
  | .finite l h => if 0 < l ∨ h < 0 then enclose (1/h) (1/l) else .whole
  | .whole => .whole

def div (a b : Box) : Box := a.mul b.reciprocal

def max : Box → Box → Box
  | .finite l h,.finite k j => .finite (Max.max l k) (Max.max h j)
  | _,_ => .whole

def abs (a : Box) : Box := a.max a.neg

def hull : Box → Box → Box
  | .finite l h,.finite k j => .finite (min l k) (Max.max h j)
  | _,_ => .whole

def positive : Box → Bool
  | .finite l _ => decide (0 < l)
  | .whole => false

def lt : Box → Box → Bool
  | .finite _ h,.finite l _ => decide (h < l)
  | _,_ => false

theorem add_contains {a b : Box} {x y : ℝ} (hx : a.Contains x) (hy : b.Contains y) :
    (a.add b).Contains (x+y) := by
  cases a <;> cases b <;> simp_all only [add, Contains, Rat.cast_add]
  exact ⟨add_le_add hx.1 hy.1, add_le_add hx.2 hy.2⟩

theorem neg_contains {a : Box} {x : ℝ} (hx : a.Contains x) : a.neg.Contains (-x) := by
  cases a with
  | whole => trivial
  | finite l h => exact ⟨by simpa only [Rat.cast_neg] using neg_le_neg hx.2, by simpa only [Rat.cast_neg] using neg_le_neg hx.1⟩

theorem sub_contains {a b : Box} {x y : ℝ} (hx : a.Contains x) (hy : b.Contains y) :
    (a.sub b).Contains (x-y) := by
  simpa only [sub,sub_eq_add_neg] using add_contains hx (neg_contains hy)

private theorem segment_mul {a b x : ℝ} (hl : a ≤ x) (hu : x ≤ b) (v : ℝ) :
    min (a*v) (b*v) ≤ x*v ∧ x*v ≤ Max.max (a*v) (b*v) := by
  by_cases h : 0 ≤ v
  · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_right hl h),
           (mul_le_mul_of_nonneg_right hu h).trans (le_max_right _ _)⟩
  · have h' : v ≤ 0 := le_of_not_ge h
    exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_right hu h'),
           (mul_le_mul_of_nonpos_right hl h').trans (le_max_left _ _)⟩

theorem mul_contains {a b : Box} {x y : ℝ} (hx : a.Contains x) (hy : b.Contains y) :
    (a.mul b).Contains (x*y) := by
  cases a with
  | whole => cases b <;> trivial
  | finite l h =>
    cases b with
    | whole => trivial
    | finite k j =>
      apply enclose_contains <;> push_cast
      have hl := segment_mul hy.1 hy.2 (l : ℝ)
      have hu := segment_mul hy.1 hy.2 (h : ℝ)
      have hv := segment_mul hx.1 hx.2 y
      rw [mul_comm y (l : ℝ),mul_comm (k : ℝ) (l : ℝ),mul_comm (j : ℝ) (l : ℝ)] at hl
      rw [mul_comm y (h : ℝ),mul_comm (k : ℝ) (h : ℝ),mul_comm (j : ℝ) (h : ℝ)] at hu
      exact (le_min ((min_le_left _ _).trans hl.1) ((min_le_right _ _).trans hu.1)).trans hv.1
      have hl := segment_mul hy.1 hy.2 (l : ℝ)
      have hu := segment_mul hy.1 hy.2 (h : ℝ)
      have hv := segment_mul hx.1 hx.2 y
      rw [mul_comm y (l : ℝ),mul_comm (k : ℝ) (l : ℝ),mul_comm (j : ℝ) (l : ℝ)] at hl
      rw [mul_comm y (h : ℝ),mul_comm (k : ℝ) (h : ℝ),mul_comm (j : ℝ) (h : ℝ)] at hu
      exact hv.2.trans (max_le (hl.2.trans (le_max_left _ _)) (hu.2.trans (le_max_right _ _)))

theorem reciprocal_contains {a : Box} {x : ℝ} (hx : a.Contains x) : a.reciprocal.Contains (1/x) := by
  cases a with
  | whole => trivial
  | finite l h =>
    simp only [reciprocal]
    split
    next condition =>
      apply enclose_contains <;> push_cast
      · rcases condition with hl | hh
        · exact one_div_le_one_div_of_le (lt_of_lt_of_le (by exact_mod_cast hl) hx.1) hx.2
        · exact one_div_le_one_div_of_neg_of_le (by exact_mod_cast hh) hx.2
      · rcases condition with hl | hh
        · exact one_div_le_one_div_of_le (by exact_mod_cast hl) hx.1
        · exact one_div_le_one_div_of_neg_of_le (lt_of_le_of_lt hx.2 (by exact_mod_cast hh)) hx.1
    next => trivial

theorem div_contains {a b : Box} {x y : ℝ} (hx : a.Contains x) (hy : b.Contains y) :
    (a.div b).Contains (x/y) := by
  simpa only [div, div_eq_mul_inv,one_mul] using mul_contains hx (reciprocal_contains hy)

theorem max_contains {a b : Box} {x y : ℝ} (hx : a.Contains x) (hy : b.Contains y) :
    (a.max b).Contains (Max.max x y) := by
  cases a <;> cases b <;> try trivial
  apply And.intro <;> push_cast
  · exact max_le_max hx.1 hy.1
  · exact max_le_max hx.2 hy.2

theorem abs_contains {a : Box} {x : ℝ} (hx : a.Contains x) : a.abs.Contains |x| := by
  simpa only [abs,abs_eq_max_neg] using max_contains hx (neg_contains hx)

theorem hull_contains {a b : Box} {x : ℝ} (hx : a.Contains x ∨ b.Contains x) : (a.hull b).Contains x := by
  cases a <;> cases b <;> try trivial
  apply And.intro <;> push_cast
  · rcases hx with h|h
    · exact (min_le_left _ _).trans h.1
    · exact (min_le_right _ _).trans h.1
  · rcases hx with h|h
    · exact h.2.trans (le_max_left _ _)
    · exact h.2.trans (le_max_right _ _)

theorem pos_of_positive {a : Box} {x : ℝ} (hx : a.Contains x) (hb : a.positive = true) : 0 < x := by
  cases a with
  | whole => contradiction
  | finite l h =>
    have hl : 0 < l := of_decide_eq_true hb
    exact lt_of_lt_of_le (by exact_mod_cast hl) hx.1

theorem lt_of_lt {a b : Box} {x y : ℝ} (hx : a.Contains x) (hy : b.Contains y)
    (hb : a.lt b = true) : x < y := by
  cases a <;> cases b <;> try contradiction
  rename_i l h k j
  have hh : h < k := of_decide_eq_true hb
  exact lt_of_le_of_lt hx.2 (lt_of_lt_of_le (by exact_mod_cast hh) hy.1)

theorem hull_abs_contains {i : Box} {a y : ℝ} (hi : i.Contains a) (hy : |y| ≤ a) :
    (i.neg.hull i).Contains y := by
  cases i with
  | whole => trivial
  | finite l h =>
    obtain ⟨hl,hu⟩ := abs_le.mp hy
    apply And.intro <;> push_cast
    · exact (min_le_left _ _).trans ((neg_le_neg hi.2).trans hl)
    · exact (hu.trans hi.2).trans (le_max_right _ _)

private def smallTrig (z : Box) : Box × Box :=
  let sq := z.mul z
  let s := z.sub ((z.mul sq).mul (ofRat (1/6)))
  let c := (ofNat 1).sub (sq.mul (ofRat (1/2)))
  (s.add (.finite (-1/1099511627776) (1/1099511627776)),
   c.add (.finite (-1/4294967296) (1/4294967296)))

private def doubleTrig (z : Box × Box) : Box × Box :=
  let ss := z.1.add z.1
  (ss.mul z.2, (ofNat 1).sub (ss.mul z.1))

private def iterateTrig : ℕ → Box × Box → Box × Box
  | 0,z => z
  | n+1,z => iterateTrig n (doubleTrig z)

/-- Divide the angle by 1024, enclose the sine/cosine remainders, then
double ten times. The cosine recurrence uses 1-2 sin², which preserves
precision for small angles. -/
def sincos (x : Box) : Box × Box := iterateTrig 10 (smallTrig (x.mul (ofRat (1/1024))))
def sin (x : Box) : Box := x.sincos.1
def cos (x : Box) : Box := x.sincos.2

private theorem smallTrig_sound {z : Box} {x : ℝ} (h : z.Contains x) (hu : |x| ≤ 1/128) :
    (smallTrig z).1.Contains (Real.sin x) ∧ (smallTrig z).2.Contains (Real.cos x) := by
  have hx : |x| ≤ 1 := by linarith
  have hs := Real.sin_bound hx
  have hc := Real.cos_bound hx
  have h5 := pow_le_pow_left₀ (abs_nonneg x) hu 5
  have h4 := pow_le_pow_left₀ (abs_nonneg x) hu 4
  have hs' : |Real.sin x - (x-x^3/6)| ≤ 1/1099511627776 := by linarith
  have hc' : |Real.cos x - (1-x^2/2)| ≤ 1/4294967296 := by linarith
  have hse : (Box.finite (-1/1099511627776) (1/1099511627776)).Contains (Real.sin x - (x-x^3/6)) := by
    convert abs_le.mp hs' using 1
    norm_num [Contains]
  have hce : (Box.finite (-1/4294967296) (1/4294967296)).Contains (Real.cos x - (1-x^2/2)) := by
    convert abs_le.mp hc' using 1
    norm_num [Contains]
  have h6 : (ofRat (1/6)).Contains (1/6:ℝ) := by simpa using ofRat_contains (1/6)
  have h2 : (ofRat (1/2)).Contains (1/2:ℝ) := by simpa using ofRat_contains (1/2)
  have h1 : (ofNat 1).Contains (1:ℝ) := by simpa using ofNat_contains 1
  constructor
  · have hs0 := sub_contains h (mul_contains (mul_contains h (mul_contains h h)) h6)
    convert add_contains hs0 hse using 1
    · rfl
    · ring
  · have hc0 := sub_contains h1 (mul_contains (mul_contains h h) h2)
    convert add_contains hc0 hce using 1
    · rfl
    · ring

private theorem doubleTrig_sound {z : Box × Box} {x : ℝ}
    (h : z.1.Contains (Real.sin x) ∧ z.2.Contains (Real.cos x)) :
    (doubleTrig z).1.Contains (Real.sin (2*x)) ∧ (doubleTrig z).2.Contains (Real.cos (2*x)) := by
  have h1 : (ofNat 1).Contains (1:ℝ) := by simpa using ofNat_contains 1
  constructor
  · rw [Real.sin_two_mul,two_mul]
    exact mul_contains (add_contains h.1 h.1) h.2
  · rw [Real.cos_two_mul_eq_one_sub]
    convert sub_contains h1 (mul_contains (add_contains h.1 h.1) h.1) using 1
    · rfl
    · ring

private theorem iterateTrig_sound (n : ℕ) {z : Box × Box} {x : ℝ}
    (h : z.1.Contains (Real.sin x) ∧ z.2.Contains (Real.cos x)) :
    (iterateTrig n z).1.Contains (Real.sin ((2:ℝ)^n*x)) ∧
      (iterateTrig n z).2.Contains (Real.cos ((2:ℝ)^n*x)) := by
  induction n generalizing x z with
  | zero => simpa [iterateTrig] using h
  | succ n ih =>
    simpa [iterateTrig,pow_succ,mul_assoc] using ih (doubleTrig_sound h)

theorem sincos_contains {i : Box} {x : ℝ} (hx : i.Contains x) (h0 : 0 ≤ x) (h2pi : x ≤ 2*Real.pi) :
    i.sincos.1.Contains (Real.sin x) ∧ i.sincos.2.Contains (Real.cos x) := by
  have hstep : (ofRat (1/1024)).Contains (1/1024 : ℝ) := by simpa using ofRat_contains (1/1024)
  have hsmall : |x*(1/1024)| ≤ (1/128 : ℝ) := by
    rw [abs_of_nonneg (by positivity)]
    linarith [Real.pi_lt_four]
  have h := iterateTrig_sound 10 (smallTrig_sound (mul_contains hx hstep) hsmall)
  norm_num at h
  rw [show (1024:ℝ)*(x*(1/1024))=x by ring] at h
  exact h

theorem sin_contains {i : Box} {x : ℝ} (hx : i.Contains x) (h0 : 0 ≤ x) (h2pi : x ≤ 2*Real.pi) :
    i.sin.Contains (Real.sin x) := (sincos_contains hx h0 h2pi).1
theorem cos_contains {i : Box} {x : ℝ} (hx : i.Contains x) (h0 : 0 ≤ x) (h2pi : x ≤ 2*Real.pi) :
    i.cos.Contains (Real.cos x) := (sincos_contains hx h0 h2pi).2

end Box
end CircleInterval
