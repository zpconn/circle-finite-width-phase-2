module

public import CircleInterval
import all CircleInterval
import Mathlib.Tactic

public section
namespace CircleInterval
namespace Box

/-- Direct circle node angle. The denominator guard in interval division
also covers an invalid n=0, while the angle lemma uses the real division convention. -/
def gridAngle (n k : ℕ) : Box := ((ofNat (2*k)).mul piBox).div (ofNat n)

theorem gridAngle_contains (n k : ℕ) : (gridAngle n k).Contains ((2*Real.pi/n)*k) := by
  have h := div_contains (mul_contains (ofNat_contains (2*k)) piBox_contains) (ofNat_contains n)
  convert h using 1
  · rfl
  · push_cast
    ring

def gridSincos (n k : ℕ) : Box × Box := (gridAngle n k).sincos

theorem gridSincos_contains {n k : ℕ} (hk : k < n) :
    (gridSincos n k).1.Contains (Real.sin ((2*Real.pi/n)*k)) ∧
      (gridSincos n k).2.Contains (Real.cos ((2*Real.pi/n)*k)) := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hk
  have hr : (k:ℝ) ≤ n := by exact_mod_cast hk.le
  apply sincos_contains (gridAngle_contains n k) (by positivity)
  field_simp
  nlinarith [mul_nonneg (sub_nonneg.mpr hr) Real.pi_pos.le]

def widthLE : Box → ℚ → Bool
  | .whole,_ => false
  | .finite l h,d => decide (h-l ≤ d)

theorem widthLE_sound {i : Box} {d : ℚ} {x y : ℝ} (hx : i.Contains x)
    (hy : i.Contains y) (hc : i.widthLE d = true) : |x-y| ≤ (d : ℝ) := by
  cases i with
  | whole => contradiction
  | finite l h =>
    have hh : h-l ≤ d := of_decide_eq_true hc
    have hr : (h:ℝ) - l ≤ d := by exact_mod_cast hh
    apply abs_le.mpr
    obtain ⟨hx₁,hx₂⟩ := hx
    obtain ⟨hy₁,hy₂⟩ := hy
    constructor <;> linarith

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
/-- A kernel-reduced precision test across the complete 47-node grid. -/
theorem grid47_precision : (List.range 47).all (fun i =>
    let p := gridSincos 47 i
    p.1.widthLE (1/10000000) && p.2.widthLE (1/10000000)) = true := by decide +kernel

end Box
end CircleInterval
