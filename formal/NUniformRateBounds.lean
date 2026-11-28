module

public import KappaSpectrumLimit
import all CircleGridSpectrum
import all CircleSpectrum
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

/-! Effective two-mode alias and projected row bounds for every N ≥ 99. -/
public section
noncomputable section
open Real CircleGridSpectrum CircleSpectrum CircleKappaSpectrumLimit
namespace CircleKappaUniformRate

/-- Reindex the exact Fourier eigenvalue by its complete congruence class. -/
theorem alias_progression {N : ℕ} (hN : 0 < N) (τ : ℝ) (r : ℤ) :
    aliasRate τ r N = ∑' j : ℤ, tangentCoeff τ (r+(N:ℤ)*j) := by
  let g (j : ℤ) := r+(N:ℤ)*j
  let f (k : ℤ) := if (k:ZMod N)=(r:ZMod N) then tangentCoeff τ k else 0
  have hn : (N:ℤ) ≠ 0 := by exact_mod_cast hN.ne'
  have inj : Function.Injective g := fun a b hab =>
    mul_left_cancel₀ hn (add_left_cancel (show r+(N:ℤ)*a=r+(N:ℤ)*b from hab))
  have hs : Function.support f ⊆ Set.range g := by
    intro k hk
    have eqr : (k:ZMod N)=(r:ZMod N) := by
      by_contra h
      exact hk (by simp [f,h])
    obtain ⟨j,hj⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (k-r) N).mp (by simp [eqr])
    exact ⟨j,by unfold g; omega⟩
  change ∑' k, f k = _
  rw [← inj.tsum_eq hs]
  apply tsum_congr
  intro j
  simp [f,g]

/-- An explicit summable envelope valid at every noncentral frequency on
both of the large-grid alias progressions. -/
theorem coefficient_envelope {τ : ℝ} (hτ' : τ ≤ 2) {k : ℤ} (hk : 4 ≤ (k:ℝ)^2) :
    tangentCoeff τ k ≤ 16/(π^2*(k:ℝ)^2) := by
  by_cases he : Even k
  · simp only [tangentCoeff,he,ite_true,ntkEven]
    have hn : 2+τ*(1+(k:ℝ)^2) ≤ 4*(k:ℝ)^2 := by
      nlinarith [mul_le_mul_of_nonneg_right hτ' (show 0 ≤ 1+(k:ℝ)^2 by positivity)]
    have hz : 0 < (k:ℝ)^2-1 := by linarith
    have hd : 0 < (k:ℝ)^2 := by linarith
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    have hh : (2+τ*(1+(k:ℝ)^2))*(k:ℝ)^2 ≤ 16*((k:ℝ)^2-1)^2 := by
      nlinarith [mul_le_mul_of_nonneg_right hn (sq_nonneg (k:ℝ)),
        mul_nonneg (show 0 ≤ (k:ℝ)^2-4 by linarith) (sq_nonneg (k:ℝ))]
    linarith only [mul_le_mul_of_nonneg_left hh (sq_nonneg π)]
  · have h1 : k.natAbs ≠ 1 := by
      intro h
      have hor : k=1 ∨ k= -1 := by omega
      rcases hor with h'|h' <;> subst k <;> norm_num at hk
    simp only [tangentCoeff, he, h1, ite_false]
    positivity

theorem two_sided_basel : (∑' j : ℤ, 1/(j:ℝ)^2) = π^2/3 := by
  let f := fun j : ℤ => 1/(j:ℝ)^2
  have he : Function.Even f := by intro j; simp [f]
  have hs : Summable f := Real.summable_one_div_int_pow.mpr (by decide : 1<2)
  rw [tsum_int_eq_zero_add_two_mul_tsum_pnat he hs,
    tsum_pnat_eq_tsum_succ (f:=fun n : ℕ => f (n:ℤ))]
  have hb := (hasSum_nat_add_iff' 1).mpr hasSum_zeta_two
  have hb' : (∑' n : ℕ, f ((n+1:ℕ):ℤ)) = π^2/6 := by
    simpa [f] using hb.tsum_eq
  rw [hb']
  simp [f]
  ring

/-- Every nonzero alias at modes zero and one lies at least 98|j| from zero. -/
theorem alias_separation {N : ℕ} (hN : 99 ≤ N) {r j : ℤ} (hr : r=0 ∨ r=1) (hj : j ≠ 0) :
    (98:ℝ)^2*(j:ℝ)^2 ≤ ((r+(N:ℤ)*j:ℤ):ℝ)^2 := by
  have hn : (99:ℝ) ≤ N := by exact_mod_cast hN
  have hj' : 1 ≤ |(j:ℝ)| := by
    have hh : (1:ℤ) ≤ |j| := (Int.add_one_le_iff.mpr (abs_pos.mpr hj))
    exact_mod_cast hh
  have hr' : |(r:ℝ)| ≤ 1 := by rcases hr with h|h <;> subst r <;> norm_num
  have b := abs_sub (r+(N:ℝ)*j) (r:ℝ)
  rw [add_sub_cancel_left,abs_mul,abs_of_nonneg (Nat.cast_nonneg N)] at b
  have hl : 98*|(j:ℝ)| ≤ |(r:ℝ)+(N:ℝ)*j| := by
    nlinarith [mul_nonneg (show 0 ≤ (N:ℝ)-99 by linarith) (abs_nonneg (j:ℝ))]
  have hs := pow_le_pow_left₀ (show 0 ≤ 98*|(j:ℝ)| by positivity) hl 2
  push_cast
  simpa only [mul_pow,sq_abs] using hs

/-- Effective error for the two rates, valid at both parities and uniformly
in the layer rate from zero through two. -/
theorem alias_error {N : ℕ} (hN : 99 ≤ N) {r : ℤ} (hr : r=0 ∨ r=1)
    {τ : ℝ} (hτ : 0 ≤ τ) (hu : τ ≤ 2) :
    tangentCoeff τ r ≤ aliasRate τ r N ∧
    aliasRate τ r N ≤ tangentCoeff τ r + 16/(3*98^2) := by
  let g := fun j : ℤ => tangentCoeff τ (r+(N:ℤ)*j)
  have hn : (N:ℤ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have inj : Function.Injective (fun j : ℤ => r+(N:ℤ)*j) :=
    fun _ _ hab => mul_left_cancel₀ hn (add_left_cancel hab)
  have hg : Summable g := (tangentCoeff_summable τ hτ hu).comp_injective inj
  let D := 16/(π^2*98^2)
  let b := fun j : ℤ => (if j=0 then tangentCoeff τ r else 0)+D*(1/(j:ℝ)^2)
  have hδ := hasSum_ite_eq (0:ℤ) (tangentCoeff τ r)
  have hb : Summable b := hδ.summable.add
    ((Real.summable_one_div_int_pow.mpr (by decide : 1<2)).mul_left D)
  have major (j : ℤ) : g j ≤ b j := by
    by_cases hj : j=0
    · simp [g,b,hj]
    · have hs := alias_separation hN hr hj
      have hjabs : (1:ℤ) ≤ |j| := (Int.add_one_le_iff.mpr (abs_pos.mpr hj))
      have hjone : (1:ℝ) ≤ |(j:ℝ)| := by exact_mod_cast hjabs
      have hj2 : (1:ℝ) ≤ (j:ℝ)^2 := by simpa using pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1) hjone 2
      have hk : 4 ≤ ((r+(N:ℤ)*j:ℤ):ℝ)^2 := by linarith
      apply (coefficient_envelope hu hk).trans
      simp only [b,hj,ite_false,zero_add,D]
      rw [show 16/(π^2*98^2)*(1/(j:ℝ)^2)=16/(π^2*(98^2*(j:ℝ)^2)) by ring]
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (mul_le_mul_of_nonneg_left hs (sq_nonneg π))
  rw [alias_progression (by omega : 0 < N)]
  change tangentCoeff τ r ≤ ∑' j, g j ∧ ∑' j, g j ≤ _
  constructor
  · simpa [g] using hg.le_tsum (0:ℤ) (fun j _ => tangentCoeff_nonneg hτ _)
  · refine (hg.tsum_le_tsum major hb).trans_eq ?_
    change (∑' j : ℤ, ((if j=0 then tangentCoeff τ r else 0)+D*(1/(j:ℝ)^2)))=_
    rw [hδ.summable.tsum_add ((Real.summable_one_div_int_pow.mpr (by decide : 1<2)).mul_left D),
      hδ.tsum_eq,tsum_mul_left,two_sided_basel]
    unfold D
    field_simp [pi_ne_zero]

/-- The normalized population row on the grid constant mode. -/
@[expose] def rowFactor (τ : ℝ) (N : ℕ) := ((2+τ)/π^2)/aliasRate τ 0 N

/-- Named fields for the two mode eigenvalues and the projected circle row. -/
structure RateBox (τ : ℝ) (N : ℕ) (amin amax bmin bmax : ℝ) : Prop where
  zero : aliasRate τ 0 N ∈ Set.Ioo amin amax
  first : aliasRate τ 1 N ∈ Set.Ioo bmin bmax
  row : rowFactor τ N ∈ Set.Ioo 0.99 1.01

private theorem row_box {N : ℕ} {τ : ℝ} (hN : 99 ≤ N) (hτ : 0 ≤ τ) (hu : τ ≤ 2)
    (hmin : 0.25 < (2+τ)/π^2) : rowFactor τ N ∈ Set.Ioo 0.99 1.01 := by
  have h := alias_error hN (r:=0) (Or.inl rfl) hτ hu
  have hform : tangentCoeff τ 0 = (2+τ)/π^2 := by simp [tangentCoeff,ntkEven]
  rw [hform] at h
  have hp : 0 < aliasRate τ 0 N := by linarith [h.1]
  constructor
  · apply (lt_div_iff₀ hp).mpr
    linarith [h.2]
  · apply (div_lt_iff₀ hp).mpr
    linarith [h.1]

/-- Uniform slow and fast enclosures with their *actual* alias spectra.
The proof holds for all grid parities. -/
theorem large_grid_rates {N : ℕ} (hN : 99 ≤ N) :
    RateBox (1/2) N 0.253 0.255 0.1874 0.19 ∧ RateBox 2 N 0.405 0.408 0.3749 0.378 := by
  have hpi : (3.1415:ℝ)^2 < π^2 := sq_lt_sq' (by linarith [pi_pos]) pi_gt_d4
  have hpu : π^2 < (3.1416:ℝ)^2 := sq_lt_sq' (by linarith [pi_pos]) pi_lt_d4
  have hp : 0 < π^2 := by positivity
  have zform (τ : ℝ) : tangentCoeff τ 0 = (2+τ)/π^2 := by simp [tangentCoeff,ntkEven]
  have fform (τ : ℝ) : tangentCoeff τ 1 = (1+τ)/8 := by norm_num [tangentCoeff]
  have sz := alias_error hN (r:=0) (Or.inl rfl) (τ:=(1/2)) (by norm_num) (by norm_num)
  have sf := alias_error hN (r:=1) (Or.inr rfl) (τ:=(1/2)) (by norm_num) (by norm_num)
  have fz := alias_error hN (r:=0) (Or.inl rfl) (τ:=2) (by norm_num) (by norm_num)
  have ff := alias_error hN (r:=1) (Or.inr rfl) (τ:=2) (by norm_num) (by norm_num)
  rw [zform] at sz fz
  rw [fform] at sf ff
  have slo : 0.253 < (2+(1/2:ℝ))/π^2 := (lt_div_iff₀ hp).mpr (by linarith)
  have shi : (2+(1/2:ℝ))/π^2 < 0.254 := (div_lt_iff₀ hp).mpr (by linarith)
  have flo : 0.405 < (2+(2:ℝ))/π^2 := (lt_div_iff₀ hp).mpr (by linarith)
  have fhi : (2+(2:ℝ))/π^2 < 0.406 := (div_lt_iff₀ hp).mpr (by linarith)
  exact ⟨⟨⟨slo.trans_le sz.1,by linarith [sz.2]⟩,⟨by linarith [sf.1],by linarith [sf.2]⟩,
    row_box hN (by norm_num) (by norm_num) (by linarith)⟩,
    ⟨⟨flo.trans_le fz.1,by linarith [fz.2]⟩,⟨by linarith [ff.1],by linarith [ff.2]⟩,
    row_box hN (by norm_num) (by norm_num) (by linarith)⟩⟩

end CircleKappaUniformRate
