module

public import CircleFourthEigen
import all CircleGridSpectrum
import all CircleSpectrum
import Mathlib.Tactic

/-! The low grid eigenvalues used in the regular-face coefficient converge
to the exact tangent-kernel Fourier coefficients. The alias limit applies
along all positive integer grids, including the odd subsequence. -/
public section
noncomputable section
open Filter Topology Real CircleGridSpectrum CircleSpectrum
namespace CircleKappaSpectrumLimit

@[expose] def aliasRate (τ : ℝ) (r : ℤ) (N : ℕ) : ℝ :=
  aliasValue (tangentCoeff τ) (r : ZMod N)

theorem alias_tendsto (a : ℤ → ℝ) (ha : Summable a) (r : ℤ) :
    Tendsto (fun N : ℕ => aliasValue a (r : ZMod N)) atTop (𝓝 (a r)) :=
  CircleFourthEigen.alias_limit a ha.norm r

/-- Affine rate dependence extends absolute summability from the two
reference rates to the whole real line. -/
theorem tangent_summable (τ : ℝ) : Summable (tangentCoeff τ) := by
  have h₀ := tangentCoeff_summable 0 (by norm_num) (by norm_num)
  have h₁ := tangentCoeff_summable 1 (by norm_num) (by norm_num)
  refine (h₀.add ((h₁.sub h₀).mul_left τ)).congr fun k => ?_
  by_cases h : Even k
  · simp only [tangentCoeff, h, ↓reduceIte, ntkEven]
    ring
  · by_cases h' : k.natAbs = 1
    · simp [tangentCoeff,h,h']
      ring
    · simp [tangentCoeff,h,h']

theorem zero_limit (τ : ℝ) :
    Tendsto (aliasRate τ 0) atTop (𝓝 ((2+τ)/π^2)) := by
  have h := alias_tendsto (tangentCoeff τ) (tangent_summable τ) 0
  have hc : tangentCoeff τ 0 = (2+τ)/π^2 := by simp [tangentCoeff,ntkEven]
  rw [← hc]
  exact h

theorem first_limit (τ : ℝ) :
    Tendsto (aliasRate τ 1) atTop (𝓝 ((1+τ)/8)) := by
  have h := alias_tendsto (tangentCoeff τ) (tangent_summable τ) 1
  have hc : tangentCoeff τ 1 = (1+τ)/8 := by norm_num [tangentCoeff]
  rw [← hc]
  exact h

/-- Normalized circle row on the constant grid mode. -/
theorem row_factor_limit (τ : ℝ) (hτ : τ ≠ -2) :
    Tendsto (fun N => ((2+τ)/π^2) / aliasRate τ 0 N) atTop (𝓝 1) := by
  have hn : ((2+τ)/π^2) ≠ 0 := div_ne_zero (by contrapose! hτ; linarith) (pow_ne_zero _ pi_ne_zero)
  rw [← div_self hn]
  exact (tendsto_const_nhds (x := (2+τ)/π^2)).div (zero_limit τ) hn

end CircleKappaSpectrumLimit
