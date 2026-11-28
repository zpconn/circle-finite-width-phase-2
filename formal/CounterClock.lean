import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic

noncomputable section
open Filter Set
open scoped Topology
namespace CircleFiniteWidth.CounterClock

/-- An explicit residual clock for `d w/dt=s*(k*(1-p*w²)-q*w)`.
Here `e` is its positive equilibrium and `b=p*e²`. -/
theorem riccati {p q k s e : ℝ} (hp : 0 ≤ p) (hk : 0 < k)
    (hs : 0 < s) (he : 0 < e) (root : q*e=k*(1-p*e^2)) :
    ∃ w : ℝ → ℝ, w 0=0 ∧ Tendsto w atTop (𝓝 e) ∧
      ∀ t : ℝ, 0≤t → 0≤w t ∧ w t≤e ∧
        HasDerivAt w (s*(k*(1-p*(w t)^2)-q*w t)) t := by
  let b := p*e^2
  let L := s*k*(1+b)/e
  have hb : 0≤b := by dsimp [b];positivity
  have hL : 0<L := by dsimp [L];positivity
  let E := fun t : ℝ => Real.exp (-L*t)
  let w := fun t : ℝ => e*(1-E t)/(1+b*E t)
  have hd (t : ℝ) : 0 < 1+b*E t := by dsimp [E];positivity
  have hlimE : Tendsto E atTop (𝓝 0) := by
    apply Real.tendsto_exp_atBot.comp
    exact Filter.Tendsto.const_mul_atTop_of_neg (by linarith : -L<0) tendsto_id
  refine ⟨w, by simp [w,E], ?_, ?_⟩
  · have hh : Tendsto w atTop (𝓝 (e*(1-0)/(1+b*0))) := ((tendsto_const_nhds.mul (tendsto_const_nhds.sub hlimE)).div
          (tendsto_const_nhds.add (tendsto_const_nhds.mul hlimE)) (by norm_num : (1:ℝ)+b*0≠0))
    simpa [w] using hh
  · intro t ht
    have hz : 0<E t := Real.exp_pos _
    have hz1 : E t ≤ 1 := by apply Real.exp_le_one_iff.mpr; exact mul_nonpos_of_nonpos_of_nonneg (by linarith) ht
    have hw : 0≤w t := div_nonneg (mul_nonneg he.le (sub_nonneg.mpr hz1)) (hd t).le
    have hw1 : w t≤e := by apply (div_le_iff₀ (hd t)).2; nlinarith [mul_nonneg (mul_nonneg he.le hb) hz.le]
    refine ⟨hw,hw1,?_⟩
    have Ed : HasDerivAt E (E t*(-L)) t := by
      simpa [E] using ((hasDerivAt_id t).const_mul (-L)).exp
    have d := ((Ed.const_sub 1).const_mul e).div ((Ed.const_mul b).const_add 1) (hd t).ne'
    convert d using 1
    · have qr : q=k*(1-b)/e := (eq_div_iff he.ne').2 root
      rw [qr]
      dsimp only [w,L]
      have hp0 : p=b/e^2 := (eq_div_iff (pow_ne_zero 2 he.ne')).2 rfl
      rw [hp0]
      field_simp [he.ne', (hd t).ne',show b*E t+1≠0 by linarith [hd t]]
      ring

end CircleFiniteWidth.CounterClock
