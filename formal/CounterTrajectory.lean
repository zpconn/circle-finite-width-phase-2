import CounterClock
import CounterFlow
import Mathlib.Analysis.Calculus.Deriv.Inv
noncomputable section
open Filter Set
open scoped Topology
namespace CircleFiniteWidth.CounterFlow

private def normClock (p x : ℝ) : ℝ := x / Real.sqrt (1-p*x^2)

private theorem normClock_deriv {p x : ℝ} (hx : 0<1-p*x^2) :
    HasDerivAt (normClock p) (1/(Real.sqrt (1-p*x^2))^3) x := by
  let D := Real.sqrt (1-p*x^2)
  have hp : 0<D := Real.sqrt_pos.mpr hx
  have hs : D^2=1-p*x^2 := Real.sq_sqrt hx.le
  have hd := (((((hasDerivAt_id x).pow 2).const_mul p).const_sub 1).sqrt hx.ne')
  have h := (hasDerivAt_id x).div hd hp.ne'
  convert h using 1
  · rfl
  · change 1/D^3 = (1*D-x*(-(p*(2*x^(2-1)*1))/(2*D)))/D^2
    field_simp [hp.ne'];norm_num1;nlinarith

private theorem normClock_factor {τ δ x : ℝ} (h : 0<1-τ*δ^2*x^2) :
    factor τ δ (normClock (τ*δ^2) x) = 1/Real.sqrt (1-τ*δ^2*x^2) := by
  let D := Real.sqrt (1-τ*δ^2*x^2);have hd : D≠0 := (Real.sqrt_pos.mpr h).ne'
  have hs : D^2=1-τ*δ^2*x^2 := Real.sq_sqrt h.le
  change Real.sqrt (1+τ*δ^2*(x/D)^2)=1/D
  have id : 1+τ*δ^2*(x/D)^2=(1/D)^2 := by field_simp [hd];nlinarith
  rw [id,Real.sqrt_sq (by dsimp [D];positivity)]

/-- The residual clock exists at every physical time and approaches the interpolation root. -/
theorem physical_clock {τ δ κ q gain : ℝ} (ht : 0<τ) (hd : 0<δ) (hk : 0<κ)
    (hq : 0<q) (hg : 0<gain) :
    ∃ v : ℝ → ℝ, v 0=0 ∧ Tendsto v atTop (𝓝 (endV τ δ κ q)) ∧
      ∀ t : ℝ, 0≤t → 0≤v t ∧ v t≤endV τ δ κ q ∧
        HasDerivAt v (gain*δ^2*factor τ δ (v t)*(κ-q*v t*factor τ δ (v t))) t := by
  let V := endV τ δ κ q;let C := factor τ δ V;let e := V/C;let p := τ*δ^2
  obtain ⟨hv,hvroot⟩ := endV_spec (δ:=δ) ht.le hk.le hq
  change q*V*C=κ at hvroot;change 0≤V at hv
  have hvp : 0<V := by by_contra! hh;have h0 : V=0 := le_antisymm hh hv;rw [h0] at hvroot;nlinarith
  have hc : 0<C := lt_of_lt_of_le zero_lt_one (factor_ge_one ht.le)
  have hcs : C^2=1+p*V^2 := factor_sq ht.le
  have he : 0<e := div_pos hvp hc
  have hp : 0≤p := by dsimp [p];positivity
  have inv : 1-p*e^2=(1/C)^2 := by dsimp [e];field_simp [hc.ne'];nlinarith
  have heeq : q*e=κ*(1-p*e^2) := by rw [inv,←hvroot];dsimp [e];field_simp
  obtain ⟨w,w0,wend,hwd⟩ := CircleFiniteWidth.CounterClock.riccati hp hk (show 0<gain*δ^2 by positivity) he heeq
  let v := fun t => normClock p (w t)
  have hepos : 0<1-p*e^2 := by rw [inv];positivity
  have hnc : normClock p e=V := by unfold normClock;rw [inv,Real.sqrt_sq (by positivity)];dsimp [e];field_simp
  refine ⟨v,by simp [v,w0,normClock],?_,?_⟩
  · change Tendsto v atTop (𝓝 V)
    rw [←hnc];exact (normClock_deriv hepos).continuousAt.tendsto.comp wend
  · intro t htime; obtain ⟨wpos,wle,wder⟩ := hwd t htime
    have hpow := (sq_le_sq₀ wpos he.le).2 wle
    have hle : 1-p*e^2 ≤ 1-p*(w t)^2 := by nlinarith [mul_le_mul_of_nonneg_left hpow hp]
    have hpos := hepos.trans_le hle
    let D := Real.sqrt (1-p*(w t)^2)
    have hD : 0<D := Real.sqrt_pos.mpr hpos
    have dSq : D^2=1-p*(w t)^2 := Real.sq_sqrt hpos.le
    have dLower : 1/C≤D := by have m := Real.sqrt_le_sqrt hle; rwa [inv,Real.sqrt_sq (by positivity)] at m
    have now : v t=w t/D := rfl
    have cf : factor τ δ (v t)=1/D := normClock_factor hpos
    refine ⟨div_nonneg wpos hD.le,?_,?_⟩
    · rw [now,div_le_iff₀ hD]; have h := mul_le_mul_of_nonneg_left dLower hv
      change w t≤V/C at wle; simpa [div_eq_mul_inv] using wle.trans (by simpa [div_eq_mul_inv] using h)
    · have eq := (normClock_deriv hpos).comp t wder
      change HasDerivAt v ((1/D^3)*(gain*δ^2*(κ*(1-p*(w t)^2)-q*w t))) t at eq
      convert eq using 1
      rw [cf,now,←dSq];field_simp [hD.ne']

private theorem fac_deriv {τ δ v : ℝ} (ht : 0≤τ) :
    HasDerivAt (factor τ δ) (τ*δ^2*v/factor τ δ v) v := by
  have hn : 0 < 1+τ*δ^2*v^2 := by positivity
  have h := ((((hasDerivAt_id v).pow 2).const_mul (τ*δ^2)).const_add 1).sqrt hn.ne'
  convert h using 1
  · rfl
  · change τ*δ^2*v/factor τ δ v=(τ*δ^2*(2*v^(2-1)*1))/(2*factor τ δ v)
    field_simp [show factor τ δ v≠0 by linarith [factor_ge_one (δ:=δ) (v:=v) ht]];ring

theorem amp_continuous (τ δ a d : ℝ) : Continuous (amp τ δ a d) := by unfold amp factor;fun_prop

theorem shift_continuous {τ : ℝ} (δ a d : ℝ) (ht : 0≤τ) : Continuous (shift τ δ a d) := by
  have h (v : ℝ) : factor τ δ v+1≠0 := by linarith [factor_ge_one (δ:=δ) (v:=v) ht]
  have H : Continuous (factor τ δ) := by unfold factor; fun_prop
  unfold shift;fun_prop (disch:=exact h _)

/-- The readout and radial coordinate obey the gradient equations with the common
scalar residual. The perpendicular coordinate is constant. -/
theorem local_derivatives {τ δ a d gain force t : ℝ} {v : ℝ → ℝ}
    (ht : 0<τ) (hd : 0<δ) (hv : HasDerivAt v (gain*δ^2*factor τ δ (v t)*force) t) :
    HasDerivAt (fun t => amp τ δ a d (v t)) (gain*force*signal τ δ a d (v t)) t ∧
    HasDerivAt (fun t => shift τ δ a d (v t)) (gain*force*τ*δ^3*amp τ δ a d (v t)) t := by
  let C := factor τ δ (v t)
  have hc : 0<C := lt_of_lt_of_le zero_lt_one (factor_ge_one ht.le)
  have cder := (fac_deriv (δ:=δ) ht.le).comp t hv
  have ad := (cder.const_mul a).add ((hv.const_mul (1+δ^2*d)).div_const δ)
  constructor
  · convert ad using 1 <;> try rfl
    rw [signal_eq ht.le];change gain*force*(δ*(1+δ^2*d)*C+τ*δ^4*a*v t) =
      a*(τ*δ^2*v t/C*(gain*δ^2*C*force))+(1+δ^2*d)*(gain*δ^2*C*force)/δ
    field_simp;ring
  · have alt (x : ℝ) : shift τ δ a d x=(1+δ^2*d)*(factor τ δ x-1)/δ^2+τ*δ*a*x := by
      unfold shift
      have hn : factor τ δ x+1≠0 := by linarith [factor_ge_one (δ:=δ) (v:=x) ht.le]
      field_simp [hn,hd.ne'];linear_combination -(1+δ^2*d)*(factor_sq (δ:=δ) (v:=x) ht.le)
    simp_rw [alt]
    have zz := (((cder.sub_const 1).const_mul (1+δ^2*d)).div_const (δ^2)).add (hv.const_mul (τ*δ*a))
    convert zz using 1 <;> try rfl
    change gain*force*τ*δ^3*(a*C+(1+δ^2*d)*v t/δ) =
      (1+δ^2*d)*(τ*δ^2*v t/C*(gain*δ^2*C*force))/δ^2+(τ*δ*a)*(gain*δ^2*C*force)
    field_simp;ring

end CircleFiniteWidth.CounterFlow
