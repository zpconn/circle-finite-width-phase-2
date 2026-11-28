module
public import KappaLargeGrid
public import NUniformRateBounds
import all KappaLargeGrid
import Mathlib.Tactic

/-! A weighted lower bound for the *actual* mixed gate histories. Weak faces are
charged to the nonnegative angular weight 1-c², whose exact grid average is one half. -/
public section
noncomputable section
open Real
namespace CircleKappaLargeGrid

@[expose] def constAmplitude (af bf aslow bs rf rs : ℝ) := 4*rf*H af bf - rs*H aslow bs/4
@[expose] def cosAmplitude (bf bs rf rs : ℝ) := 4*rf*J bf-rs*J bs/4

structure WeightBounds (af bf aslow bs rf rs : ℝ) : Prop where
  fast_pos : 0<bf
  fast_order : bf≤af
  slow_pos : 0<bs
  slow_order : bs≤aslow
  fast_weight : rf ∈ Set.Icc (0:ℝ) 1.01
  slow_weight : rs ∈ Set.Icc (0:ℝ) 1.01
  fast_H : H af bf ≤ 3.5
  fast_J : J bf ≤ 3.6
  slow_H : H aslow bs ≤ 12.5
  slow_J : J bs ≤ 14.5
  amplitude : |constAmplitude af bf aslow bs rf rs| + |cosAmplitude bf bs rf rs| ≤ 28

private theorem weak_geometry {N c C : ℝ} (hn : 99≤N) (hc : |c|≤1)
    (hC : |C-c/4| ≤ 1/(4*N)) (weak : |C| ≤ mag c/(2*N)) :
    |c|≤0.051 ∧ mag c≤1.051 ∧ N*|C|≤0.526 ∧ N*reach N c C≤1.052 := by
  have hN : 0<N := by linarith
  have h1 : |1+c|≤1+|c| := by simpa using abs_add_le (1:ℝ) c
  have hM : mag c≤2 := max_le (by linarith) (by linarith)
  have hC1 : |C| *(2*N)≤ mag c := (le_div_iff₀ (by positivity)).mp weak
  have hN1 : N*|C| ≤ 1 := by nlinarith
  have hw : |c/4| ≤ |C|+|C-c/4| := by
    have h := abs_sub C (C-c/4)
    rwa [show C-(C-c/4)=c/4 by ring] at h
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<4)] at hw
  have hs := mul_le_mul_of_nonneg_right hw hN.le
  have hD := (le_div_iff₀ (by positivity : (0:ℝ)<4*N)).mp hC
  have hcN : N*|c| ≤ 5 := by nlinarith
  have hsmall : |c|≤0.051 := by nlinarith [mul_nonneg (sub_nonneg.mpr hn) (abs_nonneg c)]
  have hm : mag c ≤ 1.051 := max_le (by linarith) (by linarith)
  have hNc : N*|C|≤0.526 := by nlinarith
  refine ⟨hsmall,hm,hNc,?_⟩
  unfold reach
  rw [mul_add]
  have heq : N*(mag c/(2*N))=mag c/2 := by field_simp
  linarith [heq]

private theorem weak_error {N a b c C h j : ℝ} (f : FaceTrace N a b c C)
    (hn : 0<N) (hb : 0<b) (hba : b≤a) (hm : mag c≤1.051)
    (hNc : N*|C|≤0.526) (hNr : N*reach N c C≤1.052) (hc : |c|≤0.051)
    (hh : H a b≤h) (hj : J b≤j) :
    N*|f.value - |C| *(H a b+c*J b)| ≤ (4*0.526+1.051)*1.052*j+0.526*(h+0.051*j) := by
  have hM : 0 ≤ mag c := (abs_nonneg _).trans (le_max_left _ _)
  have hr : 0≤reach N c C := add_nonneg (abs_nonneg _) (div_nonneg hM (by positivity))
  have hpH : 0≤ H a b := by unfold H; have := hb.trans_le hba; positivity
  have hpJ : 0≤ J b := by unfold J; positivity
  have hNN := (mul_nonneg hn.le (abs_nonneg C))
  have hT : N*weakCost N b c C ≤ (4*0.526+1.051)*1.052*j := by
    calc
      _ = (4*(N*|C|)+mag c)*(N*reach N c C)*J b := by unfold weakCost; ring
      _ ≤ _ := by
        have h0 : 0≤4*(N*|C|)+mag c := by positivity
        have h1 : 4*(N*|C|)+mag c ≤ 4*0.526+1.051 := by linarith
        exact mul_le_mul (mul_le_mul h1 hNr (mul_nonneg hn.le hr) (by norm_num)) hj hpJ
          (by norm_num)
  have hab : |H a b+c*J b|≤ h+0.051*j := by
    have hi := abs_add_le (H a b) (c*J b)
    rw [abs_of_nonneg hpH,abs_mul,abs_of_nonneg hpJ] at hi
    exact hi.trans (add_le_add hh (mul_le_mul hc hj hpJ (by norm_num)))
  have hB := f.bounded hn hb hba
  have hT' := (mul_le_mul_of_nonneg_left hB hn.le).trans hT
  have hP := mul_le_mul hNc hab (abs_nonneg _) (by norm_num)
  have hsub := mul_le_mul_of_nonneg_left (abs_sub f.value (|C| *(H a b+c*J b))) hn.le
  rw [abs_mul,abs_abs] at hsub
  nlinarith

/-- The two rate histories need not coincide, including their sliding selections. -/
theorem weighted_face_error {N af bf aslow bs rf rs c C : ℝ}
    (f : FaceTrace N af bf c C) (s : FaceTrace N aslow bs c C)
    (h : WeightBounds af bf aslow bs rf rs) (hn : 99≤N) (hc : |c|≤1)
    (hC : |C-c/4| ≤ 1/(4*N)) :
    abs ((4*rf*f.value-rs*s.value/4) - |c| /4*(constAmplitude af bf aslow bs rf rs + cosAmplitude bf bs rf rs*c)) ≤ (80*(1-c^2)+7)/N := by
  let A := constAmplitude af bf aslow bs rf rs
  let B := cosAmplitude bf bs rf rs
  have hN : 0<N := by linarith
  have hi := abs_le.mp hc
  have hsq : c^2≤1 := by nlinarith [mul_nonneg (sub_nonneg.mpr hi.2) (by linarith [hi.1] : 0≤1+c)]
  have heq : 4*rf*(|C| *(H af bf+c*J bf)) - rs*(|C| *(H aslow bs+c*J bs))/4 =
      |C| *(A+B*c) := by dsimp [A,B,constAmplitude,cosAmplitude]; ring
  have hAB : |A+B*c| ≤ 28 := by
    have ht := abs_add_le A (B*c)
    rw [abs_mul] at ht
    linarith [h.amplitude,mul_le_mul_of_nonneg_left hc (abs_nonneg B)]
  have hd : abs (|C| - |c|/4) ≤ 1/(4*N) := by
    have hp := (abs_abs_sub_abs_le_abs_sub C (c/4)).trans hC
    simpa [abs_div] using hp
  have hang : N*abs (|C| *(A+B*c)-|c|/4*(A+B*c)) ≤ 7 := by
    rw [←sub_mul,abs_mul]
    have hh := mul_le_mul hd hAB (abs_nonneg _) (by positivity : 0≤1/(4*N))
    have hmul := mul_le_mul_of_nonneg_left hh hN.le
    calc
      _ ≤ _ := hmul
      _ = _ := by field_simp; ring
  have raw : N*abs ((4*rf*f.value-rs*s.value/4)-|C| *(A+B*c)) ≤ 80*(1-c^2) := by
    by_cases reg : mag c/(2*N) < |C|
    · rw [f.regular hN h.fast_pos h.fast_order reg,s.regular hN h.slow_pos h.slow_order reg,
        heq,sub_self,abs_zero,mul_zero]
      linarith
    · obtain ⟨hc',hm,hNc,hNr⟩ := weak_geometry hn hc hC (le_of_not_gt reg)
      have ef := weak_error f hN h.fast_pos h.fast_order hm hNc hNr hc' h.fast_H h.fast_J
      have es := weak_error s hN h.slow_pos h.slow_order hm hNc hNr hc' h.slow_H h.slow_J
      let dF := f.value - |C| *(H af bf+c*J bf)
      let dS := s.value - |C| *(H aslow bs+c*J bs)
      have hF : N*|dF|≤15 := by dsimp [dF]; linarith
      have hS : N*|dS|≤58 := by dsimp [dS]; linarith
      have hrf := h.fast_weight
      have hrs := h.slow_weight
      have hprodF := mul_le_mul hrf.2 hF (mul_nonneg hN.le (abs_nonneg _)) (by norm_num : (0:ℝ)≤1.01)
      have hprodS := mul_le_mul hrs.2 hS (mul_nonneg hN.le (abs_nonneg _)) (by norm_num : (0:ℝ)≤1.01)
      have hh := mul_le_mul_of_nonneg_left (abs_sub (4*rf*dF) (rs*dS/4)) hN.le
      simp only [abs_mul,abs_div,abs_of_nonneg hrf.1,abs_of_nonneg hrs.1,abs_of_nonneg (by norm_num : (0:ℝ)≤4)] at hh
      have hrewrite : (4*rf*f.value-rs*s.value/4)-|C| *(A+B*c) = 4*rf*dF-rs*dS/4 := by
        rw [←heq]; dsimp [dF,dS]; ring
      rw [hrewrite]
      have hq2 := pow_le_pow_left₀ (abs_nonneg c) hc' 2
      rw [sq_abs] at hq2
      nlinarith
  let F := 4*rf*f.value-rs*s.value/4
  let P := |C| *(A+B*c)
  let Q := |c| /4*(A+B*c)
  change |F-Q|≤(80*(1-c^2)+7)/N
  apply (le_div_iff₀ hN).mpr
  calc
    |F-Q| *N ≤ (|F-P|+|P-Q|)*N := mul_le_mul_of_nonneg_right (abs_sub_le F P Q) hN.le
    _ = N*|F-P|+N*|P-Q| := by ring
    _ ≤ _ := add_le_add raw hang

theorem weighted_face_lower {N af bf aslow bs rf rs c C : ℝ}
    (f : FaceTrace N af bf c C) (s : FaceTrace N aslow bs c C)
    (h : WeightBounds af bf aslow bs rf rs) (hn : 99≤N) (hc : |c|≤1)
    (hC : |C-c/4| ≤ 1/(4*N)) :
    |c| /4*(constAmplitude af bf aslow bs rf rs + cosAmplitude bf bs rf rs*c)
      - (80*(1-c^2)+7)/N ≤ 4*rf*f.value-rs*s.value/4 := by
  linarith [(abs_le.mp (weighted_face_error f s h hn hc hC)).1]

open CircleKappaSpectrumLimit CircleKappaUniformRate

/-- Spectral and amplitude enclosures at the empirical modes, uniformly over the large grids. -/
theorem grid_weight_bounds {N : ℕ} (hN : 99≤N) :
    let af := aliasRate 2 0 N
    let bf := aliasRate 2 1 N
    let aslow := aliasRate (1/2) 0 N
    let bs := aliasRate (1/2) 1 N
    let rf := rowFactor 2 N
    let rs := rowFactor (1/2) N
    WeightBounds af bf aslow bs rf rs ∧
      10 ≤ constAmplitude af bf aslow bs rf rs ∧
      0 ≤ cosAmplitude bf bs rf rs ∧ cosAmplitude bf bs rf rs ≤ 12 := by
  obtain ⟨boxS,boxF⟩ := large_grid_rates hN
  generalize haf : aliasRate 2 0 N = af at *
  generalize hbf : aliasRate 2 1 N = bf at *
  generalize haslow : aliasRate (1/2) 0 N = aslow at *
  generalize hbs : aliasRate (1/2) 1 N = bs at *
  generalize hrf : rowFactor 2 N = rf at *
  generalize hrs : rowFactor (1/2) N = rs at *
  obtain ⟨haF, hbF, hrF⟩ := boxF
  obtain ⟨haS, hbS, hrS⟩ := boxS
  rw [haf] at haF
  rw [hbf] at hbF
  rw [haslow] at haS
  rw [hbs] at hbS
  rw [hrf] at hrF
  rw [hrs] at hrS
  rcases haF with ⟨aflo,afhi⟩
  rcases hbF with ⟨bflo,bfhi⟩
  rcases hrF with ⟨rflo,rfhi⟩
  rcases haS with ⟨aslo,ashi⟩
  rcases hbS with ⟨bslo,bshi⟩
  rcases hrS with ⟨rslo,rshi⟩
  have bhf : 0<bf := by linarith
  have bhs : 0<bs := by linarith
  have rf0 : 0≤rf := by linarith
  have rs0 : 0≤rs := by linarith
  have denom {a b l u l' u' : ℝ} (ha : l≤a) (ha' : a≤u) (hb : l'≤b) (hb' : b≤u')
      (hl : 0≤l) (hl' : 0≤l') :
      l'*(l+l') ≤ b*(a+b) ∧ b*(a+b) ≤ u'*(u+u') := by
    exact ⟨mul_le_mul hb (add_le_add ha hb) (add_nonneg hl hl') (hl'.trans hb),
      mul_le_mul hb' (add_le_add ha' hb') (add_nonneg (hl.trans ha) (hl'.trans hb)) (hl'.trans (hb.trans hb'))⟩
  have dF := denom aflo.le afhi.le bflo.le bfhi.le (by norm_num) (by norm_num)
  have dS := denom aslo.le ashi.le bslo.le bshi.le (by norm_num) (by norm_num)
  have hdF : 0<bf*(af+bf) := by linarith [dF.1]
  have hdS : 0<bs*(aslow+bs) := by linarith [dS.1]
  have hFl : 3.35 ≤ H af bf := (le_div_iff₀ hdF).2 (by linarith [dF.2])
  have hFu : H af bf ≤ 3.5 := (div_le_iff₀ hdF).2 (by linarith [dF.1])
  have hSl : 0 ≤ H aslow bs := one_div_nonneg.mpr hdS.le
  have hSu : H aslow bs ≤ 12.5 := (div_le_iff₀ hdS).2 (by linarith [dS.1])
  have bF0 := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤0.3749) bflo.le 2
  have bF1 := pow_le_pow_left₀ bhf.le bfhi.le 2
  have bS0 := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤0.1874) bslo.le 2
  have bS1 := pow_le_pow_left₀ bhs.le bshi.le 2
  have bdF : 0<2*bf^2 := by positivity
  have bdS : 0<2*bs^2 := by positivity
  have jFl : 3.4 ≤ J bf := (le_div_iff₀ bdF).2 (by linarith)
  have jFu : J bf ≤ 3.6 := (div_le_iff₀ bdF).2 (by linarith)
  have jSl : 13.8 ≤ J bs := (le_div_iff₀ bdS).2 (by linarith)
  have jSu : J bs ≤ 14.5 := (div_le_iff₀ bdS).2 (by linarith)
  have jS0 : 0 ≤ J bs := by linarith
  have hF0 : 0 ≤ H af bf := by linarith
  have jF0 : 0 ≤ J bf := by linarith
  have aL : 10≤constAmplitude af bf aslow bs rf rs := by
    unfold constAmplitude
    linarith only [mul_le_mul rflo.le hFl (by norm_num) rf0,
      mul_le_mul rshi.le hSu hSl (by norm_num)]
  have aU : constAmplitude af bf aslow bs rf rs ≤ 15 := by
    unfold constAmplitude
    linarith only [mul_le_mul rfhi.le hFu hF0 (by norm_num),mul_nonneg rs0 hSl]
  have bL : 0≤cosAmplitude bf bs rf rs := by
    unfold cosAmplitude
    linarith only [mul_le_mul rflo.le jFl (by norm_num) rf0,
      mul_le_mul rshi.le jSu jS0 (by norm_num)]
  have bU : cosAmplitude bf bs rf rs ≤ 12 := by
    unfold cosAmplitude
    linarith only [mul_le_mul rfhi.le jFu jF0 (by norm_num),
      mul_le_mul rslo.le jSl (by norm_num) rs0]
  refine ⟨⟨bhf,by linarith,bhs,by linarith,⟨rf0,rfhi.le⟩,⟨rs0,rshi.le⟩,hFu,jFu,hSu,jSu,?_⟩,
    aL,bL,bU⟩
  rw [abs_of_nonneg (by linarith : 0≤constAmplitude af bf aslow bs rf rs),abs_of_nonneg bL]
  linarith

end CircleKappaLargeGrid
