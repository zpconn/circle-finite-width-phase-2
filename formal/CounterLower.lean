import CounterModel

/-! Uniform positive endpoint shift on the actual Gaussian boxes. -/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology BigOperators
namespace CircleFiniteWidth.CounterLower
open CounterGeometry CounterModel CounterExpectation ActivationBands

theorem radial_bounded {σ : ℝ → ℝ} {B : ℝ} (h : ∀ t, |σ t| ≤ B) (r : ℝ) :
    |radialFeature σ r| ≤ B := by
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const
    (a:=0) (b:=2*π) (f:=fun θ => σ (r*cos θ)) (C:=B)
    (fun x _ => by simpa [Real.norm_eq_abs] using h (r*cos x))
  unfold radialFeature
  rw [abs_div, abs_of_pos (by positivity : 0<2*π), div_le_iff₀ (by positivity)]
  simpa [Real.norm_eq_abs,abs_of_pos (by positivity : 0<2*π),mul_comm] using hint

theorem end_radius_bounds {b k : ℕ} (hb : 8 ≤ b) {s : Seed b}
    (hs : s ∈ box (Pair b) (bandCenter k)) {τ : ℝ} (hp : 0<τ) (hτ : τ≤2)
    (hd : bandHeight k≤1/100) (n : Neuron b) :
    let R := bandCenter k
    let z := endPos s k τ n
    1 ≤ z ∧ R-2 ≤ radius z (s (n.1,2)) ∧ radius z (s (n.1,2)) ≤ R+2 := by
  have h := positions_in_band hb hs hp hτ hd (endClock s k τ)
    (fun i => ⟨endClock_nonneg hb hs hp hτ hd i,le_rfl⟩) n
  change |endPos s k τ n-bandCenter k|≤8/5 at h
  have hz := abs_le.mp h
  have hR := thousand_le_center k
  have hperp := (sample_bounds hs n.1).2.2
  exact ⟨by linarith [hz.1], radius_near (by linarith) h (by linarith)⟩

private theorem small_height : Tendsto bandHeight atTop (𝓝 0) := by
  refine squeeze_zero (fun k => (height_pos k).le) (fun k => height_le_inv_fourth k) ?_
  exact ((tendsto_pow_atTop (α:=ℝ) (by decide : 4≠0)).comp center_tendsto).inv_tendsto_atTop

/-- A drop estimate for the actual angular average, on a single band. -/
def DropAt (k : ℕ) : Prop :=
  ∀ r u : ℝ, bandCenter k-2 ≤ r → r≤u → u≤bandCenter k+2 →
  (u-r)/(8*π*(bandCenter k)^2) ≤ radialFeature sigma r-radialFeature sigma u

private theorem one_neuron {b k : ℕ} (hb : 8≤b) {s : Seed b}
    (hs : s ∈ box (Pair b) (bandCenter k)) (n : Neuron b)
    (hd : bandHeight k ≤ 1/100) (hdK : bandHeight k ≤ minKick b/4)
    (hdK2 : bandHeight k ≤ (minKick b)^2/1280)
    {B : ℝ} (hB : ∀ r, |sigma r| ≤ B)
    (htail : 100*B*bandHeight k*(bandCenter k)^2 ≤ (minKick b)^3/(128*π))
    (drop : DropAt k) :
    (minKick b)^3/(128*π)/(bandHeight k*(bandCenter k)^2) ≤
    endRead s k (1/2) n * radialFeature sigma (radius (endPos s k (1/2) n) (s (n.1,2))) -
    endRead s k 2 n * radialFeature sigma (radius (endPos s k 2 n) (s (n.1,2))) := by
  let δ := bandHeight k
  let R := bandCenter k
  let v := minKick b
  let κ := kick b n.1.1
  let z := endPos s k (1/2) n
  let u := endPos s k 2 n
  let a := endRead s k (1/2) n
  let f := endRead s k 2 n
  let x := radius z (s (n.1,2))
  let y := radius u (s (n.1,2))
  have dpos : 0<δ := height_pos k
  have Rpos : 0<R := by dsimp [R]; linarith [thousand_le_center k]
  have vp : 0<v := minKick_pos (by omega)
  have vk : v≤κ := (kick_range hb n.1.1).1
  obtain ⟨ar,zr⟩ := profile_bounds hb hs (by norm_num : (0:ℝ)<1/2) (by norm_num) hd n
  obtain ⟨af,zf⟩ := profile_bounds hb hs (by norm_num : (0:ℝ)<2) (by norm_num) hd n
  change |a-(baseA s n + κ/δ)| ≤ 50*δ at ar
  change |f-(baseA s n + κ/δ)| ≤ 50*δ at af
  change |(z-s (n.1,1))-(1/2)*κ^2/2| ≤ 160*δ at zr
  change |(u-s (n.1,1))-2*κ^2/2| ≤ 160*δ at zf
  have hzmin : v^2/2 ≤ u-z := by
    have hk2 := (sq_le_sq₀ vp.le (vp.le.trans vk)).2 vk
    change δ ≤ v^2/1280 at hdK2
    nlinarith [(abs_le.mp zr).2,(abs_le.mp zf).1]
  obtain ⟨hz,hrL,_⟩ := end_radius_bounds hb hs (by norm_num : (0:ℝ)<1/2) (by norm_num) hd n
  obtain ⟨_,_,hrU⟩ := end_radius_bounds hb hs (by norm_num : (0:ℝ)<2) (by norm_num) hd n
  have dxy : v^2/4 ≤ y-x := by
    have hu : z≤u := by nlinarith [sq_nonneg v]
    have h := radius_gap hz hu (by linarith [(sample_bounds hs n.1).2.2] : |s (n.1,2)|≤1)
    change (u-z)/2 ≤ y-x at h
    linarith
  have hxy : x≤y := by nlinarith [sq_nonneg v]
  have hF := drop x y hrL hxy hrU
  change (y-x)/(8*π*R^2) ≤ _ at hF
  have hdif : v^2/(32*π*R^2) ≤ radialFeature sigma x-radialFeature sigma y := by
    apply le_trans _ hF
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    nlinarith [mul_nonneg (sub_nonneg.mpr dxy) (show 0≤32*π*R^2 by positivity)]
  have hdiff : |a-f| ≤ 100*δ := abs_le.mpr ⟨by linarith [(abs_le.mp ar).1,(abs_le.mp af).2],
    by linarith [(abs_le.mp ar).2,(abs_le.mp af).1]⟩
  have hhead : v/(2*δ) ≤ a := by
    have ha := (abs_le.mp ar).1
    have hinit := (abs_le.mp (sample_read_bound hs n)).1
    have hdκ : δ≤v/4 := hdK
    have hedge : 3/2 ≤ v/(2*δ) := (le_div_iff₀ (by positivity)).2 (by linarith)
    have hkdiv : v/δ ≤ κ/δ := div_le_div_of_nonneg_right vk dpos.le
    have hid : v/δ = 2*(v/(2*δ)) := by ring
    change δ ≤ 1/100 at hd
    linarith
  have h := signed_contribution hhead (by positivity) hdif (by positivity) hdiff (radial_bounded hB y)
  change v^3/(128*π)/(δ*R^2) ≤ a*radialFeature sigma x-f*radialFeature sigma y
  apply le_trans _ h
  have hB0 : 0≤B := (abs_nonneg _).trans (hB 0)
  have hd1 : δ≤1 := by change δ≤1/100 at hd;linarith
  change 100*B*δ*R^2 ≤ v^3/(128*π) at htail
  have aux : 100*B*δ*(δ*R^2) ≤ v^3/(128*π) := calc
    _ ≤ 100*B*δ*R^2 := by
      nlinarith [mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤100) hB0) dpos.le)
        (mul_nonneg (sub_nonneg.mpr hd1) (sq_nonneg R))]
    _ ≤ _ := htail
  have hbad : 100*δ*B ≤ (v^3/(128*π))/(δ*R^2) :=
    (le_div_iff₀ (by positivity)).2 (by linarith only [aux])
  rw [show v/(2*δ)*(v^2/(32*π*R^2))=2*(v^3/(128*π)/(δ*R^2)) by ring]
  linarith

theorem endpoint_envelope {b : ℕ} (hb : 8≤b) (hdrop : ∀ᶠ k in atTop, DropAt k) :
    ∃ c : ℝ, 0<c ∧ ∀ᶠ k in atTop, ∀ s ∈ box (Pair b) (bandCenter k),
      c/(bandHeight k*(bandCenter k)^2) ≤ endY s k (1/2)-endY s k 2 := by
  obtain ⟨B,hB⟩ := sigma_bounded
  let v := minKick b
  have hbp : 0<b := by omega
  have vp : 0<v := minKick_pos hbp
  have small (x : ℝ) (hx : 0<x) : ∀ᶠ k in atTop, bandHeight k ≤ x :=
    (small_height.eventually_lt_const hx).mono (fun _ h => h.le)
  have ulim : Tendsto (fun k => (100*B)*(bandHeight k*(bandCenter k)^2)) atTop (𝓝 0) := by
    simpa using height_times_sq_tendsto.const_mul (100*B)
  have threshold : 0 < v^3/(128*π) := by positivity
  have : Nonempty (Fin b) := ⟨⟨0,hbp⟩⟩
  let J := (Fintype.card (Neuron b) : ℝ)
  have jpos : 0<J := by dsimp [J]; exact_mod_cast Fintype.card_pos (α:=Neuron b)
  refine ⟨(rootWidth b)⁻¹*(J*(v^3/(128*π))), mul_pos (inv_pos.mpr (root_pos hbp)) (mul_pos jpos threshold), ?_⟩
  filter_upwards [hdrop, small (1/100) (by norm_num),small (v/4) (by positivity),
    small (v^2/1280) (by positivity), ulim.eventually_lt_const threshold] with k hk hd hdK hdK2 htail
  intro s hs
  have htail' : 100*B*bandHeight k*(bandCenter k)^2 ≤ v^3/(128*π) := by
    simpa [mul_assoc] using htail.le
  have hbound := Finset.sum_le_sum (s:=Finset.univ) (fun n _ => one_neuron hb hs n hd hdK hdK2 hB htail' hk)
  rw [endY_eq_sum, endY_eq_sum, ←mul_sub, ←Finset.sum_sub_distrib]
  have hind := mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr (root_pos hbp).le)
  calc
    _ = (rootWidth b)⁻¹ * ∑ _n : Neuron b, ((minKick b)^3/(128*π)/(bandHeight k*(bandCenter k)^2)) := by
      simp [J,v,nsmul_eq_mul]; ring
    _ ≤ _ := hind

end CircleFiniteWidth.CounterLower
