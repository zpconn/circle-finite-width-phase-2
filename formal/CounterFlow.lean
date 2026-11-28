import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

noncomputable section
open Filter Set
open scoped BigOperators Topology
namespace CircleFiniteWidth.CounterFlow

def factor (τ δ v : ℝ) : ℝ := Real.sqrt (1 + τ*δ^2*v^2)
def amp (τ δ a d v : ℝ) : ℝ := a*factor τ δ v + (1+δ^2*d)*v/δ
def shift (τ δ a d v : ℝ) : ℝ := τ*(1+δ^2*d)*v^2/(factor τ δ v+1) + τ*δ*a*v

def avgQ {b : ℕ} (τ δ : ℝ) (a d : Fin b → ℝ) : ℝ :=
  (∑ j, ((1+δ^2*d j)^2 + τ*δ^4*(a j)^2)) / b

theorem factor_ge_one {τ δ v : ℝ} (hτ : 0 ≤ τ) : 1 ≤ factor τ δ v := by
  apply Real.one_le_sqrt.mpr; nlinarith [mul_nonneg (mul_nonneg hτ (sq_nonneg δ)) (sq_nonneg v)]
theorem factor_sq {τ δ v : ℝ} (hτ : 0 ≤ τ) : (factor τ δ v)^2 = 1 + τ*δ^2*v^2 := by
  apply Real.sq_sqrt; positivity

private theorem exists_v {τ δ κ q : ℝ} (ht : 0 ≤ τ) (hk : 0 ≤ κ) (hq : 0 < q) :
    ∃ v : ℝ, 0 ≤ v ∧ q*v*factor τ δ v = κ := by
  have h : Continuous (fun v : ℝ => q*v*factor τ δ v) := by unfold factor; fun_prop
  have hp : 0 ≤ κ/q := div_nonneg hk hq.le
  have hm : κ ∈ Set.Icc ((fun v : ℝ => q*v*factor τ δ v) 0) ((fun v : ℝ => q*v*factor τ δ v) (κ/q)) := by
    constructor
    · simpa using hk
    · change κ ≤ q * (κ/q) * factor τ δ (κ/q)
      rw [show q*(κ/q)=κ by field_simp]
      exact le_mul_of_one_le_right hk (factor_ge_one ht)
  obtain ⟨v,hv,he⟩ := intermediate_value_Icc hp h.continuousOn hm
  exact ⟨v,hv.1,he⟩

noncomputable def endV (τ δ κ q : ℝ) : ℝ :=
  open Classical in
  if h : ∃ v : ℝ, 0 ≤ v ∧ q*v*factor τ δ v = κ then h.choose else 0

theorem endV_spec {τ δ κ q : ℝ} (ht : 0 ≤ τ) (hk : 0 ≤ κ) (hq : 0 < q) :
    0 ≤ endV τ δ κ q ∧ q*endV τ δ κ q*factor τ δ (endV τ δ κ q) = κ := by
  classical
  have h := exists_v (δ:=δ) ht hk hq
  simpa [endV,h] using h.choose_spec

private theorem endpoint_control {τ δ κ q : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1/100)
    (ht : 0 < τ) (ht' : τ ≤ 2) (hk : 0 < κ) (hk' : κ ≤ 1) (hq : |q-1| ≤ 5*δ^2) :
    let v := endV τ δ κ q
    0 ≤ v ∧ v ≤ 11/10 ∧ 1 ≤ factor τ δ v ∧ factor τ δ v ≤ 2 ∧
    |factor τ δ v-1| ≤ 8*δ^2 ∧ |v-κ| ≤ 36*δ^2 := by
  let v := endV τ δ κ q
  let C := factor τ δ v
  have hd2 : δ^2 ≤ (1/100:ℝ)^2 := (sq_le_sq₀ hδ.le (by norm_num)).2 hδ'
  have qq := abs_le.mp hq
  have hq' : 99/100 ≤ q := by nlinarith [qq.1]
  have qpos : 0 < q := by linarith
  obtain ⟨vpos,eq⟩ := endV_spec (δ:=δ) ht.le hk.le qpos
  change 0 ≤ v at vpos; change q*v*C=κ at eq
  have c1 : 1 ≤ C := factor_ge_one ht.le
  have qv : q*v ≤ κ := by nlinarith [mul_nonneg (mul_nonneg qpos.le vpos) (sub_nonneg.mpr c1)]
  have v1 : v ≤ 11/10 := by nlinarith [mul_nonneg (sub_nonneg.mpr hq') vpos]
  have v2 : v^2 ≤ 4 := by nlinarith [(sq_le_sq₀ vpos (by norm_num : (0:ℝ) ≤ 2)).2 (by linarith : v≤2)]
  have cr : C^2 = 1+τ*δ^2*v^2 := factor_sq ht.le
  have htc : τ*δ^2*v^2 ≤ 2*δ^2*4 := by gcongr
  have cdev : C-1 ≤ 8*δ^2 := by nlinarith [sq_nonneg (C-1)]
  have c2 : C ≤ 2 := by nlinarith
  have cad : |C-1| ≤ 8*δ^2 := by rwa [abs_of_nonneg (sub_nonneg.mpr c1)]
  have dev : |q*C-1| ≤ 18*δ^2 := calc
    _ = |(q-1)*C+(C-1)| := by ring_nf
    _ ≤ |q-1| *|C| +|C-1| := by rw [←abs_mul]; exact abs_add_le ..
    _ ≤ (5*δ^2)*2+8*δ^2 := by rw [abs_of_nonneg (by linarith : 0≤C)]; gcongr
    _ = _ := by ring
  have vdev : |v-κ| ≤ 36*δ^2 := calc
    _ = |v*(q*C-1)| := by rw [←eq,abs_sub_comm v]; congr 1;ring
    _ = |v| *|q*C-1| := abs_mul ..
    _ ≤ 2*(18*δ^2) := by rw [abs_of_nonneg vpos];gcongr;linarith
    _ = _ := by ring
  exact ⟨vpos,v1,c1,c2,cad,vdev⟩

theorem endpoint_bounds {τ δ κ q a d : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1/100)
    (ht : 0 < τ) (ht' : τ ≤ 2) (hk : 0 < κ) (hk' : κ ≤ 1)
    (hq : |q-1| ≤ 5*δ^2) (ha : |a| ≤ 1) (hd : |d| ≤ 1) :
    let v := endV τ δ κ q
    |amp τ δ a d v - (a+κ/δ)| ≤ 50*δ ∧ |shift τ δ a d v - τ*κ^2/2| ≤ 160*δ := by
  let v := endV τ δ κ q;let C := factor τ δ v
  obtain ⟨hv,hv1,hc,hc2,hcd,hvd⟩ := endpoint_control hδ hδ' ht ht' hk hk' hq
  change 0≤v at hv;change v≤11/10 at hv1;change 1≤C at hc;change C≤2 at hc2
  change |C-1| ≤8*δ^2 at hcd;change |v-κ| ≤36*δ^2 at hvd
  have hd1 : δ≤1 := by linarith
  have hd2 : δ^2≤δ := by nlinarith [mul_nonneg hδ.le (sub_nonneg.mpr hd1)]
  have va : |v| ≤2 := by rw [abs_of_nonneg hv];linarith
  have vv : |v^2| ≤4 := by rw [abs_of_nonneg (sq_nonneg _)];nlinarith [(sq_le_sq₀ hv (by norm_num : (0:ℝ)≤2)).2 (by linarith : v≤2)]
  have e1 : |a*(C-1)| ≤1*(8*δ^2) := by rw [abs_mul];gcongr
  have e2 : |(v-κ)/δ| ≤36*δ := by rw [abs_div,abs_of_pos hδ,div_le_iff₀ hδ];nlinarith
  have e3 : |δ*d*v| ≤δ*1*2 := by simp only [abs_mul,abs_of_pos hδ];gcongr
  have vp : |v+κ| ≤3 := by rw [abs_of_nonneg (by positivity)];linarith
  have e4 : |v^2-κ^2| ≤(36*δ^2)*3 := calc
    _ = |(v-κ)*(v+κ)| := by ring_nf
    _ = |v-κ| *|v+κ| := abs_mul ..
    _ ≤ _ := by gcongr
  have e5 : |δ^2*d*v^2| ≤δ^2*1*4 := by simp only [abs_mul,abs_of_nonneg (sq_nonneg δ)];gcongr
  have k2 : |κ^2| ≤1 := by rw [abs_of_nonneg (sq_nonneg _)];nlinarith [(sq_le_sq₀ hk.le zero_le_one).2 hk']
  have e6 : |κ^2*(C-1)/2| ≤ 4*δ^2 := calc
    _ = |κ^2| *|C-1| /2 := by rw [abs_div,abs_mul];norm_num
    _ ≤ 1*(8*δ^2)/2 := by gcongr
    _ = _ := by ring
  have eb : |(v^2-κ^2)+δ^2*d*v^2-κ^2*(C-1)/2| ≤ 116*δ^2 := by
    calc
      _ ≤ |(v^2-κ^2)+δ^2*d*v^2| +|κ^2*(C-1)/2| := abs_sub ..
      _ ≤ (|v^2-κ^2| +|δ^2*d*v^2|)+|κ^2*(C-1)/2| := by gcongr;exact abs_add_le ..
      _ ≤ _ := by linarith
  have hden : 0<C+1 := by linarith
  have et : |τ/(C+1)| ≤ 1 := by rw [abs_of_nonneg (div_nonneg ht.le hden.le),div_le_iff₀ hden];linarith
  have e7 : |τ*δ*a*v| ≤ 2*δ*1*2 := by simp only [abs_mul,abs_of_pos ht,abs_of_pos hδ];gcongr
  constructor
  · have id : amp τ δ a d v - (a+κ/δ) = a*(C-1)+(v-κ)/δ+δ*d*v := by
      unfold amp;dsimp [C];field_simp;ring
    change |amp τ δ a d v - (a+κ/δ)| ≤ _
    rw [id];calc
      _ ≤ |a*(C-1)+(v-κ)/δ| +|δ*d*v| := abs_add_le ..
      _ ≤ |a*(C-1)| +|(v-κ)/δ| +|δ*d*v| := by gcongr;exact abs_add_le ..
      _ ≤ _ := by nlinarith
  · have id : shift τ δ a d v - τ*κ^2/2 = τ/(C+1)*((v^2-κ^2)+δ^2*d*v^2-κ^2*(C-1)/2)+τ*δ*a*v := by
      change τ*(1+δ^2*d)*v^2/(C+1)+τ*δ*a*v-τ*κ^2/2 = _;field_simp;ring
    change |shift τ δ a d v - τ*κ^2/2| ≤ _
    rw [id];calc
      _ ≤ |τ/(C+1)| *|(v^2-κ^2)+δ^2*d*v^2-κ^2*(C-1)/2| +|τ*δ*a*v| := by rw [←abs_mul];exact abs_add_le ..
      _ ≤ 1*(116*δ^2)+(2*δ*1*2) := by gcongr
      _ ≤ _ := by nlinarith

theorem stays_in_band {τ δ κ q a d v : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1/100)
    (ht : 0 < τ) (ht' : τ ≤ 2) (hk : 0 < κ) (hk' : κ ≤ 1)
    (hq : |q-1| ≤ 5*δ^2) (ha : |a| ≤ 1) (hd : |d| ≤ 1)
    (hv : 0 ≤ v) (hv' : v ≤ endV τ δ κ q) : |shift τ δ a d v| ≤ 3/2 := by
  have v1 := (endpoint_control hδ hδ' ht ht' hk hk' hq).2.1
  have hv1 : v ≤ 11/10 := hv'.trans v1
  have hvs := (sq_le_sq₀ hv (by norm_num : (0:ℝ)≤11/10)).2 hv1
  have hd2 := (sq_le_sq₀ hδ.le (by norm_num : (0:ℝ)≤1/100)).2 hδ'
  have hc : 1 ≤ factor τ δ v := factor_ge_one ht.le
  have e1 : |1+δ^2*d| ≤ 101/100 := calc
    _ ≤ |(1:ℝ)| + |δ^2*d| := abs_add_le ..
    _ ≤ 1+δ^2*1 := by rw [abs_mul,abs_of_nonneg (sq_nonneg δ),abs_one];gcongr
    _ ≤ _ := by nlinarith
  have hh : |τ/(factor τ δ v+1)| ≤ 1 := by rw [abs_of_nonneg (by positivity : 0≤τ/(factor τ δ v+1)),div_le_iff₀ (by linarith)];linarith
  have e2 : |τ*δ*a*v| ≤ 2*(1/100)*1*(11/10) := by simp only [abs_mul,abs_of_pos ht,abs_of_pos hδ,abs_of_nonneg hv];gcongr
  unfold shift
  rw [show τ*(1+δ^2*d)*v^2/(factor τ δ v+1) = τ/(factor τ δ v+1)*(1+δ^2*d)*v^2 by ring]
  calc
    _ ≤ |τ/(factor τ δ v+1)| * |1+δ^2*d| * |v^2| + |τ*δ*a*v| := by simp only [←abs_mul];exact abs_add_le ..
    _ ≤ 1*(101/100)*(11/10)^2 + 2*(1/100)*1*(11/10) := by rw [abs_of_nonneg (sq_nonneg v)];gcongr
    _ ≤ _ := by norm_num

theorem avgQ_bound {b : ℕ} (hb : 0 < b) {τ δ : ℝ} (ht : 0 < τ) (ht' : τ ≤ 2)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (a d : Fin b → ℝ) (ha : ∀ j, |a j| ≤ 1) (hd : ∀ j, |d j| ≤ 1) :
    |avgQ τ δ a d-1| ≤ 5*δ^2 := by
  have hb' : (0:ℝ) < b := by exact_mod_cast hb
  have hd1 : δ≤1 := by linarith
  have hd2 : δ^2 ≤ 1 := by simpa using (sq_le_sq₀ hδ.le zero_le_one).2 hd1
  have hd4 : δ^4 ≤ δ^2 := by nlinarith [mul_nonneg (sq_nonneg δ) (sub_nonneg.mpr hd2)]
  let f := fun j : Fin b => (1+δ^2*d j)^2+τ*δ^4*(a j)^2
  have bounds (j : Fin b) : |f j-1| ≤ 5*δ^2 := by
    have hdd : (d j)^2 ≤ 1 := by simpa [sq_abs] using (sq_le_sq₀ (abs_nonneg _) zero_le_one).2 (hd j)
    have haa : (a j)^2 ≤ 1 := by simpa [sq_abs] using (sq_le_sq₀ (abs_nonneg _) zero_le_one).2 (ha j)
    have h1 : |2*δ^2*d j| ≤ 2*δ^2*1 := by rw [abs_mul,abs_of_nonneg (by positivity : 0≤2*δ^2)];gcongr;exact hd j
    have h2 : |δ^4*(d j)^2| ≤ δ^4*1 := by rw [abs_of_nonneg (by positivity)];gcongr
    have h3 : |τ*δ^4*(a j)^2| ≤ 2*δ^4*1 := by rw [abs_of_nonneg (by positivity)];gcongr
    rw [show f j-1=2*δ^2*d j+δ^4*(d j)^2+τ*δ^4*(a j)^2 by dsimp [f];ring]
    calc
      _ ≤ |2*δ^2*d j+δ^4*(d j)^2| + |τ*δ^4*(a j)^2| := abs_add_le ..
      _ ≤ |2*δ^2*d j| + |δ^4*(d j)^2| + |τ*δ^4*(a j)^2| := by gcongr;exact abs_add_le ..
      _ ≤ _ := by linarith
  have lb := Finset.sum_le_sum (s:=Finset.univ) (fun (j : Fin b) _ => show 1-5*δ^2 ≤ f j by linarith [(abs_le.mp (bounds j)).1])
  have ub := Finset.sum_le_sum (s:=Finset.univ) (fun (j : Fin b) _ => show f j ≤ 1+5*δ^2 by linarith [(abs_le.mp (bounds j)).2])
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at lb ub
  have lo : 1-5*δ^2 ≤ (∑ j, f j)/b := (le_div_iff₀ hb').2 (by nlinarith)
  have hi : (∑ j, f j)/b ≤ 1+5*δ^2 := (div_le_iff₀ hb').2 (by nlinarith)
  change |(∑ j, f j)/b-1| ≤ 5*δ^2
  exact abs_le.mpr ⟨by linarith,by linarith⟩
/-- The affine feature evaluated at the evolving own-node projection. -/
def signal (τ δ a d v : ℝ) : ℝ := δ * (1+δ^2*(d + shift τ δ a d v))

theorem signal_eq {τ δ a d v : ℝ} (ht : 0≤τ) :
    signal τ δ a d v = δ*(1+δ^2*d)*factor τ δ v+τ*δ^4*a*v := by
  have h := factor_sq (δ:=δ) (v:=v) ht
  have hn : factor τ δ v+1≠0 := by linarith [factor_ge_one (δ:=δ) (v:=v) ht]
  unfold signal shift;field_simp [hn];linear_combination -(δ+δ^3*d)*h

theorem mirrored_signal {τ δ a d v : ℝ} (ht : 0≤τ) (hδ : δ ≠ 0) :
    amp τ δ a d v * signal τ δ a d v + amp τ δ (-a) d v * signal τ δ (-a) d v =
    2 * ((1+δ^2*d)^2+τ*δ^4*a^2) * v * factor τ δ v := by
  rw [signal_eq ht, signal_eq ht];unfold amp;field_simp;ring

theorem group_output {b : ℕ} (hb : 0<b) {τ δ v : ℝ} (ht : 0≤τ) (hδ : δ ≠ 0)
    (a d : Fin b → ℝ) :
    (∑ j, (amp τ δ (a j) (d j) v * signal τ δ (a j) (d j) v +
      amp τ δ (-a j) (d j) v * signal τ δ (-a j) (d j) v)) =
    (2*b)*avgQ τ δ a d*v*factor τ δ v := by
  have hbr : (b:ℝ)≠0 := by exact_mod_cast hb.ne'
  simp_rw [mirrored_signal ht hδ]
  simp only [avgQ, ← Finset.sum_mul, ← Finset.mul_sum];field_simp

end CircleFiniteWidth.CounterFlow
