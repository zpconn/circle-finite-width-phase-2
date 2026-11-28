module
public import N5WeakFaces
public import N5RateData
import all N5RateData
import all KappaLargeGrid
import Mathlib.Tactic

/-! Signed mixed-target transport on the five-node grid. The regular faces use
the exact crossing integral. The two remaining fast faces use their inward
histories and the late-time tube estimate. -/
public section
noncomputable section
open Real CircleFiniteWidth.N5RateData CircleKappaLargeGrid
namespace CircleKappaFive

abbrev Faces (τ : ℝ) := (i : Fin 5) → FaceTrace 5 (rate0 τ) (rate1 τ) (c i) (faceC i)
abbrev ReverseFaces (τ : ℝ) := (i : Fin 5) → FaceTrace 5 (rate0 τ) (rate1 τ) (c i) (reverseFaceC i)

/-- Reflection reindexes the opposite tangent without imposing paired gate choices. -/
def reflect {τ : ℝ} (f : ReverseFaces τ) : Faces τ := fun i => by
  simpa only [reverseFaceC_eq,neg_neg,c_neg] using f (-i)

def earlyHistory (f : Faces 2) := Captures (f 1) ∧ Captures (f 4)

private theorem mag_upper {x M : ℝ} (h1 : -M≤x) (h2 : x≤M)
    (h3 : -M≤1+x) (h4 : 1+x≤M) : mag x≤M :=
  max_le (abs_le.mpr ⟨h1,h2⟩) (abs_le.mpr ⟨h3,h4⟩)

private theorem rates_int {a b aL aU bL bU : ℝ} (h1 : aL≤a) (h2 : a≤aU)
    (h3 : bL≤b) (h4 : b≤bU) (pl : 0<aL) (ql : 0<bL) :
    1/(bU*(aU+bU))≤H a b ∧ H a b≤1/(bL*(aL+bL)) ∧
      1/(2*bU^2)≤J b ∧ J b≤1/(2*bL^2) := by
  have pa := pl.trans_le h1
  have pb := ql.trans_le h3
  have pU := pb.trans_le h4
  unfold H J
  refine ⟨one_div_le_one_div_of_le (by positivity) ?_,
    one_div_le_one_div_of_le (by positivity) ?_,
    one_div_le_one_div_of_le (by positivity) ?_,
    one_div_le_one_div_of_le (by positivity) ?_⟩ <;> gcongr

private theorem fastInts : 3.05≤H (rate0 2) (rate1 2) ∧
    3.10≤J (rate1 2) ∧ J (rate1 2)≤3.11 := by
  obtain ⟨al,au,bl,bu⟩ := fast_rates
  obtain ⟨lh,_,lj,uj⟩ := rates_int al.le au.le bl.le bu.le (by norm_num) (by norm_num)
  exact ⟨le_trans (by norm_num) lh,le_trans (by norm_num) lj,le_trans uj (by norm_num)⟩

private theorem slowInts : H (rate0 (1/2)) (rate1 (1/2))≤11.42 ∧
    13.15≤J (rate1 (1/2)) ∧ J (rate1 (1/2))≤13.18 := by
  obtain ⟨al,au,bl,bu⟩ := slow_rates
  obtain ⟨_,uh,lj,uj⟩ := rates_int al.le au.le bl.le bu.le (by norm_num) (by norm_num)
  exact ⟨le_trans uh (by norm_num),le_trans (by norm_num) lj,le_trans uj (by norm_num)⟩

private theorem negative_reg_fast {x y : ℝ} (f : FaceTrace 5 (rate0 2) (rate1 2) x y)
    (xl : -0.81≤x) (xh : x≤-0.809) (yl : 0.18≤|y|) :
    |y| *0.5309 ≤ f.value := by
  obtain ⟨ha,_,hb,hb'⟩ := fast_rates
  obtain ⟨h,j,j'⟩ := fastInts
  have M : mag x≤1 := mag_upper (by linarith) (by linarith) (by linarith) (by linarith)
  rw [f.regular (by norm_num) (by linarith) (by linarith) (by linarith)]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  have p := mul_le_mul_of_nonneg_right xl (by linarith : 0≤J (rate1 2))
  linarith

private theorem negative_reg_slow {x y : ℝ} (f : FaceTrace 5 (rate0 (1/2)) (rate1 (1/2)) x y)
    (xl : -0.81≤x) (xh : x≤-0.809) (yl : 0.18≤|y|) :
    f.value≤|y| *0.782 := by
  obtain ⟨ha,_,hb,hb'⟩ := slow_rates
  obtain ⟨h,j,_⟩ := slowInts
  have M : mag x≤1 := mag_upper (by linarith) (by linarith) (by linarith) (by linarith)
  rw [f.regular (by norm_num) (by linarith) (by linarith) (by linarith)]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  have p := mul_le_mul_of_nonneg_right xh (by linarith : 0≤J (rate1 (1/2)))
  linarith

private theorem zero_reg {τ : ℝ} (f : Faces τ) (hb : 0<rate1 τ) (hba : rate1 τ≤rate0 τ) :
    (f 0).value = (H (rate0 τ) (rate1 τ)+J (rate1 τ))/4 := by
  have C : c 0=1 := by rw [c_eq];rfl
  have W : faceC 0=1/4 := by rw [faceC_eq];rfl
  rw [(f 0).regular (by norm_num) hb hba (by norm_num [C,W,mag]),C,W]
  norm_num
  ring

private theorem neg_bounds (i : Fin 5) (hi : i=2 ∨ i=3) :
    -0.81≤c i ∧ c i≤-0.809 ∧ 0.18≤|faceC i| ∧ |faceC i|≤0.224 := by
  rcases hi with rfl|rfl
  · obtain ⟨l,u,v,w⟩ := face_bounds 2
    norm_num [cLo,cHi,faceLo,faceHi] at l u v w
    rw [abs_of_nonpos (by linarith)]
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  · obtain ⟨l,u,v,w⟩ := face_bounds 3
    norm_num [cLo,cHi,faceLo,faceHi] at l u v w
    rw [abs_of_nonpos (by linarith)]
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩

private theorem weak_slow {x y Y : ℝ} (f : FaceTrace 5 (rate0 (1/2)) (rate1 (1/2)) x y)
    (hm : mag x≤1.31) (hy : |y|≤Y) : f.value ≤ (20*Y+1.31)*(Y+0.131)*13.18 := by
  obtain ⟨ha,_,hb,hb'⟩ := slow_rates
  have pm : 0 ≤ mag x := (abs_nonneg x).trans (le_max_left _ _)
  have pY := (abs_nonneg y).trans hy
  apply (le_abs_self _).trans ((f.bounded (by norm_num) (by linarith) (by linarith)).trans _)
  unfold weakCost reach
  have re : |y|+mag x/(2*5)≤Y+0.131 := by linarith
  have lb : 4*5*|y|+mag x≤20*Y+1.31 := by linarith
  exact mul_le_mul (mul_le_mul lb re (by positivity) (by positivity)) slowInts.2.2
    (by linarith [slowInts.2.1]) (by positivity)

theorem weak_data (i : Fin 5) (hi : i=1 ∨ i=4) :
    0.309≤c i ∧ mag (c i)≤1.31 ∧ |faceC i|≤0.112 := by
  rcases hi with rfl|rfl
  · obtain ⟨l,u,v,w⟩ := face_bounds 1
    norm_num [cLo,cHi,faceLo,faceHi] at l u v w
    exact ⟨by linarith,mag_upper (by linarith) (by linarith) (by linarith) (by linarith),
      abs_le.mpr ⟨by linarith,by linarith⟩⟩
  · obtain ⟨l,u,v,w⟩ := face_bounds 4
    norm_num [cLo,cHi,faceLo,faceHi] at l u v w
    exact ⟨by linarith,mag_upper (by linarith) (by linarith) (by linarith) (by linarith),
      abs_le.mpr ⟨by linarith,by linarith⟩⟩

theorem fast_integral (f : Faces 2) (hh : earlyHistory f) : 1.59 < ∑ i, (f i).value := by
  obtain ⟨a,a',b,b'⟩ := fast_rates
  obtain ⟨h,j,_⟩ := fastInts
  have f0 := zero_reg f (by linarith) (by linarith)
  obtain ⟨l,w,v⟩ := weak_data 1 (Or.inl rfl)
  have f1 := weak_fast_lower (f 1) hh.1 a'.le b.le (by linarith) l w v
  obtain ⟨l,w,v⟩ := weak_data 4 (Or.inr rfl)
  have f4 := weak_fast_lower (f 4) hh.2 a'.le b.le (by linarith) l w v
  obtain ⟨l2,u2,m2,_⟩ := neg_bounds 2 (Or.inl rfl)
  obtain ⟨l3,u3,m3,_⟩ := neg_bounds 3 (Or.inr rfl)
  have f2 := negative_reg_fast (f 2) l2 u2 m2
  have f3 := negative_reg_fast (f 3) l3 u3 m3
  rw [Fin.sum_univ_five]
  linarith

theorem slow_integral (f : Faces (1/2)) : (∑ i, (f i).value) < 23.1 := by
  obtain ⟨a,_,b,b'⟩ := slow_rates
  obtain ⟨h,_,j⟩ := slowInts
  have f0 := zero_reg f (by linarith) (by linarith)
  obtain ⟨_,w,v⟩ := weak_data 1 (Or.inl rfl)
  have f1 := weak_slow (f 1) w v
  obtain ⟨_,w,_⟩ := weak_data 4 (Or.inr rfl)
  obtain ⟨_,_,l4,u4⟩ := face_bounds 4
  norm_num [faceLo,faceHi] at l4 u4
  have f4 := weak_slow (f 4) w (show |faceC 4|≤0.043 from abs_le.mpr ⟨by linarith,by linarith⟩)
  obtain ⟨l2,u2,m2,n2⟩ := neg_bounds 2 (Or.inl rfl)
  obtain ⟨l3,u3,m3,n3⟩ := neg_bounds 3 (Or.inr rfl)
  have f2 := negative_reg_slow (f 2) l2 u2 m2
  have f3 := negative_reg_slow (f 3) l3 u3 m3
  rw [Fin.sum_univ_five]
  linarith

/-- The oriented sum in the normalization of the limiting mixed coefficient,
before averaging the two tangential directions. -/
def oriented (τ : ℝ) (f : Faces τ) := rowFactor τ*τ^2*(∑ i,(f i).value)/(5*π)

theorem mixed_oriented_positive (f : Faces 2) (s : Faces (1/2)) (hf : earlyHistory f) :
    0 < oriented 2 f - oriented (1/2) s := by
  obtain ⟨pf,_⟩ := fast_row_bounds
  obtain ⟨ps,ps'⟩ := slow_row_bounds
  have F := fast_integral f hf
  have S := slow_integral s
  unfold oriented
  rw [←sub_div]
  apply div_pos _ (by positivity)
  have lo := mul_le_mul (by linarith : 0.97 ≤ rowFactor 2) F.le (by norm_num) (by linarith)
  have hi := mul_le_mul_of_nonneg_left S.le (by linarith : 0≤rowFactor (1/2))
  linarith

/-- Both orientations can have different continuations after the inward
interval. Reflection of the second tangent is a relabelling of its actual
coefficients. -/
theorem mixed_paired_positive (f : Faces 2) (fr : ReverseFaces 2) (s : Faces (1/2))
    (sr : ReverseFaces (1/2)) (hf : earlyHistory f) (hr : earlyHistory (reflect fr)) :
    0 < (oriented 2 f + oriented 2 (reflect fr) -
      (oriented (1/2) s + oriented (1/2) (reflect sr)))/2 := by
  linarith [mixed_oriented_positive f s hf,mixed_oriented_positive (reflect fr) (reflect sr) hr]

end CircleKappaFive
