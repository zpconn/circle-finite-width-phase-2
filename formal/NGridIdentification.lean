module

public import FiniteKappaMesh
public import NUniformRateBounds
public import N3Kappa
import all N3Kappa
public import N3RateData
public import N5KappaPositive
import all N5KappaPositive
public import N5RateData
import all N3RateData
import all N5RateData
import all CircleGridSpectrum
import all CircleFirstCosineReference
import all CircleKernelIdentification
import Mathlib.Tactic

/-! Identify the folded polar kernel, two Fourier modes, and both tangent
orientations on one physical mesh. -/
public section
noncomputable section
open Real MeasureTheory Finset CircleGridSpectrum CircleFirstCosineReference CircleKernelIdentification
open CircleKappaSpectrumLimit
namespace CircleFiniteMesh

theorem folded_cartesian {n i : ℕ} (hi : i<n) (τ : ℝ) :
    cartesianKernel τ 0 (angle n i) = row n τ i := by
  have pos := (angle_range hi).1
  by_cases h : i ≤ n-i
  · simp [cartesian_kernel_isotropic, row, distance, min_eq_left h, abs_of_nonneg pos]
  · have hn : (n:ℝ)≠0 := by exact_mod_cast (show n≠0 by omega)
    have hdist : distance n i=2*π-angle n i := by
      rw [distance, min_eq_right (by omega), angle, angle, Nat.cast_sub hi.le]
      field_simp
    have per : cartesianKernel τ 0 (angle n i) = cartesianKernel τ 0 (angle n i-2*π) := by
      simp [cartesianKernel,cartesianProduct,projection]
    rw [per,cartesian_kernel_isotropic,sub_zero,abs_of_nonpos (by linarith [(angle_range hi).2]),row,hdist]
    ring_nf

theorem rate0_alias {n : ℕ} (hn : 0<n) {τ : ℝ} (hl : 0≤τ) (hu : τ≤2) :
    rate0 n τ = aliasRate τ 0 n := by
  let : NeZero n := ⟨hn.ne'⟩
  let i0 : Fin n := ⟨0,hn⟩
  have h := sampled_column τ hl hu i0
  have entry (j : Fin n) : sampledMatrix τ j i0 = row n τ j := by
    rw [sampledMatrix_cartesian]
    have hh : physicalAngle i0=0 := by simp [physicalAngle,i0]
    rw [hh]
    calc cartesianKernel τ (physicalAngle j) 0 = cartesianKernel τ 0 (angle n j) := by
           simp [cartesian_kernel_isotropic,physicalAngle,angle]
         _ = row n τ j := folded_cartesian j.isLt τ
  simp_rw [entry] at h
  simpa [rate0,aliasRate,Fin.sum_univ_eq_sum_range] using h

theorem rate1_alias {n : ℕ} (hn : 0<n) {τ : ℝ} (hl : 0≤τ) (hu : τ≤2) :
    rate1 n τ = aliasRate τ 1 n := by
  let : NeZero n := ⟨hn.ne'⟩
  let i0 : Fin n := ⟨0,hn⟩
  have h := cosine_eigen τ hl hu i0
  have hz : physicalAngle i0 = 0 := by simp [physicalAngle,i0]
  have entry (j : Fin n) : sampledMatrix τ i0 j = row n τ j := by
    rw [sampledMatrix_cartesian, hz]
    exact folded_cartesian j.isLt τ
  simp_rw [entry,cosine,hz,cos_zero,mul_one] at h
  have he := Fin.sum_univ_eq_sum_range (fun i => row n τ i*cos (angle n i)) n
  rw [rate1, ← he]
  simpa [firstEigen,aliasRate,physicalAngle,angle] using h

/-- One physical orientation for both branches of each tangent. -/
theorem physical_angle {N : ℕ} (i : Fin N) : angle N i = physicalAngle i := by rw [angle,physicalAngle]

theorem physical_cosine {N : ℕ} (i : Fin N) : cos (angle N i) = cosine i := by rw [physical_angle,cosine]

theorem row_factor_alias {N : ℕ} (hn : 0<N) {τ : ℝ} (hl : 0≤τ) (hu : τ≤2) :
    (2+τ)/(π*π*rate0 N τ) = CircleKappaUniformRate.rowFactor τ N := by
  rw [rate0_alias hn hl hu,CircleKappaUniformRate.rowFactor]
  ring

theorem n5_geometry (i : Fin 5) : angle 5 i = CircleFiniteWidth.N5RateData.angle i ∧
    cos (angle 5 i) = CircleFiniteWidth.N5RateData.c i ∧
    speed 5 i true = CircleFiniteWidth.N5RateData.faceC i ∧
    speed 5 i false = CircleFiniteWidth.N5RateData.reverseFaceC i := by
  have h : angle 5 i=CircleFiniteWidth.N5RateData.angle i := by
    unfold angle CircleFiniteWidth.N5RateData.angle; norm_num;ring
  simp [speed,h,CircleFiniteWidth.N5RateData.faceC,CircleFiniteWidth.N5RateData.reverseFaceC,
    CircleFiniteWidth.N5RateData.c,sub_eq_add_neg,neg_div]

theorem n5_rates (τ : ℝ) : rate0 5 τ = CircleFiniteWidth.N5RateData.rate0 τ ∧
    rate1 5 τ = CircleFiniteWidth.N5RateData.rate1 τ := by
  have h3 : cos (2*π/5*3)=cos (4*π/5) := by
    rw [show 2*π/5*3=2*π-(4*π/5) by ring,cos_two_pi_sub]
  have h4 : cos (2*π/5*4)=cos (2*π/5) := by
    rw [show 2*π/5*4=2*π-(2*π/5) by ring,cos_two_pi_sub]
  have h2 : 2*π/5*2=4*π/5 := by ring
  constructor <;> norm_num [rate0,rate1,row,distance,angle,Finset.sum_range_succ,
    CircleFiniteWidth.N5RateData.rate0,CircleFiniteWidth.N5RateData.rate1,h3,h4,h2] <;> ring

private theorem three_angles :
    cos (2*π/3) = -1/2 ∧ sin (2*π/3) = sqrt 3/2 ∧
    cos (2*π/3*2) = -1/2 ∧ sin (2*π/3*2) = -(sqrt 3/2) := by
  have h : 2*π/3 = π-π/3 := by ring
  rw [show 2*π/3*2=2*π-(2*π/3) by ring,cos_two_pi_sub,sin_two_pi_sub,
    h,cos_pi_sub,sin_pi_sub,cos_pi_div_three,sin_pi_div_three]
  norm_num

theorem n3_rates (τ : ℝ) : rate0 3 τ = CircleFiniteWidth.N3RateData.rate0 τ ∧
    rate1 3 τ = CircleFiniteWidth.N3RateData.rate1 τ := by
  constructor <;> norm_num [rate0,rate1,row,distance,angle,Finset.sum_range_succ,
    three_angles.1,three_angles.2.2.1,CircleFiniteWidth.N3RateData.rate0,
    CircleFiniteWidth.N3RateData.rate1,CircleFiniteWidth.N3RateData.diagonal,
    CircleFiniteWidth.N3RateData.offdiag] <;> ring

theorem n3_row (τ : ℝ) : (2+τ)/(π*π*rate0 3 τ) = CircleFiniteWidth.N3RateData.rowFactor τ := by
  rw [(n3_rates τ).1,CircleFiniteWidth.N3RateData.rowFactor,pow_two]

theorem n5_row (τ : ℝ) : (2+τ)/(π*π*rate0 5 τ) = CircleFiniteWidth.N5RateData.rowFactor τ := by
  rw [(n5_rates τ).1,CircleFiniteWidth.N5RateData.rowFactor,CircleSpectrum.k0]
  ring

/-- Class index of a tangency on the three-point grid, allowing independent
gate histories for the two orientations. -/
@[expose] def threeClass (i : Fin 3) (d : Bool) : Fin 3 := if d then i else -i

@[expose] def threeNeighbor (i : Fin 3) (d : Bool) : Fin 3 :=
  if d then (![1,2,0] : Fin 3 → Fin 3) i else (![2,0,1] : Fin 3 → Fin 3) i

theorem threeNeighbor_mod (i : Fin 3) (d : Bool) :
    threeNeighbor i d = if d then i+1 else i-1 := by
  cases d <;> fin_cases i <;> decide

theorem three_trig (i : Fin 3) :
    cos (angle 3 i) = (![1,-1/2,-1/2] : Fin 3 → ℝ) i ∧
    sin (angle 3 i) = (![0,sqrt 3/2,-(sqrt 3/2)] : Fin 3 → ℝ) i := by
  fin_cases i <;> norm_num [angle,three_angles.1,three_angles.2.1,three_angles.2.2.1,three_angles.2.2.2]

/-- Exactly one of the two off-node inputs is active. It has inner product
−1/2 with the tangent node and its index depends on the orientation. -/
theorem three_active (i j : Fin 3) (d : Bool) :
    (0 < (if d then (1:ℝ) else -1)*sin (angle 3 j-angle 3 i) ↔ j=threeNeighbor i d) ∧
    cos (angle 3 (threeNeighbor i d)-angle 3 i) = -1/2 := by
  have hs := sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have hpos := sqrt_pos.mpr (by norm_num : (0:ℝ) < 3)
  rw [sin_sub,cos_sub]
  simp only [fun k => (three_trig k).1, fun k => (three_trig k).2]
  cases d <;> fin_cases i <;> fin_cases j <;> norm_num [threeNeighbor,Fin.neg_def,Fin.add_def,Fin.sub_def]
    <;> (repeat' apply And.intro) <;> nlinarith

/-- Explicit correspondence with the N=3 face classes. The second
orientation uses the reflected node permutation. -/
theorem n3_geometry (i : Fin 3) (d : Bool) :
    cos (angle 3 i) = (![1,-1/2,-1/2] : Fin 3 → ℝ) (threeClass i d) ∧
    speed 3 i d = (![1/4,0,-1/4] : Fin 3 → ℝ) (threeClass i d) := by
  have hs := sq_sqrt (by norm_num : (0:ℝ)≤3)
  simp only [speed,(three_trig i).1,(three_trig i).2]
  cases d <;> fin_cases i <;> norm_num [threeClass,tan_pi_div_three,Fin.neg_def] <;> nlinarith

/-- For the three-node mixed residual the off-node ambient force combines
with half the self-force to give exactly the N=3 projected coefficient. -/
theorem three_centered_velocity (A B : ℝ) (i : Fin 3) (d : Bool) :
    -(A+B*cos (angle 3 (threeNeighbor i d)))/6 + ((A+B*cos (angle 3 i))/3)/2 =
      B*speed 3 i d := by
  rw [(n3_geometry i d).2,(three_trig (threeNeighbor i d)).1,(three_trig i).1]
  cases d <;> fin_cases i <;> norm_num [threeNeighbor,threeClass,Fin.neg_def] <;> ring

/-- Six physical node-orientation incidences contribute each of the three
characteristic classes once in each orientation. -/
theorem three_orientations_sum (v : Bool → Fin 3 → ℝ) :
    (∑ i : Fin 3, (v false (threeClass i false)+v true (threeClass i true))) =
      (v false 0+v false 1+v false 2)+(v true 0+v true 1+v true 2) := by
  norm_num [Fin.sum_univ_three,threeClass,Fin.neg_def]
  ring

/-- The physical Gram evolves the two independent amplitudes of the
constant-plus-cosine target with precisely the two displayed rates. -/
theorem three_grid_action (τ A B : ℝ) (i : Fin 3) :
    CircleFiniteWidth.N3RateData.gridAction τ (fun j => A+B*cos (angle 3 j)) i =
      rate0 3 τ*A+rate1 3 τ*B*cos (angle 3 i) := by
  rw [CircleFiniteWidth.N3RateData.mode_decomposition,(n3_rates τ).1,(n3_rates τ).2]
  have hs : (∑ j : Fin 3, (A+B*cos (angle 3 j))) = 3*A := by
    simp only [fun j => (three_trig j).1,Fin.sum_univ_three]
    norm_num
    ring
  rw [hs]
  ring

/-- The coefficient divided by grid size is obtained by summing the two
oriented, time-integrated spatial fluxes, with the width-independent circle
row projection. Each orientation's input is the sum over its physical nodes
of the unscaled projected flux integral. -/
@[expose] def orientedCoefficient (n : ℕ) (τ : ℝ) (F : Bool → ℝ) : ℝ :=
  ((2+τ)/(π*π*rate0 n τ))*τ^2/(2*π)*(F false+F true)

theorem mesh_oriented_coefficient {n : ℕ} (hn : 0<n) {τ : ℝ} (f : Trace n τ) :
    coefficient f = orientedCoefficient n τ (fun d => (∑ i, (f i d).value)/n) := by
  have hnr : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  unfold coefficient orientedCoefficient
  rw [Finset.sum_add_distrib]
  ring

/-- The three-node early and late transport integrals use the same
normalization. The three-point certificate reports κ(3), while the
mesh convention reports κ(3)/3. -/
theorem n3_oriented_coefficient (T : Bool → CircleKappaThree.ThreeTails) :
    let fast := fun d => ∫ t, CircleKappaThree.fastRaw _ _ (T d).fastOblique t ∂CircleKappaThree.μ
    let slow := fun d => ∫ t, CircleKappaThree.slowRaw _ _ (T d).slowMain (T d).slowCenter t ∂CircleKappaThree.μ
    CircleKappaThree.mixedThree (T false) (T true) =
      3*(orientedCoefficient 3 2 fast-orientedCoefficient 3 (1/2) slow) := by
  simp only [CircleKappaThree.mixedThree,CircleKappaThree.orientationCoefficient,orientedCoefficient,n3_row]
  ring

/-- Transporting an actual face simply changes equal physical parameters. -/
private def moveFace {n a b c C a' b' c' C' : ℝ}
    (ha : a=a') (hb : b=b') (hc : c=c') (hC : C=C') (f : CircleKappaLargeGrid.FaceTrace n a b c C) :
    CircleKappaLargeGrid.FaceTrace n a' b' c' C' := ha ▸ hb ▸ hc ▸ hC ▸ f

private theorem moveFace_value {n a b c C a' b' c' C' : ℝ}
    (ha : a=a') (hb : b=b') (hc : c=c') (hC : C=C') (f : CircleKappaLargeGrid.FaceTrace n a b c C) :
    (moveFace ha hb hc hC f).value = f.value := by
  subst a';subst b';subst c';subst C';rfl

/-- Reindex each of the two physical directions as the five characteristic
classes while retaining every gate trajectory. -/
def fiveFacesFor {τ : ℝ} (d : Bool) (f : Trace 5 τ) : CircleKappaFive.Faces τ :=
  fun i => match d with
  | true => moveFace (n5_rates τ).1 (n5_rates τ).2 (n5_geometry i).2.1 (n5_geometry i).2.2.1 (f i true)
  | false => moveFace (n5_rates τ).1 (n5_rates τ).2
      ((n5_geometry (-i)).2.1.trans (CircleFiniteWidth.N5RateData.c_neg i))
      (by rw [(n5_geometry (-i)).2.2.2,CircleFiniteWidth.N5RateData.reverseFaceC_eq, neg_neg]) (f (-i) false)

theorem fiveFacesFor_sum {τ : ℝ} (d : Bool) (f : Trace 5 τ) :
    (∑ i, (fiveFacesFor d f i).value) = ∑ i, (f i d).value := by
  cases d
  · simp only [fiveFacesFor,moveFace_value]
    exact Fintype.sum_equiv (Equiv.neg (Fin 5)) _ _ (fun i => rfl)
  · simp only [fiveFacesFor,moveFace_value]

theorem n5_mesh_oriented {τ : ℝ} (f : Trace 5 τ) :
    coefficient f = (CircleKappaFive.oriented τ (fiveFacesFor false f)+
      CircleKappaFive.oriented τ (fiveFacesFor true f))/2 := by
  unfold CircleKappaFive.oriented coefficient
  rw [Finset.sum_add_distrib,fiveFacesFor_sum,fiveFacesFor_sum,n5_row]
  norm_num
  ring

/-- Five-point positivity of the same physical coefficient as the finite
polar mesh, including both weak fast faces in each orientation. -/
theorem five_mesh_positive (f : Trace 5 2) (s : Trace 5 (1/2))
    (h : ∀ d, CircleKappaFive.earlyHistory (fiveFacesFor d f)) : 0 < coefficient f-coefficient s := by
  rw [n5_mesh_oriented,n5_mesh_oriented]
  linarith [CircleKappaFive.mixed_oriented_positive _ (fiveFacesFor false s) (h false),
    CircleKappaFive.mixed_oriented_positive _ (fiveFacesFor true s) (h true)]

end CircleFiniteMesh
