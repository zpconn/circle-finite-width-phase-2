module

public import GridAngularLimit
public import KappaFaceBounds
public import KappaPositive
public import NGridIdentification
public import GridMixedSign
import all GridMixedSign
import all KappaFaceBounds
import all KappaPositive
import all CircleSpectrum
import all CircleFirstCosineReference
import Mathlib.Tactic

/-! The finite-mesh mixed coefficient converges uniformly over the two gate
histories at each orientation. Its normalization is already built into
`CircleFiniteMesh.coefficient`. -/
@[expose] public section
noncomputable section
open Real Filter CircleKappaLargeGrid CircleKappaUniformRate CircleKappaSpectrumLimit
open CircleFiniteWidth.GridAngularLimit CircleFirstCosineReference CircleGridSpectrum
open scoped Topology
namespace CircleFiniteMesh

def gridA (N : ℕ) := constAmplitude (rate0 N 2) (rate1 N 2)
  (rate0 N (1/2)) (rate1 N (1/2)) (rowFactor 2 N) (rowFactor (1/2) N)
def gridB (N : ℕ) := cosAmplitude (rate1 N 2) (rate1 N (1/2)) (rowFactor 2 N) (rowFactor (1/2) N)

/-- The closed regular-face approximation retains the actual finite-grid rates and angular means. -/
def regularApprox (N : ℕ) :=
  (gridA N*mean (fun t => |cos t|) N + gridB N*mean (fun t => |cos t| * cos t) N)/(4*π)

private def signedFace {N : ℕ} (f : Trace N 2) (s : Trace N (1/2)) (i : Fin N) (d : Bool) :=
  4*rowFactor 2 N*(f i d).value-rowFactor (1/2) N*(s i d).value/4
private def leadingFace {N : ℕ} (i : Fin N) := |cosine i|/4*(gridA N+gridB N*cosine i)

private theorem one_error {N : ℕ} (hn : 99≤N) (f : Trace N 2) (s : Trace N (1/2))
    (i : Fin N) (d : Bool) :
    |signedFace f s i d-leadingFace i| ≤ (80*(1-(cosine i)^2)+7)/N := by
  have hp : 0<N := by omega
  have wr : WeightBounds (rate0 N 2) (rate1 N 2) (rate0 N (1/2)) (rate1 N (1/2))
      (rowFactor 2 N) (rowFactor (1/2) N) := by
    rw [rate0_alias hp (by norm_num) (by norm_num),rate1_alias hp (by norm_num) (by norm_num),
      rate0_alias hp (by norm_num) (by norm_num),rate1_alias hp (by norm_num) (by norm_num)]
    exact (grid_weight_bounds hn).1
  have hc : |cos (angle N i)| ≤ 1 := abs_cos_le_one _
  have hC : |speed N i d - cos (angle N i)/4| ≤ 1/(4*(N:ℝ)) := by
    simpa only [speed,CircleGridMixed.faceSpeed,physical_angle,cosine] using
      CircleGridMixed.faceSpeed_close hn d i
  have h := weighted_face_error (f i d) (s i d) wr (by exact_mod_cast hn) hc hC
  simpa only [signedFace,leadingFace,gridA,gridB,physical_cosine] using h

private theorem sum_error {N : ℕ} (hn : 99≤N) (f : Trace N 2) (s : Trace N (1/2))
    (d : Bool) : |∑ i : Fin N, (signedFace f s i d-leadingFace i)| ≤ 47 := by
  have h := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => one_error hn f s i d)
  have hm := cosine_sums (show 3≤N by omega)
  have hp : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  simp only [←Finset.sum_div, Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_sub_distrib,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,hm.2] at h
  refine (Finset.abs_sum_le_sum_abs _ _).trans (h.trans ?_)
  apply (div_le_iff₀ hp).2
  linarith

private theorem leading_sum {N : ℕ} (hn : 0<N) :
    regularApprox N = ((∑ i : Fin N, leadingFace i)+(∑ i : Fin N, leadingFace i))/(2*π*N) := by
  have eq (i : Fin N) : leadingFace i =
      ((gridA N)*|cosine i| + (gridB N)*(|cosine i| * cosine i))/4 := by unfold leadingFace;ring
  unfold regularApprox mean
  simp_rw [eq]
  simp only [←Finset.sum_div, Finset.sum_add_distrib, ←Finset.mul_sum, cosine]
  have hp : (N:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp
  ring

private theorem coefficient_sum {N : ℕ} (hn : 0<N) (f : Trace N 2) (s : Trace N (1/2)) :
    coefficient f - coefficient s =
      ((∑ i : Fin N, signedFace f s i false)+(∑ i : Fin N, signedFace f s i true))/(2*π*N) := by
  unfold coefficient signedFace
  rw [row_factor_alias hn (by norm_num) (by norm_num),row_factor_alias hn (by norm_num) (by norm_num)]
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.sum_div,←Finset.mul_sum]
  ring

/-- Uniform over the fast and slow sliding selections, independently at all 2N faces. -/
theorem paired_quadrature_error {N : ℕ} (hn : 99≤N) (f : Trace N 2) (s : Trace N (1/2)) :
    |coefficient f - coefficient s - regularApprox N| ≤ 47/(π*N) := by
  have hN : 0<N := by omega
  have hp : (0:ℝ)<N := by exact_mod_cast hN
  rw [coefficient_sum hN f s,leading_sum hN,←sub_div]
  let err (d : Bool) := ∑ i : Fin N, (signedFace f s i d - leadingFace i)
  have eq : ((∑ i : Fin N, signedFace f s i false)+(∑ i : Fin N, signedFace f s i true)) -
      ((∑ i : Fin N, leadingFace i)+(∑ i : Fin N, leadingFace i)) = err false+err true := by
    simp only [err,Finset.sum_sub_distrib]
    ring
  rw [eq,abs_div,abs_of_pos (by positivity : (0:ℝ)<2*π*N)]
  have h := (abs_add_le (err false) (err true)).trans
    (add_le_add (sum_error hn f s false) (sum_error hn f s true))
  exact (div_le_div_of_nonneg_right h (by positivity)).trans_eq (by field_simp;ring)

/-- Grid rate limits are for the sampled Gaussian tangent kernel in the direct finite coefficient. -/
private theorem rate_limits {τ : ℝ} (hl : 0≤τ) (hu : τ≤2) :
    Tendsto (fun N => rate0 N τ) atTop (𝓝 (CircleKappa.zeroRate τ)) ∧
    Tendsto (fun N => rate1 N τ) atTop (𝓝 (CircleKappa.firstRate τ)) := by
  constructor
  · apply (zero_limit τ).congr'
    filter_upwards [eventually_gt_atTop 0] with N hN using (rate0_alias hN hl hu).symm
  · rw [CircleKappa.firstRate_eq]
    apply (first_limit τ).congr'
    filter_upwards [eventually_gt_atTop 0] with N hN using (rate1_alias hN hl hu).symm

private theorem amplitude_limits {τ : ℝ} (hl : 0≤τ) (hu : τ≤2) :
    Tendsto (fun N => H (rate0 N τ) (rate1 N τ)) atTop
      (𝓝 (H (CircleKappa.zeroRate τ) (CircleKappa.firstRate τ))) ∧
    Tendsto (fun N => J (rate1 N τ)) atTop (𝓝 (J (CircleKappa.firstRate τ))) := by
  obtain ⟨a,b⟩ := rate_limits hl hu
  have ha : 0<CircleKappa.zeroRate τ := by unfold CircleKappa.zeroRate CircleSpectrum.k0; positivity
  have hb : 0<CircleKappa.firstRate τ := by rw [CircleKappa.firstRate_eq]; positivity
  constructor
  · exact tendsto_const_nhds.div (b.mul (a.add b)) (mul_pos hb (add_pos ha hb)).ne'
  · exact tendsto_const_nhds.div (tendsto_const_nhds.mul (b.pow 2)) (by positivity)

private theorem normalized_amplitude {τ : ℝ} (hτ : 0≤τ) :
    τ^2*H (CircleKappa.zeroRate τ) (CircleKappa.firstRate τ)/(2*π^2) =
    CircleKappa.continuumCoeff τ := by
  rw [CircleKappa.continuumCoeff_eq hτ]
  unfold H
  simp only [div_eq_mul_inv,mul_inv_rev,one_mul]
  ring

theorem regularApprox_limit : Tendsto regularApprox atTop (𝓝 CircleKappa.continuumPaired) := by
  let h τ := H (CircleKappa.zeroRate τ) (CircleKappa.firstRate τ)
  let j τ := J (CircleKappa.firstRate τ)
  obtain ⟨hf,jf⟩ := amplitude_limits (by norm_num : (0:ℝ) ≤ 2) (by norm_num)
  obtain ⟨hs,js⟩ := amplitude_limits (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  have rf : Tendsto (rowFactor 2) atTop (𝓝 1) := row_factor_limit 2 (by norm_num)
  have rs : Tendsto (rowFactor (1/2)) atTop (𝓝 1) := row_factor_limit (1/2) (by norm_num)
  have a : Tendsto gridA atTop (𝓝 (4*h 2-h (1/2)/4)) := by
    change Tendsto (fun N => 4*rowFactor 2 N*H (rate0 N 2) (rate1 N 2)-
      rowFactor (1/2) N*H (rate0 N (1/2)) (rate1 N (1/2))/4) atTop _
    simpa only [h,mul_one,one_mul] using
      (((tendsto_const_nhds (x:=(4:ℝ))).mul rf).mul hf).sub ((rs.mul hs).div_const 4)
  have b : Tendsto gridB atTop (𝓝 (4*j 2-j (1/2)/4)) := by
    change Tendsto (fun N => 4*rowFactor 2 N*J (rate1 N 2)-
      rowFactor (1/2) N*J (rate1 N (1/2))/4) atTop _
    simpa only [j,mul_one,one_mul] using
      (((tendsto_const_nhds (x:=(4:ℝ))).mul rf).mul jf).sub ((rs.mul js).div_const 4)
  have ht := ((a.mul abs_cos_limit).add (b.mul abs_cos_cos_limit)).div_const (4*π)
  have eq : ((4*h 2-h (1/2)/4)*(2/π)+(4*j 2-j (1/2)/4)*0)/(4*π) =
      CircleKappa.continuumPaired := by
    unfold CircleKappa.continuumPaired
    rw [← normalized_amplitude (by norm_num : (0:ℝ)≤2),← normalized_amplitude (by norm_num : (0:ℝ)≤1/2)]
    dsimp [h];ring
  rw [eq] at ht
  exact ht

/-- The convergence threshold is independent of the chosen fast, slow and orientation histories. -/
theorem uniform_coefficient_limit (ε : ℝ) (hε : 0<ε) :
    ∀ᶠ N : ℕ in atTop, ∀ (f : Trace N 2) (s : Trace N (1/2)),
      |coefficient f-coefficient s-CircleKappa.continuumPaired| < ε := by
  have hh : 0<ε/2 := by positivity
  filter_upwards [eventually_ge_atTop 99,
    (tendsto_const_div_atTop_nhds_zero_nat (47/π)).eventually_lt_const hh,
    (Metric.tendsto_nhds.mp regularApprox_limit) (ε/2) hh] with N hn hb ha
  intro f s
  rw [Real.dist_eq] at ha
  have cost := paired_quadrature_error hn f s
  rw [show 47/(π*(N:ℝ))=(47/π)/N by ring] at cost
  exact (abs_sub_le _ (regularApprox N) _).trans_lt (by linarith)

/-- The certified decimal interval eventually holds for every admissible microscopic coefficient. -/
theorem uniform_coefficient_enclosure :
    ∀ᶠ N : ℕ in atTop, ∀ (f : Trace N 2) (s : Trace N (1/2)),
      0.53930430860 < coefficient f-coefficient s ∧ coefficient f-coefficient s < 0.53930430862 := by
  obtain ⟨hl,hu⟩ := CircleKappa.continuumPaired_enclosure
  let ε := min (CircleKappa.continuumPaired-0.53930430860) (0.53930430862-CircleKappa.continuumPaired)
  have hp : 0<ε := lt_min (sub_pos.mpr hl) (sub_pos.mpr hu)
  filter_upwards [uniform_coefficient_limit ε hp] with N hn
  intro f s
  obtain ⟨lo,hi⟩ := abs_lt.mp (hn f s)
  have h1 : ε ≤ CircleKappa.continuumPaired-0.53930430860 := min_le_left _ _
  have h2 : ε ≤ 0.53930430862-CircleKappa.continuumPaired := min_le_right _ _
  constructor <;> linarith

/-- Grids may tend to infinity along an arbitrary filter, including only odd sizes.
Only eventual realization of the signed observable by face histories is required. -/
theorem realized_coefficient_limit_along {ι : Type*} {l : Filter ι} {n : ι → ℕ}
    (hn : Tendsto n l atTop) {v : ι → ℝ}
    (hv : ∀ᶠ t in l, ∃ (f : Trace (n t) 2) (s : Trace (n t) (1/2)), v t = coefficient f-coefficient s) :
    Tendsto v l (𝓝 CircleKappa.continuumPaired) := by
  have err : Tendsto (fun t => v t-regularApprox (n t)) l (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hv,hn.eventually (eventually_ge_atTop 99),
      ((tendsto_const_div_atTop_nhds_zero_nat (47/π)).comp hn).eventually_lt_const hε] with t h ht hb
    obtain ⟨f,s,hv'⟩ := h
    rw [Real.dist_eq,sub_zero,hv']
    exact (paired_quadrature_error ht f s).trans_lt (by convert hb using 1; dsimp; ring)
  simpa only [Function.comp_apply,sub_add_cancel,zero_add] using err.add (regularApprox_limit.comp hn)

theorem realized_coefficient_limit {v : ℕ → ℝ}
    (hv : ∀ᶠ N in atTop, ∃ (f : Trace N 2) (s : Trace N (1/2)), v N = coefficient f-coefficient s) :
    Tendsto v atTop (𝓝 CircleKappa.continuumPaired) :=
  realized_coefficient_limit_along tendsto_id hv

theorem paired_coefficient_limit (f : (N : ℕ) → Trace N 2) (s : (N : ℕ) → Trace N (1/2)) :
    Tendsto (fun N => coefficient (f N)-coefficient (s N)) atTop (𝓝 CircleKappa.continuumPaired) :=
  realized_coefficient_limit (Eventually.of_forall (fun N => ⟨f N,s N,rfl⟩))

end CircleFiniteMesh
