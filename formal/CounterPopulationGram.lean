import ActivationBands
import CounterGeometry
import Mathlib

/-! Positive definiteness of the population training kernel for the smooth endpoint example. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped BigOperators Matrix
open CircleFiniteWidth.ActivationBands CircleFiniteWidth.CounterGeometry

namespace CircleFiniteWidth.CounterPopulationGram

abbrev planeLaw : Measure (ℝ × ℝ) := (gaussianReal 0 1).prod (gaussianReal 0 1)

private instance : Measure.IsOpenPosMeasure (gaussianReal 0 1) :=
  (gaussianReal_absolutelyContinuous' 0 (by norm_num : (1:NNReal) ≠ 0)).isOpenPosMeasure

def feature (i : Fin 3) (w : ℝ × ℝ) : ℝ := sigma (dot w (node i))

def hidden (l : ℝ × ℝ → ℝ) (i : Fin 3) (w : ℝ × ℝ) : ℝ :=
  deriv sigma (dot w (node i)) * l (node i)

def gram (f : Fin 3 → ℝ × ℝ → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => ∫ w, f i w * f j w ∂planeLaw

/-- The independent standard normal readout has second moment one. In the hidden
term the two coordinate gradient Grams add; their coefficient is the hidden learning rate. -/
def populationKernel (tau : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  gram feature + tau • (gram (hidden Prod.fst) + gram (hidden Prod.snd))

theorem gaussian_second_moment : ∫ a : ℝ, a^2 ∂gaussianReal 0 1 = 1 := by
  have h := variance_fun_id_gaussianReal (μ:=0) (v:=1)
  rw [variance_eq_integral measurable_id'.aemeasurable] at h
  simpa [integral_id_gaussianReal] using h

/-- Entrywise readout term and the hidden derivative term, with the squared Gaussian
readout and the node inner product written explicitly. -/
theorem populationKernel_entry (tau : ℝ) (i j : Fin 3) :
    populationKernel tau i j =
      (∫ w, feature i w * feature j w ∂planeLaw) +
      tau * (∫ a : ℝ, a^2 ∂gaussianReal 0 1) * dot (node i) (node j) *
      (∫ w, deriv sigma (dot w (node i)) * deriv sigma (dot w (node j)) ∂planeLaw) := by
  have h (l : ℝ × ℝ → ℝ) : gram (hidden l) i j =
      (∫ w, deriv sigma (dot w (node i))*deriv sigma (dot w (node j)) ∂planeLaw) *
        (l (node i)*l (node j)) := by
    unfold gram hidden
    rw [← integral_mul_const]
    apply integral_congr_ae
    apply ae_of_all
    intro w
    dsimp
    ring
  simp only [populationKernel,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,gaussian_second_moment,mul_one]
  rw [h Prod.fst,h Prod.snd]
  unfold gram dot
  ring

private def Regular (f : Fin 3 → ℝ × ℝ → ℝ) : Prop :=
  ∀ i, Continuous (f i) ∧ ∃ C : ℝ, ∀ w, |f i w| ≤ C

private theorem feature_regular : Regular feature := by
  intro i
  have hdot : Continuous (fun w => dot w (node i)) := by unfold dot; fun_prop
  refine ⟨(sigma_smooth (n:=1)).continuous.comp hdot, ?_⟩
  obtain ⟨C,h⟩ := sigma_bounded
  exact ⟨C, fun w => h _⟩

private theorem hidden_regular (l : ℝ × ℝ → ℝ) : Regular (hidden l) := by
  intro i
  have hdot : Continuous (fun w => dot w (node i)) := by unfold dot; fun_prop
  have hd : Continuous (deriv sigma) := (sigma_smooth (n:=1)).continuous_deriv (by norm_num)
  refine ⟨(hd.comp hdot).mul continuous_const, ?_⟩
  obtain ⟨C,h⟩ := sigma_derivatives_bounded 1
  refine ⟨C * |l (node i)|, fun w => ?_⟩
  rw [hidden, abs_mul]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  simpa using h (dot w (node i))

private theorem pair_integrable {f : Fin 3 → ℝ × ℝ → ℝ} (hf : Regular f) (i j : Fin 3) :
    Integrable (fun w => f i w * f j w) planeLaw := by
  obtain ⟨C,hC⟩ := (hf i).2
  obtain ⟨D,hD⟩ := (hf j).2
  refine Integrable.of_bound (((hf i).1.mul (hf j).1).aestronglyMeasurable) (C*D) ?_
  exact ae_of_all _ fun w => by
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hC w) (hD w) (abs_nonneg _) ((abs_nonneg _).trans (hC w))

private theorem gram_hermitian (f : Fin 3 → ℝ × ℝ → ℝ) : (gram f).IsHermitian := by
  ext i j
  simp [gram, Matrix.conjTranspose_apply, mul_comm]

private theorem quad_identity {f : Fin 3 → ℝ × ℝ → ℝ} (hf : Regular f) (c : Fin 3 → ℝ) :
    star c ⬝ᵥ ((gram f) *ᵥ c) = ∫ w, (∑ i, c i*f i w)^2 ∂planeLaw := by
  let t (i j : Fin 3) (w : ℝ × ℝ) := (c i*c j)*(f i w*f j w)
  have ht (i j : Fin 3) : Integrable (t i j) planeLaw := (pair_integrable hf i j).const_mul _
  calc
    _ = ∑ i, ∑ j, ∫ w, t i j w ∂planeLaw := by
      simp only [dotProduct,Matrix.mulVec,Pi.star_apply,star_trivial,gram,Finset.mul_sum,
        t,integral_const_mul]
      congr 1
      ext i
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = ∫ w, ∑ i, ∑ j, t i j w ∂planeLaw := by
      rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => ht i j)]
      simp only [integral_finsetSum _ (fun j _ => ht _ j)]
    _ = _ := by
      apply integral_congr_ae
      apply ae_of_all
      intro w
      change (∑ i, ∑ j, t i j w) = (∑ i, c i*f i w)^2
      rw [pow_two, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by dsimp [t]; ring

private theorem gram_psd {f : Fin 3 → ℝ × ℝ → ℝ} (hf : Regular f) : (gram f).PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (gram_hermitian _)
  intro c
  rw [quad_identity hf]
  exact integral_nonneg fun _ => sq_nonneg _

/-- At ten units along the perpendicular to node i, just feature i is active. -/
theorem feature_witness (i j : Fin 3) :
    feature j (frame i 0 10) = if j=i then 1 else 0 := by
  split_ifs with h
  · subst j
    rw [feature,at_own_node]
    exact sigma_one_near_origin (by norm_num)
  · have hs := Real.sq_sqrt (show 0 ≤ (3:ℝ) by norm_num)
    have hn := Real.sqrt_nonneg (3:ℝ)
    have lower : 1 ≤ (10 * √(3:ℝ))/2 := by nlinarith
    have upper : (10 * √(3:ℝ))/2 ≤ 996 := by nlinarith
    apply sigma_eq_zero_middle
    · rcases at_other_node (Ne.symm h) 0 10 with hp | hp <;> rw [hp] <;>
        simpa only [neg_zero,zero_div,zero_add,zero_sub,abs_neg] using lower.trans (le_abs_self _)
    · rcases at_other_node (Ne.symm h) 0 10 with hp | hp <;> rw [hp] <;> linarith

private theorem square_integrable {f : Fin 3 → ℝ × ℝ → ℝ} (hf : Regular f) (c : Fin 3 → ℝ) :
    Integrable (fun w => (∑ i, c i*f i w)^2) planeLaw := by
  have h (w : ℝ × ℝ) : (∑ i, c i*f i w)^2 =
      ∑ i, ∑ j, (c i*c j)*(f i w*f j w) := by
    rw [pow_two, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  simp_rw [h]
  exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    (pair_integrable hf i j).const_mul _

theorem feature_gram_posDef : (gram feature).PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos (gram_hermitian _)
  intro c hc
  rw [quad_identity feature_regular]
  obtain ⟨i,hi⟩ : ∃ i, c i ≠ 0 := by
    by_contra! allzero
    exact hc (funext allzero)
  apply integral_pos_of_integrable_nonneg_nonzero (x:=frame i 0 10)
  · exact (continuous_finsetSum _ (fun j _ => continuous_const.mul (feature_regular j).1)).pow _
  · exact square_integrable feature_regular c
  · exact fun _ => sq_nonneg _
  · simpa [feature_witness,Finset.sum_ite_eq'] using pow_ne_zero 2 hi

/-- The actual three-node population kernel is positive definite at every nonnegative
hidden rate, including zero. -/
theorem populationKernel_posDef {tau : ℝ} (ht : 0 ≤ tau) : (populationKernel tau).PosDef := by
  unfold populationKernel
  apply feature_gram_posDef.add_posSemidef
  exact ((gram_psd (hidden_regular _)).add (gram_psd (hidden_regular _))).smul ht

end CircleFiniteWidth.CounterPopulationGram
