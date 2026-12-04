import RequestProject.ManuscriptSampling
import Mathlib.Probability.Distributions.Uniform
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Moments.Variance

/-! # The independent block model and Chebyshev bounds -/

open MeasureTheory ProbabilityTheory Filter
namespace QRuler.Manuscript

instance {h : ℕ} : MeasurableSpace (Block h) := ⊤

instance {h : ℕ} : DiscreteMeasurableSpace (Block h) := ⟨fun _ => trivial⟩

/-- The law of a single block, with probabilities proportional to manuscript masses. -/
noncomputable def blockLaw {h : ℕ} (hh : 4 ≤ h) {a : ℝ} (ha : 1 ≤ a) : Measure (Block h) :=
  (PMF.ofFintype (fun b => ENNReal.ofReal (probability a b)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun b _ => probability_nonneg hh ha b), sum_probability hh ha,
      ENNReal.ofReal_one])).toMeasure

noncomputable instance {h : ℕ} (hh : 4 ≤ h) {a : ℝ} (ha : 1 ≤ a) :
    IsProbabilityMeasure (blockLaw hh ha) := by unfold blockLaw; infer_instance

/-- The law of `n` independent draws with replacement. -/
noncomputable def draws {h : ℕ} (hh : 4 ≤ h) {a : ℝ} (ha : 1 ≤ a) (n : ℕ) :
    Measure (Fin n → Block h) :=
  Measure.pi (fun _ => blockLaw hh ha)

noncomputable instance {h : ℕ} (hh : 4 ≤ h) {a : ℝ} (ha : 1 ≤ a) (n : ℕ) :
    IsProbabilityMeasure (draws hh ha n) := by unfold draws; infer_instance

theorem integral_blockLaw {h : ℕ} (hh : 4 ≤ h) {a : ℝ} (ha : 1 ≤ a) (F : Block h → ℝ) :
    ∫ b, F b ∂blockLaw hh ha = ∑ b, probability a b * F b := by
  rw [MeasureTheory.integral_fintype]
  · apply Finset.sum_congr rfl
    intro b _
    simp [measureReal_def, blockLaw, ENNReal.toReal_ofReal (probability_nonneg hh ha b)]
  · exact (MemLp.of_discrete (p := 1)).integrable le_rfl

theorem integral_draw_coord {h n : ℕ} (hh : 4 ≤ h) {a : ℝ} (ha : 1 ≤ a)
    (i : Fin n) (F : Block h → ℝ) :
    ∫ ω, F (ω i) ∂draws hh ha n = ∑ b, probability a b * F b := by
  have he : MeasurePreserving (fun ω : Fin n → Block h => ω i) (draws hh ha n) (blockLaw hh ha) :=
    measurePreserving_eval (fun _ => blockLaw hh ha) i
  rw [← integral_map he.measurable.aemeasurable Measurable.of_discrete.aestronglyMeasurable,
    he.map_eq, integral_blockLaw]

theorem integral_draw_sum {h : ℕ} (hh : 4 ≤ h) {a : ℝ} (ha : 1 ≤ a) (n : ℕ) (F : Block h → ℝ) :
    ∫ ω, (∑ i : Fin n, F (ω i)) ∂draws hh ha n =
      (n:ℝ) * ((∑ b, mass a b * F b) / totalMass h a) := by
  rw [integral_finset_sum]
  · simp_rw [integral_draw_coord hh ha, probability, div_mul_eq_mul_div, ← Finset.sum_div]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [mul_div_assoc]
  · intro i _
    exact (MemLp.of_discrete (p := 1)).integrable le_rfl

/-- Concatenate the sampled blocks in coordinate order. -/
def concatSample {h n : ℕ} (ω : Fin n → Block h) : List ℕ :=
  (List.ofFn (fun i => word (ω i))).flatten

theorem concatSample_cons {h n : ℕ} (b : Block h) (ω : Fin n → Block h) :
    concatSample (Fin.cons b ω) = word b ++ concatSample ω := by
  simp [concatSample, List.ofFn_succ]

theorem integral_draws_succ {h n : ℕ} (hh : 4 ≤ h) {a : ℝ} (ha : 1 ≤ a)
    (F : (Fin (n+1) → Block h) → ℝ) :
    ∫ ω, F ω ∂draws hh ha (n+1) =
      ∑ b, probability a b * ∫ ω, F (Fin.cons b ω) ∂draws hh ha n := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => Block h) 0
  have hpres : MeasurePreserving e (draws hh ha (n+1))
      ((blockLaw hh ha).prod (draws hh ha n)) :=
    measurePreserving_piFinSuccAbove (fun _ => blockLaw hh ha) 0
  rw [← hpres.symm.integral_comp']
  have he (x : Block h × (Fin n → Block h)) : e.symm x = Fin.cons x.1 x.2 := by
    simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]
  simp_rw [he]
  rw [integral_prod (fun x : Block h × (Fin n → Block h) => F (Fin.cons x.1 x.2))
    ((MemLp.of_discrete (p := 1)).integrable le_rfl), integral_blockLaw]

theorem wordMean_eq_integral {h : ℕ} (hh : 4 ≤ h) {a : ℝ} (ha : 1 ≤ a)
    (n : ℕ) (F : List ℕ → ℝ) :
    wordMean (h := h) a n F = ∫ ω, F (concatSample ω) ∂draws hh ha n := by
  induction n generalizing F with
  | zero => simp [wordMean, concatSample]
  | succ n ih =>
    rw [wordMean, integral_draws_succ hh ha]
    simp_rw [concatSample_cons, ih _]

theorem variance_draw_sum_le {h : ℕ} (hh : 4 ≤ h) {a : ℝ} (ha : 1 ≤ a)
    (n : ℕ) (F : Block h → ℝ) {l u : ℝ} (hF : ∀ b, F b ∈ Set.Icc l u) :
    variance (fun ω : Fin n → Block h => ∑ i : Fin n, F (ω i)) (draws hh ha n) ≤
      (n:ℝ) * ((u-l)/2)^2 := by
  have hi : iIndepFun (fun i : Fin n => fun ω : Fin n → Block h => F (ω i)) (draws hh ha n) := by
    unfold draws
    exact iIndepFun_pi (𝓧 := fun _ => ℝ) (X := fun _ b => F b)
      (fun _ => Measurable.of_discrete.aemeasurable)
  have hsum := IndepFun.variance_sum (s := Finset.univ)
    (X := fun i : Fin n => fun ω : Fin n → Block h => F (ω i))
    (fun _ _ => MemLp.of_discrete)
    (fun i _ j _ hij => hi.indepFun hij)
  rw [show (fun ω : Fin n → Block h => ∑ i : Fin n, F (ω i)) =
      ∑ i : Fin n, (fun ω : Fin n → Block h => F (ω i)) by ext ω; simp, hsum]
  calc
    _ ≤ ∑ _ : Fin n, ((u-l)/2)^2 := Finset.sum_le_sum fun _ _ =>
      variance_le_sq_of_bounded (Eventually.of_forall fun ω => hF _) Measurable.of_discrete.aemeasurable
    _ = _ := by simp

/-- A common Chebyshev estimate for sums of bounded functions of the draws. -/
theorem chebyshev_draw_sum {h : ℕ} (hh : 4 ≤ h) {a : ℝ} (ha : 1 ≤ a)
    (n : ℕ) (F : Block h → ℝ) {l u t : ℝ} (hF : ∀ b, F b ∈ Set.Icc l u) (ht : 0 < t) :
    draws hh ha n {ω | t ≤ |(∑ i : Fin n, F (ω i)) -
      (n:ℝ) * ((∑ b, mass a b * F b) / totalMass h a)|} ≤
      ENNReal.ofReal ((n:ℝ)*((u-l)/2)^2 / t^2) := by
  have H := meas_ge_le_variance_div_sq (μ := draws hh ha n)
    (X := fun ω => ∑ i : Fin n, F (ω i)) MemLp.of_discrete ht
  rw [integral_draw_sum hh ha n F] at H
  exact H.trans (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
    (variance_draw_sum_le hh ha n F hF) (sq_nonneg t)))

end QRuler.Manuscript
