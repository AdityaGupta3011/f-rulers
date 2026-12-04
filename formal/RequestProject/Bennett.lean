import Mathlib

open scoped BigOperators
open scoped Real
open scoped Nat
open scoped Classical
open scoped Pointwise

set_option maxHeartbeats 8000000
set_option maxRecDepth 4000
set_option synthInstance.maxHeartbeats 20000
set_option synthInstance.maxSize 128

set_option relaxedAutoImplicit false
set_option autoImplicit false

/-! # The Bennett function and moment generating function bounds -/

namespace Bennett

open MeasureTheory ProbabilityTheory Real

/-- The Bennett function `h(u) = (1+u) log(1+u) - u`. -/
noncomputable def bennettFun (u : ℝ) : ℝ := (1 + u) * Real.log (1 + u) - u

/--
Key analytic inequality: the function `u ↦ (e^u - 1 - u)/u²` is monotone.
Cross-multiplied form valid for `y ≤ m` with `m > 0`.
-/
lemma exp_sub_mul_le (m y : ℝ) (hym : y ≤ m) (hm : 0 < m) :
    (Real.exp y - 1 - y) * m ^ 2 ≤ (Real.exp m - 1 - m) * y ^ 2 := by
  by_cases hy : 0 < y;
  · -- To prove the inequality, it suffices to show that the derivative of the function $f(u) = \frac{e^u - 1 - u}{u^2}$ is non-negative for $u > 0$.
    have h_deriv_nonneg : ∀ u > 0, deriv (fun u => (Real.exp u - 1 - u) / u^2) u ≥ 0 := by
      intro u hu;
      have h_N_nonneg : ∀ u > 0, (u - 2) * Real.exp u + u + 2 ≥ 0 := by
        -- Let's choose any $u > 0$ and derive a contradiction to show that $(u - 2) * \exp u + u + 2 \geq 0$.
        intro u hu
        have h_deriv : ∀ u > 0, deriv (fun u => (u - 2) * Real.exp u + u + 2) u ≥ 0 := by
          norm_num [ Real.differentiableAt_exp ];
          exact fun u hu => by nlinarith [ Real.exp_pos u, Real.exp_neg u, mul_inv_cancel₀ ( ne_of_gt ( Real.exp_pos u ) ), Real.add_one_le_exp u, Real.add_one_le_exp ( -u ) ] ;
        have := exists_deriv_eq_slope ( f := fun u => ( u - 2 ) * Real.exp u + u + 2 ) hu; norm_num at *;
        exact this ( Continuous.continuousOn <| by continuity ) ( Differentiable.differentiableOn <| by norm_num [ Real.differentiable_exp ] ) |> fun ⟨ c, hc₁, hc₂ ⟩ => by nlinarith [ h_deriv c hc₁.1, mul_div_cancel₀ ( ( u - 2 ) * Real.exp u + u + 2 ) hu.ne' ] ;
      norm_num [ Real.differentiableAt_exp, hu.ne' ];
      exact div_nonneg ( by nlinarith [ h_N_nonneg u hu, Real.exp_pos u ] ) ( sq_nonneg _ );
    by_contra h_contra;
    have := exists_deriv_eq_slope ( f := fun u => ( Real.exp u - 1 - u ) / u ^ 2 ) ( show y < m from lt_of_le_of_ne hym ( by aesop_cat ) ) ; norm_num at *;
    exact absurd ( this ( continuousOn_of_forall_continuousAt fun u hu => DifferentiableAt.continuousAt <| by exact DifferentiableAt.div ( by norm_num [ Real.differentiableAt_exp ] ) ( by norm_num ) <| by nlinarith [ hu.1 ] ) ( fun u hu => DifferentiableAt.differentiableWithinAt <| by exact DifferentiableAt.div ( by norm_num [ Real.differentiableAt_exp ] ) ( by norm_num ) <| by nlinarith [ hu.1 ] ) ) ( by rintro ⟨ c, ⟨ hyc, hcm ⟩, hcd ⟩ ; have := h_deriv_nonneg c ( by linarith ) ; rw [ hcd, div_eq_mul_inv ] at this; nlinarith [ inv_mul_cancel₀ ( by linarith : ( m - y ) ≠ 0 ), show ( Real.exp m - 1 - m ) / m ^ 2 < ( Real.exp y - 1 - y ) / y ^ 2 from by rw [ div_lt_div_iff₀ ] <;> nlinarith ] );
  · -- Since $y \leq 0$, we have $y = -z$ for some $z \geq 0$.
    obtain ⟨z, rfl⟩ : ∃ z, y = -z := by
      exact ⟨ -y, by ring ⟩;
    -- We'll use the fact that $e^{-z} \leq 1 - z + \frac{z^2}{2}$ for $z \geq 0$.
    have h_exp_neg_z : ∀ z : ℝ, 0 ≤ z → Real.exp (-z) ≤ 1 - z + z^2 / 2 := by
      -- Let's choose any $z \geq 0$ and derive the inequality.
      intro z hz
      have h_deriv : ∀ t ∈ Set.Icc 0 z, deriv (fun t => Real.exp (-t) - (1 - t + t^2 / 2)) t ≤ 0 := by
        intro t ht; norm_num [ Real.exp_ne_zero, Real.exp_neg, Real.differentiableAt_exp, sub_add_eq_add_sub ];
        rw [ div_le_iff₀ ] <;> nlinarith [ Real.exp_pos t, Real.exp_neg t, mul_inv_cancel₀ ( ne_of_gt ( Real.exp_pos t ) ), Real.add_one_le_exp t, Real.add_one_le_exp ( -t ), ht.1 ];
      by_contra h_contra;
      have := exists_deriv_eq_slope ( f := fun t => Real.exp ( -t ) - ( 1 - t + t ^ 2 / 2 ) ) ( show z > 0 from hz.lt_of_ne ( by rintro rfl; norm_num at h_contra ) ) ; norm_num at this;
      exact absurd ( this ( Continuous.continuousOn <| by exact Continuous.sub ( Real.continuous_exp.comp <| ContinuousNeg.continuous_neg ) <| by continuity ) ( Differentiable.differentiableOn <| by exact Differentiable.sub ( Differentiable.exp <| differentiable_id.neg ) <| by norm_num [ sub_add ] ) ) ( by rintro ⟨ c, ⟨ hc₁, hc₂ ⟩, hc ⟩ ; nlinarith [ h_deriv c ⟨ by linarith, by linarith ⟩, mul_div_cancel₀ ( Real.exp ( -z ) - ( 1 - z + z ^ 2 / 2 ) ) ( by linarith : z ≠ 0 ) ] );
    have := h_exp_neg_z z ( by linarith );
    -- We'll use the fact that $e^m \geq 1 + m + \frac{m^2}{2}$ for $m \geq 0$.
    have h_exp_m : ∀ m : ℝ, 0 ≤ m → Real.exp m ≥ 1 + m + m^2 / 2 := by
      exact fun m a => quadratic_le_exp_of_nonneg a
    nlinarith [ h_exp_m m hm.le, mul_le_mul_of_nonneg_left ( h_exp_m m hm.le ) ( sq_nonneg z ) ]

/--
Pointwise bound used to bound the moment generating function of a bounded,
mean-zero random variable. For `c ≥ 0`, `M > 0` and `x ≤ M`:
`exp (c x) ≤ 1 + c x + (x²/M²)(exp (cM) - 1 - cM)`.
-/
lemma exp_mul_le (M x c : ℝ) (hM : 0 < M) (hc : 0 ≤ c) (hx : x ≤ M) :
    Real.exp (c * x) ≤ 1 + c * x + (x ^ 2 / M ^ 2) * (Real.exp (c * M) - 1 - c * M) := by
  by_cases hc_zero : c = 0;
  · aesop;
  · -- We can apply the lemma `exp_sub_mul_le` with $y = c * x$ and $m = c * M$.
    have h_apply : (Real.exp (c * x) - 1 - c * x) * (c * M) ^ 2 ≤ (Real.exp (c * M) - 1 - c * M) * (c * x) ^ 2 := by
      exact exp_sub_mul_le _ _ ( by nlinarith ) ( by positivity );
    field_simp;
    nlinarith [ show 0 < c ^ 2 by positivity ]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/--
Per-variable moment generating function bound (Bennett's second improvement):
for a mean-zero random variable `X` with `|X| ≤ M` a.e., and `c ≥ 0`,
`mgf X μ c ≤ exp ((𝔼[X²]/M²)(exp (cM) - 1 - cM))`.
-/
lemma mgf_le_of_bound {X : Ω → ℝ} (hX : Measurable X) (hmean : μ[X] = 0)
    {M : ℝ} (hM : 0 < M) (hbound : ∀ᵐ ω ∂μ, |X ω| ≤ M) {c : ℝ} (hc : 0 ≤ c) :
    mgf X μ c ≤
      Real.exp (μ[fun ω => (X ω) ^ 2] / M ^ 2 * (Real.exp (c * M) - 1 - c * M)) := by
  refine' le_trans ( MeasureTheory.integral_mono_of_nonneg _ _ _ ) _;
  refine' fun ω => 1 + c * X ω + ( X ω ^ 2 / M ^ 2 ) * ( Real.exp ( c * M ) - 1 - c * M );
  · exact Filter.Eventually.of_forall fun ω => Real.exp_nonneg _;
  · apply_rules [ MeasureTheory.Integrable.add, MeasureTheory.Integrable.mul_const, MeasureTheory.Integrable.const_mul ];
    · norm_num;
    · refine' MeasureTheory.Integrable.mono' _ _ _;
      exacts [ fun _ => M, MeasureTheory.integrable_const _, hX.aestronglyMeasurable, hbound ];
    · refine' MeasureTheory.Integrable.mono' _ _ _;
      exacts [ fun ω => M ^ 2, by norm_num, by exact hX.pow_const 2 |> Measurable.aestronglyMeasurable, by filter_upwards [ hbound ] with ω hω using by simpa using pow_le_pow_left₀ ( abs_nonneg _ ) hω 2 ];
  · filter_upwards [ hbound ] with ω hω using exp_mul_le M ( X ω ) c hM hc ( le_of_abs_le hω );
  · rw [ MeasureTheory.integral_add, MeasureTheory.integral_add ] <;> norm_num;
    · simp +decide [ MeasureTheory.integral_const_mul, MeasureTheory.integral_mul_const, hmean ];
      rw [ MeasureTheory.integral_div ] ; exact Real.add_one_le_exp _ |> le_trans ( by ring_nf; norm_num ) ;
    · refine' MeasureTheory.Integrable.const_mul _ _;
      refine' MeasureTheory.Integrable.mono' _ _ _;
      exacts [ fun _ => M, MeasureTheory.integrable_const _, hX.aestronglyMeasurable, hbound ];
    · refine' MeasureTheory.Integrable.const_mul _ _;
      refine' MeasureTheory.Integrable.mono' _ _ _;
      exacts [ fun _ => M, MeasureTheory.integrable_const _, hX.aestronglyMeasurable, hbound ];
    · refine' MeasureTheory.Integrable.mul_const _ _;
      refine' MeasureTheory.Integrable.div_const _ _;
      refine' MeasureTheory.Integrable.mono' _ _ _;
      exacts [ fun ω => M ^ 2, MeasureTheory.integrable_const _, hX.pow_const 2 |> Measurable.aestronglyMeasurable, by filter_upwards [ hbound ] with ω hω using by simpa using pow_le_pow_left₀ ( abs_nonneg _ ) hω 2 ]

/--
The optimisation step: choosing the Chernoff parameter `c = log(1 + Mt/σ²)/M`
makes the exponent equal to `-(σ²/M²) h(Mt/σ²)`.
-/
lemma optimize (M t S2 : ℝ) (hM : 0 < M) (ht : 0 ≤ t) (hS2 : 0 < S2) :
    S2 / M ^ 2 * (Real.exp (Real.log (1 + M * t / S2) / M * M) - 1
        - Real.log (1 + M * t / S2) / M * M)
      - Real.log (1 + M * t / S2) / M * t
    = -(S2 / M ^ 2) * bennettFun (M * t / S2) := by
  rw [ div_mul_cancel₀ _ hM.ne' ];
  rw [ Real.exp_log ( by positivity ) ]
  simp only [bennettFun]
  field_simp
  ring

end Bennett
