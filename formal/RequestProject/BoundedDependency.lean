import RequestProject.Bennett

/-! # Bennett tail bound for sums with independent color classes -/

open scoped BigOperators
open scoped Real
open scoped Classical

set_option maxHeartbeats 8000000
set_option maxRecDepth 4000

namespace Bennett

open MeasureTheory ProbabilityTheory Real

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-! ## Analytic lemmas -/

/-
The Bennett function dominates the simple quadratic `u²/(2(1+u/3))` on `[0,∞)`.
-/
lemma bennettFun_ge_quadratic {u : ℝ} (hu : 0 ≤ u) :
    u ^ 2 / (2 * (1 + u / 3)) ≤ bennettFun u := by
  -- By definition of $f$, we know that its derivative is non-negative.
  have h_deriv_nonneg : ∀ u > 0, deriv (fun u => (1 + u) * Real.log (1 + u) - u - u^2 / (2 + 2 * u / 3)) u ≥ 0 := by
    intro u hu
    have h_log_bound : Real.log (1 + u) ≥ 2 * u / (2 + u) := by
      have h_log_bound : ∀ u : ℝ, 0 < u → Real.log (1 + u) ≥ 2 * u / (2 + u) := by
        intro u hu
        have h_deriv_nonneg : ∀ u : ℝ, 0 < u → deriv (fun u => Real.log (1 + u) - 2 * u / (2 + u)) u ≥ 0 := by
          intro u hu; norm_num [ add_comm, mul_comm, ne_of_gt, add_pos, hu ];
          rw [ inv_eq_one_div, div_le_div_iff₀ ] <;> nlinarith
        have := exists_deriv_eq_slope ( f := fun u => Real.log ( 1 + u ) - 2 * u / ( 2 + u ) ) hu; norm_num at *;
        contrapose! this;
        exact ⟨ ContinuousOn.sub ( ContinuousOn.log ( continuousOn_const.add continuousOn_id ) fun x hx => by linarith [ hx.1 ] ) ( ContinuousOn.div ( continuousOn_const.mul continuousOn_id ) ( continuousOn_const.add continuousOn_id ) fun x hx => by linarith [ hx.1 ] ), fun x hx => DifferentiableAt.differentiableWithinAt ( by exact DifferentiableAt.sub ( DifferentiableAt.log ( differentiableAt_id.const_add _ ) ( by linarith [ hx.1 ] ) ) ( DifferentiableAt.div ( differentiableAt_id.const_mul _ ) ( differentiableAt_id.const_add _ ) ( by linarith [ hx.1 ] ) ) ), fun c hc => by rw [ ne_eq, eq_div_iff ] <;> nlinarith [ h_deriv_nonneg c hc.1 ] ⟩;
      exact h_log_bound u hu;
    norm_num [ add_comm, mul_comm, ne_of_gt ( show 0 < 2 + u by positivity ), ne_of_gt ( show 0 < 2 + 2 * u / 3 by positivity ) ] at *;
    norm_num [ show u + 1 ≠ 0 by linarith, show 2 + u * 2 / 3 ≠ 0 by linarith ];
    rw [ div_le_iff₀ ] at * <;> nlinarith [ sq_nonneg ( u - 2 ), mul_div_cancel₀ ( u * 2 ) ( by linarith : ( u + 2 ) ≠ 0 ) ];
  -- Since $f$ is differentiable and its derivative is non-negative, we can apply the Mean Value Theorem to $f$ on the interval $[0, u]$.
  have h_mvt : ∀ u > 0, ∃ c ∈ Set.Ioo 0 u, deriv (fun u => (1 + u) * Real.log (1 + u) - u - u^2 / (2 + 2 * u / 3)) c = ( (1 + u) * Real.log (1 + u) - u - u^2 / (2 + 2 * u / 3) - ( (1 + 0) * Real.log (1 + 0) - 0 - 0^2 / (2 + 2 * 0 / 3) ) ) / (u - 0) := by
    intros u hu_pos; apply_rules [ exists_deriv_eq_slope ];
    · exact continuousOn_of_forall_continuousAt fun x hx => by exact ContinuousAt.sub ( ContinuousAt.sub ( ContinuousAt.mul ( continuousAt_const.add continuousAt_id ) ( ContinuousAt.log ( continuousAt_const.add continuousAt_id ) ( by linarith [ hx.1 ] ) ) ) continuousAt_id ) ( ContinuousAt.div ( continuousAt_id.pow 2 ) ( continuousAt_const.add ( continuousAt_const.mul continuousAt_id |> ContinuousAt.div_const <| 3 ) ) ( by linarith [ hx.1 ] ) ) ;
    · exact fun x hx => DifferentiableAt.differentiableWithinAt ( by exact DifferentiableAt.sub ( DifferentiableAt.sub ( DifferentiableAt.mul ( differentiableAt_id.const_add _ ) ( DifferentiableAt.log ( differentiableAt_id.const_add _ ) ( by linarith [ hx.1 ] ) ) ) ( differentiableAt_id ) ) ( DifferentiableAt.div ( differentiableAt_id.pow 2 ) ( by norm_num [ mul_comm ] ) ( by linarith [ hx.1 ] ) ) ) ;
  cases lt_or_eq_of_le hu <;> simp_all +decide [ bennettFun ];
  · obtain ⟨ c, ⟨ hc₁, hc₂ ⟩, hc ⟩ := h_mvt u ‹_› ; have := h_deriv_nonneg c hc₁ ; rw [ hc ] at this ; rw [ le_div_iff₀ ( by positivity ) ] at this ; ring_nf at * ; linarith;
  · subst_vars; norm_num

/-
Monotone exponent comparison: the Bennett exponent dominates the quadratic
exponent.  Here `V` plays the role of the total variance (`≤ b m`).
-/
lemma exp_bennett_le {b V t m ρ : ℝ} (hb : 0 < b) (hV : 0 < V) (ht : 0 < t)
    (hVm : V ≤ b * m) (hm : 0 ≤ m) (hρ : 0 < ρ) :
    Real.exp (-(V / (ρ * b ^ 2)) * bennettFun (b * t / V))
      ≤ Real.exp (-(t ^ 2) / (2 * ρ * b * (m + t / 3))) := by
  refine' Real.exp_le_exp.mpr _;
  -- By `bennettFun_ge_quadratic`, we have `bennettFun (b*t/V) ≥ (b*t/V)^2 / (2*(1 + (b*t/V)/3))`.
  have h_bennett_ge_quadratic : bennettFun (b * t / V) ≥ (b * t / V) ^ 2 / (2 * (1 + (b * t / V) / 3)) := by
    exact bennettFun_ge_quadratic ( by positivity );
  refine' le_trans ( mul_le_mul_of_nonpos_left h_bennett_ge_quadratic _ ) _;
  · exact neg_nonpos_of_nonneg ( by positivity );
  · field_simp;
    linarith

/-! ## Second-moment bound -/

/-
For a nonnegative random variable bounded by `b`, the centered second moment
(the variance) is at most `b · 𝔼[Y]`.
-/
lemma sq_centered_le {Y : Ω → ℝ} (hmeas : Measurable Y) {b : ℝ}
    (hnonneg : ∀ᵐ ω ∂μ, 0 ≤ Y ω) (hbound : ∀ᵐ ω ∂μ, Y ω ≤ b) :
    μ[fun ω => (Y ω - μ[Y]) ^ 2] ≤ b * μ[Y] := by
  by_cases hY : MeasureTheory.Integrable Y μ <;> simp_all +decide [ MeasureTheory.integral_undef ];
  · have h_var_le_b.mean : ∫ ω, (Y ω - ∫ ω, Y ω ∂μ) ^ 2 ∂μ ≤ ∫ ω, Y ω ^ 2 ∂μ := by
      simp +decide only [sub_sq];
      rw [ MeasureTheory.integral_add, MeasureTheory.integral_sub ] <;> norm_num;
      · simpa [ MeasureTheory.integral_const_mul, MeasureTheory.integral_mul_const ] using by nlinarith;
      · refine' MeasureTheory.Integrable.mono' ( hY.norm.const_mul ( |b| ) ) _ _;
        · simpa only [ sq ] using hY.aestronglyMeasurable.mul hY.aestronglyMeasurable;
        · filter_upwards [ hnonneg, hbound ] with ω hω₁ hω₂ using by simpa [ abs_of_nonneg hω₁ ] using by cases abs_cases b <;> nlinarith;
      · exact MeasureTheory.Integrable.mul_const ( MeasureTheory.Integrable.const_mul hY _ ) _;
      · refine' MeasureTheory.Integrable.sub _ _;
        · refine' MeasureTheory.Integrable.mono' _ _ _;
          exacts [ fun ω => b ^ 2, MeasureTheory.integrable_const _, by exact ( hmeas.pow_const 2 |> Measurable.aestronglyMeasurable ), by filter_upwards [ hnonneg, hbound ] with ω hω₁ hω₂ using by rw [ Real.norm_of_nonneg ( sq_nonneg _ ) ] ; nlinarith ];
        · exact MeasureTheory.Integrable.mul_const ( MeasureTheory.Integrable.const_mul hY _ ) _;
    refine' le_trans h_var_le_b.mean ( le_trans ( MeasureTheory.integral_mono_of_nonneg _ _ _ ) _ );
    refine' fun ω => b * Y ω;
    · exact Filter.Eventually.of_forall fun ω => sq_nonneg _;
    · exact hY.const_mul _;
    · filter_upwards [ hnonneg, hbound ] with ω hω₁ hω₂ using by nlinarith only [ hω₁, hω₂ ] ;
    · rw [ MeasureTheory.integral_const_mul ];
  · contrapose! hY;
    refine' MeasureTheory.Integrable.mono' _ _ _;
    exacts [ fun ω => b, MeasureTheory.integrable_const _, hmeas.aestronglyMeasurable, by filter_upwards [ hnonneg, hbound ] with ω hω₁ hω₂ using abs_le.mpr ⟨ by linarith, by linarith ⟩ ]

/-! ## MGF of an independent centered sum -/

/-
Bennett's moment generating function bound for a finite sum of **independent**
mean-zero variables bounded by `b`: for `s ≥ 0`,
`mgf (∑ Zᵢ) μ s ≤ exp ((∑ 𝔼[Zᵢ²] / b²)(e^{sb} - 1 - sb))`.
-/
lemma mgf_indep_sum_le {J : Type*} [Fintype J] {Z : J → Ω → ℝ}
    (hmeas : ∀ i, Measurable (Z i)) (hindep : iIndepFun Z μ)
    (hmean : ∀ i, μ[Z i] = 0) {b : ℝ} (hb : 0 < b)
    (hbound : ∀ i, ∀ᵐ ω ∂μ, |Z i ω| ≤ b) {s : ℝ} (hs : 0 ≤ s) :
    mgf (fun ω => ∑ i, Z i ω) μ s
      ≤ Real.exp ((∑ i, μ[fun ω => (Z i ω) ^ 2]) / b ^ 2
          * (Real.exp (s * b) - 1 - s * b)) := by
  have h_mgf_prod : mgf (fun ω => ∑ i, Z i ω) μ s ≤ ∏ i, mgf (Z i) μ s := by
    have h_prod : mgf (fun ω => ∑ i, Z i ω) μ s = ∏ i, mgf (Z i) μ s := by
      convert hindep.mgf_sum _ _ ; aesop;
      assumption;
    rw [h_prod];
  refine' le_trans h_mgf_prod ( le_trans ( Finset.prod_le_prod _ fun i _ => Bennett.mgf_le_of_bound ( hmeas i ) ( hmean i ) hb ( hbound i ) hs ) _ );
  · exact fun i _ => mgf_nonneg;
  · simp +decide [ ← Real.exp_sum, Finset.sum_div _ _ _, Finset.sum_mul ]

/-! ## Hölder step -/

/-
**Hölder for moment generating functions.**  For a finite family of
functions `g c` and `ρ = card κ`, the mgf of the sum at `θ` is bounded by the
product over colours of the mgf at `ρθ`, each raised to the power `1/ρ`.
-/
omit [IsProbabilityMeasure μ] in
lemma mgf_sum_le_prod_holder {κ : Type*} [Fintype κ] [Nonempty κ]
    {g : κ → Ω → ℝ} {θ : ℝ}
    {ρ : ℝ} (hρ : ρ = Fintype.card κ)
    (hintS : Integrable (fun ω => Real.exp (θ * ∑ c, g c ω)) μ)
    (hint : ∀ c, Integrable (fun ω => Real.exp (ρ * θ * g c ω)) μ) :
    mgf (fun ω => ∑ c, g c ω) μ θ
      ≤ ∏ c, (mgf (g c) μ (ρ * θ)) ^ ((1 : ℝ) / ρ) := by
  have h_integrable : ∀ c, AEMeasurable (fun ω => Real.exp (ρ * θ * g c ω)) μ := by
    exact fun c => ( ‹∀ c, Integrable ( fun ω => Real.exp ( ρ * θ * g c ω ) ) μ› c ).1.aemeasurable;
  have h_integrable : ∫⁻ ω, (∏ c, ENNReal.ofReal (Real.exp (ρ * θ * g c ω))) ^ (1 / ρ) ∂μ ≤ ∏ c, (∫⁻ ω, ENNReal.ofReal (Real.exp (ρ * θ * g c ω)) ∂μ) ^ (1 / ρ) := by
    have := @ENNReal.lintegral_prod_norm_pow_le;
    convert this Finset.univ ( fun c _ => AEMeasurable.ennreal_ofReal ( h_integrable c ) ) ( show ∑ c : κ, ( 1 / ρ : ℝ ) = 1 from ?_ ) ( fun c _ => ?_ ) using 1;
    · congr! 1;
      ext ω; rw [ ENNReal.prod_rpow_of_nonneg ] ; aesop;
    · simp +decide [ hρ ];
    · exact div_nonneg zero_le_one ( hρ.symm ▸ Nat.cast_nonneg _ );
  have h_integrable : ∫⁻ ω, (∏ c, ENNReal.ofReal (Real.exp (ρ * θ * g c ω))) ^ (1 / ρ) ∂μ = ∫⁻ ω, ENNReal.ofReal (Real.exp (θ * ∑ c, g c ω)) ∂μ := by
    refine' MeasureTheory.lintegral_congr fun ω => _;
    rw [ ← ENNReal.ofReal_prod_of_nonneg fun _ _ => Real.exp_nonneg _ ];
    rw [ ← Real.exp_sum, ← Finset.mul_sum _ _ _, mul_comm ];
    rw [ ENNReal.ofReal_rpow_of_nonneg ( Real.exp_nonneg _ ) ] ; norm_num [ hρ, mul_assoc, mul_comm, mul_left_comm ];
    · rw [ ← Real.exp_mul, mul_comm ] ; ring_nf ; norm_num [ Fintype.card_pos_iff ];
    · exact div_nonneg zero_le_one ( hρ.symm ▸ Nat.cast_nonneg _ );
  convert ENNReal.toReal_mono _ ‹_› using 1;
  · rw [ h_integrable, ← MeasureTheory.ofReal_integral_eq_lintegral_ofReal ];
    · rw [ ENNReal.toReal_ofReal ( MeasureTheory.integral_nonneg fun _ => Real.exp_nonneg _ ) ];
      rfl;
    · exact hintS;
    · exact Filter.Eventually.of_forall fun ω => Real.exp_nonneg _;
  · rw [ ENNReal.toReal_prod ];
    refine' Finset.prod_congr rfl fun c _ => _;
    rw [ ← ENNReal.toReal_rpow ];
    rw [ ← MeasureTheory.integral_eq_lintegral_of_nonneg_ae ];
    · simp +decide [ mgf ];
    · exact Filter.Eventually.of_forall fun ω => Real.exp_nonneg _;
    · exact MeasureTheory.Integrable.aestronglyMeasurable ( ‹∀ c, Integrable ( fun ω => Real.exp ( ρ * θ * g c ω ) ) μ› c );
  · refine' ne_of_lt ( ENNReal.prod_lt_top fun c _ => ENNReal.rpow_lt_top_of_nonneg ( by rw [ hρ ] ; positivity ) ( ne_of_lt ( MeasureTheory.Integrable.lintegral_lt_top ( by exact MeasureTheory.Integrable.ofReal ( by exact ‹∀ c, Integrable ( fun ω => Real.exp ( ρ * θ * g c ω ) ) μ› c ) ) ) ) )

/-! ## Degenerate (zero variance) case -/

/-
If every variable has zero centered second moment, the whole sum equals its
mean almost surely, so the strict upper tail has measure zero.
-/
lemma tail_measure_zero_of_var_zero {ι : Type*} [Fintype ι] {Y : ι → Ω → ℝ}
    (hmeas : ∀ i, Measurable (Y i)) {b : ℝ}
    (hnonneg : ∀ i, ∀ᵐ ω ∂μ, 0 ≤ Y i ω) (hbound : ∀ i, ∀ᵐ ω ∂μ, Y i ω ≤ b)
    (hvar : ∀ i, μ[fun ω => (Y i ω - μ[Y i]) ^ 2] = 0)
    {t : ℝ} (ht : 0 < t) (m : ℝ) (hm : m = ∑ i, μ[Y i]) :
    μ.real {ω | m + t ≤ ∑ i, Y i ω} = 0 := by
  simp +decide [ MeasureTheory.measureReal_def ];
  by_contra h_contra;
  have h_zero_variance : ∀ᵐ ω ∂μ, ∀ i, Y i ω = ∫ x, Y i x ∂μ := by
    have h_zero_variance : ∀ i, ∀ᵐ ω ∂μ, (Y i ω - ∫ x, Y i x ∂μ) ^ 2 = 0 := by
      intro i;
      have h_zero_variance : MeasureTheory.Integrable (fun ω => (Y i ω - ∫ x, Y i x ∂μ) ^ 2) μ := by
        refine' MeasureTheory.MemLp.integrable_sq _;
        refine' MemLp.sub _ _;
        · refine' MemLp.mono' _ _ _;
          refine' fun ω => |b| + |0|;
          · exact memLp_const _;
          · exact hmeas i |> Measurable.aestronglyMeasurable;
          · filter_upwards [ hnonneg i, hbound i ] with ω hω₁ hω₂ using by rw [ Real.norm_eq_abs, abs_of_nonneg hω₁ ] ; cases abs_cases b <;> cases abs_cases ( 0 : ℝ ) <;> linarith;
        · exact memLp_const _;
      exact MeasureTheory.integral_eq_zero_iff_of_nonneg ( fun _ => sq_nonneg _ ) h_zero_variance |>.1 ( hvar i );
    filter_upwards [ MeasureTheory.ae_all_iff.2 h_zero_variance ] with ω hω using fun i => sub_eq_zero.mp ( sq_eq_zero_iff.mp ( hω i ) );
  exact h_contra ( by rw [ MeasureTheory.measure_eq_zero_iff_ae_notMem.mpr ( by filter_upwards [ h_zero_variance ] with ω hω; aesop ) ] ; norm_num )

/-! ## Centered colour-sum MGF bound -/

/-- The centered sum over a single colour class. -/
noncomputable def colorClassSum {ι κ : Type*} [Fintype ι] (color : ι → κ)
    (Z : ι → Ω → ℝ) (c : κ) : Ω → ℝ :=
  fun ω => ∑ i : {i : ι // color i = c}, Z ↑i ω

/-- Colour-class sums are measurable. -/
lemma measurable_colorClassSum {ι κ : Type*} [Fintype ι] (color : ι → κ)
    {Z : ι → Ω → ℝ} (hmeas : ∀ i, Measurable (Z i)) (c : κ) :
    Measurable (colorClassSum color Z c) := by
  unfold colorClassSum
  exact Finset.measurable_sum _ (fun i _ => hmeas _)

omit [MeasurableSpace Ω] in
/-- Summing the colour-class sums recovers the total sum. -/
lemma sum_colorClassSum {ι κ : Type*} [Fintype ι] [Fintype κ] (color : ι → κ)
    (Z : ι → Ω → ℝ) (ω : Ω) :
    ∑ c, colorClassSum color Z c ω = ∑ i, Z i ω := by
  simpa [colorClassSum] using Fintype.sum_fiberwise color (fun i => Z i ω)

/-
If `h` is a.e. bounded in absolute value, `exp (r * h)` is integrable on a
probability measure.
-/
lemma integrable_exp_mul_of_abs_le {h : Ω → ℝ} (hmeas : Measurable h) {C : ℝ}
    (hbd : ∀ᵐ ω ∂μ, |h ω| ≤ C) (r : ℝ) :
    Integrable (fun ω => Real.exp (r * h ω)) μ := by
  refine' MeasureTheory.Integrable.mono' _ _ _;
  refine' fun ω => Real.exp ( |r| * C );
  · norm_num;
  · exact Real.continuous_exp.comp_aestronglyMeasurable ( hmeas.aestronglyMeasurable.const_mul _ );
  · filter_upwards [ hbd ] with ω hω using by simpa using Real.exp_le_exp.2 ( show r * h ω ≤ |r| * C by cases abs_cases r <;> nlinarith [ abs_le.mp hω ] ) ;

/-
A finite sum of a.e.-`b`-bounded variables is a.e. bounded by `card ι * b`.
-/
omit [IsProbabilityMeasure μ] in
lemma abs_sum_le_card_mul {ι : Type*} [Fintype ι] {Z : ι → Ω → ℝ} {b : ℝ}
    (hbound : ∀ i, ∀ᵐ ω ∂μ, |Z i ω| ≤ b) :
    ∀ᵐ ω ∂μ, |∑ i, Z i ω| ≤ (Fintype.card ι : ℝ) * b := by
  filter_upwards [ MeasureTheory.ae_all_iff.2 hbound ] with ω hω using le_trans ( Finset.abs_sum_le_sum_abs _ _ ) ( le_trans ( Finset.sum_le_sum fun i _ => hω i ) ( by simp +decide [ mul_comm ] ) )

/-
Product bound: combining the per-colour independent Bennett MGF bound with the
`1/ρ` powers coming from Hölder.
-/
lemma prod_colorClassSum_mgf_le {ι : Type*} [Fintype ι] {κ : Type*} [Fintype κ]
    (color : ι → κ) {Z : ι → Ω → ℝ} (hmeas : ∀ i, Measurable (Z i))
    (hindep : ∀ c : κ, iIndepFun (fun (i : {i : ι // color i = c}) => Z ↑i) μ)
    (hmean : ∀ i, μ[Z i] = 0) {b : ℝ} (hb : 0 < b)
    (hbound : ∀ i, ∀ᵐ ω ∂μ, |Z i ω| ≤ b)
    {ρ : ℝ} (hρpos : 0 < ρ) {θ : ℝ} (hθ : 0 ≤ θ) :
    ∏ c, (mgf (colorClassSum color Z c) μ (ρ * θ)) ^ ((1 : ℝ) / ρ)
      ≤ Real.exp ((∑ i, μ[fun ω => (Z i ω) ^ 2]) / (ρ * b ^ 2)
          * (Real.exp (ρ * θ * b) - 1 - ρ * θ * b)) := by
  convert Finset.prod_le_prod ?_ ?_;
  rotate_left;
  all_goals try infer_instance;
  use fun c => Real.exp ( ( ∑ i : { i // color i = c }, ∫ x, ( Z i x ) ^ 2 ∂μ ) / ( ρ * b ^ 2 ) * ( Real.exp ( ρ * θ * b ) - 1 - ρ * θ * b ) );
  · exact fun _ _ => Real.rpow_nonneg ( by exact MeasureTheory.integral_nonneg fun _ => Real.exp_nonneg _ ) _;
  · intro c _;
    refine' le_trans ( Real.rpow_le_rpow ( _ ) ( mgf_indep_sum_le _ _ _ _ _ _ ) ( by positivity ) ) _;
    any_goals positivity;
    any_goals intro i; exact hmeas _;
    · exact MeasureTheory.integral_nonneg fun _ => Real.exp_nonneg _;
    · exact hindep c;
    · exact fun i => hmean _;
    · exact fun i => hbound i;
    · rw [ ← Real.exp_mul ] ; ring_nf ; norm_num [ hρpos.ne' ];
  · simp +decide only [div_mul_eq_mul_div, ← exp_sum];
    simp +decide only [← Finset.sum_div, ← Finset.sum_mul,
        Fintype.sum_fiberwise color (fun i => ∫ (x_1 : Ω), Z i x_1 ^ 2 ∂μ)]

/-- MGF bound for the centered total sum under a finite colouring: combines the
Hölder step with the per-colour independent Bennett MGF bound.  Introduces the
dependency penalty `ρ = card κ`. -/
lemma mgf_centered_colorSum_le {ι : Type*} [Fintype ι] {κ : Type*} [Fintype κ]
    (color : ι → κ) {Z : ι → Ω → ℝ} (hmeas : ∀ i, Measurable (Z i))
    (hindep : ∀ c : κ, iIndepFun (fun (i : {i : ι // color i = c}) => Z ↑i) μ)
    (hmean : ∀ i, μ[Z i] = 0) {b : ℝ} (hb : 0 < b)
    (hbound : ∀ i, ∀ᵐ ω ∂μ, |Z i ω| ≤ b)
    {ρ : ℝ} (hρ : ρ = Fintype.card κ) (hρpos : 0 < ρ) {θ : ℝ} (hθ : 0 ≤ θ) :
    mgf (fun ω => ∑ i, Z i ω) μ θ
      ≤ Real.exp ((∑ i, μ[fun ω => (Z i ω) ^ 2]) / (ρ * b ^ 2)
          * (Real.exp (ρ * θ * b) - 1 - ρ * θ * b)) := by
  haveI : Nonempty κ := Fintype.card_pos_iff.mp (Nat.cast_pos.mp (hρ ▸ hρpos))
  have hfun : (fun ω => ∑ i, Z i ω) = (fun ω => ∑ c, colorClassSum color Z c ω) := by
    funext ω; rw [sum_colorClassSum]
  rw [hfun]
  refine le_trans ?_ (prod_colorClassSum_mgf_le color hmeas hindep hmean hb hbound hρpos hθ)
  refine mgf_sum_le_prod_holder (g := colorClassSum color Z) hρ ?_ ?_
  · -- integrability of exp (θ * ∑ c, colorClassSum c)
    have hb2 : ∀ᵐ ω ∂μ, |∑ c, colorClassSum color Z c ω| ≤ (Fintype.card ι : ℝ) * b := by
      have := abs_sum_le_card_mul (μ := μ) hbound
      filter_upwards [this] with ω hω
      rw [sum_colorClassSum]; exact hω
    exact integrable_exp_mul_of_abs_le
      (Finset.measurable_sum _ (fun c _ => measurable_colorClassSum color hmeas c)) hb2 θ
  · intro c
    have hb2 : ∀ᵐ ω ∂μ, |colorClassSum color Z c ω| ≤ (Fintype.card {i : ι // color i = c} : ℝ) * b :=
      abs_sum_le_card_mul (μ := μ) (fun i => hbound _)
    exact integrable_exp_mul_of_abs_le (measurable_colorClassSum color hmeas c) hb2 (ρ * θ)

/-! ## Bounded-dependency Bennett tail -/

/-
**Bounded-dependency Bennett tail (card version).**  Let `Y : ι → Ω → ℝ` with
`0 ≤ Yᵢ ≤ b` almost surely, and let `color : ι → κ` be a finite colouring such
that each colour class is an independent subfamily.  With `ρ = card κ`,
`X = ∑ Yᵢ` and `m = 𝔼 X`, for `t > 0`,
```
P(X - m ≥ t) ≤ exp (- t² / (2 ρ b (m + t/3))).
```
-/
theorem boundedDependency_nonneg_bounded_tail_card {ι : Type*} [Fintype ι]
    {κ : Type*} [Fintype κ] (color : ι → κ) {Y : ι → Ω → ℝ}
    (hmeas : ∀ i, Measurable (Y i))
    (hindep : ∀ c : κ, iIndepFun (fun (i : {i : ι // color i = c}) => Y ↑i) μ)
    {b : ℝ} (hb : 0 < b)
    (hnonneg : ∀ i, ∀ᵐ ω ∂μ, 0 ≤ Y i ω)
    (hbound : ∀ i, ∀ᵐ ω ∂μ, Y i ω ≤ b)
    {t : ℝ} (ht : 0 < t) (m : ℝ) (hm : m = ∑ i, μ[Y i]) :
    μ.real {ω | m + t ≤ ∑ i, Y i ω}
      ≤ Real.exp (-(t ^ 2) / (2 * (Fintype.card κ : ℝ) * b * (m + t / 3))) := by
  by_contra h_contra;
  -- Set up the Chernoff parameter and apply the Chernoff bound.
  set ρ := (Fintype.card κ : ℝ)
  have hρpos : 0 < ρ := by
    by_cases hκ : Nonempty κ <;> simp_all +decide;
    · exact Nat.cast_pos.mpr ( Fintype.card_pos );
    · simp +zetaDelta at *;
      exact h_contra.not_ge ( le_trans ( MeasureTheory.measureReal_le_one ) ( by norm_num ) )
  set V := ∑ i, μ[fun ω => (Y i ω - μ[Y i]) ^ 2]
  by_cases hV : V = 0;
  · have h_zero_var : μ.real {ω | m + t ≤ ∑ i, Y i ω} = 0 := by
      apply tail_measure_zero_of_var_zero hmeas hnonneg hbound (fun i => ?_) ht m hm;
      rw [ Finset.sum_eq_zero_iff_of_nonneg fun _ _ => MeasureTheory.integral_nonneg fun _ => sq_nonneg _ ] at hV ; aesop;
    exact h_contra <| h_zero_var.symm ▸ by positivity;
  · -- Chernoff parameter: let `c₀ := Real.log (1 + b*t/V) / b` (so `c₀ ≥ 0` since `1 + b*t/V ≥ 1`), and `θ := c₀ / ρ ≥ 0`. Note `ρ * θ = c₀`.
    set c₀ := Real.log (1 + b * t / V) / b
    set θ := c₀ / ρ
    have hc₀pos : 0 ≤ c₀ := by
      exact div_nonneg ( Real.log_nonneg ( le_add_of_nonneg_right ( div_nonneg ( mul_nonneg hb.le ht.le ) ( Finset.sum_nonneg fun _ _ => MeasureTheory.integral_nonneg fun _ => sq_nonneg _ ) ) ) ) hb.le
    have hθpos : 0 ≤ θ := by
      exact div_nonneg hc₀pos hρpos.le
    have hρθ : ρ * θ = c₀ := by
      rw [ mul_div_cancel₀ _ hρpos.ne' ];
    -- Apply the Chernoff bound.
    have h_chernoff : μ.real {ω | m + t ≤ ∑ i, Y i ω} ≤ Real.exp (-θ * t) * mgf (fun ω => ∑ i, (Y i ω - μ[Y i])) μ θ := by
      have h_integrable : Integrable (fun ω => Real.exp (θ * ∑ i, (Y i ω - μ[Y i]))) μ := by
        apply integrable_exp_mul_of_abs_le;
        exact Finset.measurable_sum _ fun i _ => Measurable.sub ( hmeas i ) measurable_const;
        swap;
        exact ( Fintype.card ι : ℝ ) * b + ∑ i, |∫ x, Y i x ∂μ|;
        filter_upwards [ MeasureTheory.ae_all_iff.2 hnonneg, MeasureTheory.ae_all_iff.2 hbound ] with ω hω₁ hω₂;
        exact le_trans ( Finset.abs_sum_le_sum_abs _ _ ) ( le_trans ( Finset.sum_le_sum fun i _ => show |Y i ω - ∫ x, Y i x ∂μ| ≤ b + |∫ x, Y i x ∂μ| by cases abs_cases ( Y i ω - ∫ x, Y i x ∂μ ) <;> cases abs_cases ( ∫ x, Y i x ∂μ ) <;> linarith [ hω₁ i, hω₂ i ] ) ( by simp +decide [ Finset.sum_add_distrib ] ) );
      convert ProbabilityTheory.measure_ge_le_exp_mul_mgf ( ε := t ) hθpos h_integrable using 1;
      simp +decide [ hm, Finset.sum_sub_distrib ];
      simp +decide only [le_sub_iff_add_le'];
    -- Apply the mgf bound.
    have h_mgf_bound : mgf (fun ω => ∑ i, (Y i ω - μ[Y i])) μ θ ≤ Real.exp ((V / (ρ * b ^ 2)) * (Real.exp (ρ * θ * b) - 1 - ρ * θ * b)) := by
      apply mgf_centered_colorSum_le color (fun i => (hmeas i).sub measurable_const) (fun c => ?_) (fun i => ?_) hb (fun i => ?_) (by rfl) hρpos hθpos;
      · convert hindep c |> fun h => h.comp ( fun i x => x - ∫ x, Y ( i : ι ) x ∂μ ) ( fun i => measurable_id.sub_const _ ) using 1;
      · rw [ MeasureTheory.integral_sub ] <;> norm_num;
        refine' MeasureTheory.Integrable.mono' _ _ _;
        exacts [ fun ω => b, by norm_num, hmeas i |> Measurable.aestronglyMeasurable, by filter_upwards [ hnonneg i, hbound i ] with ω hω₁ hω₂ using abs_le.mpr ⟨ by linarith, by linarith ⟩ ];
      · filter_upwards [ hnonneg i, hbound i ] with ω hω₁ hω₂ using abs_le.mpr ⟨ by linarith [ show 0 ≤ ∫ x, Y i x ∂μ from MeasureTheory.integral_nonneg_of_ae ( hnonneg i ), show ∫ x, Y i x ∂μ ≤ b from by
                                                                                                                                                                                refine' le_trans ( MeasureTheory.integral_mono_ae _ _ ( hbound i ) ) _ <;> norm_num [ hb.le ];
                                                                                                                                                                                refine' MeasureTheory.Integrable.mono' _ _ _;
                                                                                                                                                                                exact fun ω => b;
                                                                                                                                                                                · norm_num;
                                                                                                                                                                                · exact hmeas i |> Measurable.aestronglyMeasurable;
                                                                                                                                                                                · filter_upwards [ hnonneg i, hbound i ] with ω hω₁ hω₂ using abs_le.mpr ⟨ by linarith, by linarith ⟩ ], by linarith [ show 0 ≤ ∫ x, Y i x ∂μ from MeasureTheory.integral_nonneg_of_ae ( hnonneg i ), show ∫ x, Y i x ∂μ ≤ b from by
                                                                                                                                                                                                                                                                                                                    refine' le_trans ( MeasureTheory.integral_mono_ae _ _ ( hbound i ) ) _ <;> norm_num [ hb.le ];
                                                                                                                                                                                                                                                                                                                    refine' MeasureTheory.Integrable.mono' _ _ _;
                                                                                                                                                                                                                                                                                                                    exact fun ω => b;
                                                                                                                                                                                                                                                                                                                    · norm_num;
                                                                                                                                                                                                                                                                                                                    · exact hmeas i |> Measurable.aestronglyMeasurable;
                                                                                                                                                                                                                                                                                                                    · filter_upwards [ hnonneg i, hbound i ] with ω hω₁ hω₂ using abs_le.mpr ⟨ by linarith, by linarith ⟩ ] ⟩;
    -- Combine the bounds.
    have h_combined : μ.real {ω | m + t ≤ ∑ i, Y i ω} ≤ Real.exp (-(V / (ρ * b ^ 2)) * bennettFun (b * t / V)) := by
      refine le_trans h_chernoff <| le_trans ( mul_le_mul_of_nonneg_left h_mgf_bound <| by positivity ) ?_;
      rw [ ← Real.exp_add ];
      have := Bennett.optimize b t V hb ht.le ( lt_of_le_of_ne ( Finset.sum_nonneg fun _ _ => MeasureTheory.integral_nonneg fun _ => sq_nonneg _ ) ( Ne.symm hV ) ) ; simp_all +decide [ div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm ] ;
      simp +zetaDelta at *;
      field_simp at *;
      linarith;
    refine' h_contra ( h_combined.trans _ );
    apply exp_bennett_le hb (by
    exact lt_of_le_of_ne ( Finset.sum_nonneg fun _ _ => MeasureTheory.integral_nonneg fun _ => sq_nonneg _ ) ( Ne.symm hV )) ht (by
    have hV_le_bm : ∀ i, μ[fun ω => (Y i ω - μ[Y i]) ^ 2] ≤ b * μ[Y i] := by
      exact fun i => sq_centered_le ( hmeas i ) ( hnonneg i ) ( hbound i );
    simpa only [ hm, Finset.mul_sum _ _ _ ] using Finset.sum_le_sum fun i _ => hV_le_bm i) (by
    exact hm.symm ▸ Finset.sum_nonneg fun i _ => MeasureTheory.integral_nonneg_of_ae ( hnonneg i )) hρpos

end Bennett
