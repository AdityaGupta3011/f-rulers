/-
Copyright (c) 2026 Adity. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adity
-/
import RequestProject.RealExponentAnalytic
import RequestProject.FDefs

/-!
# The real-exponent lower bound

This file proves the real-exponent analogue `lower_bound_f_real` of the fully-formalised
integer lower bound `QRuler.lower_bound_f`.  It reuses the exponent-independent combinatorial
machinery from `LowerF` (`SigB`, `WSigB`, `qGapsB`, `DeltaB`, `rearrangementB`,
`weighted_cesaro`), replacing the natural power sums by the real
power sums `SigR`/`rpow` and the constants `expo`/`c` by `expoR`/`cR`.
-/

open scoped BigOperators
open Filter

namespace QRuler

/-
Power-sum ratio limit (real exponent): `SigR k q / q^{k+1} → 1/(k+1)` for `k ≥ 0`.
-/
theorem SigR_ratio_tendsto (k : ℝ) (hk : 0 ≤ k) :
    Filter.Tendsto (fun q : ℕ => SigR k q / (q : ℝ) ^ (k + 1))
      Filter.atTop (nhds (1 / (k + 1))) := by
  -- This mirrors the already-proved `QRuler.calNr_tendsto` in RealExponentAnalytic.lean (which proves `calNr a Q / (2Q)^(a+1) → 1/(a+1)`, i.e. `SigR a (2Q)/(2Q)^(a+1) → 1/(a+1)`), and `QRuler.Sig_ratio_tendsto` in LowerF.lean. Here we want `SigR k q / q^(k+1) → 1/(k+1)` as q → ∞.
  have h_squeeze : ∀ q : ℕ, 1 ≤ q → (q : ℝ) ^ (k + 1) / (k + 1) ≤ SigR k q ∧ SigR k q ≤ ((q : ℝ) + 1) ^ (k + 1) / (k + 1) := by
    exact fun q hq => ⟨ QRuler.SigR_ge k hk q, QRuler.SigR_le k hk q ⟩;
  -- Divide numerator and denominator by q^(k+1).
  have h_div : Filter.Tendsto (fun q : ℕ => ((q + 1 : ℝ) ^ (k + 1)) / (q : ℝ) ^ (k + 1)) Filter.atTop (nhds 1) := by
    have h_div : Filter.Tendsto (fun q : ℕ => ((1 + 1 / (q : ℝ)) ^ (k + 1))) Filter.atTop (nhds 1) := by
      convert Filter.Tendsto.rpow ( tendsto_const_nhds.add ( tendsto_one_div_atTop_nhds_zero_nat ) ) tendsto_const_nhds _ using 2 <;> norm_num;
    refine h_div.congr' ( by filter_upwards [ Filter.eventually_gt_atTop 0 ] with q hq using by rw [ ← Real.div_rpow ( by positivity ) ( by positivity ), add_div, div_self ( by positivity ) ] );
  refine' ( tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ( by simpa using h_div.div_const ( k + 1 ) ) _ _ );
  · filter_upwards [ Filter.eventually_ge_atTop 1 ] with q hq using by rw [ le_div_iff₀ ( by positivity ) ] ; convert h_squeeze q hq |>.1 using 1 ; ring;
  · filter_upwards [ Filter.eventually_ge_atTop 1 ] with q hq using by rw [ div_right_comm ] ; exact div_le_div_of_nonneg_right ( h_squeeze q hq |>.2 ) ( by positivity ) ;

/-
The floor budget inherits the real asymptotic `⌊f(d)⌋₊ / d^a → c`.
-/
theorem floorBudget_tendsto_real (f : ℕ → ℝ) (a c : ℝ) (ha : 0 < a) (hc : 0 < c)
    (hf1 : ∀ d : ℕ, 1 ≤ d → 1 ≤ f d)
    (hlim : Filter.Tendsto (fun d : ℕ => f d / (d : ℝ) ^ a) Filter.atTop (nhds c)) :
    Filter.Tendsto (fun d : ℕ => (floorBudget f d : ℝ) / (d : ℝ) ^ a) Filter.atTop (nhds c) := by
  convert hlim.sub ( show Filter.Tendsto ( fun d : ℕ => ( f d - ⌊f d⌋₊ ) / ( d : ℝ ) ^ a ) Filter.atTop ( nhds 0 ) from ?_ ) using 2 <;> norm_num [ floorBudget ] ; ring;
  refine' squeeze_zero_norm' _ _;
  use fun n => 1 / ( n : ℝ ) ^ a;
  · filter_upwards [ Filter.eventually_gt_atTop 0 ] with n hn using by rw [ Real.norm_of_nonneg ( div_nonneg ( sub_nonneg.2 <| Nat.floor_le <| by linarith [ hf1 n hn ] ) <| by positivity ) ] ; exact div_le_div_of_nonneg_right ( sub_le_iff_le_add'.2 <| by linarith [ Nat.lt_floor_add_one <| f n ] ) <| by positivity;
  · exact tendsto_const_nhds.div_atTop ( tendsto_rpow_atTop ha |> Filter.Tendsto.comp <| tendsto_natCast_atTop_atTop )

/-
**Cesàro asymptotics of `SigB` (real exponent).** If `b(d)/d^a → c` (with `a ≥ 0`), then
`SigB b q / q^{a+1} → c/(a+1)`.
-/
theorem SigB_asymp_real_of_nonneg (b : ℕ → ℕ) (a c : ℝ) (ha : 0 ≤ a)
    (hlim : Filter.Tendsto (fun d : ℕ => (b d : ℝ) / (d : ℝ) ^ a) Filter.atTop (nhds c)) :
    Filter.Tendsto (fun q : ℕ => (SigB b q : ℝ) / (q : ℝ) ^ (a + 1))
      Filter.atTop (nhds (c / (a + 1))) := by
  have h_cesaro : Filter.Tendsto (fun q => (∑ d ∈ Finset.Icc 1 q, (b d : ℝ)) / (SigR a q)) Filter.atTop (nhds c) := by
    convert QRuler.weighted_cesaro ( fun d : ℕ => ( d : ℝ ) ^ a ) ( fun d : ℕ => ( b d : ℝ ) / ( d : ℝ ) ^ a ) c _ _ hlim using 1;
    · exact funext fun q => by rw [ Finset.sum_congr rfl fun x hx => mul_div_cancel₀ _ <| ne_of_gt <| Real.rpow_pos_of_pos ( Nat.cast_pos.mpr <| Finset.mem_Icc.mp hx |>.1 ) _ ] ; rfl;
    · exact fun d => by positivity;
    · exact Filter.tendsto_atTop_mono ( fun q => by exact le_trans ( by norm_num ) ( Finset.sum_le_sum fun _ _ => Real.one_le_rpow ( mod_cast Finset.mem_Icc.mp ‹_› |>.1 ) ( by positivity ) ) ) tendsto_natCast_atTop_atTop;
  have := QRuler.SigR_ratio_tendsto a ( by linarith );
  convert h_cesaro.mul this using 2 <;> norm_num [ SigB ];
  · by_cases h : SigR a ‹_› = 0 <;> simp_all +decide [ div_mul_div_cancel₀ ];
    contrapose! h;
    exact ne_of_gt <| Finset.sum_pos ( fun x hx => Real.rpow_pos_of_pos ( Nat.cast_pos.mpr <| Finset.mem_Icc.mp hx |>.1 ) _ ) <| Finset.nonempty_Icc.mpr <| Nat.pos_of_ne_zero <| by aesop;
  · ring

/-
**Cesàro asymptotics of `WSigB` (real exponent).** If `b(d)/d^a → c` (with `a ≥ 0`), then
`WSigB b q / q^{a+2} → c/(a+2)`.
-/
theorem WSigB_asymp_real_of_nonneg (b : ℕ → ℕ) (a c : ℝ) (ha : 0 ≤ a)
    (hlim : Filter.Tendsto (fun d : ℕ => (b d : ℝ) / (d : ℝ) ^ a) Filter.atTop (nhds c)) :
    Filter.Tendsto (fun q : ℕ => (WSigB b q : ℝ) / (q : ℝ) ^ (a + 2))
      Filter.atTop (nhds (c / (a + 2))) := by
  -- Apply the weighted Cesàro theorem with `w d = (d:ℝ)^(a+1)` and `v d = (b d:ℝ)/(d:ℝ)^a`.
  have h_weighted_cesaro : Filter.Tendsto (fun q : ℕ => (∑ d ∈ Finset.Icc 1 q, (d : ℝ) ^ (a + 1) * ((b d : ℝ) / (d : ℝ) ^ a)) / (∑ d ∈ Finset.Icc 1 q, (d : ℝ) ^ (a + 1))) Filter.atTop (nhds c) := by
    apply_rules [ QRuler.weighted_cesaro ];
    · exact fun d => by positivity;
    · refine' Filter.tendsto_atTop_mono ( fun q => _ ) tendsto_natCast_atTop_atTop;
      exact le_trans ( by norm_num ) ( Finset.sum_le_sum fun _ _ => Real.one_le_rpow ( mod_cast Finset.mem_Icc.mp ‹_› |>.1 ) ( by positivity ) );
  -- Simplify the expression using the fact that $(d:ℝ)^(a+1) * ((b d:ℝ)/(d:ℝ)^a) = (d:ℝ) * b d$.
  have h_simplify : ∀ q : ℕ, (∑ d ∈ Finset.Icc 1 q, (d : ℝ) ^ (a + 1) * ((b d : ℝ) / (d : ℝ) ^ a)) = (WSigB b q : ℝ) := by
    intro q; rw [ show WSigB b q = ∑ d ∈ Finset.Icc 1 q, d * b d from rfl ] ; norm_cast; simp +decide [ mul_div, mul_comm, Real.rpow_add_one ] ;
    refine Finset.sum_congr rfl fun x hx => ?_ ; rw [ Real.rpow_add ( by norm_cast; linarith [ Finset.mem_Icc.mp hx ] ), Real.rpow_one ] ; ring;
    rw [ mul_inv_cancel_right₀ ( ne_of_gt ( Real.rpow_pos_of_pos ( Nat.cast_pos.mpr ( Finset.mem_Icc.mp hx |>.1 ) ) _ ) ) ];
  have h_sum_approx : Filter.Tendsto (fun q : ℕ => (∑ d ∈ Finset.Icc 1 q, (d : ℝ) ^ (a + 1)) / (q : ℝ) ^ (a + 2)) Filter.atTop (nhds (1 / (a + 2))) := by
    convert SigR_ratio_tendsto ( a + 1 ) ( by linarith ) using 1;
    · norm_num [ add_assoc, SigR ];
    · ring;
  have := h_weighted_cesaro.mul h_sum_approx; simp_all +decide [ div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm ] ;
  exact this.congr' ( by filter_upwards [ Filter.eventually_gt_atTop 0 ] with q hq; rw [ mul_inv_cancel₀ ( ne_of_gt <| Finset.sum_pos ( fun x hx => Real.rpow_pos_of_pos ( Nat.cast_pos.mpr <| Finset.mem_Icc.mp hx |>.1 ) _ ) <| Finset.nonempty_Icc.mpr hq ) ] ; ring )

/-
Auxiliary: `(qGapsB b (n-1))^{a+1} / n → (a+1)/c`.
-/
theorem qnpow_over_n_tendsto_of_nonneg (b : ℕ → ℕ) (a c : ℝ) (ha : 0 ≤ a) (hc : 0 < c)
    (hb1 : ∀ d : ℕ, 1 ≤ d → 1 ≤ b d)
    (hlim : Filter.Tendsto (fun d : ℕ => (b d : ℝ) / (d : ℝ) ^ a) Filter.atTop (nhds c)) :
    Filter.Tendsto (fun n : ℕ => (qGapsB b (n - 1) : ℝ) ^ (a + 1) / (n : ℝ))
      Filter.atTop (nhds ((a + 1) / c)) := by
  have := @QRuler.SigB_asymp_real_of_nonneg;
  -- Let $q(n) = qGapsB b (n-1)$. We need to show that $q(n)^{a+1} / n \to (a+1)/c$ as $n \to \infty$.
  set q := fun n : ℕ => qGapsB b (n - 1);
  -- By definition of $q$, we know that $q(n) \to \infty$ as $n \to \infty$.
  have h_q_inf : Filter.Tendsto q Filter.atTop Filter.atTop := by
    convert QRuler.qGapsB_tendsto_atTop b hb1 |> Filter.Tendsto.comp <| Filter.tendsto_sub_atTop_nat 1 using 1;
  -- By definition of $q$, we know that $SigB b (q(n)) \leq n-1 < SigB b (q(n)+1)$.
  have h_bounds : ∀ n ≥ 2, (SigB b (q n) : ℝ) ≤ (n - 1 : ℝ) ∧ (n - 1 : ℝ) < (SigB b (q n + 1) : ℝ) := by
    intro n hn
    have h_bounds : SigB b (q n) ≤ n - 1 ∧ n - 1 < SigB b (q n + 1) := by
      exact ⟨ SigB_qGapsB_le b ( n - 1 ), lt_SigB_qGapsB_succ b ( n - 1 ) hb1 ( Nat.sub_pos_of_lt hn ) ⟩;
    exact ⟨ by rw [ le_sub_iff_add_le ] ; norm_cast; linarith [ Nat.sub_add_cancel ( by linarith : 1 ≤ n ) ], by rw [ sub_lt_iff_lt_add ] ; norm_cast; linarith [ Nat.sub_add_cancel ( by linarith : 1 ≤ n ) ] ⟩;
  -- Using the bounds, we can derive the following inequality:
  have h_ineq : Filter.Tendsto (fun n : ℕ => (SigB b (q n) : ℝ) / (q n : ℝ) ^ (a + 1)) Filter.atTop (nhds (c / (a + 1))) ∧ Filter.Tendsto (fun n : ℕ => (SigB b (q n + 1) : ℝ) / (q n : ℝ) ^ (a + 1)) Filter.atTop (nhds (c / (a + 1))) := by
    have h_ineq : Filter.Tendsto (fun n : ℕ => (SigB b (q n) : ℝ) / (q n : ℝ) ^ (a + 1)) Filter.atTop (nhds (c / (a + 1))) := by
      exact this b a c ha hlim |> Filter.Tendsto.comp <| h_q_inf;
    have h_ineq : Filter.Tendsto (fun n : ℕ => (SigB b (q n + 1) : ℝ) / ((q n + 1) : ℝ) ^ (a + 1)) Filter.atTop (nhds (c / (a + 1))) := by
      convert this b a c ha hlim |> Filter.Tendsto.comp <| Filter.tendsto_add_atTop_nat 1 |> Filter.Tendsto.comp <| h_q_inf using 2 ; norm_num;
    have h_ineq : Filter.Tendsto (fun n : ℕ => ((q n + 1) : ℝ) ^ (a + 1) / (q n : ℝ) ^ (a + 1)) Filter.atTop (nhds 1) := by
      have h_ineq : Filter.Tendsto (fun n : ℕ => ((1 + 1 / (q n : ℝ)) ^ (a + 1))) Filter.atTop (nhds 1) := by
        exact le_trans ( Filter.Tendsto.rpow ( tendsto_const_nhds.add <| tendsto_const_nhds.div_atTop <| tendsto_natCast_atTop_atTop.comp h_q_inf ) tendsto_const_nhds <| Or.inl <| by positivity ) <| by norm_num;
      refine h_ineq.congr' ( by filter_upwards [ h_q_inf.eventually_gt_atTop 0 ] with n hn; rw [ ← Real.div_rpow ( by positivity ) ( by positivity ), add_div, div_self ( by positivity ) ] );
    have := Filter.Tendsto.mul ‹Tendsto ( fun n : ℕ => ( SigB b ( q n + 1 ) : ℝ ) / ( q n + 1 ) ^ ( a + 1 ) ) atTop ( nhds ( c / ( a + 1 ) ) ) › h_ineq;
    simp_all +decide [ div_mul_div_cancel₀, ne_of_gt ( Real.rpow_pos_of_pos ( Nat.cast_add_one_pos _ ) _ ) ];
  -- Using the bounds, we can derive the following inequality for the ratio:
  have h_ratio : Filter.Tendsto (fun n : ℕ => ((n - 1 : ℝ) / (q n : ℝ) ^ (a + 1))) Filter.atTop (nhds (c / (a + 1))) := by
    refine' tendsto_of_tendsto_of_tendsto_of_le_of_le' h_ineq.1 h_ineq.2 _ _;
    · filter_upwards [ Filter.eventually_ge_atTop 2 ] with n hn using div_le_div_of_nonneg_right ( h_bounds n hn |>.1 ) ( by positivity );
    · filter_upwards [ Filter.eventually_ge_atTop 2 ] with n hn using div_le_div_of_nonneg_right ( h_bounds n hn |>.2.le ) ( by positivity );
  have h_ratio : Filter.Tendsto (fun n : ℕ => ((n : ℝ) / (q n : ℝ) ^ (a + 1))) Filter.atTop (nhds (c / (a + 1))) := by
    convert h_ratio.add ( show Filter.Tendsto ( fun n : ℕ => ( 1 : ℝ ) / ( q n : ℝ ) ^ ( a + 1 ) ) Filter.atTop ( nhds 0 ) from ?_ ) using 2 <;> ring;
    exact tendsto_inv_atTop_zero.comp ( tendsto_rpow_atTop ( by positivity ) |> Filter.Tendsto.comp <| tendsto_natCast_atTop_atTop.comp h_q_inf );
  simpa using h_ratio.inv₀ ( by positivity )

/-
Auxiliary: the partially-filled final layer of `Δ_b` is negligible:
`(n-1 - SigB b (q n))·(q n + 1) / n^{expoR a} → 0`, where `q n = qGapsB b (n-1)`.
-/
theorem deltaB_remainder_tendsto_of_nonneg (b : ℕ → ℕ) (a c : ℝ) (ha : 0 ≤ a) (hc : 0 < c)
    (hb1 : ∀ d : ℕ, 1 ≤ d → 1 ≤ b d)
    (hlim : Filter.Tendsto (fun d : ℕ => (b d : ℝ) / (d : ℝ) ^ a) Filter.atTop (nhds c)) :
    Filter.Tendsto (fun n : ℕ =>
        ((n : ℝ) - 1 - (SigB b (qGapsB b (n - 1)) : ℝ)) * ((qGapsB b (n - 1) : ℝ) + 1)
          / (n : ℝ) ^ expoR a)
      Filter.atTop (nhds 0) := by
  -- Using the fact that $b(q_n + 1) / (q_n + 1)^a \to c$, we can bound the numerator.
  have h_num_bound : Filter.Tendsto (fun n : ℕ => (b (qGapsB b (n - 1) + 1) : ℝ) / ((qGapsB b (n - 1) + 1) ^ a)) Filter.atTop (nhds c) := by
    convert hlim.comp ( show Filter.Tendsto ( fun n : ℕ => qGapsB b ( n - 1 ) + 1 ) Filter.atTop Filter.atTop from Filter.tendsto_atTop_atTop.mpr _ ) using 2;
    · norm_num;
    · intro b_1;
      have := QRuler.qGapsB_tendsto_atTop b ( fun d hd => hb1 d hd );
      exact Filter.eventually_atTop.mp ( this.eventually_ge_atTop b_1 ) |> fun ⟨ i, hi ⟩ => ⟨ i + 1, fun n hn => Nat.le_succ_of_le ( hi _ ( Nat.le_sub_one_of_lt hn ) ) ⟩;
  -- Using the fact that $(q_n + 1)^{a + 1} / n^{expoR a} \to 0$, we can bound the denominator.
  have h_denom_bound : Filter.Tendsto (fun n : ℕ => ((qGapsB b (n - 1) + 1) : ℝ) ^ (a + 1) / (n : ℝ) ^ (expoR a)) Filter.atTop (nhds 0) := by
    have h_denom_bound : Filter.Tendsto (fun n : ℕ => ((qGapsB b (n - 1) + 1) : ℝ) ^ (a + 1) / (n : ℝ)) Filter.atTop (nhds ((a + 1) / c)) := by
      have h_denom_bound : Filter.Tendsto (fun n : ℕ => ((qGapsB b (n - 1)) : ℝ) ^ (a + 1) / (n : ℝ)) Filter.atTop (nhds ((a + 1) / c)) := by
        have := qnpow_over_n_tendsto_of_nonneg b a c ha hc hb1 hlim;
        convert this using 1;
      have h_denom_bound : Filter.Tendsto (fun n : ℕ => ((qGapsB b (n - 1) + 1) : ℝ) ^ (a + 1) / ((qGapsB b (n - 1)) : ℝ) ^ (a + 1)) Filter.atTop (nhds 1) := by
        have h_denom_bound : Filter.Tendsto (fun n : ℕ => ((qGapsB b (n - 1) + 1) : ℝ) / (qGapsB b (n - 1) : ℝ)) Filter.atTop (nhds 1) := by
          have h_denom_bound : Filter.Tendsto (fun n : ℕ => (qGapsB b (n - 1) : ℝ)) Filter.atTop Filter.atTop := by
            have h_qGapsB_tendsto : Filter.Tendsto (fun n : ℕ => qGapsB b n) Filter.atTop Filter.atTop := by
              apply_rules [ QRuler.qGapsB_tendsto_atTop ];
            exact tendsto_natCast_atTop_atTop.comp ( h_qGapsB_tendsto.comp ( Filter.tendsto_sub_atTop_nat 1 ) );
          norm_num [ add_div ];
          exact le_trans ( Filter.Tendsto.add ( tendsto_const_nhds.congr' ( by filter_upwards [ h_denom_bound.eventually_ne_atTop 0 ] with n hn; rw [ div_self hn ] ) ) ( tendsto_inv_atTop_zero.comp h_denom_bound ) ) ( by norm_num );
        convert h_denom_bound.rpow_const _ using 1 <;> norm_num;
        exact funext fun n => by rw [ Real.div_rpow ( by positivity ) ( by positivity ) ] ;
      have := h_denom_bound.mul ‹Tendsto ( fun n : ℕ => ( qGapsB b ( n - 1 ) : ℝ ) ^ ( a + 1 ) / n ) atTop ( nhds ( ( a + 1 ) / c ) ) ›;
      simp_all +decide [ div_mul_div_cancel₀ ];
      refine' this.congr' ( by filter_upwards [ h_denom_bound.eventually_ne one_ne_zero ] with n hn; rw [ div_mul_div_cancel₀ ( by aesop ) ] );
    have h_denom_bound : Filter.Tendsto (fun n : ℕ => ((n : ℝ) ^ (expoR a)) / (n : ℝ)) Filter.atTop Filter.atTop := by
      have h_denom_bound : Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ (expoR a - 1)) Filter.atTop Filter.atTop := by
        exact tendsto_rpow_atTop ( by rw [ expoR ] ; ring_nf; nlinarith [ inv_mul_cancel₀ ( by linarith : ( 1 + a ) ≠ 0 ) ] ) |> Filter.Tendsto.comp <| tendsto_natCast_atTop_atTop;
      refine h_denom_bound.congr' ( by filter_upwards [ Filter.eventually_gt_atTop 0 ] with n hn; rw [ Real.rpow_sub_one ( by positivity ) ] );
    have := Filter.Tendsto.div_atTop ‹Tendsto ( fun n : ℕ => ( ( qGapsB b ( n - 1 ) + 1 : ℝ ) ^ ( a + 1 ) / n ) ) Filter.atTop ( nhds ( ( a + 1 ) / c ) ) › h_denom_bound;
    refine' this.congr' ( by filter_upwards [ Filter.eventually_gt_atTop 0 ] with n hn; rw [ div_div_div_cancel_right₀ ( by positivity ) ] );
  -- Using the fact that $(n - 1 - SigB b (qGapsB b (n - 1))) \leq b(qGapsB b (n - 1) + 1)$, we can bound the numerator.
  have h_num_bound : ∀ᶠ n in Filter.atTop, (n - 1 - SigB b (qGapsB b (n - 1)) : ℝ) ≤ b (qGapsB b (n - 1) + 1) := by
    filter_upwards [ Filter.eventually_gt_atTop 1 ] with n hn;
    have := lt_SigB_qGapsB_succ b ( n - 1 );
    unfold SigB at *;
    erw [ Finset.sum_Ioc_succ_top ] at this <;> norm_num at *;
    norm_cast ; linarith! [ this hb1 ( Nat.sub_pos_of_lt hn ), Nat.sub_add_cancel hn.le ];
  -- Using the bounds, we can show that the limit is zero.
  have h_limit_zero : Filter.Tendsto (fun n : ℕ => (b (qGapsB b (n - 1) + 1) : ℝ) * ((qGapsB b (n - 1) + 1) : ℝ) / (n : ℝ) ^ (expoR a)) Filter.atTop (nhds 0) := by
    convert ‹Tendsto ( fun n : ℕ => ( b ( qGapsB b ( n - 1 ) + 1 ) : ℝ ) / ( qGapsB b ( n - 1 ) + 1 ) ^ a ) atTop ( nhds c ) ›.mul h_denom_bound using 2 <;> ring;
    rw [ Real.rpow_add ( by positivity ), Real.rpow_one ] ; ring;
    norm_num [ ne_of_gt ( Real.rpow_pos_of_pos ( by positivity : 0 < ( 1 + qGapsB b ( ‹_› - 1 ) : ℝ ) ) a ) ];
  refine' squeeze_zero_norm' _ h_limit_zero;
  filter_upwards [ h_num_bound, Filter.eventually_gt_atTop 1 ] with n hn hn' ; rw [ Real.norm_of_nonneg ( div_nonneg ( mul_nonneg ( sub_nonneg.mpr <| ?_ ) <| by positivity ) <| by positivity ) ] ; gcongr;
  have := SigB_qGapsB_le b ( n - 1 ) ; cases n <;> norm_num at * ; linarith;

/-
**Asymptotics of `Δ_b` (real exponent).** If `b(d)/d^a → c` with `c > 0`, `a ≥ 0`, and
`b(d) ≥ 1`, then `Δ_b(n) / n^{(a+2)/(a+1)} → c^{-1/(a+1)} · c_a`.
-/
theorem DeltaB_asymptotic_real_of_nonneg (b : ℕ → ℕ) (a c : ℝ) (ha : 0 ≤ a) (hc : 0 < c)
    (hb1 : ∀ d : ℕ, 1 ≤ d → 1 ≤ b d)
    (hlim : Filter.Tendsto (fun d : ℕ => (b d : ℝ) / (d : ℝ) ^ a) Filter.atTop (nhds c)) :
    Filter.Tendsto (fun n : ℕ => (DeltaB b n : ℝ) / (n : ℝ) ^ expoR a)
      Filter.atTop (nhds (cfR a c)) := by
  have h_decomp : ∀ᶠ n in Filter.atTop, (DeltaB b n : ℝ) = WSigB b (qGapsB b (n - 1)) + ((n : ℝ) - 1 - SigB b (qGapsB b (n - 1))) * ((qGapsB b (n - 1) : ℝ) + 1) := by
    refine' Filter.eventually_atTop.mpr ⟨ 2, fun n hn => _ ⟩ ; rcases n with ( _ | _ | n ) <;> norm_num at *;
    have h_subst : (SigB b (qGapsB b (n + 1)) : ℝ) ≤ n + 1 := by
      exact_mod_cast QRuler.SigB_qGapsB_le b ( n + 1 ) |> le_trans <| by norm_num;
    norm_cast at *;
    rw [ Int.subNatNat_of_le h_subst ] ; norm_cast;
  have h_main : Filter.Tendsto (fun n : ℕ => (WSigB b (qGapsB b (n - 1)) : ℝ) / (n : ℝ) ^ expoR a) Filter.atTop (nhds (cfR a c)) := by
    have h_main : Filter.Tendsto (fun n : ℕ => (WSigB b (qGapsB b (n - 1)) : ℝ) / ((qGapsB b (n - 1) : ℝ) ^ (a + 2))) Filter.atTop (nhds (c / (a + 2))) := by
      have h_main : Filter.Tendsto (fun q : ℕ => (WSigB b q : ℝ) / (q : ℝ) ^ (a + 2)) Filter.atTop (nhds (c / (a + 2))) := by
        convert QRuler.WSigB_asymp_real_of_nonneg b a c ha hlim using 1;
      refine h_main.comp ?_;
      have h_qGapsB_tendsto : Filter.Tendsto (fun n => qGapsB b n) Filter.atTop Filter.atTop := by
        apply QRuler.qGapsB_tendsto_atTop;
        assumption;
      exact h_qGapsB_tendsto.comp ( Filter.tendsto_sub_atTop_nat 1 );
    have h_main : Filter.Tendsto (fun n : ℕ => ((qGapsB b (n - 1) : ℝ) ^ (a + 2)) / (n : ℝ) ^ expoR a) Filter.atTop (nhds (((a + 1) / c) ^ expoR a)) := by
      have h_main : Filter.Tendsto (fun n : ℕ => ((qGapsB b (n - 1) : ℝ) ^ (a + 1)) / (n : ℝ)) Filter.atTop (nhds ((a + 1) / c)) := by
        have := qnpow_over_n_tendsto_of_nonneg b a c ha hc hb1 hlim;
        convert this using 1;
      convert h_main.rpow_const _ using 1;
      · ext; rw [ Real.div_rpow ( by positivity ) ( by positivity ), ← Real.rpow_mul ( by positivity ) ] ; ring;
        unfold expoR; ring;
        grind;
      · exact Or.inl <| by positivity;
    have := Filter.Tendsto.mul ‹Tendsto ( fun n : ℕ => ( WSigB b ( qGapsB b ( n - 1 ) ) : ℝ ) / ( qGapsB b ( n - 1 ) ) ^ ( a + 2 ) ) atTop ( nhds ( c / ( a + 2 ) ) ) › h_main;
    convert this.congr' _ using 2;
    · convert cfR_const_identity a c ( by linarith ) hc |> Eq.symm using 1;
      ring;
    · filter_upwards [ h_main.eventually_ne ( show ( ( a + 1 ) / c ) ^ expoR a ≠ 0 by positivity ) ] with n hn using by rw [ div_mul_div_cancel₀ ( by aesop ) ] ;
  convert h_main.add ( deltaB_remainder_tendsto_of_nonneg b a c ha hc hb1 hlim ) |> Filter.Tendsto.congr' _ using 2;
  · ring;
  · filter_upwards [ h_decomp ] with n hn using by rw [ hn, add_div ] ;

end QRuler
