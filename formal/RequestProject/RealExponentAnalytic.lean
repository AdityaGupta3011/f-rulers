/-
Copyright (c) 2026 Adity. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adity
-/
import Mathlib

/-! # Real power sums and the asymptotic constants -/

open scoped BigOperators
open Filter

namespace QRuler

/-! ### Real constants and exponents -/

/-- The real normalising exponent `(a+2)/(a+1)`. -/
noncomputable def expoR (a : ℝ) : ℝ := (a + 2) / (a + 1)

/-- The sharp constant `c_a = (a+1)^{(a+2)/(a+1)}/(a+2)` for real `a`. -/
noncomputable def cR (a : ℝ) : ℝ := (a + 1) ^ ((a + 2) / (a + 1)) / (a + 2)

/-- The generalised sharp constant `c_a(c) = c^{-1/(a+1)} · c_a` for real `a`. -/
noncomputable def cfR (a c : ℝ) : ℝ := c ^ (-(1 / (a + 1))) * cR a

/-- Sanity check: at `f(d) = d^a` (so `c = 1`) the generalised constant is `c_a`. -/
theorem cfR_one (a : ℝ) : cfR a 1 = cR a := by
  simp [cfR, Real.one_rpow]

/-! ### Real power sums -/

/-- Real power sum `∑_{s=1}^{q} s^k` (using `Real.rpow`). -/
noncomputable def SigR (k : ℝ) (q : ℕ) : ℝ := ∑ s ∈ Finset.Icc 1 q, (s : ℝ) ^ k

/-
Lower integral bound on a real power sum: `q^{k+1}/(k+1) ≤ ∑_{s=1}^{q} s^k` for `k ≥ 0`.
-/
theorem SigR_ge (k : ℝ) (hk : 0 ≤ k) (q : ℕ) :
    (q : ℝ) ^ (k + 1) / (k + 1) ≤ SigR k q := by
  unfold SigR;
  induction' q with q ih <;> norm_num [ Finset.sum_Ioc_succ_top, (Nat.succ_eq_succ ▸ Finset.Icc_succ_left_eq_Ioc) ] at *;
  · rw [ Real.zero_rpow ( by linarith ), zero_div ];
  · have h_integral : ∫ x in (q : ℝ)..((q + 1) : ℝ), x ^ k ≤ (q + 1 : ℝ) ^ k := by
      exact le_trans ( intervalIntegral.integral_mono_on ( by norm_num ) ( by exact intervalIntegral.intervalIntegrable_rpow' ( by linarith ) ) ( by norm_num ) fun x hx => Real.rpow_le_rpow ( by linarith [ hx.1 ] ) hx.2 ( by linarith ) ) ( by norm_num );
    rw [ integral_rpow ] at h_integral;
    · grind;
    · exact Or.inl ( by linarith )

/-
Upper integral bound on a real power sum: `∑_{s=1}^{q} s^k ≤ (q+1)^{k+1}/(k+1)` for `k ≥ 0`.
-/
theorem SigR_le (k : ℝ) (hk : 0 ≤ k) (q : ℕ) :
    SigR k q ≤ ((q : ℝ) + 1) ^ (k + 1) / (k + 1) := by
  unfold SigR;
  induction' q with q ih;
  · norm_num;
    linarith;
  · -- By the properties of the integral, we can bound the term $(q + 1)^k$.
    have h_integral_bound : (q + 1 : ℝ) ^ k ≤ ∫ x in (q + 1 : ℝ)..((q + 1) + 1 : ℝ), x ^ k := by
      refine' le_trans _ ( intervalIntegral.integral_mono_on _ _ _ fun x hx => Real.rpow_le_rpow ( by linarith [ hx.1 ] ) hx.1 ( by linarith ) ) <;> norm_num;
      exact intervalIntegral.intervalIntegrable_rpow' ( by linarith );
    erw [ integral_rpow ] at h_integral_bound <;> norm_num at *;
    · norm_num [ Finset.sum_Ioc_succ_top, (Nat.succ_eq_succ ▸ Finset.Icc_succ_left_eq_Ioc) ] at * ; ring_nf at * ; linarith;
    · exact Or.inl ( by linarith )

/-
The constant identity behind the upper-bound limit:
`c · (1/(a+2)) · ((a+1)/c)^{expoR a} = c^{-1/(a+1)} · c_a = cfR a c`.
-/
theorem cfR_const_identity (a c : ℝ) (ha : 0 ≤ a) (hc : 0 < c) :
    c * (1 / (a + 2)) * (((a + 1) / c) ^ expoR a) = cfR a c := by
  have ha1 : (0 : ℝ) < a + 1 := by linarith
  unfold cfR; rw [ Real.div_rpow ( by positivity ) ( by positivity ) ] ; ring;
  unfold cR; rw [ show ( - ( 1 + a ) ⁻¹ : ℝ ) = 1 - ( ( a + 1 ) / ( a + 1 ) + 1 / ( a + 1 ) ) by field_simp; ring ] ; rw [ Real.rpow_sub hc ] ; norm_num ; ring;
  unfold expoR; ring;

end QRuler
