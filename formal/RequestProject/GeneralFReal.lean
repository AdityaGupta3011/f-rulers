/-
Copyright (c) 2026 Adity. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adity
-/
import RequestProject.ManuscriptAsymptotic

/-! # Real caps as a corollary of the revised manuscript -/

open Filter

namespace QRuler

/-- Real caps bounded below by one have the same ruler asymptotic as their integer floors. -/
theorem main_f_real (a : ℝ) (ha : 1 ≤ a) (f : ℕ → ℝ) (c : ℝ) (hc : 0 < c)
    (hf1 : ∀ d : ℕ, 1 ≤ d → 1 ≤ f d)
    (hlim : Tendsto (fun d : ℕ => f d / (d : ℝ) ^ a) atTop (nhds c)) :
    Tendsto (fun n : ℕ => (Lf f n : ℝ) / (n : ℝ) ^ expoR a) atTop (nhds (cfR a c)) := by
  have hruler (A : Finset ℤ) : IsFRuler (fun d => (floorBudget f d : ℝ)) A ↔ IsFRuler f A := by
    constructor
    · intro hA d hd
      have hnonneg : 0 ≤ f d.toNat := zero_le_one.trans (hf1 _ (by omega))
      exact (hA d hd).trans (Nat.floor_le hnonneg)
    · intro hA d hd
      exact Nat.cast_le.mpr (Nat.le_floor (hA d hd))
  have hdiam (n : ℕ) : Df (floorBudget f) n = Lf f n := by
    unfold Df Lf
    congr 1
    ext D
    simp only [diamSetF, Set.mem_setOf_eq, hruler]
  simpa only [hdiam] using
    main_f_nat a ha (floorBudget f) c hc (floorBudget_tendsto_real f a c (by linarith) hc hf1 hlim)

end QRuler
