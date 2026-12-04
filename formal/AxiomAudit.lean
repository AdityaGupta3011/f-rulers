import RequestProject.Final

#print axioms QRuler.main_f_real
#print axioms QRuler.exists_ruler_diam_eq_Df
#print axioms QRuler.main_f_nat
#print axioms QRuler.lower_bound_one_gap
#print axioms QRuler.lower_bound_two_gaps
#print axioms QRuler.lower_bound_three_gaps
#print axioms QRuler.three_gap_factor_strict_near_zero
#print axioms QRuler.not_tendsto_one_gap_below_barrier
#print axioms QRuler.lm_ruler_asymptotic
#print axioms QRuler.polynomial_ruler_asymptotic
#print axioms QRuler.Manuscript.prefixMean_le_of_one_draw
#print axioms QRuler.Manuscript.totalMass_scaled
#print axioms QRuler.Manuscript.weighted_length_scaled
#print axioms QRuler.Manuscript.weighted_diameter_scaled
#print axioms QRuler.Manuscript.weighted_letter_le
#print axioms QRuler.Manuscript.uniform_one_draw
#print axioms QRuler.Manuscript.uniform_prefix
#print axioms QRuler.Manuscript.chebyshev_draw_sum
#print axioms QRuler.Manuscript.uniform_startMean
#print axioms QRuler.Manuscript.additive_bad_events_small
#print axioms QRuler.Manuscript.indep_sampleStartCount_class
#print axioms QRuler.Manuscript.cap_bad_event_small
#print axioms QRuler.Manuscript.marks_of_word
#print axioms QRuler.Manuscript.four_mark_golomb_diameter
#print axioms QRuler.Manuscript.scale_construction
#print axioms QRuler.Manuscript.upper_of_scaled
#print axioms QRuler.Manuscript.main_f_nat_manuscript
#print axioms QRuler.Manuscript.totalMass_pos
#print axioms QRuler.Manuscript.outer_triple_mass
#print axioms QRuler.Manuscript.middle_triple_mass
#print axioms QRuler.prefix_weight_inequality

open Filter QRuler QRuler.Manuscript

example : gapInterval 4 = {5} := by
  have h : (2:ℕ) = Nat.sqrt 4 := Nat.eq_sqrt.mpr (by norm_num)
  ext r
  simp only [mem_gapInterval, ← h, Finset.mem_singleton]
  omega

example : gapInterval 5 = {6, 7} := by
  have h : (2:ℕ) = Nat.sqrt 5 := Nat.eq_sqrt.mpr (by norm_num)
  ext r
  simp only [mem_gapInterval, ← h, Finset.mem_insert, Finset.mem_singleton]
  omega

example (a : ℝ) (t : ℤ) : prefixMean 4 a 0 t = 0 := by
  simp [prefixMean, wordMean, GeneralA.prefWC]
example {h n : ℕ} (ω : Fin (n+1) → Block h) : sampleTail ω n = [] := by
  have hdrop : (List.ofFn (fun i => word (ω i))).drop (n+1) = [] :=
    List.drop_eq_nil_of_le (by simp)
  unfold sampleTail
  simp only [hdrop, List.flatten_nil]

private def eventuallyOne (d : ℕ) : ℕ := if d ≤ 10 then 0 else 1

example (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, 2 ^ expoR 0 * cfR 0 1 / 3 - ε ≤
      (Df eventuallyOne n : ℝ) / (n : ℝ)^expoR 0 := by
  apply lower_bound_two_gaps le_rfl zero_lt_one eventuallyOne _ ε hε
  apply (tendsto_const_nhds (x := (1 : ℝ))).congr'
  filter_upwards [eventually_gt_atTop 10] with d hd
  simp [eventuallyOne, Real.rpow_zero, not_le.mpr hd]
