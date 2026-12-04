import RequestProject.ManuscriptInventory
import RequestProject.RealExponentLower

/-! # Asymptotic block mass and expected gap count -/

open Filter
namespace QRuler.Manuscript

def width (h : ℕ) := lastGap h - h

private theorem sum_offsets (h : ℕ) (F : ℕ → ℝ) :
    ∑ r ∈ gapInterval h, F (r-h) = ∑ i ∈ Finset.Icc 1 (width h), F i := by
  apply Finset.sum_bij (fun r _ => r-h)
  · intro r hr
    have := mem_gapInterval_last.mp hr
    apply Finset.mem_Icc.mpr
    unfold width
    omega
  · intro r hr s hs he
    have := mem_gapInterval_last.mp hr
    have := mem_gapInterval_last.mp hs
    omega
  · intro i hi
    have hi' := Finset.mem_Icc.mp hi
    unfold width at hi'
    exact ⟨h+i, mem_gapInterval_last.mpr ⟨by omega, by omega⟩, by omega⟩
  · intros; rfl

private theorem sum_pred_power (a : ℝ) (ha : 0 < a) (m : ℕ) :
    ∑ i ∈ Finset.Icc 1 m, ((i-1:ℕ):ℝ)^a = SigR a m - (m:ℝ)^a := by
  induction m with
  | zero => simp [SigR, Real.zero_rpow ha.ne']
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m+1), ih]
    simp [SigR, Finset.sum_Icc_succ_top (by omega : 1 ≤ m+1)]

private theorem upper_ge {h : ℕ} (hh : 4 ≤ h) : h ≤ lastGap h := by
  have hs := Nat.sqrt_lt_self (show 1<h by omega)
  unfold lastGap
  omega

private theorem sqrt_ratio : Tendsto (fun h : ℕ => (h.sqrt : ℝ) / h) atTop (nhds 0) := by
  have hinv := tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp
    (tendsto_natCast_atTop_atTop (R := ℝ)))
  apply squeeze_zero' (Eventually.of_forall (fun _ => by positivity)) _ hinv
  filter_upwards [eventually_gt_atTop (0:ℕ)] with h hh
  change _ ≤ (Real.sqrt h)⁻¹
  have hp : (0:ℝ) < h := by exact_mod_cast hh
  have hroot := Real.sqrt_pos.mpr hp
  calc
    _ ≤ Real.sqrt h / h := div_le_div_of_nonneg_right Real.nat_sqrt_le_real_sqrt hp.le
    _ = Real.sqrt h / (Real.sqrt h * Real.sqrt h) := by rw [Real.mul_self_sqrt hp.le]
    _ = _ := by field_simp

private theorem lastGap_ratio : Tendsto (fun h : ℕ => (lastGap h : ℝ) / h) atTop (nhds 2) := by
  have H := ((tendsto_const_nhds (x := (2:ℝ))).sub sqrt_ratio).sub tendsto_one_div_atTop_nhds_zero_nat
  simp only [sub_zero] at H
  apply H.congr'
  filter_upwards [eventually_ge_atTop 4] with h hh
  have hs := Nat.sqrt_le_self h
  unfold lastGap
  rw [Nat.cast_sub (by omega : 1 ≤ 2*h-h.sqrt), Nat.cast_sub (by omega : h.sqrt ≤ 2*h)]
  push_cast
  field_simp

private theorem width_ratio : Tendsto (fun h : ℕ => (width h : ℝ)/h) atTop (nhds 1) := by
  have H := lastGap_ratio.sub (tendsto_const_nhds (x := (1:ℝ)))
  norm_num at H
  apply H.congr'
  filter_upwards [eventually_ge_atTop 4] with h hh
  rw [width, Nat.cast_sub (upper_ge hh), sub_div, div_self (by positivity)]

private theorem power_sum_scaled (p : ℝ) (hp : 0 ≤ p) (k : ℕ → ℕ) {c : ℝ} (hc : 0 < c)
    (hk : Tendsto (fun h : ℕ => (k h : ℝ)/h) atTop (nhds c)) :
    Tendsto (fun h : ℕ => SigR p (k h) / (h:ℝ)^(p+1)) atTop (nhds (c^(p+1)/(p+1))) := by
  have kinf : Tendsto k atTop atTop := by
    have H := hk.pos_mul_atTop hc (tendsto_natCast_atTop_atTop (R := ℝ))
    have H' : Tendsto (fun h : ℕ => (k h : ℝ)) atTop atTop := by
      apply H.congr'
      filter_upwards [eventually_gt_atTop (0:ℕ)] with h hh
      exact div_mul_cancel₀ _ (by positivity)
    exact tendsto_natCast_atTop_iff.mp H'
  have H := ((SigR_ratio_tendsto p hp).comp kinf).mul (hk.rpow_const (p := p+1) (Or.inl hc.ne'))
  convert H.congr' _ using 1
  · ring_nf
  · filter_upwards [kinf.eventually_gt_atTop 0] with h hh
    change _ / _ * (_ / _) ^ _ = _
    rw [Real.div_rpow (by positivity) (by positivity), div_mul_div_cancel₀
      (ne_of_gt (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hh) _))]

private theorem gap_power_sum {h : ℕ} (hh : 4 ≤ h) (p : ℝ) :
    ∑ r ∈ gapInterval h, (r:ℝ)^p = SigR p (lastGap h) - SigR p h := by
  have hsets : Finset.Icc 1 (lastGap h) \ Finset.Icc 1 h = gapInterval h := by
    ext r
    simp only [Finset.mem_sdiff, Finset.mem_Icc, mem_gapInterval_last]
    omega
  rw [← hsets, SigR, SigR, Finset.sum_sdiff_eq_sub (Finset.Icc_subset_Icc_right (upper_ge hh))]

private theorem gap_power_sum_scaled (a : ℝ) (ha : 0 ≤ a) :
    Tendsto (fun h : ℕ => (∑ r ∈ gapInterval h, (r:ℝ)^a) / (h:ℝ)^(a+1)) atTop
      (nhds ((2^(a+1)-1)/(a+1))) := by
  have H := (power_sum_scaled a ha lastGap (by norm_num) lastGap_ratio).sub (SigR_ratio_tendsto a ha)
  rw [← sub_div] at H
  apply H.congr'
  filter_upwards [eventually_ge_atTop 4] with h hh
  rw [gap_power_sum hh a, sub_div]

private theorem shift_power_sum (h : ℕ) (a : ℝ) :
    ∑ r ∈ gapInterval h, ((r:ℝ)-h)^a = SigR a (width h) := by
  rw [SigR, ← sum_offsets h (fun i => (i:ℝ)^a)]
  apply Finset.sum_congr rfl
  intro r hr
  rw [Nat.cast_sub (mem_gapInterval.mp hr).1.le]

private theorem triple_mass_formula (h : ℕ) (a : ℝ) (ha : 0 < a) :
    ∑ r ∈ gapInterval h, ((r-h-1:ℕ):ℝ)^a = SigR a (width h) - (width h:ℝ)^a := by
  rw [← sum_pred_power a ha, ← sum_offsets]

private theorem width_power_negligible (a : ℝ) (ha : 0 ≤ a) :
    Tendsto (fun h : ℕ => (width h:ℝ)^a / (h:ℝ)^(a+1)) atTop (nhds 0) := by
  have H := (width_ratio.rpow_const (p := a) (Or.inl one_ne_zero)).mul tendsto_one_div_atTop_nhds_zero_nat
  simp only [Real.one_rpow, mul_zero] at H
  apply H.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with h hh
  have hh' : (0:ℝ) < h := by exact_mod_cast hh
  rw [Real.div_rpow (by positivity) hh'.le, div_mul_div_comm, mul_one, Real.rpow_add_one hh'.ne']

private theorem shift_mass_scaled {a : ℝ} (ha : 0 ≤ a) :
    Tendsto (fun h : ℕ => SigR a (width h) / (h:ℝ)^(a+1)) atTop (nhds (1/(a+1))) := by
  simpa using power_sum_scaled a ha width zero_lt_one width_ratio

theorem triple_mass_scaled {a : ℝ} (ha : 1 ≤ a) :
    Tendsto (fun h : ℕ => (∑ p : Triple h, mass a (.inr p)) / (h:ℝ)^(a+1))
      atTop (nhds (1/(a+1))) := by
  have H := (shift_mass_scaled (by linarith : 0 ≤ a)).sub (width_power_negligible a (by linarith))
  simp only [sub_zero] at H
  apply H.congr'
  filter_upwards [] with h
  have he := weighted_outer_sum (h := h) a (by linarith) (fun _ => 1)
  simp only [one_mul] at he
  rw [he, triple_mass_formula h a (by linarith), sub_div]

/-- The total mass has the leading coefficient used to normalize the prefix bounds. -/
theorem totalMass_scaled {a : ℝ} (ha : 1 ≤ a) :
    Tendsto (fun h : ℕ => totalMass h a / (h:ℝ)^(a+1)) atTop
      (nhds ((2^(a+1)-2)/(a+1))) := by
  have ha₀ : 0 ≤ a := by linarith
  have H := (gap_power_sum_scaled a ha₀).sub (shift_mass_scaled ha₀)
  have H' := H.sub (width_power_negligible a ha₀)
  simp only [sub_zero, ← sub_div] at H'
  rw [show (2^(a+1)-1-1 : ℝ) = 2^(a+1)-2 by ring] at H'
  apply H'.congr'
  filter_upwards [] with h
  rw [totalMass_eq h a (by linarith), Finset.sum_sub_distrib, ← Finset.mul_sum, shift_power_sum,
    triple_mass_formula h a (by linarith)]
  congr 1
  ring

/-- Total weighted gap count before division by the block mass. -/
theorem weighted_length_scaled {a : ℝ} (ha : 1 ≤ a) :
    Tendsto (fun h : ℕ => (∑ b : Block h, mass a b * (word b).length) / (h:ℝ)^(a+1))
      atTop (nhds (2^(a+1)/(a+1))) := by
  have ha₀ : 0 ≤ a := by linarith
  have H := ((gap_power_sum_scaled a ha₀).add (shift_mass_scaled ha₀)).sub
    ((width_power_negligible a ha₀).const_mul 3)
  simp only [mul_zero, sub_zero, ← add_div] at H
  rw [show (2^(a+1)-1+1 : ℝ) = 2^(a+1) by ring] at H
  apply H.congr'
  filter_upwards [] with h
  rw [weighted_length_eq h a (by linarith), Finset.sum_sub_distrib, ← Finset.mul_sum, shift_power_sum,
    triple_mass_formula h a (by linarith)]
  rw [← mul_div_assoc, ← sub_div]
  congr 1
  ring

private theorem shift_inc {h r : ℕ} (hr : h < r) (a : ℝ) :
    increment a (r-h-1) = ((r:ℝ)-h)^a - ((r-h-1:ℕ):ℝ)^a := by
  unfold increment
  have he : ((r-h-1:ℕ):ℝ) + 1 = (r:ℝ)-h := by
    rw [Nat.cast_sub (by omega : 1 ≤ r-h), Nat.cast_sub hr.le]
    push_cast
    ring
  rw [he]

private theorem outer_defect_scaled (a : ℝ) (ha : 0 < a) :
    Tendsto (fun h : ℕ =>
      (∑ r ∈ gapInterval h, (r:ℝ) * increment a (r-h-1)) / (h:ℝ)^(a+2))
      atTop (nhds 0) := by
  have H := (width_power_negligible a ha.le).const_mul 2
  simp only [mul_zero] at H
  apply squeeze_zero' (Eventually.of_forall fun h =>
    div_nonneg (Finset.sum_nonneg fun r _ => mul_nonneg (by positivity) (increment_nonneg ha.le _))
      (by positivity)) _ H
  filter_upwards [eventually_gt_atTop (0:ℕ)] with h hh
  have hh' : (0:ℝ) < h := by exact_mod_cast hh
  have hsum : ∑ r ∈ gapInterval h, increment a (r-h-1) = (width h:ℝ)^a := by
    calc
      _ = (∑ r ∈ gapInterval h, ((r:ℝ)-h)^a) -
          ∑ r ∈ gapInterval h, ((r-h-1:ℕ):ℝ)^a := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun r hr => shift_inc (mem_gapInterval.mp hr).1 a
      _ = _ := by rw [shift_power_sum, triple_mass_formula h a ha]; ring
  have hei : ∑ r ∈ gapInterval h, (r:ℝ) * increment a (r-h-1) ≤ (2*h) * (width h:ℝ)^a := by
    rw [← hsum, Finset.mul_sum]
    exact Finset.sum_le_sum fun r hr => mul_le_mul_of_nonneg_right
      (by exact_mod_cast (show r ≤ 2*h by have := (mem_gapInterval.mp hr).2; omega))
      (increment_nonneg ha.le _)
  refine (div_le_div_of_nonneg_right hei (Real.rpow_nonneg hh'.le _)).trans_eq ?_
  rw [show a+2 = a+1+1 by ring, Real.rpow_add_one hh'.ne']
  field_simp

private theorem sum_rev_offsets (h : ℕ) (F : ℕ → ℝ) :
    ∑ s ∈ gapInterval h, F (lastGap h-s) =
      ∑ i ∈ Finset.Icc 1 (width h), F (i-1) := by
  apply Finset.sum_bij (fun s _ => lastGap h-s+1)
  · intro s hs
    have := mem_gapInterval_last.mp hs
    apply Finset.mem_Icc.mpr
    unfold width
    omega
  · intro s hs r hr he
    have := mem_gapInterval_last.mp hs
    have := mem_gapInterval_last.mp hr
    omega
  · intro i hi
    have := Finset.mem_Icc.mp hi
    unfold width at this
    exact ⟨lastGap h-(i-1), mem_gapInterval_last.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro s _; simp

theorem strip_ratio : Tendsto (fun h : ℕ => ((2*h-lastGap h:ℕ):ℝ)/h) atTop (nhds 0) := by
  have H := (tendsto_const_nhds (x := (2:ℝ))).sub lastGap_ratio
  simp only [sub_self] at H
  apply H.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with h hh
  have hle : lastGap h ≤ 2*h := by unfold lastGap; omega
  rw [Nat.cast_sub hle, sub_div]
  push_cast
  field_simp

private theorem lower_weight_scaled {a : ℝ} (ha : 0 < a) :
    Tendsto (fun h : ℕ =>
      (∑ s ∈ gapInterval h, ((2*h-s:ℕ):ℝ) * ((lastGap h-s:ℕ):ℝ)^a) /
        (h:ℝ)^(a+2)) atTop (nhds (1/(a+2))) := by
  have H₁ := strip_ratio.mul ((shift_mass_scaled ha.le).sub (width_power_negligible a ha.le))
  have H₂ := (shift_mass_scaled (show 0 ≤ a+1 by linarith)).sub
    (width_power_negligible (a+1) (by linarith))
  have H := H₁.add H₂
  simp only [sub_zero, zero_mul, zero_add] at H
  convert H.congr' _ using 1
  · congr 1 <;> ring
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with h hh
    have hle : lastGap h ≤ 2*h := by unfold lastGap; omega
    have he : ∑ s ∈ gapInterval h, ((2*h-s:ℕ):ℝ) * ((lastGap h-s:ℕ):ℝ)^a =
        ((2*h-lastGap h:ℕ):ℝ) * (SigR a (width h) - (width h:ℝ)^a) +
          (SigR (a+1) (width h) - (width h:ℝ)^(a+1)) := by
      rw [← sum_pred_power a ha, ← sum_pred_power (a+1) (by linarith), Finset.mul_sum,
        ← Finset.sum_add_distrib, ← sum_rev_offsets h (fun j =>
          ((2*h-lastGap h:ℕ):ℝ) * (j:ℝ)^a + (j:ℝ)^(a+1))]
      apply Finset.sum_congr rfl
      intro s hs
      have hs' := (mem_gapInterval_last.mp hs).2
      have hcast : ((2*h-s:ℕ):ℝ) = ((2*h-lastGap h:ℕ):ℝ) + ((lastGap h-s:ℕ):ℝ) := by
        rw [← Nat.cast_add]
        exact_mod_cast (show 2*h-s = (2*h-lastGap h)+(lastGap h-s) by omega)
      rw [hcast, Real.rpow_add_one' (by positivity) (by linarith : a+1 ≠ 0)]
      ring
    rw [he, show a+1+1 = a+2 by ring, show (h:ℝ)^(a+2) = (h:ℝ)^(a+1)*h by
      rw [← Real.rpow_add_one (show (h:ℝ) ≠ 0 by positivity)]; congr 1; ring]
    field_simp

/-- Total weighted gap sum before division by the block mass. -/
theorem weighted_diameter_scaled {a : ℝ} (ha : 1 ≤ a) :
    Tendsto (fun h : ℕ => (∑ b : Block h, mass a b * (word b).sum) / (h:ℝ)^(a+2))
      atTop (nhds (2^(a+2)/(a+2))) := by
  have H₁ := gap_power_sum_scaled (a+1) (by linarith)
  have H₂ := (outer_defect_scaled a (by linarith)).const_mul 2
  have H₃ := lower_weight_scaled (show 0 < a by linarith)
  have H := (H₁.sub H₂).add H₃
  simp only [mul_zero, sub_zero] at H
  convert H.congr' _ using 1
  · congr 1
    rw [show a+1+1 = a+2 by ring, ← add_div]
    congr 1
    ring
  · filter_upwards [] with h
    rw [show a+1+1 = a+2 by ring, ← mul_div_assoc, ← sub_div, ← add_div,
      weighted_diameter_eq h a (by linarith)]
    congr 1
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    have he : (∑ r ∈ gapInterval h, ((r:ℝ)^(a+1) -
          2 * ((r:ℝ) * increment a (r-h-1)))) =
        ∑ r ∈ gapInterval h, ((r:ℝ)*((r:ℝ)^a - 2*((r:ℝ)-h)^a) +
          (2*r:ℝ)*((r-h-1:ℕ):ℝ)^a) := by
      apply Finset.sum_congr rfl
      intro r hr
      rw [Real.rpow_add_one' (by positivity) (by linarith : a+1 ≠ 0),
        shift_inc (mem_gapInterval.mp hr).1 a]
      ring
    rw [he, Finset.sum_add_distrib]
    ring

end QRuler.Manuscript
