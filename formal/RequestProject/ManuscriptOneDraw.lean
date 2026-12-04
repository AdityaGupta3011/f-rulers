import RequestProject.ManuscriptMoments
import RequestProject.ManuscriptPrefixMass

/-! # Uniform comparison of one-draw prefix and tail masses -/

open Filter
namespace QRuler.Manuscript

private theorem compare_mass {a η δ β H P T : ℝ}
    (ha : 1 ≤ a) (hη : 0 < η) (hH : 0 < H)
    (hδ : δ = η/(2*(a+1)*(a+1+η)))
    (hβ : 1/(2*(a+1)) ≤ β)
    (hP : P ≤ (a+1)*β*H^a/2) (hT : (β-δ)*H^(a+1) ≤ T) :
    P ≤ ((a+1+η)/(2*H))*T := by
  have hA : 0 < a+1 := by linarith
  have hB : 0 < a+1+η := by linarith
  have hx : (a+1+η)*δ = η*(1/(2*(a+1))) := by
    rw [hδ]
    field_simp
  have hy := mul_le_mul_of_nonneg_left hβ hη.le
  have hcoef : (a+1)*β ≤ (a+1+η)*(β-δ) := by nlinarith only [hx, hy]
  calc
    P ≤ (a+1)*β*H^a/2 := hP
    _ ≤ (a+1+η)*(β-δ)*H^a/2 := by
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef (by positivity)) (by norm_num)
    _ = ((a+1+η)/(2*H))*((β-δ)*H^(a+1)) := by
      rw [Real.rpow_add_one hH.ne']
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hT (by positivity)

/-- Uniform in the target weight. This is the mass formulation of
the manuscript's lemma `initialsegmentonedraw`. -/
theorem uniform_one_draw {a : ℝ} (ha : 1 ≤ a) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ h : ℕ in atTop, 4 ≤ h ∧ ∀ t : ℕ,
      prefixMass h a t ≤ ((a+1+η)/(2*(h:ℝ))) * tailMass h a t := by
  let δ := η/(2*(a+1)*(a+1+η))
  have hA : 0 < a+1 := by linarith
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hW := (totalMass_scaled ha).eventually
    (eventually_gt_nhds (sub_lt_self ((2^(a+1)-2)/(a+1)) hδ))
  have hTrip := (triple_mass_scaled ha).eventually
    (eventually_gt_nhds (sub_lt_self (1/(a+1)) (half_pos hδ)))
  have hstriplim := (strip_ratio.pow 2).div_const 2
  simp only [zero_pow (by decide : (2:ℕ) ≠ 0), zero_div] at hstriplim
  have hStrip := hstriplim.eventually (eventually_lt_nhds (half_pos hδ))
  have hinv := tendsto_one_div_atTop_nhds_zero_nat.const_mul (2:ℝ)
  simp only [mul_zero] at hinv
  have hInv := hinv.eventually (eventually_lt_nhds (half_pos hδ))
  filter_upwards [eventually_ge_atTop 4, hW, hTrip, hStrip, hInv] with h hh hW hTrip hStrip hInv
  refine ⟨hh, ?_⟩
  intro t
  have hH : (0:ℝ) < h := by exact_mod_cast (show 0 < h by omega)
  have hp : 0 < (h:ℝ)^(a+1) := by positivity
  have htrip : (1/(a+1)-δ/2)*(h:ℝ)^(a+1) ≤ (∑ p : Triple h, mass a (.inr p)) :=
    (lt_div_iff₀ hp).mp hTrip |>.le
  have htwo : 2 ≤ (2:ℝ)^a := by
    simpa using Real.rpow_le_rpow_of_exponent_le (x := (2:ℝ)) (by norm_num) ha
  by_cases hFirst : t ≤ 2*h
  · let β := (2^(a+1)-2)/(a+1)
    have hβ : 1/(2*(a+1)) ≤ β := by
      dsimp [β]
      have hz := Real.rpow_le_rpow_of_exponent_le (x := (2:ℝ)) (by norm_num) (show 2 ≤ a+1 by linarith)
      norm_num at hz
      rw [show 1/(2*(a+1)) = (1/2)/(a+1) by rw [div_div]]
      exact div_le_div_of_nonneg_right (by linarith) hA.le
    have hP : prefixMass h a t ≤ (a+1)*β*(h:ℝ)^a/2 := by
      refine (prefixMass_le_first ha hFirst).trans_eq ?_
      dsimp [β]
      rw [Real.rpow_add_one (by norm_num : (2:ℝ) ≠ 0)]
      field_simp
      <;> ring
    have hT : (β-δ)*(h:ℝ)^(a+1) ≤ tailMass h a t := by
      rw [tailMass_eq_of_le_two hFirst]
      exact (lt_div_iff₀ hp).mp hW |>.le
    exact compare_mass ha hη hH rfl hβ hP hT
  by_cases hPair : t ≤ 3*h
  · let k := t-2*h
    have hk : 0 < k := by dsimp [k]; omega
    have hk₀ : k ≤ h := by dsimp [k]; omega
    have ht : t = 2*h+k := by dsimp [k]; omega
    rw [ht]
    let u : ℝ := ((h-k:ℕ):ℝ)/h
    let β := 1/(a+1)+u^2/2
    have hβ : 1/(2*(a+1)) ≤ β := by
      dsimp [β]
      rw [show 1/(2*(a+1)) = (1/2)/(a+1) by rw [div_div]]
      exact (div_le_div_of_nonneg_right (by norm_num : (1:ℝ)/2 ≤ 1) hA.le).trans
        (le_add_of_nonneg_right (by positivity))
    have hP : prefixMass h a (2*h+k) ≤ (a+1)*β*(h:ℝ)^a/2 := by
      rcases eq_or_lt_of_le hk₀ with he | hlt
      · have H := prefixMass_pair_le ha hk hk₀
        simp only [show h-k=0 by omega, Nat.cast_zero, zero_mul] at H
        exact H.trans (by dsimp [β, u]; positivity)
      · refine (prefixMass_pair_scaled_le ha hk hlt).trans_eq ?_
        dsimp only [β, u]
        field_simp
        <;> ring
    have hT : (β-δ)*(h:ℝ)^(a+1) ≤ tailMass h a (2*h+k) := by
      have hf : (h:ℝ)^(a+1) = (h:ℝ)^(a-1)*(h:ℝ)^2 := by
        rw [show a+1 = a-1+(2:ℝ) by ring, Real.rpow_add hH, ← Real.rpow_natCast]
        norm_num
      have he : (h:ℝ)^(a-1)*((((h-k:ℕ):ℝ)^2-(((2*h-lastGap h:ℕ):ℝ)^2))/2) =
          (u^2/2 - ((((2*h-lastGap h:ℕ):ℝ)/h)^2)/2)*(h:ℝ)^(a+1) := by
        rw [hf]
        dsimp [u]
        field_simp
        <;> ring
      have hx := tailMass_pair_ge ha hk hk₀
      rw [he] at hx
      have H := mul_le_mul_of_nonneg_right hStrip.le hp.le
      dsimp [β]
      linarith only [hx, htrip, H]
    exact compare_mass ha hη hH rfl hβ hP hT
  by_cases hFull : t ≤ 5*h
  · let v : ℝ := ((t-4*h:ℕ):ℝ)/h
    let β := (1-v^(a+1)/(2:ℝ)^a)/(a+1)
    have hv : 0 ≤ v := by dsimp [v]; positivity
    have hv₁ : v ≤ 1 := by
      dsimp [v]; exact (div_le_one hH).mpr (by exact_mod_cast (show t-4*h ≤ h by omega))
    have hrem : v^(a+1)/(2:ℝ)^a ≤ 1/2 := by
      have hvp := Real.rpow_le_rpow hv hv₁ (show 0 ≤ a+1 by linarith)
      rw [Real.one_rpow] at hvp
      apply (div_le_iff₀ (by positivity)).mpr
      linarith
    have hβ : 1/(2*(a+1)) ≤ β := by
      dsimp [β]
      rw [show 1/(2*(a+1)) = (1/2)/(a+1) by rw [div_div]]
      exact div_le_div_of_nonneg_right (by linarith) hA.le
    have hP : prefixMass h a t ≤ (a+1)*β*(h:ℝ)^a/2 := by
      refine (prefixMass_full_scaled_le ha (by omega) hFull).trans_eq ?_
      dsimp only [β, v]
      field_simp
    have hT : (β-δ)*(h:ℝ)^(a+1) ≤ tailMass h a t := by
      have hx := tailMass_full_ge ha (by omega : 2 ≤ h) hFull
      have he : (((t-4*h:ℕ):ℝ)/2)^(a+1)*2/(a+1) =
          (v^(a+1)/(2:ℝ)^a/(a+1))*(h:ℝ)^(a+1) := by
        dsimp only [v]
        rw [Real.div_rpow (by positivity) (by norm_num), Real.div_rpow (by positivity) hH.le,
          Real.rpow_add_one (by norm_num : (2:ℝ) ≠ 0)]
        field_simp
      have hy : (2*(1/(h:ℝ)))*(h:ℝ)^(a+1) = 2*(h:ℝ)^a := by
        rw [Real.rpow_add_one hH.ne']
        field_simp
      have H := mul_le_mul_of_nonneg_right hInv.le hp.le
      rw [hy] at H
      rw [he] at hx
      dsimp [β]
      rw [sub_div]
      linarith only [hx, htrip, H]
    exact compare_mass ha hη hH rfl hβ hP hT
  rw [prefixMass_zero_of_gt a (by omega)]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by
    split_ifs; exacts [mass_nonneg ha _, le_rfl])

/-- The manuscript's prefix bound for any finite number of draws. -/
theorem uniform_prefix {a : ℝ} (ha : 1 ≤ a) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ h : ℕ in atTop, ∀ (n : ℕ) (t : ℤ),
      prefixMean h a n t ≤ (a+1+η)/(2*(h:ℝ)) := by
  filter_upwards [uniform_one_draw ha hη] with h hh
  rcases hh with ⟨hh, hb⟩
  let q := (a+1+η)/(2*(h:ℝ))
  have hq : 0 ≤ q := by dsimp [q]; positivity
  refine prefixMean_le_of_one_draw hh ha hq ?_
  intro t
  by_cases ht : t ≤ h
  · have hz := prefixMean_zero_of_le hh ha 1 ht
    rw [prefixMean_succ hh ha] at hz
    have H (b : Block h) : prefixMean h a 0 (t-(word b).sum) = 0 :=
      prefixMean_zero_of_le hh ha 0 (by omega)
    simp only [H, add_zero] at hz
    rw [hz]
    exact Finset.sum_nonneg fun b _ =>
      mul_nonneg (probability_nonneg hh ha b) (by split_ifs; exacts [hq, le_rfl])
  · let d := t.toNat
    have hd : (d:ℤ) = t := by dsimp [d]; omega
    rw [← hd]
    have hsub (b : Block h) : (d:ℤ)-(h:ℤ) ≤ (word b).sum ↔ d-h ≤ (word b).sum := by omega
    simp_rw [hsub, probability, div_mul_eq_mul_div, ← Finset.sum_div]
    apply div_le_div_of_nonneg_right _ (totalMass_pos hh ha).le
    change prefixMass h a d ≤ _
    refine (hb d).trans_eq ?_
    unfold tailMass
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    split_ifs <;> ring

end QRuler.Manuscript
