import RequestProject.ManuscriptOneDraw
import RequestProject.GapWords

/-! # Windows starting in one specified block -/

open GeneralA Filter QRuler.Construction
namespace QRuler.Manuscript

def middleGap {h : ℕ} (p : Triple h) := 2*h-p.val.2.val

/-- Count every window of weight `d` that starts in `b` and then may continue into the tail. -/
def startCount {h : ℕ} (b : Block h) (tail : List ℕ) (d : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (word b).length, prefWC ((word b).drop i ++ tail) d

theorem word_positive {h : ℕ} (b : Block h) {d : ℕ} (hd : d ∈ word b) : 0 < d := by
  have he := (Real.sqrt_nonneg (h:ℝ)).trans_lt (gap_gt_sqrt b hd)
  exact_mod_cast he

theorem startCount_le_three {h : ℕ} (b : Block h) (tail : List ℕ)
    (ht : ∀ d ∈ tail, 0 < d) (d : ℕ) : startCount b tail d ≤ 3 := by
  unfold startCount
  refine (Finset.sum_le_sum (fun i _ => ?_) :
    (∑ i ∈ Finset.range (word b).length, prefWC ((word b).drop i ++ tail) d) ≤
      ∑ _ ∈ Finset.range (word b).length, 1).trans ?_
  · apply prefWC_le_one_of_pos
    intro m hm
    rcases List.mem_append.mp hm with h | h
    · exact word_positive b (List.mem_of_mem_drop h)
    · exact ht _ h
  · simpa using word_length_le_three b

private theorem psum_drop_eq (w : List ℕ) {i : ℕ} (hi : i ≤ w.length) (j : ℕ) :
    psum (w.drop i) j = psum w (i+j) - psum w i := by
  have h := psum_append_right (w.take i) (w.drop i) j
  have hsum : ((w.take i).sum:ℤ) = psum w i := rfl
  rw [List.length_take, min_eq_left hi, List.take_append_drop, hsum] at h
  omega

private theorem endWC_eq_prefix (w : List ℕ) {i : ℕ} (hi : i ≤ w.length) (d : ℕ) :
    endWC w i d = prefWC (w.drop i) d := by
  unfold endWC prefWC
  apply Finset.card_bij (fun j _ => j-i)
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_range] at hj
    apply Finset.mem_filter.mpr
    rw [List.length_drop, psum_drop_eq w hi, show i+(j-i) = j by omega]
    exact ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hj.2.2⟩
  · intro j hj k hk he
    simp only [Finset.mem_filter, Finset.mem_range] at hj hk
    omega
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_Icc, List.length_drop] at hj
    refine ⟨i+j, ?_, by omega⟩
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, by omega, psum_drop_eq w hi j ▸ hj.2⟩

theorem startCount_split {h : ℕ} (b : Block h) (tail : List ℕ) (d : ℕ) :
    startCount b tail d = windowCount (word b) d +
      ∑ i ∈ Finset.range (word b).length, prefWC tail ((d:ℤ)-sufWt (word b) i) := by
  have hs (i : ℕ) : (((word b).drop i).sum:ℤ) = sufWt (word b) i := by
    unfold sufWt psum
    have H := congrArg List.sum (List.take_append_drop i (word b))
    rw [List.sum_append] at H
    omega
  unfold startCount
  rw [windowCount_eq_sum_endWC, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [prefWC_append, hs, endWC_eq_prefix _ (Finset.mem_range.mp hi).le]

/-- The contribution from the second and third starting positions of a triple. -/
noncomputable def innerMean {h : ℕ} (a : ℝ) (n d : ℕ) (p : Triple h) : ℝ :=
  let r := p.val.1.val
  let s := middleGap p
  (prefWC [s,r] d : ℝ) + prefixMean h a n ((d:ℤ)-(s+r:ℕ)) +
    ((prefWC [r] d : ℝ) + prefixMean h a n ((d:ℤ)-r))

/-- Expected count per starting block in front of `n` remaining draws. -/
noncomputable def startMean (h : ℕ) (a : ℝ) (n d : ℕ) : ℝ :=
  prefixMean h a (n+1) d +
  ∑ p : Triple h, probability a (.inr p) * innerMean a n d p

theorem startMean_eq_wordMean {h : ℕ} (hh : 4 ≤ h) {a : ℝ} (ha : 1 ≤ a) (n d : ℕ) :
    (∑ b : Block h, probability a b * wordMean (h := h) a n (fun w => (startCount b w d:ℝ))) =
      startMean h a n d := by
  have he : prefixMean h a (n+1) d =
      ∑ b : Block h, probability a b * wordMean (h := h) a n (fun w => (prefWC (word b ++ w) d:ℝ)) := rfl
  have ht (p : Triple h) :
      wordMean (h := h) a n (fun w => (startCount (.inr p) w d:ℝ)) =
        wordMean (h := h) a n (fun w => (prefWC (word (.inr p) ++ w) d:ℝ)) + innerMean a n d p := by
    have hF (w : List ℕ) : (startCount (.inr p) w d : ℝ) =
        (prefWC (word (.inr p) ++ w) d:ℝ) +
          ((prefWC ([middleGap p,p.val.1.val] ++ w) d:ℝ) +
            (prefWC ([p.val.1.val] ++ w) d:ℝ)) := by
      simp [startCount, word, middleGap, Finset.sum_range_succ, Nat.cast_add]
      ring
    simp only [hF, wordMean_add, wordMean_prefWC_append hh ha, innerMean, List.sum_cons, List.sum_nil,
      add_zero]
  rw [startMean, he, Fintype.sum_sum_type, Fintype.sum_sum_type, add_assoc, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro p _
  rw [ht, mul_add]

private theorem prefWC_pair (s r d : ℕ) :
    prefWC [s,r] d = (if d = s then 1 else 0) + (if d = s+r then 1 else 0) := by
  have hc : Finset.Icc (1:ℕ) 2 = {1,2} := by decide
  rw [prefWC, Finset.card_filter, show ([s,r]:List ℕ).length = 2 by rfl, hc,
    Finset.sum_insert (by decide : (1:ℕ) ∉ {2}), Finset.sum_singleton]
  have ha : psum [s,r] 1 = (s:ℤ) := rfl
  have hb : psum [s,r] 2 = ((s+r:ℕ):ℤ) := by simp [psum, Nat.cast_add]
  rw [ha, hb]
  simp only [Int.natCast_inj]
  split_ifs <;> omega

theorem innerMean_le_of_outer_le {a q : ℝ} {h n d : ℕ} (p : Triple h) (hd : 2*h < d)
    (hr : p.val.1.val ≤ d-h) (hq : ∀ t, prefixMean h a n t ≤ q) :
    innerMean a n d p ≤ 2*q := by
  have hm := (mem_gapInterval.mp p.val.2.property).1
  have hp := (mem_gapInterval.mp p.val.1.property).2
  unfold innerMean middleGap
  dsimp
  rw [prefWC_pair, if_neg (show d ≠ 2*h-p.val.2.val by omega),
    if_neg (show d ≠ 2*h-p.val.2.val+p.val.1.val by omega)]
  change _ + _ + ((prefWC (word (.inl p.val.1)) d : ℝ)+_) ≤ _
  rw [prefWC_single, if_neg (by omega)]
  push_cast
  have H := hq ((d:ℤ)-((2*h-p.val.2.val+p.val.1.val:ℕ):ℤ))
  push_cast at H
  linarith only [H, hq ((d:ℤ)-p.val.1.val)]

theorem innerMean_eq_of_outer_gt {a : ℝ} {h n d : ℕ} (hh : 4 ≤ h) (ha : 1 ≤ a)
    (p : Triple h) (hd : 2*h < d) (hr : d-h < p.val.1.val) :
    innerMean a n d p = if d = 2*h+(p.val.1.val-p.val.2.val) then 1 else 0 := by
  have hm := (mem_gapInterval.mp p.val.2.property).2
  have hp := (mem_gapInterval.mp p.val.1.property).2
  have hd₀ := p.property
  have hres₁ : (d:ℤ)-(2*h-p.val.2.val+p.val.1.val:ℕ) ≤ h := by omega
  push_cast at hres₁
  have hres₂ : (d:ℤ)-p.val.1.val ≤ h := by omega
  have he : 2*h-p.val.2.val+p.val.1.val = 2*h+(p.val.1.val-p.val.2.val) := by omega
  unfold innerMean middleGap
  dsimp
  rw [prefixMean_zero_of_le hh ha n hres₁, prefixMean_zero_of_le hh ha n hres₂,
    prefWC_pair, if_neg (show d ≠ 2*h-p.val.2.val by omega), he]
  change _ + _ + ((prefWC (word (.inl p.val.1)) d : ℝ)+_) = _
  rw [prefWC_single, if_neg (show d ≠ p.val.1.val by omega)]
  split_ifs <;> norm_num

/-- Short windows consist of single gaps, including at the zone boundary. -/
theorem startMean_short_bound {a : ℝ} {h n d : ℕ} (hh : 4 ≤ h) (ha : 1 ≤ a)
    (hd : d ≤ 2*h) : startMean h a n d ≤ (d:ℝ)^a/totalMass h a := by
  have htail (b : Block h) : prefixMean h a n ((d:ℤ)-(word b).sum) = 0 := by
    have := (word_weight_bounds b).1
    exact prefixMean_zero_of_le hh ha n (by omega)
  unfold startMean
  rw [prefixMean_succ hh ha]
  simp only [htail, add_zero, Fintype.sum_sum_type]
  rw [add_assoc, ← Finset.sum_add_distrib]
  have hs (r : Gap h) :
      prefWC (word (.inl r)) d = (word (.inl r)).count d := by
    rw [prefWC_single]
    have hcomm : r.val = d ↔ d = r.val := eq_comm
    simp only [word, List.count_cons, List.count_nil, zero_add, beq_iff_eq, hcomm]
  have htr (p : Triple h) :
      (prefWC (word (.inr p)) d : ℝ)+innerMean a n d p = ((word (.inr p)).count d : ℝ) := by
    have hr := (mem_gapInterval.mp p.val.1.property).1
    have hp := p.property
    have hw := triple_adjacent_gt p
    have hw' := (word_weight_bounds (.inr p)).1
    have ha' : 2*h < (word (.inr p)).sum := by simp [word]; omega
    have hz₁ : prefixMean h a n ((d:ℤ)-(2*h-p.val.2.val+p.val.1.val:ℕ)) = 0 :=
      prefixMean_zero_of_le hh ha n (by omega)
    have hz₂ : prefixMean h a n ((d:ℤ)-p.val.1.val) = 0 :=
      prefixMean_zero_of_le hh ha n (by omega)
    rw [prefWC_triple, if_neg (show d ≠ 2*h+(p.val.1.val-p.val.2.val) by omega),
      if_neg (show d ≠ (word (.inr p)).sum by omega)]
    unfold innerMean middleGap
    dsimp only
    rw [hz₁, hz₂, prefWC_pair, if_neg (show d ≠ 2*h-p.val.2.val+p.val.1.val by omega)]
    have he := prefWC_single p.val.1 d
    change prefWC [p.val.1.val] d = _ at he
    rw [he]
    have h₁ : p.val.1.val = d ↔ d = p.val.1.val := eq_comm
    have h₂ : 2*h-p.val.2.val = d ↔ d = 2*h-p.val.2.val := eq_comm
    simp only [word, List.count_cons, List.count_nil, beq_iff_eq, h₁, h₂]
    split_ifs <;> norm_num
  calc
    _ = ∑ b : Block h, probability a b * ((word b).count d : ℝ) := by
      rw [Fintype.sum_sum_type]
      simp only [hs, ← mul_add, htr]
    _ ≤ _ := by
      simp only [probability, div_mul_eq_mul_div, ← Finset.sum_div]
      exact div_le_div_of_nonneg_right (weighted_letter_le ha d) (totalMass_pos hh ha).le

private theorem truncated_outer_mass {h d : ℕ} {a : ℝ} (ha : 1 ≤ a) (hh : 4 ≤ h) (hd : 2*h < d) :
    (∑ p : Triple h, if p.val.1.val ≤ d-h then mass a (.inr p) else 0) ≤
      ((min (d-2*h) h : ℕ):ℝ)^(a+1)/(a+1) := by
  let m := min (d-2*h) h
  let P := (gapInterval h).filter (fun r => r ≤ d-h)
  have hm : 0 < m := by dsimp [m]; omega
  have h₁ : (∑ p : Triple h, if p.val.1.val ≤ d-h then mass a (.inr p) else 0) =
      ∑ r ∈ P, ((r-h-1:ℕ):ℝ)^a := by
    let F (r : ℕ) : ℝ := if r ≤ d-h then 1 else 0
    rw [show (∑ p : Triple h, if p.val.1.val ≤ d-h then mass a (.inr p) else 0) =
        ∑ p : Triple h, F p.val.1.val * mass a (.inr p) by
      apply Finset.sum_congr rfl
      intro p _
      dsimp [F]
      split_ifs <;> simp,
      weighted_outer_sum a (by linarith), show P = _ by rfl, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro r _
    dsimp [F]
    split_ifs <;> simp
  let O (r : ℕ) := r-h-1
  have hinj : Set.InjOn O ↑P := by
    intro r hr s hs he
    have hr' := (mem_gapInterval.mp (Finset.mem_filter.mp hr).1).1
    have hs' := (mem_gapInterval.mp (Finset.mem_filter.mp hs).1).1
    dsimp [O] at he
    omega
  have hsub : P.image O ⊆ Finset.range m := by
    intro j hj
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hj
    have hp := Finset.mem_filter.mp hr
    have hband := mem_gapInterval.mp hp.1
    apply Finset.mem_range.mpr
    dsimp [O, m]
    omega
  rw [h₁, ← Finset.sum_image (f := fun k : ℕ => (k:ℝ)^a) hinj]
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans ?_
  have he : (∑ k ∈ Finset.range m, (k:ℝ)^a) = SigR a (m-1) := by
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    rw [hn, show n.succ-1 = n by omega, SigR]
    have hs : Finset.range n.succ = insert 0 (Finset.Icc 1 n) := by
      ext i
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
      omega
    rw [hs, Finset.sum_insert (by simp), Nat.cast_zero, Real.zero_rpow (by linarith : a ≠ 0), zero_add]
  rw [he]
  have H := SigR_le a (by linarith) (m-1)
  rw [show ((m-1:ℕ):ℝ)+1 = (m:ℝ) by rw [Nat.cast_sub hm, Nat.cast_one]; ring] at H
  exact H

private theorem exceptional_pair_mass {h d : ℕ} {a : ℝ} (ha : 1 ≤ a) (hd : 2*h < d) :
    (∑ p : Triple h, if d-h < p.val.1.val ∧ d = 2*h+(p.val.1.val-p.val.2.val)
        then mass a (.inr p) else 0) ≤
      (h:ℝ)^a - ((min (d-2*h) h : ℕ):ℝ)^a := by
  let m := min (d-2*h) h
  let P := Finset.univ.filter (fun p : Triple h =>
    d-h < p.val.1.val ∧ d = 2*h+(p.val.1.val-p.val.2.val))
  let O (p : Triple h) := p.val.1.val-h-1
  have hinj : Set.InjOn O ↑P := by
    intro p hp q hq he
    have hp' := (Finset.mem_filter.mp hp).2
    have hq' := (Finset.mem_filter.mp hq).2
    have hp₀ := p.property
    have hq₀ := q.property
    have hp₁ := (mem_gapInterval.mp p.val.1.property).1
    have hq₁ := (mem_gapInterval.mp q.val.1.property).1
    dsimp [O] at he
    exact Subtype.ext (Prod.ext (Subtype.ext (by omega)) (Subtype.ext (by omega)))
  have hsub : P.image O ⊆ Finset.Ico m h := by
    intro j hj
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hj
    have hp' := (Finset.mem_filter.mp hp).2.1
    have hband := mem_gapInterval.mp p.val.1.property
    apply Finset.mem_Ico.mpr
    dsimp [O, m]
    omega
  rw [← Finset.sum_filter]
  change ∑ p ∈ P, mass a (.inr p) ≤ _
  calc
    _ ≤ ∑ p ∈ P, increment a (O p) := by
      apply Finset.sum_le_sum
      intro p hp
      have hs := (mem_gapInterval.mp p.val.2.property).1
      have hidx : p.val.1.val-p.val.2.val-1 ≤ O p := by dsimp [O]; omega
      exact rpow_difference_mono (a := a) (w := 1) ha zero_le_one
        (Set.mem_Ici.mpr (Nat.cast_nonneg _)) (Set.mem_Ici.mpr (Nat.cast_nonneg _))
        (Nat.cast_le.mpr hidx)
    _ ≤ ∑ j ∈ Finset.Ico m h, increment a j := by
      rw [← Finset.sum_image hinj]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => increment_nonneg (by linarith) j)
    _ = _ := by rw [Finset.sum_Ico_eq_sub _ (min_le_right _ _), sum_increment a (by linarith),
      sum_increment a (by linarith)]

/-- Bound the two internal starting positions using the truncated outer-mass
estimate and the exceptional tail of the power increments. -/
theorem startMean_long_bound {a q : ℝ} {h n d : ℕ} (hh : 4 ≤ h) (ha : 1 ≤ a)
    (hd : 2*h < d) (hq₀ : 0 ≤ q) (hq : ∀ k t, prefixMean h a k t ≤ q) :
    startMean h a n d ≤ q +
      (2*q*(((min (d-2*h) h:ℕ):ℝ)^(a+1)/(a+1)) +
        ((h:ℝ)^a - ((min (d-2*h) h:ℕ):ℝ)^a))/totalMass h a := by
  have hp := totalMass_pos hh ha
  unfold startMean
  apply add_le_add (hq ..)
  simp only [probability, div_mul_eq_mul_div, ← Finset.sum_div]
  apply div_le_div_of_nonneg_right _ hp.le
  calc
    _ ≤ ∑ p : Triple h, (2*q*(if p.val.1.val ≤ d-h then mass a (.inr p) else 0) +
        (if d-h < p.val.1.val ∧ d = 2*h+(p.val.1.val-p.val.2.val)
          then mass a (.inr p) else 0)) := by
      apply Finset.sum_le_sum
      intro p _
      by_cases hr : p.val.1.val ≤ d-h
      · rw [if_pos hr, if_neg (fun e => (not_lt_of_ge hr) e.1), add_zero]
        simpa [mul_comm] using mul_le_mul_of_nonneg_left
          (innerMean_le_of_outer_le p hd hr (hq n)) (mass_nonneg ha (.inr p))
      · rw [if_neg hr, mul_zero, zero_add, innerMean_eq_of_outer_gt hh ha p hd (by omega)]
        by_cases hs : d = 2*h+(p.val.1.val-p.val.2.val)
        · rw [if_pos hs, if_pos ⟨lt_of_not_ge hr, hs⟩, mul_one]
        · rw [if_neg hs, if_neg (fun e => hs e.2), mul_zero]
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      exact add_le_add (mul_le_mul_of_nonneg_left (truncated_outer_mass ha hh hd) (by positivity))
        (exceptional_pair_mass ha hd)

/-- The uniform per-start expectation bound in the manuscript. -/
theorem uniform_startMean {a : ℝ} (ha : 1 ≤ a) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ h : ℕ in atTop, 4 ≤ h ∧ ∀ (n d : ℕ),
      startMean h a n d ≤ (1+ε)*(d:ℝ)^a/totalMass h a := by
  let η := ε*(a+1)/2
  have hA : 0 < a+1 := by linarith
  have hη : 0 < η := by dsimp [η]; positivity
  let C (h : ℕ) := (a+1+η)/2*(totalMass h a/(h:ℝ)^(a+1))+1+η/(a+1)
  have hC : Tendsto C atTop (nhds ((1+ε/2)*(2:ℝ)^a)) := by
    have H := (((totalMass_scaled ha).const_mul ((a+1+η)/2)).add_const 1).add_const (η/(a+1))
    convert H using 1
    congr 1
    dsimp [η]
    rw [Real.rpow_add_one (by norm_num : (2:ℝ) ≠ 0)]
    field_simp <;> ring
  have he : (1+ε/2)*(2:ℝ)^a < (1+ε)*(2:ℝ)^a := by gcongr <;> linarith
  filter_upwards [eventually_ge_atTop 4, uniform_prefix ha hη, hC.eventually (eventually_lt_nhds he)]
    with h hh hpre hlim
  refine ⟨hh, ?_⟩
  intro n d
  have hW := totalMass_pos hh ha
  by_cases hshort : d ≤ 2*h
  · exact (startMean_short_bound hh ha hshort).trans (div_le_div_of_nonneg_right
      (le_mul_of_one_le_left (by positivity) (by linarith)) hW.le)
  have hH : (0:ℝ) < h := by exact_mod_cast (show 0 < h by omega)
  let q := (a+1+η)/(2*(h:ℝ))
  have hq : 0 ≤ q := by dsimp [q]; positivity
  let m := min (d-2*h) h
  have hm : (m:ℝ) ≤ h := by exact_mod_cast (min_le_right (d-2*h) h)
  have hm₀ : (0:ℝ) ≤ m := by positivity
  have hi : 2*q*((m:ℝ)^(a+1)/(a+1)) = (1+η/(a+1))*(m:ℝ)^a*((m:ℝ)/h) := by
    dsimp [q]
    rw [Real.rpow_add_one' hm₀ hA.ne']
    field_simp <;> ring
  have hi' : 2*q*((m:ℝ)^(a+1)/(a+1)) ≤ (1+η/(a+1))*(m:ℝ)^a := by
    rw [hi]
    exact mul_le_of_le_one_right (by positivity) ((div_le_one hH).mpr hm)
  have hqW : q*totalMass h a = (a+1+η)/2*(totalMass h a/(h:ℝ)^(a+1))*(h:ℝ)^a := by
    dsimp [q]
    rw [Real.rpow_add_one hH.ne']
    field_simp <;> ring
  have hmPow := Real.rpow_le_rpow hm₀ hm (show 0 ≤ a by linarith)
  have hcalc : q*totalMass h a + 2*q*((m:ℝ)^(a+1)/(a+1)) + ((h:ℝ)^a-(m:ℝ)^a) ≤
      C h*(h:ℝ)^a := by
    rw [hqW]
    dsimp [C]
    nlinarith only [hi', mul_le_mul_of_nonneg_left hmPow (show 0 ≤ η/(a+1) by positivity)]
  have hcp := mul_le_mul_of_nonneg_right hlim.le (Real.rpow_nonneg hH.le a)
  have hd : (2*(h:ℝ))^a ≤ (d:ℝ)^a :=
    Real.rpow_le_rpow (by positivity) (by exact_mod_cast (show 2*h ≤ d by omega)) (by linarith)
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hH.le] at hd
  have H := startMean_long_bound (n := n) hh ha (show 2*h < d by omega) hq hpre
  change startMean h a n d ≤ q + (2*q*((m:ℝ)^(a+1)/(a+1)) +
    ((h:ℝ)^a-(m:ℝ)^a))/totalMass h a at H
  refine H.trans ((le_div_iff₀ hW).mpr ?_)
  rw [add_mul, div_mul_cancel₀ _ hW.ne']
  linarith only [hcalc, hcp, mul_le_mul_of_nonneg_left hd (show 0 ≤ 1+ε by linarith)]

end QRuler.Manuscript
