import RequestProject.ManuscriptBlocks

/-! # Weighted inventory of the manuscript block family -/

namespace QRuler.Manuscript

def lastGap (h : ℕ) := 2*h - h.sqrt - 1

theorem gapInterval_eq (h : ℕ) : gapInterval h = Finset.Ioc h (lastGap h) := by
  ext r
  rw [mem_gapInterval, Finset.mem_Ioc]
  unfold lastGap
  omega

theorem mem_gapInterval_last {h r : ℕ} :
    r ∈ gapInterval h ↔ h < r ∧ r ≤ lastGap h := by rw [gapInterval_eq, Finset.mem_Ioc]

private def byOuter (h : ℕ) : Triple h ≃ (Σ r : Gap h, ↥(Finset.Ico (h+1) r.val)) where
  toFun p := ⟨p.val.1, p.val.2.val, Finset.mem_Ico.mpr
    ⟨(mem_gapInterval.mp p.val.2.property).1, p.property⟩⟩
  invFun p := ⟨(p.1, ⟨p.2.val, by
    have := mem_gapInterval.mp p.1.property
    have := Finset.mem_Ico.mp p.2.property
    apply mem_gapInterval.mpr
    omega⟩), (Finset.mem_Ico.mp p.2.property).2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def byMiddle (h : ℕ) : Triple h ≃ (Σ s : Gap h, ↥(Finset.Ioc s.val (lastGap h))) where
  toFun p := ⟨p.val.2, p.val.1.val, Finset.mem_Ioc.mpr
    ⟨p.property, (mem_gapInterval_last.mp p.val.1.property).2⟩⟩
  invFun p := ⟨(⟨p.2.val, by
    have := (mem_gapInterval.mp p.1.property).1
    have := Finset.mem_Ioc.mp p.2.property
    apply mem_gapInterval_last.mpr
    omega⟩, p.1), (Finset.mem_Ioc.mp p.2.property).1⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem weighted_outer_sum {h : ℕ} (a : ℝ) (ha : 0 < a) (F : ℕ → ℝ) :
    ∑ p : Triple h, F p.val.1.val * mass a (.inr p) =
      ∑ r ∈ gapInterval h, F r * ((r-h-1 : ℕ) : ℝ)^a := by
  let summand (p : Σ r : Gap h, ↥(Finset.Ico (h+1) r.val)) :=
    F p.1.val * increment a (p.1.val-p.2.val-1)
  change ∑ p : Triple h, summand (byOuter h p) = _
  rw [(byOuter h).sum_comp, Fintype.sum_sigma]
  conv_rhs => rw [← Finset.sum_coe_sort]
  apply Finset.sum_congr rfl
  intro r _
  dsimp only [summand]
  rw [← Finset.mul_sum, Finset.sum_coe_sort (Finset.Ico (h+1) r.val)
    (fun s => increment a (r.val-s-1)), outer_triple_mass a ha]

theorem weighted_middle_sum {h : ℕ} (a : ℝ) (ha : 0 < a) (F : ℕ → ℝ) :
    ∑ p : Triple h, F p.val.2.val * mass a (.inr p) =
      ∑ s ∈ gapInterval h, F s * ((lastGap h-s : ℕ) : ℝ)^a := by
  let summand (p : Σ s : Gap h, ↥(Finset.Ioc s.val (lastGap h))) :=
    F p.1.val * increment a (p.2.val-p.1.val-1)
  change ∑ p : Triple h, summand (byMiddle h p) = _
  rw [(byMiddle h).sum_comp, Fintype.sum_sigma]
  conv_rhs => rw [← Finset.sum_coe_sort]
  apply Finset.sum_congr rfl
  intro s _
  dsimp only [summand]
  rw [← Finset.mul_sum, Finset.sum_coe_sort (Finset.Ioc s.val (lastGap h))
    (fun r => increment a (r-s.val-1)), middle_triple_mass a ha]

theorem totalMass_eq (h : ℕ) (a : ℝ) (ha : 0 < a) :
    totalMass h a = (∑ r ∈ gapInterval h, ((r:ℝ)^a - 2*((r:ℝ)-h)^a)) +
      ∑ r ∈ gapInterval h, ((r-h-1 : ℕ) : ℝ)^a := by
  unfold totalMass
  rw [Fintype.sum_sum_type]
  congr 1
  · exact Finset.sum_coe_sort (gapInterval h) (fun r => (r:ℝ)^a - 2*((r:ℝ)-h)^a)
  · simpa using weighted_outer_sum (h := h) a ha (fun _ => 1)

theorem weighted_length_eq (h : ℕ) (a : ℝ) (ha : 0 < a) :
    ∑ b : Block h, mass a b * (word b).length =
      (∑ r ∈ gapInterval h, ((r:ℝ)^a - 2*((r:ℝ)-h)^a)) +
      3 * ∑ r ∈ gapInterval h, ((r-h-1 : ℕ) : ℝ)^a := by
  rw [Fintype.sum_sum_type]
  congr 1
  · simpa [word, mass] using (Finset.sum_coe_sort (gapInterval h) (fun r =>
      (r:ℝ)^a - 2*((r:ℝ)-h)^a))
  · simpa [word, mul_comm, Finset.mul_sum] using weighted_outer_sum (h := h) a ha (fun _ => 3)

theorem weighted_diameter_eq (h : ℕ) (a : ℝ) (ha : 0 < a) :
    ∑ b : Block h, mass a b * (word b).sum =
      (∑ r ∈ gapInterval h, (r:ℝ) * ((r:ℝ)^a - 2*((r:ℝ)-h)^a)) +
      ((∑ r ∈ gapInterval h, (2*r:ℝ) * ((r-h-1 : ℕ) : ℝ)^a) +
       ∑ s ∈ gapInterval h, ((2*h-s : ℕ):ℝ) * ((lastGap h-s : ℕ):ℝ)^a) := by
  rw [Fintype.sum_sum_type]
  congr 1
  · simpa [word, mass, mul_comm] using Finset.sum_coe_sort (gapInterval h)
      (fun r => (r:ℝ) * ((r:ℝ)^a - 2*((r:ℝ)-h)^a))
  · rw [← weighted_outer_sum a ha (fun r => 2*(r:ℝ)),
        ← weighted_middle_sum a ha (fun s => ((2*h-s:ℕ):ℝ)), ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p _
    simp [word, Nat.cast_add]
    ring

/-- Exact split of the weighted inventory into outer and middle letters. -/
theorem weighted_letter_eq (h : ℕ) (a : ℝ) (ha : 0 < a) (d : ℕ) :
    ∑ b : Block h, mass a b * ((word b).count d : ℝ) =
      (∑ r ∈ gapInterval h, if d = r then
        (r:ℝ)^a - 2*((r:ℝ)-h)^a + 2*((r-h-1:ℕ):ℝ)^a else 0) +
      ∑ s ∈ gapInterval h, if d = 2*h-s then ((lastGap h-s:ℕ):ℝ)^a else 0 := by
  rw [Fintype.sum_sum_type]
  have hs : ∑ r : Gap h, mass a (.inl r) * ((word (.inl r)).count d : ℝ) =
      ∑ r ∈ gapInterval h, if d = r then (r:ℝ)^a - 2*((r:ℝ)-h)^a else 0 := by
    conv_rhs => rw [← Finset.sum_coe_sort]
    apply Finset.sum_congr rfl
    intro r _
    have hcomm : r.val = d ↔ d = r.val := eq_comm
    simp only [word, mass, List.count_cons, List.count_nil, beq_iff_eq, hcomm]
    split_ifs <;> norm_num
  rw [hs]
  let outer (r : ℕ) : ℝ := if d = r then 2 else 0
  let middle (s : ℕ) : ℝ := if d = 2*h-s then 1 else 0
  have ht : ∑ p : Triple h, mass a (.inr p) * ((word (.inr p)).count d : ℝ) =
      (∑ p : Triple h, outer p.val.1.val * mass a (.inr p)) +
      ∑ p : Triple h, middle p.val.2.val * mass a (.inr p) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p _
    have hr : p.val.1.val = d ↔ d = p.val.1.val := eq_comm
    have hm : 2*h-p.val.2.val = d ↔ d = 2*h-p.val.2.val := eq_comm
    simp only [word, outer, middle, List.count_cons, List.count_nil, beq_iff_eq, hr, hm]
    split_ifs <;> push_cast <;> ring
  rw [ht, weighted_outer_sum a ha outer, weighted_middle_sum a ha middle, ← add_assoc,
    ← Finset.sum_add_distrib]
  congr 1
  · apply Finset.sum_congr rfl
    intro r _
    by_cases hr : d = r <;> simp [outer, hr]
  · apply Finset.sum_congr rfl
    intro r _
    by_cases hr : d = 2*h-r <;> simp [middle, hr]

theorem weighted_letter_le {h : ℕ} {a : ℝ} (ha : 1 ≤ a) (d : ℕ) :
    ∑ b : Block h, mass a b * ((word b).count d : ℝ) ≤ (d:ℝ)^a := by
  rw [weighted_letter_eq h a (by linarith)]
  let middle (s : ℕ) := if d = 2*h-s then ((lastGap h-s:ℕ):ℝ)^a else 0
  have hu : lastGap h ≤ 2*h := by unfold lastGap; omega
  have ho (r : ℕ) (hr : h < r) :
      (r:ℝ)^a - 2*((r:ℝ)-h)^a + 2*((r-h-1:ℕ):ℝ)^a ≤ (r:ℝ)^a := by
    have hb : ((r-h-1:ℕ):ℝ) ≤ (r:ℝ)-h := by
      rw [← Nat.cast_sub hr.le]
      exact_mod_cast (Nat.sub_le (r-h) 1)
    linarith [Real.rpow_le_rpow (by positivity) hb (show 0 ≤ a by linarith)]
  by_cases hd : h < d
  · have hm : ∑ s ∈ gapInterval h, middle s = 0 := by
      apply Finset.sum_eq_zero
      intro s hs
      have hlow := (mem_gapInterval.mp hs).1
      dsimp [middle]
      rw [if_neg (by omega)]
    change _ + (∑ s ∈ gapInterval h, middle s) ≤ _
    rw [hm, add_zero]
    by_cases he : d ∈ gapInterval h
    · rw [Finset.sum_eq_single_of_mem d he (fun s _ hne => if_neg (Ne.symm hne))]
      simpa using ho d hd
    · have hz : (∑ r ∈ gapInterval h, if d = r then
          (r:ℝ)^a - 2*((r:ℝ)-h)^a + 2*((r-h-1:ℕ):ℝ)^a else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro r hr
        exact if_neg (fun e : d = r => he (e.symm ▸ hr))
      rw [hz]
      positivity
  · have hout : (∑ r ∈ gapInterval h, if d = r then
        (r:ℝ)^a - 2*((r:ℝ)-h)^a + 2*((r-h-1:ℕ):ℝ)^a else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro r hr
      have := (mem_gapInterval.mp hr).1
      rw [if_neg (by omega)]
    rw [hout, zero_add]
    change (∑ s ∈ gapInterval h, middle s) ≤ _
    have hsingle (s : ℕ) (hs : s ∈ gapInterval h) (hne : s ≠ 2*h-d) : middle s = 0 := by
      have hsmall := (mem_gapInterval.mp hs).2
      dsimp [middle]
      rw [if_neg (by omega)]
    by_cases he : 2*h-d ∈ gapInterval h
    · rw [Finset.sum_eq_single_of_mem _ he hsingle]
      dsimp [middle]
      split_ifs
      · have hb : lastGap h-(2*h-d) ≤ d := by omega
        exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast hb) (by linarith)
      · positivity
    · rw [Finset.sum_eq_zero (fun s hs => hsingle s hs (fun e => he (e ▸ hs)))]
      positivity

end QRuler.Manuscript
