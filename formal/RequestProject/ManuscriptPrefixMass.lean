import RequestProject.ManuscriptInventory
import RequestProject.ManuscriptSampling
import RequestProject.ManuscriptPrefix
import RequestProject.RealExponentAnalytic

/-! # One-draw prefix masses -/

open GeneralA
namespace QRuler.Manuscript

noncomputable def prefixMass (h : ℕ) (a : ℝ) (t : ℕ) : ℝ :=
  ∑ b : Block h, mass a b * (prefWC (word b) t : ℝ)

noncomputable def tailMass (h : ℕ) (a : ℝ) (t : ℕ) : ℝ :=
  ∑ b : Block h, if t-h ≤ (word b).sum then mass a b else 0

theorem prefWC_single {h : ℕ} (r : Gap h) (t : ℕ) :
    prefWC (word (.inl r)) t = if t = r.val then 1 else 0 := by
  simp [prefWC, word, psum, Finset.filter_singleton, eq_comm]
  split_ifs <;> simp

theorem prefWC_triple {h : ℕ} (p : Triple h) (t : ℕ) :
    prefWC (word (.inr p)) t =
      (if t = p.val.1.val then 1 else 0) +
      (if t = 2*h + (p.val.1.val-p.val.2.val) then 1 else 0) +
      (if t = (word (.inr p)).sum then 1 else 0) := by
  have hset : Finset.Icc (1:ℕ) 3 = {1,2,3} := by decide
  have h₁ := (mem_gapInterval.mp p.val.2.property).2
  have h₂ := p.property
  rw [prefWC, Finset.card_filter, show (word (.inr p)).length = 3 by rfl, hset]
  rw [Finset.sum_insert (by decide : (1:ℕ) ∉ {2,3}),
    Finset.sum_insert (by decide : (2:ℕ) ∉ {3}), Finset.sum_singleton]
  have he : p.val.1.val + (2*h-p.val.2.val) = 2*h+(p.val.1.val-p.val.2.val) := by omega
  have hm : psum (word (.inr p)) 2 = (2*h+(p.val.1.val-p.val.2.val):ℕ) := by
    change ((p.val.1.val+(2*h-p.val.2.val):ℕ):ℤ) = _
    rw [he]
  have ha : psum (word (.inr p)) 1 = (p.val.1.val:ℤ) := rfl
  have hb : psum (word (.inr p)) 3 = ((word (.inr p)).sum:ℤ) := by
    simp [psum, word, Nat.cast_add]
  rw [ha, hm, hb]
  simp only [Int.natCast_inj]
  split_ifs <;> omega

private theorem triple_weight_gt {h : ℕ} (p : Triple h) :
    3*h < (word (.inr p)).sum := by
  have r := (mem_gapInterval.mp p.val.1.property).1
  have : 2*h < p.val.1.val + (2*h-p.val.2.val) := triple_adjacent_gt p
  simp [word]
  omega

theorem tailMass_eq_of_le_two {h t : ℕ} {a : ℝ} (ht : t ≤ 2*h) :
    tailMass h a t = totalMass h a := by
  apply Finset.sum_congr rfl
  intro b _
  have hw := (word_weight_bounds b).1
  rw [if_pos (by omega)]

theorem tailMass_ge_triples_of_le_four {h t : ℕ} {a : ℝ} (ha : 1 ≤ a) (ht : t ≤ 4*h) :
    (∑ p : Triple h, mass a (.inr p)) ≤ tailMass h a t := by
  unfold tailMass
  rw [Fintype.sum_sum_type]
  have he : ∑ p : Triple h, (if t-h ≤ (word (.inr p)).sum then mass a (.inr p) else 0) =
      ∑ p : Triple h, mass a (.inr p) := by
    apply Finset.sum_congr rfl
    intro p _
    have := triple_weight_gt p
    rw [if_pos (by omega)]
  rw [he, le_add_iff_nonneg_left]
  exact Finset.sum_nonneg (fun _ _ => by split_ifs; exacts [mass_nonneg ha _, le_rfl])

/-- When the target is at most `2h`, only first gaps can be prefixes. -/
theorem prefixMass_le_first {h t : ℕ} {a : ℝ} (ha : 1 ≤ a) (ht : t ≤ 2*h) :
    prefixMass h a t ≤ (2^a-1)*(h:ℝ)^a := by
  unfold prefixMass
  rw [Fintype.sum_sum_type]
  have hsing : (∑ r : Gap h, mass a (.inl r) * (prefWC (word (.inl r)) t : ℝ)) =
      ∑ r ∈ gapInterval h, if t = r then (r:ℝ)^a - 2*((r:ℝ)-h)^a else 0 := by
    conv_rhs => rw [← Finset.sum_coe_sort]
    apply Finset.sum_congr rfl
    intro r _
    rw [prefWC_single]
    split_ifs <;> simp [mass]
  rw [hsing]
  let F (r : ℕ) : ℝ := if t = r then 1 else 0
  have htrip : (∑ p : Triple h, mass a (.inr p) * (prefWC (word (.inr p)) t : ℝ)) =
      ∑ p : Triple h, F p.val.1.val * mass a (.inr p) := by
    apply Finset.sum_congr rfl
    intro p _
    have w := triple_weight_gt p
    have hr := p.property
    rw [prefWC_triple, if_neg (show t ≠ 2*h+(p.val.1.val-p.val.2.val) by omega),
      if_neg (show t ≠ (word (.inr p)).sum by omega)]
    by_cases he : t = p.val.1.val <;> simp [F, he]
  rw [htrip, weighted_outer_sum a (by linarith) F, ← Finset.sum_add_distrib]
  by_cases hm : t ∈ gapInterval h
  · rw [Finset.sum_eq_single_of_mem t hm (fun r _ hr => by simp [F, Ne.symm hr])]
    have hr := (mem_gapInterval.mp hm).1
    have hr' : (h:ℝ) ≤ t := by exact_mod_cast hr.le
    have hle : ((t-h-1:ℕ):ℝ) ≤ (t:ℝ)-h := by
      rw [← Nat.cast_sub hr.le]
      exact_mod_cast Nat.sub_le (t-h) 1
    have htt : (t:ℝ) ≤ 2*h := by exact_mod_cast ht
    have hh : (h:ℝ) ∈ Set.Ici 0 := Set.mem_Ici.mpr (Nat.cast_nonneg h)
    have hw := rpow_difference_mono (a := a) (w := h) ha (Nat.cast_nonneg h)
      (Set.mem_Ici.mpr (sub_nonneg.mpr hr')) hh (by linarith)
    have hstep := Real.rpow_le_rpow (by positivity) hle (show 0 ≤ a by linarith)
    have htop : ((h:ℝ)+h)^a = 2^a*(h:ℝ)^a := by
      rw [show (h:ℝ)+h = 2*h by ring, Real.mul_rpow (by norm_num) (by positivity)]
    dsimp only at hw
    rw [htop, sub_add_cancel] at hw
    simp [F]
    nlinarith
  · rw [Finset.sum_eq_zero (fun r hr => by
      have he : t ≠ r := fun he => hm (he.symm ▸ hr)
      simp [F, he])]
    exact mul_nonneg (sub_nonneg.mpr (Real.one_le_rpow (by norm_num) (by linarith))) (by positivity)

private def triplesAtOffset (h k : ℕ) : Finset (Triple h) :=
  Finset.univ.filter fun p => k = p.val.1.val-p.val.2.val

private theorem triplesAtOffset_card_le (h k : ℕ) :
    (triplesAtOffset h k).card ≤ h-k := by
  have hi : (triplesAtOffset h k).card ≤ (Finset.Ioc h (2*h-k)).card := by
    apply Finset.card_le_card_of_injOn (fun p : Triple h => p.val.2.val)
    · intro p hp
      have he := (Finset.mem_filter.mp hp).2
      have hr := mem_gapInterval.mp p.val.1.property
      have hs := mem_gapInterval.mp p.val.2.property
      have hp' := p.property
      exact Finset.mem_Ioc.mpr ⟨hs.1, by omega⟩
    · intro p hp q hq he
      have hp' := (Finset.mem_filter.mp hp).2
      have hq' := (Finset.mem_filter.mp hq).2
      have hp0 := p.property
      have hq0 := q.property
      apply Subtype.ext
      exact Prod.ext (Subtype.ext (by dsimp at he; omega)) (Subtype.ext he)
  simpa [Nat.card_Ioc, show 2*h-k-h = h-k by omega] using hi

/-- At distance `2h+k` the only possible within-block prefix is a triple's
first two gaps. Its mass is bounded by the number of possible middle gaps. -/
theorem prefixMass_pair_le {h k : ℕ} {a : ℝ} (ha : 1 ≤ a) (hk : 0 < k) (hk' : k ≤ h) :
    prefixMass h a (2*h+k) ≤ ((h-k:ℕ):ℝ) * increment a (k-1) := by
  unfold prefixMass
  rw [Fintype.sum_sum_type]
  have hsingle : (∑ r : Gap h, mass a (.inl r) * (prefWC (word (.inl r)) ((2*h+k:ℕ):ℤ) : ℝ)) = 0 := by
    apply Finset.sum_eq_zero
    intro r _
    have := (mem_gapInterval.mp r.property).2
    rw [prefWC_single, if_neg (by omega)]
    simp
  rw [hsingle, zero_add]
  have htrip : (∑ p : Triple h, mass a (.inr p) *
      (prefWC (word (.inr p)) ((2*h+k:ℕ):ℤ) : ℝ)) = (triplesAtOffset h k).card * increment a (k-1) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const, triplesAtOffset, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro p _
    have hr := (mem_gapInterval.mp p.val.1.property).2
    have hw := triple_weight_gt p
    rw [prefWC_triple, if_neg (show 2*h+k ≠ p.val.1.val by omega),
      if_neg (show 2*h+k ≠ (word (.inr p)).sum by omega)]
    by_cases he : k = p.val.1.val-p.val.2.val
    · simp [mass, he]
    · simp [he]
  rw [htrip]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (triplesAtOffset_card_le h k))
    (increment_nonneg (by linarith) _)

/-- The uniform numerator estimate for the manuscript's second prefix range. -/
theorem prefixMass_pair_scaled_le {h k : ℕ} {a : ℝ} (ha : 1 ≤ a)
    (hk : 0 < k) (hk' : k < h) :
    prefixMass h a (2*h+k) ≤
      (1/2 + (a+1)*(((h-k:ℕ):ℝ)/h)^2/4)*(h:ℝ)^a := by
  have h₀ : (0:ℝ) < h := by exact_mod_cast Nat.zero_lt_of_lt hk'
  have hk₁ : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hk₂ : (k:ℝ) < h := by exact_mod_cast hk'
  let u : ℝ := ((h-k:ℕ):ℝ)/h
  have hu : 0 < u := by dsimp [u]; exact div_pos (Nat.cast_pos.mpr (by omega)) h₀
  have hu' : u < 1 := by dsimp [u]; rw [div_lt_one h₀, Nat.cast_sub hk'.le]; linarith
  have he₁ : (h-k:ℕ) = u*h := by dsimp [u]; field_simp
  have he₂ : (k:ℝ) = (1-u)*h := by
    have hs := Nat.cast_sub (R := ℝ) hk'.le
    rw [he₁] at hs
    nlinarith
  have hi : increment a (k-1) ≤ a*(k:ℝ)^(a-1) := by
    have hh : ((k-1:ℕ):ℝ)+1 = (k:ℝ) := by rw [Nat.cast_sub hk]; norm_num
    unfold increment
    rw [hh, Nat.cast_sub hk, Nat.cast_one]
    exact rpow_unit_difference_le ha hk₁
  calc
    _ ≤ ((h-k:ℕ):ℝ) * increment a (k-1) := prefixMass_pair_le ha hk hk'.le
    _ ≤ ((h-k:ℕ):ℝ) * (a*(k:ℝ)^(a-1)) := mul_le_mul_of_nonneg_left hi (by positivity)
    _ = (a*u*(1-u)^(a-1))*(h:ℝ)^a := by
      conv_lhs => rw [he₁, he₂, Real.mul_rpow (by linarith) h₀.le]
      rw [show (h:ℝ)^a = (h:ℝ)^(a-1)*h by rw [← Real.rpow_add_one h₀.ne']; congr 1; ring]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (prefix_weight_inequality ha hu hu') (by positivity)

private theorem triple_weight_eq {h : ℕ} (p : Triple h) :
    (word (.inr p)).sum = 2*h + p.val.1.val + (p.val.1.val-p.val.2.val) := by
  have := (mem_gapInterval.mp p.val.2.property).2
  have := p.property
  simp [word]
  omega

/-- The full-triple prefix mass telescopes after reindexing by the offset. -/
theorem prefixMass_full_le {h t : ℕ} {a : ℝ} (ha : 1 ≤ a) (h₁ : 3*h < t) (h₂ : t ≤ 5*h) :
    prefixMass h a t ≤ (((t-3*h)/2:ℕ):ℝ)^a - ((t-4*h:ℕ):ℝ)^a := by
  let fiber := Finset.univ.filter (fun p : Triple h => (word (.inr p)).sum = t)
  let f (p : Triple h) := p.val.1.val-p.val.2.val-1
  have hzero : (∑ r : Gap h, mass a (.inl r) * (prefWC (word (.inl r)) t : ℝ)) = 0 := by
    apply Finset.sum_eq_zero
    intro r _
    have := (mem_gapInterval.mp r.property).2
    rw [prefWC_single, if_neg (by omega)]
    simp
  have hpre : prefixMass h a t = ∑ p ∈ fiber, increment a (f p) := by
    rw [prefixMass, Fintype.sum_sum_type, hzero, zero_add]
    unfold fiber
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro p _
    have hr := (mem_gapInterval.mp p.val.1.property).2
    have hs := (mem_gapInterval.mp p.val.2.property).1
    have hk := p.property
    rw [prefWC_triple, if_neg (show t ≠ p.val.1.val by omega),
      if_neg (show t ≠ 2*h+(p.val.1.val-p.val.2.val) by omega)]
    by_cases hw : (word (.inr p)).sum = t
    · simp [mass, f, hw]
    · simp [hw, Ne.symm hw]
  have he (p : Triple h) (hp : p ∈ fiber) :
      2*h + p.val.1.val + (p.val.1.val-p.val.2.val) = t := by
    rw [← triple_weight_eq p]
    exact (Finset.mem_filter.mp hp).2
  have hinj : Set.InjOn f ↑fiber := by
    intro p hp q hq ht
    have hpw := he p hp
    have hqw := he q hq
    have hp' := p.property
    have hq' := q.property
    dsimp only [f] at ht
    apply Subtype.ext
    exact Prod.ext (Subtype.ext (by omega)) (Subtype.ext (by omega))
  have hsub : fiber.image f ⊆ Finset.Ico (t-4*h) ((t-3*h)/2) := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    have hpw := he p hp
    have hp' := p.property
    have hr := (mem_gapInterval.mp p.val.1.property).2
    have hs := (mem_gapInterval.mp p.val.2.property).1
    apply Finset.mem_Ico.mpr
    dsimp only [f]
    omega
  have hira : t-4*h ≤ (t-3*h)/2 := by omega
  rw [hpre, ← Finset.sum_image hinj]
  calc
    _ ≤ ∑ x ∈ Finset.Ico (t-4*h) ((t-3*h)/2), increment a x :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => increment_nonneg (by linarith) x)
    _ = _ := by rw [Finset.sum_Ico_eq_sub _ hira, sum_increment a (by linarith),
      sum_increment a (by linarith)]

private theorem singleton_mass_lower {h : ℕ} (r : Gap h) {a : ℝ} (ha : 1 ≤ a) :
    (h:ℝ)^(a-1)*(2*h-r.val) ≤ mass a (.inl r) := by
  have hr := mem_gapInterval.mp r.property
  have hlo : (h:ℝ) ≤ r.val := by exact_mod_cast hr.1.le
  have hhi : (r.val:ℝ) ≤ 2*h := by exact_mod_cast (show r.val ≤ 2*h by omega)
  have hx : 0 ≤ (r.val:ℝ)-h := sub_nonneg.mpr hlo
  have h₁ := Real.add_rpow_le_rpow_add (Nat.cast_nonneg h) hx ha
  rw [show (h:ℝ)+(r.val-h) = r.val by ring] at h₁
  have h₂ := Real.rpow_le_rpow hx (show (r.val:ℝ)-h ≤ h by linarith) (show 0 ≤ a-1 by linarith)
  have h₃ := mul_le_mul_of_nonneg_right h₂ hx
  rw [← Real.rpow_add_one' hx (by linarith : a-1+1 ≠ 0), sub_add_cancel] at h₃
  have h₄ := Real.rpow_add_one' (x := (h:ℝ)) (Nat.cast_nonneg h) (show a-1+1 ≠ 0 by linarith)
  rw [sub_add_cancel] at h₄
  dsimp [mass]
  nlinarith

private theorem sum_triangle_ge (lo hi : ℕ) :
    ((hi:ℝ)^2-(lo:ℝ)^2)/2 ≤ ∑ j ∈ Finset.Icc lo hi, (j:ℝ) := by
  by_cases hlo : lo ≤ hi
  · have hsum (n : ℕ) : ∑ j ∈ Finset.range n, (j:ℝ) = (n:ℝ)*((n:ℝ)-1)/2 := by
      cases n with
      | zero => simp
      | succ n =>
        have H₀ : (∑ j ∈ Finset.range (n+1), j)*2 = (n+1)*n := by
          simpa using Finset.sum_range_id_mul_two (n+1)
        have H : (∑ j ∈ Finset.range (n+1), (j:ℝ))*2 = ((n+1:ℕ):ℝ)*(n:ℝ) := by
          have H' := congrArg (fun m : ℕ => (m:ℝ)) H₀
          push_cast at H'
          push_cast
          exact H'
        push_cast at *
        nlinarith
    rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sub _ (by omega), hsum, hsum]
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) lo, Nat.cast_nonneg (α := ℝ) hi]
  · have hl : (hi:ℝ) ≤ lo := by exact_mod_cast (by omega : hi ≤ lo)
    have hm := sq_le_sq' ((neg_nonpos.mpr (Nat.cast_nonneg lo)).trans (Nat.cast_nonneg hi)) hl
    exact (by linarith : ((hi:ℝ)^2-(lo:ℝ)^2)/2 ≤ 0).trans (Finset.sum_nonneg fun _ _ => by positivity)

/-- The second prefix range retains every triple and a triangular layer of
singletons, with the removed top strip accounted for by its exact width. -/
theorem tailMass_pair_ge {h k : ℕ} {a : ℝ} (ha : 1 ≤ a) (hk : 0 < k) (hk' : k ≤ h) :
    (∑ p : Triple h, mass a (.inr p)) +
        (h:ℝ)^(a-1)*((((h-k:ℕ):ℝ)^2-(((2*h-lastGap h:ℕ):ℝ)^2))/2)
      ≤ tailMass h a (2*h+k) := by
  let lo := 2*h-lastGap h
  let kept := (gapInterval h).filter (fun r => h+k ≤ r)
  have hlast : lastGap h ≤ 2*h := by unfold lastGap; omega
  have hrw : ∑ r ∈ kept, ((2*h-r:ℕ):ℝ) = ∑ j ∈ Finset.Icc lo (h-k), (j:ℝ) := by
    apply Finset.sum_bij (fun r _ => 2*h-r)
    · intro r hr
      obtain ⟨hmem, hthr⟩ := Finset.mem_filter.mp hr
      have hh := (mem_gapInterval_last.mp hmem).2
      apply Finset.mem_Icc.mpr
      dsimp [lo]
      omega
    · intro r hr s hs he
      have hr' := (mem_gapInterval_last.mp (Finset.mem_filter.mp hr).1).2
      have hs' := (mem_gapInterval_last.mp (Finset.mem_filter.mp hs).1).2
      omega
    · intro j hj
      have hj' := Finset.mem_Icc.mp hj
      dsimp [lo] at hj'
      exact ⟨2*h-j, Finset.mem_filter.mpr
        ⟨mem_gapInterval_last.mpr ⟨by omega, by omega⟩, by omega⟩, by omega⟩
    · intros; rfl
  have hl : (h:ℝ)^(a-1)*(∑ j ∈ Finset.Icc lo (h-k), (j:ℝ)) ≤
      ∑ r : Gap h, if (2*h+k)-h ≤ (word (.inl r)).sum then mass a (.inl r) else 0 := by
    rw [← hrw, Finset.mul_sum]
    change _ ≤ ∑ r : Gap h, if (2*h+k)-h ≤ r.val then
      (r.val:ℝ)^a - 2*((r.val:ℝ)-h)^a else 0
    rw [Finset.sum_coe_sort (gapInterval h) (fun r => if (2*h+k)-h ≤ r then
      (r:ℝ)^a - 2*((r:ℝ)-h)^a else 0)]
    dsimp [kept]
    rw [Finset.sum_filter]
    apply Finset.sum_le_sum
    intro r hr
    have hh := (mem_gapInterval_last.mp hr).2
    have he : 2*h+k-h = h+k := by omega
    rw [he]
    split_ifs
    · rw [Nat.cast_sub (hlast.trans' hh)]
      push_cast
      exact singleton_mass_lower ⟨r, hr⟩ ha
    · exact le_rfl
  have ht : ∑ p : Triple h, (if (2*h+k)-h ≤ (word (.inr p)).sum then mass a (.inr p) else 0) =
      ∑ p : Triple h, mass a (.inr p) := by
    apply Finset.sum_congr rfl
    intro p _
    have := triple_weight_gt p
    rw [if_pos (by omega)]
  unfold tailMass
  rw [Fintype.sum_sum_type, ht, add_comm]
  exact add_le_add ((mul_le_mul_of_nonneg_left (sum_triangle_ge lo (h-k)) (by positivity)).trans hl) le_rfl

private theorem summation_by_parts (a : ℝ) (ha : 0 < a) (C : ℝ) (n : ℕ) :
    (∑ j ∈ Finset.range n, (C-2*(j:ℝ)) * increment a j) =
      2 * (∑ j ∈ Finset.range n, (j:ℝ)^a) + (C+2-2*(n:ℝ))*(n:ℝ)^a := by
  induction n with
  | zero => simp [Real.zero_rpow ha.ne']
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
    simp only [increment, Nat.cast_succ]
    ring

private theorem range_power_le (a : ℝ) (ha : 0 < a) (n : ℕ) :
    (∑ j ∈ Finset.range n, (j:ℝ)^a) + (n:ℝ)^a = SigR a n := by
  induction n with
  | zero => simp [SigR, Real.zero_rpow ha.ne']
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    exact (Finset.sum_Icc_succ_top (by omega : 1 ≤ n+1) (fun k : ℕ => (k:ℝ)^a)).symm

/-- At the largest prefix targets, the omitted triples form a triangular
region in the outer-index and offset coordinates. -/
theorem missing_triple_mass_le {h x : ℕ} {a : ℝ} (ha : 1 ≤ a) (hh : 2 ≤ h) (hx : x ≤ h) :
    (∑ p : Triple h, if (word (.inr p)).sum < 3*h+x then mass a (.inr p) else 0) ≤
      ((x:ℝ)/2)^(a+1)*2/(a+1) + 2*(h:ℝ)^a := by
  let F := Finset.univ.filter (fun p : Triple h => (word (.inr p)).sum < 3*h+x)
  let e (p : Triple h) : ℕ × ℕ := (p.val.1.val-p.val.2.val-1, p.val.1.val-h)
  let C (j : ℕ) := Finset.Ioc (j+1) (x-(j+1))
  let R := (Finset.range (x/2)).sigma C
  let f (p : Triple h) : Σ _ : ℕ, ℕ := ⟨(e p).1, (e p).2⟩
  have hi : Set.InjOn f ↑F := by
    intro p hp q hq he
    have hr := (mem_gapInterval.mp p.val.1.property).1
    have hs := (mem_gapInterval.mp q.val.1.property).1
    have hp' := p.property
    have hq' := q.property
    have h₁ := congrArg Sigma.fst he
    have h₂ := congrArg (fun z : Σ _ : ℕ, ℕ => z.2) he
    dsimp [f, e] at h₁ h₂
    exact Subtype.ext (Prod.ext (Subtype.ext (by omega)) (Subtype.ext (by omega)))
  have hsub : F.image f ⊆ R := by
    intro y hy
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hy
    have hpw := (Finset.mem_filter.mp hp).2
    rw [triple_weight_eq p] at hpw
    have hs := (mem_gapInterval.mp p.val.2.property).1
    have hr := p.property
    apply Finset.mem_sigma.mpr
    simp only [f, e, Finset.mem_range, C, Finset.mem_Ioc]
    omega
  have hm : (∑ p : Triple h, if (word (.inr p)).sum < 3*h+x then mass a (.inr p) else 0) ≤
      ∑ j ∈ Finset.range (x/2), ((x:ℝ)-2-2*(j:ℝ))*increment a j := by
    rw [← Finset.sum_filter]
    change ∑ p ∈ F, increment a (f p).1 ≤ _
    rw [← Finset.sum_image (f := fun y : Σ _ : ℕ, ℕ => increment a y.1) hi]
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun p _ _ => increment_nonneg (by linarith) p.1)).trans_eq ?_
    unfold R
    rw [Finset.sum_sigma]
    apply Finset.sum_congr rfl
    intro j hj
    have hj' := Finset.mem_range.mp hj
    simp only [C, Finset.sum_const, nsmul_eq_mul, Nat.card_Ioc]
    have he : ((x-(j+1)-(j+1):ℕ):ℝ) = (x:ℝ)-2-2*(j:ℝ) := by
      rw [Nat.cast_sub (by omega : j+1 ≤ x-(j+1)), Nat.cast_sub (by omega : j+1 ≤ x)]
      push_cast
      ring
    rw [he]
  have hl : ∑ j ∈ Finset.range (x/2), ((x:ℝ)-2-2*(j:ℝ))*increment a j ≤ 2*SigR a (x/2) := by
    rw [summation_by_parts a (by linarith), ← range_power_le a (by linarith)]
    have H : (x:ℝ)-2*((x/2:ℕ):ℝ) ≤ 2 := by
      have : x ≤ 2*(x/2)+2 := by omega
      have := Nat.cast_le (α := ℝ).mpr this
      push_cast at this
      linarith
    nlinarith [mul_le_mul_of_nonneg_right H (Real.rpow_nonneg (Nat.cast_nonneg (x/2)) a)]
  have hp : ((x/2:ℕ):ℝ) ≤ (x:ℝ)/2 := by
    have H : 2*(x/2) ≤ x := by omega
    have H' : (↑(2*(x/2 : ℕ):ℕ):ℝ) ≤ x := by exact_mod_cast H
    push_cast at H'
    linarith
  have hstep := rpow_unit_difference_le (a := a+1) (x := (x:ℝ)/2+1) (by linarith)
    (by linarith [Nat.cast_nonneg (α := ℝ) x])
  rw [add_sub_cancel_right, add_sub_cancel_right] at hstep
  have hsmall : (x:ℝ)/2+1 ≤ h := by
    have : (x:ℝ) ≤ h := by exact_mod_cast hx
    have : (2:ℝ) ≤ h := by exact_mod_cast hh
    linarith
  have hbound := Real.rpow_le_rpow (by positivity)
    (show ((x/2:ℕ):ℝ)+1 ≤ (x:ℝ)/2+1 by linarith) (show 0 ≤ a+1 by linarith)
  have hlift := Real.rpow_le_rpow (by positivity) hsmall (show 0 ≤ a by linarith)
  have hs := SigR_le a (by linarith) (x/2)
  have hcoef : (0:ℝ) < a+1 := by linarith
  refine hm.trans (hl.trans ?_)
  rw [le_div_iff₀ hcoef] at hs
  apply le_of_mul_le_mul_right _ hcoef
  rw [add_mul, div_mul_cancel₀ _ hcoef.ne']
  nlinarith [mul_le_mul_of_nonneg_left hlift hcoef.le]

theorem tailMass_full_ge {h t : ℕ} {a : ℝ} (ha : 1 ≤ a) (hh : 2 ≤ h) (ht : t ≤ 5*h) :
    (∑ p : Triple h, mass a (.inr p)) - (((t-4*h:ℕ):ℝ)/2)^(a+1)*2/(a+1) -
        2*(h:ℝ)^a ≤ tailMass h a t := by
  let x := t-4*h
  have hx : x ≤ h := by dsimp [x]; omega
  have hcmp : (∑ p : Triple h, (if (word (.inr p)).sum < t-h then mass a (.inr p) else 0)) ≤
      ∑ p : Triple h, if (word (.inr p)).sum < 3*h+x then mass a (.inr p) else 0 := by
    apply Finset.sum_le_sum
    intro p _
    split_ifs <;> try exact le_rfl
    · dsimp [x] at *
      omega
    · exact mass_nonneg ha _
  have htriple := hcmp.trans (missing_triple_mass_le ha hh hx)
  unfold tailMass
  rw [Fintype.sum_sum_type]
  have hsplit : (∑ p : Triple h, if t-h ≤ (word (.inr p)).sum then mass a (.inr p) else 0) =
      (∑ p : Triple h, mass a (.inr p)) -
      ∑ p : Triple h, if (word (.inr p)).sum < t-h then mass a (.inr p) else 0 := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro p _
    simp only [← not_le]
    by_cases hp : t-h ≤ (word (.inr p)).sum <;> simp [hp]
  rw [hsplit]
  have hsing : 0 ≤ ∑ r : Gap h, if t-h ≤ (word (.inl r)).sum then mass a (.inl r) else 0 :=
    Finset.sum_nonneg fun r _ => by split_ifs; exacts [mass_nonneg ha _, le_rfl]
  dsimp [x] at htriple
  linarith

theorem prefixMass_full_scaled_le {h t : ℕ} {a : ℝ} (ha : 1 ≤ a) (h₁ : 3*h < t) (h₂ : t ≤ 5*h) :
    prefixMass h a t ≤ (1 - ((((t-4*h:ℕ):ℝ)/h)^(a+1))/(2:ℝ)^a)*(h:ℝ)^a/2 := by
  let x : ℝ := (t-4*h:ℕ)
  have hx : 0 ≤ x := Nat.cast_nonneg _
  have hxh : x ≤ h := by dsimp [x]; exact_mod_cast (show t-4*h ≤ h by omega)
  have hh : (0:ℝ) < h := by exact_mod_cast (show 0 < h by omega)
  have hb : (((t-3*h)/2:ℕ):ℝ) ≤ ((h:ℝ)+x)/2 := by
    have H : 2*((t-3*h)/2) ≤ h+(t-4*h) := by omega
    have H' := Nat.cast_le (α := ℝ).mpr H
    dsimp [x]
    push_cast at H'
    linarith
  have hj := (convexOn_rpow ha).2
    (show (h:ℝ) ∈ Set.Ici 0 from hh.le) (show x ∈ Set.Ici 0 from hx)
    (show 0 ≤ (1/2:ℝ) by norm_num) (show 0 ≤ (1/2:ℝ) by norm_num) (by norm_num)
  have hj' : (((h:ℝ)+x)/2)^a ≤ ((h:ℝ)^a+x^a)/2 := by
    have he : (1/2:ℝ) • (h:ℝ) + (1/2:ℝ) • x = ((h:ℝ)+x)/2 := by simp only [smul_eq_mul]; ring
    rw [he] at hj
    simp only [smul_eq_mul] at hj
    linarith
  have hpow := Real.rpow_le_rpow (by positivity) hb (show 0 ≤ a by linarith)
  have hv : 0 ≤ x/(h:ℝ) := by positivity
  have hv₁ : x/(h:ℝ) ≤ 1 := (div_le_one hh).mpr hxh
  have hrem : (x/(h:ℝ))^(a+1)/(2:ℝ)^a ≤ (x/(h:ℝ))^a := by
    rw [Real.rpow_add_one' hv (by linarith : a+1 ≠ 0)]
    apply (div_le_iff₀ (by positivity)).mpr
    exact mul_le_mul_of_nonneg_left (hv₁.trans (Real.one_le_rpow (by norm_num) (by linarith))) (by positivity)
  have hele : (x/(h:ℝ))^a*(h:ℝ)^a = x^a := by
    rw [Real.div_rpow hx hh.le, div_mul_cancel₀ _ (by positivity)]
  have hr := mul_le_mul_of_nonneg_right hrem (Real.rpow_nonneg hh.le a)
  rw [hele] at hr
  change prefixMass h a t ≤ (1 - (x/(h:ℝ))^(a+1)/(2:ℝ)^a)*(h:ℝ)^a/2
  have hn := prefixMass_full_le ha h₁ h₂
  change prefixMass h a t ≤ _ - x^a at hn
  nlinarith only [hn, hpow, hj', hr]

theorem prefixMass_zero_of_gt {h t : ℕ} (a : ℝ) (ht : 5*h < t) :
    prefixMass h a t = 0 := by
  apply Finset.sum_eq_zero
  intro b _
  cases b with
  | inl r =>
    have := (mem_gapInterval.mp r.property).2
    rw [prefWC_single, if_neg (by omega)]
    simp
  | inr p =>
    have hr := (mem_gapInterval.mp p.val.1.property).2
    have hw := (word_weight_bounds (.inr p)).2
    rw [prefWC_triple, if_neg (show t ≠ p.val.1.val by omega),
      if_neg (show t ≠ 2*h+(p.val.1.val-p.val.2.val) by omega),
      if_neg (show t ≠ (word (.inr p)).sum by omega)]
    simp

end QRuler.Manuscript
