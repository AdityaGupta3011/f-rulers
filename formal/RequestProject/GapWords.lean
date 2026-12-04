/-
Copyright (c) 2026 Adity. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adity
-/

import Mathlib

/-! # Prefix sums, windows, and locality for finite gap words -/

open scoped BigOperators
open Finset

namespace GeneralA

/-- Prefix sum of a gap-word (as an integer). -/
def psum (g : List ℕ) (k : ℕ) : ℤ := ((g.take k).sum : ℤ)

/-- Window count `c_g(d) = #{(i,j) : i<j, psum-difference = d}` (mark-pairs at distance `d`). -/
def windowCount (g : List ℕ) (d : ℕ) : ℕ :=
  ((Finset.range (g.length + 1) ×ˢ Finset.range (g.length + 1)).filter
    (fun p => p.1 < p.2 ∧ psum g p.2 - psum g p.1 = (d : ℤ))).card

/-- Windows of weight `d` whose start index is `< n`. -/
def startWC (g : List ℕ) (d n : ℕ) : ℕ :=
  ((Finset.range (g.length + 1) ×ˢ Finset.range (g.length + 1)).filter
    (fun p => p.1 < n ∧ p.1 < p.2 ∧ psum g p.2 - psum g p.1 = (d : ℤ))).card

/-- Number of nonempty prefixes of `g` of weight `e`. -/
def prefWC (g : List ℕ) (e : ℤ) : ℕ :=
  ((Finset.Icc 1 g.length).filter (fun t => psum g t = e)).card

/-- Weight of the suffix of `g` starting at position `p`. -/
def sufWt (g : List ℕ) (p : ℕ) : ℤ := (g.sum : ℤ) - psum g p

/-- Prefix sums of a left part are unchanged by appending. -/
lemma psum_append_left (a b : List ℕ) {k : ℕ} (hk : k ≤ a.length) :
    psum (a ++ b) k = psum a k := by
  unfold psum; rw [List.take_append_of_le_length hk]

/-- Prefix sums past the left part shift by the weight of the left part. -/
lemma psum_append_right (a b : List ℕ) (t : ℕ) :
    psum (a ++ b) (a.length + t) = (a.sum : ℤ) + psum b t := by
  unfold psum; simp [List.take_add]

/-- Windows of `a ++ b` are those starting in `a` (`startWC`) together with those of `b`. -/
lemma windowCount_append (a b : List ℕ) (d : ℕ) :
    windowCount (a ++ b) d = startWC (a ++ b) d a.length + windowCount b d := by
  unfold windowCount startWC
  rw [show (Finset.filter (fun p : ℕ × ℕ => p.1 < p.2 ∧ psum (a ++ b) p.2 - psum (a ++ b) p.1 = ↑d)
        (Finset.range ((a ++ b).length + 1) ×ˢ Finset.range ((a ++ b).length + 1)))
      = Finset.filter (fun p : ℕ × ℕ =>
          p.1 < a.length ∧ p.1 < p.2 ∧ psum (a ++ b) p.2 - psum (a ++ b) p.1 = ↑d)
          (Finset.range ((a ++ b).length + 1) ×ˢ Finset.range ((a ++ b).length + 1)) ∪
        Finset.image (fun p : ℕ × ℕ => (a.length + p.1, a.length + p.2))
          (Finset.filter (fun p : ℕ × ℕ => p.1 < p.2 ∧ psum b p.2 - psum b p.1 = ↑d)
            (Finset.range (b.length + 1) ×ˢ Finset.range (b.length + 1))) from ?_]
  · rw [Finset.card_union_of_disjoint, Finset.card_image_of_injective] <;>
      norm_num [Function.Injective]
    rw [Finset.disjoint_right]; aesop
  · ext ⟨i, j⟩; simp [Finset.mem_union, Finset.mem_image]
    constructor
    · intro h
      by_cases hi : i < a.length
      · exact Or.inl ⟨h.1, hi, h.2.1, h.2.2⟩
      · refine Or.inr ⟨i - a.length, j - a.length, ?_, ?_, ?_⟩ <;> try omega
        rw [show psum (a ++ b) j = (a.sum : ℤ) + psum b (j - a.length) from ?_,
          show psum (a ++ b) i = (a.sum : ℤ) + psum b (i - a.length) from ?_] at h; omega
        · convert psum_append_right a b (i - a.length) using 1
          rw [Nat.add_sub_of_le (le_of_not_gt hi)]
        · convert psum_append_right a b (j - a.length) using 1
          rw [Nat.add_sub_of_le (by linarith)]
    · rintro (⟨⟨hi, hj⟩, hij, h⟩ | ⟨i, j, ⟨⟨hi, hj⟩, hij, h⟩, rfl, rfl⟩) <;>
        simp_all +decide [psum_append_right]

/-- **Renewal crossing decomposition** (the reusable core): windows of `a ++ b` starting in `a`
split into the internal windows of `a` and the crossing windows — a nonempty suffix of `a` (of
weight `sufWt a p`) followed by a nonempty prefix-window of `b`. Proved over arbitrary lists. -/
lemma startWC_decomp (a b : List ℕ) (d : ℕ) :
    startWC (a ++ b) d a.length
      = windowCount a d + ∑ p ∈ Finset.range a.length, prefWC b ((d : ℤ) - sufWt a p) := by
  unfold startWC windowCount sufWt
  have h_split : Finset.filter (fun p : ℕ × ℕ => p.1 < a.length ∧ p.1 < p.2 ∧
        psum (a ++ b) p.2 - psum (a ++ b) p.1 = d)
        (Finset.product (Finset.range (a.length + b.length + 1))
          (Finset.range (a.length + b.length + 1))) =
      (Finset.filter (fun p : ℕ × ℕ => p.1 < p.2 ∧ psum a p.2 - psum a p.1 = d)
        (Finset.product (Finset.range (a.length + 1)) (Finset.range (a.length + 1)))) ∪
      (Finset.biUnion (Finset.range a.length) (fun p => Finset.image (fun t => (p, a.length + t))
        (Finset.filter (fun t => psum b t = d - (a.sum - psum a p)) (Finset.Icc 1 b.length)))) := by
    ext ⟨p, q⟩
    by_cases hp : p < a.length <;> by_cases hq : q ≤ a.length <;> simp +decide [hp, hq]
    · grind +suggestions
    · constructor <;> intro h
      · refine' ⟨q - a.length, _, _⟩ <;> norm_num [Nat.add_sub_of_le (le_of_not_ge hq)]
        rw [show psum (a ++ b) q = (a.sum : ℤ) + psum b (q - a.length) from ?_,
          show psum (a ++ b) p = psum a p from ?_] at h
        · exact ⟨⟨Nat.sub_pos_of_lt (lt_of_not_ge hq), by linarith⟩,
            by rw [show (List.map Nat.cast a).sum = (a.sum : ℤ) by simp +decide]; linarith⟩
        · exact psum_append_left _ _ (by linarith)
        · convert psum_append_right a b (q - a.length) using 1
          rw [Nat.add_sub_of_le (le_of_not_ge hq)]
      · rcases h with ⟨k, ⟨⟨hk₁, hk₂⟩, hk₃⟩, rfl⟩; simp_all +decide [psum_append_right]
        exact ⟨by linarith, by linarith, by rw [psum_append_left _ _ (by linarith)]; ring⟩
    · grind
  simp_all +decide
  rw [Finset.card_union_of_disjoint, Finset.card_biUnion]
  · simp +decide [Finset.card_image_of_injective, Function.Injective, prefWC]
  · exact fun i hi j hj hij => Finset.disjoint_left.mpr fun x hx₁ hx₂ => hij <| by aesop
  · rw [Finset.disjoint_left]; aesop

/-- Nonempty prefixes of `x ++ B` are those inside `x` together with those reaching into `B`
(shifted by the weight of `x`). -/
theorem prefWC_append (x B : List ℕ) (e : ℤ) :
    prefWC (x ++ B) e = prefWC x e + prefWC B (e - (x.sum : ℤ)) := by
  unfold prefWC
  rw [List.length_append]
  have hdisj : Disjoint (Finset.Icc 1 x.length)
      (Finset.Icc (x.length + 1) (x.length + B.length)) := by
    rw [Finset.disjoint_left]
    intro t h1 h2
    simp only [Finset.mem_Icc] at h1 h2
    omega
  have hsplit : Finset.Icc 1 (x.length + B.length)
      = Finset.Icc 1 x.length ∪ Finset.Icc (x.length + 1) (x.length + B.length) := by
    ext t
    simp only [Finset.mem_Icc, Finset.mem_union]
    omega
  rw [hsplit, Finset.filter_union,
    Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj)]
  congr 1
  · congr 1
    refine Finset.filter_congr fun t ht => ?_
    simp only [Finset.mem_Icc] at ht
    rw [psum_append_left x B ht.2]
  · have himg : (Finset.Icc (x.length + 1) (x.length + B.length)).filter
        (fun t => psum (x ++ B) t = e)
      = ((Finset.Icc 1 B.length).filter
          (fun s => psum B s = e - (x.sum : ℤ))).image (fun s => x.length + s) := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        obtain ⟨s, rfl⟩ : ∃ s, t = x.length + s := ⟨t - x.length, by omega⟩
        rw [psum_append_right] at h3
        exact ⟨s, ⟨⟨by omega, by omega⟩, by omega⟩, rfl⟩
      · rintro ⟨s, ⟨⟨hs1, hs2⟩, hs3⟩, rfl⟩
        refine ⟨⟨by omega, by omega⟩, ?_⟩
        rw [psum_append_right]
        omega
    rw [himg, Finset.card_image_of_injective _ (fun p q h => by omega)]

end GeneralA

namespace QRuler.Construction

open GeneralA

/-- One-step recurrence for the prefix sum. -/
theorem psum_succ_of_lt {g : List ℕ} {t : ℕ} (ht : t < g.length) :
    psum g (t + 1) = psum g t + ((g[t]'ht : ℕ) : ℤ) := by
  unfold psum
  rw [List.sum_take_succ g t ht]
  push_cast
  simp [List.get_eq_getElem]

/-- `psum g 0 = 0`. -/
@[simp] theorem psum_zero (g : List ℕ) : psum g 0 = 0 := by
  simp [psum]

/-- Strict monotonicity of the prefix sums of a positive-letter word. -/
theorem psum_lt_of_pos {g : List ℕ} (hg : ∀ x ∈ g, 0 < x) {s t : ℕ} (hst : s < t)
    (ht : t ≤ g.length) : psum g s < psum g t := by
  induction t with
  | zero => omega
  | succ n ih =>
    have hn : n < g.length := by omega
    have hpos : (0 : ℤ) < ((g[n]'hn : ℕ) : ℤ) := by
      exact_mod_cast hg _ (List.getElem_mem hn)
    rw [psum_succ_of_lt hn]
    rcases Nat.lt_or_ge s n with h | h
    · have := ih h (by omega)
      linarith
    · have hsn : s = n := by omega
      subst hsn
      linarith

/-- A prefix sum never exceeds the total weight. -/
theorem psum_le_sum (g : List ℕ) (k : ℕ) : psum g k ≤ (g.sum : ℤ) := by
  unfold psum
  have h := List.sum_take_add_sum_drop g k
  have : (g.take k).sum ≤ g.sum := by omega
  exact_mod_cast this

/-
For a word all of whose letters are positive, the prefix sums are strictly increasing, so
there is at most one prefix of any given weight: `prefWC g e ≤ 1`.
-/
theorem prefWC_le_one_of_pos (g : List ℕ) (hg : ∀ x ∈ g, 0 < x) (e : ℤ) :
    prefWC g e ≤ 1 := by
  -- Since the prefix sums are strictly increasing, if $s < t$, then $psum g s < psum g t$.
  have h_strict_mono : ∀ s t : ℕ, s < t → t ≤ g.length → psum g s < psum g t := by
    intro s t hst ht; unfold psum; induction' hst with s t hst ih <;> simp_all +decide [ List.take_append, List.sum_append ] ;
    exact lt_add_of_lt_of_nonneg ( hst ( by linarith ) ) ( Nat.cast_nonneg _ );
  exact Finset.card_le_one.mpr fun x hx y hy => le_antisymm ( le_of_not_gt fun hxy => by linarith [ h_strict_mono _ _ hxy ( by aesop ), Finset.mem_filter.mp hx, Finset.mem_filter.mp hy ] ) ( le_of_not_gt fun hyx => by linarith [ h_strict_mono _ _ hyx ( by aesop ), Finset.mem_filter.mp hx, Finset.mem_filter.mp hy ] )

/-- The number of weight-`d` windows of `g` whose start position is exactly `p`. -/
def endWC (g : List ℕ) (p d : ℕ) : ℕ :=
  ((Finset.range (g.length + 1)).filter
    (fun q => p < q ∧ psum g q - psum g p = (d : ℤ))).card

/-- The pair count splits over the start position. -/
theorem windowCount_eq_sum_endWC (g : List ℕ) (d : ℕ) :
    windowCount g d = ∑ p ∈ Finset.range g.length, endWC g p d := by
  have H : Set.MapsTo (Prod.fst : ℕ × ℕ → ℕ)
      ↑((Finset.range (g.length + 1) ×ˢ Finset.range (g.length + 1)).filter
        (fun p : ℕ × ℕ => p.1 < p.2 ∧ psum g p.2 - psum g p.1 = (d : ℤ)))
      ↑(Finset.range g.length) := by
    intro x hx
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product,
      Finset.mem_range] at hx ⊢
    omega
  unfold windowCount
  rw [Finset.card_eq_sum_card_fiberwise H]
  refine Finset.sum_congr rfl fun p hp => ?_
  simp only [Finset.mem_range] at hp
  have hset : ((Finset.range (g.length + 1) ×ˢ Finset.range (g.length + 1)).filter
        (fun x : ℕ × ℕ => x.1 < x.2 ∧ psum g x.2 - psum g x.1 = (d : ℤ))).filter
        (fun x => x.1 = p)
      = ((Finset.range (g.length + 1)).filter
          (fun q => p < q ∧ psum g q - psum g p = (d : ℤ))).image (fun q => (p, q)) := by
    ext x
    obtain ⟨x1, x2⟩ := x
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_image,
      Prod.mk.injEq]
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, h3, h4⟩, rfl⟩
      exact ⟨x2, ⟨h2, h3, h4⟩, rfl, rfl⟩
    · rintro ⟨q, ⟨hq1, hq2, hq3⟩, rfl, rfl⟩
      exact ⟨⟨⟨by omega, hq1⟩, hq2, hq3⟩, rfl⟩
  rw [hset, Finset.card_image_of_injective _ (fun x y hxy => by simpa using hxy)]
  rfl

/-- **Crossing recursion.**  Windows of `u ++ v` at distance `d` split into the internal
windows of `u`, the internal windows of `v`, and the crossing windows (a nonempty suffix of
`u` of weight `sufWt u p` followed by a nonempty prefix-window of `v`). -/
theorem windowCount_append_decomp (u v : List ℕ) (d : ℕ) :
    windowCount (u ++ v) d
      = windowCount u d + windowCount v d
        + ∑ p ∈ Finset.range u.length, prefWC v ((d : ℤ) - sufWt u p) := by
  rw [windowCount_append, startWC_decomp]; ring

/-- A window of weight `d` cannot exist once `d` exceeds the total word weight. -/
theorem windowCount_eq_zero_of_gt (g : List ℕ) {d : ℕ} (hd : g.sum < d) :
    windowCount g d = 0 := by
  rw [windowCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro x _
  rintro ⟨-, heq⟩
  have h1 : psum g x.2 ≤ (g.sum : ℤ) := psum_le_sum g x.2
  have h2 : (0 : ℤ) ≤ psum g x.1 := by
    unfold psum
    positivity
  have h4 : (g.sum : ℤ) < (d : ℤ) := by exact_mod_cast hd
  omega

/-- Splitting a flattened block list at the `k`-th block. -/
theorem flatten_take_append_drop (L : List (List ℕ)) (k : ℕ) :
    L.flatten = (L.take k).flatten ++ (L.drop k).flatten := by
  conv_lhs => rw [← List.take_append_drop k L]
  rw [List.flatten_append]

/-- If every block weighs at least `w` and there are at least `k` of them, the first `k`
blocks weigh at least `k·w`. -/
theorem le_sum_flatten_take {L : List (List ℕ)} {w k : ℕ} (hw : ∀ l ∈ L, w ≤ l.sum)
    (hk : k ≤ L.length) : k * w ≤ ((L.take k).flatten).sum := by
  rw [List.sum_flatten]
  have hmem : ∀ x ∈ (L.take k).map List.sum, w ≤ x := by
    intro x hx
    simp only [List.mem_map] at hx
    obtain ⟨l, hl, rfl⟩ := hx
    exact hw l (List.mem_of_mem_take hl)
  have hlen : ((L.take k).map List.sum).length = k := by
    simp only [List.length_map, List.length_take]
    omega
  have h := List.card_nsmul_le_sum ((L.take k).map List.sum) w hmem
  rw [hlen] at h
  simpa [smul_eq_mul] using h

/-- **Truncation.**  A prefix of `L.flatten` of weight `< k·w` never reaches past the first
`k` blocks, so only those blocks matter. -/
theorem prefWC_flatten_take {L : List (List ℕ)} {w k : ℕ} (hw : ∀ l ∈ L, w ≤ l.sum)
    {e : ℤ} (he : e < ((k * w : ℕ) : ℤ)) :
    prefWC L.flatten e = prefWC ((L.take k).flatten) e := by
  by_cases hk : L.length ≤ k
  · rw [List.take_of_length_le hk]
  · push_neg at hk
    have hsum : ((k * w : ℕ) : ℤ) ≤ (((L.take k).flatten).sum : ℤ) := by
      exact_mod_cast le_sum_flatten_take hw (le_of_lt hk)
    set A := (L.take k).flatten with hA
    set B := (L.drop k).flatten with hB
    have hsplit : L.flatten = A ++ B := flatten_take_append_drop L k
    unfold prefWC
    rw [hsplit]
    congr 1
    ext t
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨ht1, ht2⟩, ht3⟩
      by_cases htn : t ≤ A.length
      · exact ⟨⟨ht1, htn⟩, by rwa [psum_append_left A B htn] at ht3⟩
      · exfalso
        push_neg at htn
        obtain ⟨s, rfl⟩ : ∃ s, t = A.length + s := ⟨t - A.length, by omega⟩
        rw [psum_append_right A B s] at ht3
        have hBs : (0 : ℤ) ≤ psum B s := by unfold psum; exact Int.natCast_nonneg _
        omega
    · rintro ⟨⟨ht1, ht2⟩, ht3⟩
      refine ⟨⟨ht1, ?_⟩, ?_⟩
      · simp only [List.length_append]; omega
      · rwa [psum_append_left A B ht2]

/-- The suffix of a positive-letter word from an interior position is nonempty, hence has
weight `≥ 1`. -/
theorem one_le_sufWt_of_pos {g : List ℕ} (hg : ∀ x ∈ g, 0 < x) {p : ℕ} (hp : p < g.length) :
    (1 : ℤ) ≤ sufWt g p := by
  have h := psum_lt_of_pos hg hp (le_refl g.length)
  have h2 : psum g g.length = (g.sum : ℤ) := by
    unfold psum; rw [List.take_of_length_le (le_refl _)]
  unfold sufWt
  omega

/-- The paper's dependency width `ρ_d = 1 + ⌈d/(Q+1)⌉`. -/
def rho (Q d : ℕ) : ℕ := 1 + (d + Q) / (Q + 1)

/-- `d ≤ ⌈d/(Q+1)⌉ · (Q+1)`: the tail reach of a weight-`d` window. -/
theorem le_rho_pred_mul (Q d : ℕ) : d ≤ (rho Q d - 1) * (Q + 1) := by
  unfold rho
  simp only [Nat.add_sub_cancel_left]
  have h1 : (Q + 1) * ((d + Q) / (Q + 1)) + (d + Q) % (Q + 1) = d + Q := Nat.div_add_mod _ _
  have h2 : (d + Q) % (Q + 1) < Q + 1 := Nat.mod_lt _ (by omega)
  have h3 : (d + Q) / (Q + 1) * (Q + 1) = (Q + 1) * ((d + Q) / (Q + 1)) := Nat.mul_comm _ _
  omega

theorem one_le_rho (Q d : ℕ) : 1 ≤ rho Q d := by unfold rho; exact Nat.le_add_right 1 _

end QRuler.Construction
