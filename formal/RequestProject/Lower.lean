import RequestProject.Defs

/-! # Consecutive gaps of finite rulers -/

open scoped BigOperators

set_option maxHeartbeats 1000000

namespace QRuler

/-- The multiset of consecutive gaps of a finite set of integers. -/
noncomputable def gapMultiset (A : Finset ℤ) : Multiset ℤ :=
  (A.sort (· ≤ ·)).zipWith (fun x y => y - x) (A.sort (· ≤ ·)).tail

/-
Consecutive gaps are positive.
-/
theorem gap_pos (A : Finset ℤ) : ∀ x ∈ gapMultiset A, 1 ≤ x := by
  intro x hx; by_contra h; simp_all +decide [ gapMultiset ] ;
  have h_sorted : List.Pairwise (fun x y => x < y) (A.sort (· ≤ ·)) := by
    convert Finset.sortedLT_sort A using 1;
    grind;
  rw [ List.pairwise_iff_get ] at h_sorted;
  obtain ⟨ i, hi ⟩ := List.mem_iff_get.mp hx;
  simp_all +decide [ List.get ];
  linarith [ h_sorted ⟨ i, by simpa using i.2.trans_le ( by simp ) ⟩ ⟨ i + 1, by simpa using Nat.succ_lt_of_lt_pred ( show i.val < List.length ( A.sort fun x1 x2 => x1 ≤ x2 ) - 1 from by simpa using i.2 ) ⟩ ( Nat.lt_succ_self _ ) ]

/-
The number of consecutive gaps equal to `d` is at most `r_A(d)`.
-/
theorem gap_count_le_rA (A : Finset ℤ) (d : ℤ) :
    (gapMultiset A).count d ≤ rA A d := by
  -- Let `l` be the sorted list of elements in `A`.
  set l := A.sort (· ≤ ·) with hl;
  -- The count of `d` in the gap multiset is the number of positions `i` in the list `l` where `l[i+1] - l[i] = d`.
  have h_count : Multiset.count d (gapMultiset A) = Finset.card (Finset.filter (fun i => l[i+1]! - l[i]! = d) (Finset.range (l.length - 1))) := by
    have h_count : gapMultiset A = Multiset.ofList (List.map (fun i => l[i+1]! - l[i]!) (List.range (l.length - 1))) := by
      refine' congr_arg _ ( List.ext_get _ _ ) <;> simp +decide [ List.get ];
      · rw [ Finset.length_sort ];
      · grind;
    rw [ h_count, Multiset.coe_count ];
    rw [ List.count ];
    rw [ List.countP_map ];
    rw [ List.countP_eq_length_filter ] ; aesop;
  -- Each position `i` in the list `l` where `l[i+1] - l[i] = d` corresponds to a pair `(x, y)` in `A` with `y - x = d`.
  have h_pairs : Finset.image (fun i => (l[i]!, l[i+1]!)) (Finset.filter (fun i => l[i+1]! - l[i]! = d) (Finset.range (l.length - 1))) ⊆ Finset.filter (fun p => p.2 - p.1 = d) (A ×ˢ A) := by
    have h_mem : ∀ i < l.length, l[i]! ∈ A := by
      intros i hi; exact (by
      convert Finset.mem_sort ( α := ℤ ) ( · ≤ · ) |>.1 <| List.getElem_mem <| show i < List.length ( A.sort ( · ≤ · ) ) from hi using 1;
      grind);
    grind;
  have := Finset.card_le_card h_pairs;
  rw [ Finset.card_image_of_injOn ] at this;
  · exact h_count.symm ▸ this;
  · intros i hi j hj hij;
    have h_unique : List.Nodup l := by
      exact Finset.sort_nodup _ _;
    grind +suggestions

/-
The gaps sum to the diameter.
-/
theorem gap_sum_eq_diam (A : Finset ℤ) : (gapMultiset A).sum = diam A := by
  unfold gapMultiset;
  rcases h : A.sort ( · ≤ · ) with ( _ | ⟨ x, _ | ⟨ y, l ⟩ ⟩ ) <;> simp_all +decide [ diam ];
  · replace h := congr_arg List.length h; simp_all +decide ;
  · -- Since the list is [x], the set A must be {x}, and thus the maximum and minimum are both x.
    have hA : A = {x} := by
      simpa using congr_arg List.toFinset h;
    aesop;
  · -- By definition of `A.sort`, we know that `x` is the minimum element and `y` is the maximum element of `A`.
    have h_min_max : A.min' (by
    exact ⟨ x, Finset.mem_sort ( α := ℤ ) ( · ≤ · ) |>.1 ( h.symm ▸ List.mem_cons_self ) ⟩) = x ∧ A.max' (by
    exact ⟨ x, Finset.mem_sort ( α := ℤ ) ( · ≤ · ) |>.1 ( h.symm ▸ List.mem_cons_self ) ⟩) = List.getLast! (x :: y :: l) := by
      all_goals generalize_proofs at *;
      have h_min_max : A.min' ‹_› = (A.sort (· ≤ ·)).head! ∧ A.max' ‹_› = (A.sort (· ≤ ·)).getLast! := by
        grind +suggestions;
      aesop
    generalize_proofs at *;
    have h_telescope : ∀ {l : List ℤ}, l ≠ [] → List.sum (List.zipWith (fun x y => y - x) l (List.tail l)) = List.getLast! l - List.head! l := by
      intro l hl; induction l <;> simp_all +decide [ List.getLast! ] ;
      cases ‹List ℤ› <;> simp_all +decide [ List.getLast ]
    generalize_proofs at *;
    specialize @h_telescope ( x :: y :: l ) ; aesop

/-
The number of gaps is `#A - 1`.
-/
theorem gap_card (A : Finset ℤ) : (gapMultiset A).card = A.card - 1 := by
  unfold gapMultiset;
  simp +zetaDelta at *

end QRuler
