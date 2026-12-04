/-
Copyright (c) 2026 Adity. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adity
-/
import RequestProject.LowerF

/-!
# Foundational definitions for variable-multiplicity rulers

This file contains only the definitions and generic order/deletion-facing lemmas needed by
the real-exponent theorem. It deliberately excludes the older integer-exponent upper-bound
pipeline.
-/

open scoped BigOperators

namespace QRuler

def IsFRuler (f : ℕ → ℝ) (A : Finset ℤ) : Prop :=
  ∀ d : ℤ, 1 ≤ d → (rA A d : ℝ) ≤ f d.toNat

/-- The set of achievable diameters of `f`-rulers with `n` marks. -/
def diamSetF (f : ℕ → ℝ) (n : ℕ) : Set ℕ :=
  { D : ℕ | ∃ A : Finset ℤ, IsFRuler f A ∧ A.card = n ∧ diamN A = D }

/-- `L_f(n)` = least diameter of an `f`-ruler with `n` marks (`0` if none exists). -/
noncomputable def Lf (f : ℕ → ℝ) (n : ℕ) : ℕ := sInf (diamSetF f n)

/-! ### Existence of `f`-rulers

When `f(d) ≥ 1` for every `d ≥ 1`, the powers-of-two set is an `f`-ruler of every size, so
`diamSetF f n` is nonempty. -/

/-
If `f(d) ≥ 1` for all `d ≥ 1`, then `f`-rulers of every size exist.
-/
theorem exists_FRuler (f : ℕ → ℝ) (hf1 : ∀ d : ℕ, 1 ≤ d → 1 ≤ f d) (n : ℕ) :
    ∃ A : Finset ℤ, IsFRuler f A ∧ A.card = n := by
  use Finset.image (fun i => 2^i) (Finset.range n);
  refine' ⟨ fun d hd => _, _ ⟩;
  · -- Since the image of $2^i$ is a Sidon set, each difference $d$ can appear at most once.
    have h_sidon : ∀ d : ℤ, 1 ≤ d → (rA (Finset.image (fun i => 2^i) (Finset.range n)) d) ≤ 1 := by
      intro d hd
      have h_diff : ∀ i j : ℕ, i < j → i < n → j < n → (2^j - 2^i : ℤ) = d → ∀ k l : ℕ, k < l → k < n → l < n → (2^l - 2^k : ℤ) = d → (i, j) = (k, l) := by
        intros i j hij hi hj h_eq k l hkl hk hl h_eq'
        have h_exp : 2^i * (2^(j-i) - 1) = 2^k * (2^(l-k) - 1) := by
          simp +decide [ mul_tsub, ← pow_add, add_tsub_cancel_of_le hij.le, add_tsub_cancel_of_le hkl.le, ← h_eq, ← h_eq' ];
          grind;
        apply_fun fun x => x.factorization 2 at h_exp ; simp_all +decide;
        rw [ Nat.factorization_mul, Nat.factorization_mul ] at h_exp <;> simp_all +decide [ ne_of_gt ];
        rw [ Nat.factorization_eq_zero_of_not_dvd, Nat.factorization_eq_zero_of_not_dvd ] at h_exp <;> norm_num [ ← even_iff_two_dvd, Nat.one_le_iff_ne_zero, parity_simps ] at * ; aesop;
        · exact Nat.sub_ne_zero_of_lt hkl;
        · exact Nat.sub_ne_zero_of_lt hij;
      contrapose! h_diff;
      obtain ⟨ x, hx ⟩ := Finset.one_lt_card.mp h_diff;
      rcases hx with ⟨ hx₁, y, hy₁, hxy ⟩ ; simp_all +decide [ Finset.mem_filter, Finset.mem_product ] ;
      rcases hx₁ with ⟨ ⟨ ⟨ i, hi, hi' ⟩, ⟨ j, hj, hj' ⟩ ⟩, hx ⟩ ; rcases hy₁ with ⟨ ⟨ ⟨ k, hk, hk' ⟩, ⟨ l, hl, hl' ⟩ ⟩, hy ⟩ ; use i, j, ?_, hi, hj, ?_, k, l, ?_, hk, hl, ?_ <;> simp_all +decide [ sub_eq_iff_eq_add ] ;
      · grind;
      · exact Nat.lt_of_not_ge fun h => by linarith [ pow_le_pow_right₀ ( by decide : 1 ≤ 2 ) h ] ;
      · exact Nat.lt_of_not_ge fun h => by linarith [ pow_le_pow_right₀ ( by decide : 1 ≤ 2 ) h ] ;
    exact le_trans ( mod_cast h_sidon d hd ) ( hf1 _ ( by linarith [ Int.toNat_of_nonneg ( by linarith : 0 ≤ d ) ] ) );
  · rw [ Finset.card_image_of_injective ] <;> norm_num [ Function.Injective ]

/-! ### The generalised lower bound

The lower bound `L_f(n) ≥ Δ_b(n)` follows from a rearrangement argument with the integer
budget `b(d) = ⌊f(d)⌋₊`, and `Δ_b(n)/n^{(a+2)/(a+1)} → c^{-1/(a+1)} c_a`. -/

/-- The integer budget `b(d) = ⌊f(d)⌋₊` associated to a real bound `f`. -/
noncomputable def floorBudget (f : ℕ → ℝ) : ℕ → ℕ := fun d => ⌊f d⌋₊

/-
For an `f`-ruler `A`, the lower-bound quantity `Δ_b(#A)` with `b = ⌊f⌋₊` bounds its
diameter from below.
-/
theorem diamF_ge_DeltaB (f : ℕ → ℝ) (A : Finset ℤ) (hA : IsFRuler f A) :
    DeltaB (floorBudget f) A.card ≤ diamN A := by
  -- Let `G := (gapMultiset A).map Int.toNat`.
  set G : Multiset ℕ := (gapMultiset A).map Int.toNat
  have hG_pos : ∀ x ∈ G, 1 ≤ x := by
    intro x hx
    obtain ⟨y, hy⟩ : ∃ y ∈ gapMultiset A, x = Int.toNat y := by
      aesop;
    linarith [ QRuler.gap_pos A y hy.1, Int.toNat_of_nonneg ( by linarith [ QRuler.gap_pos A y hy.1 ] : 0 ≤ y ) ]
  have hG_card : G.card = A.card - 1 := by
    rw [ Multiset.card_map, QRuler.gap_card ]
  have hG_sum : G.sum = diamN A := by
    have hG_sum : G.sum = (gapMultiset A).sum := by
      have hG_sum : ∀ {m : Multiset ℤ}, (∀ x ∈ m, 0 ≤ x) → (m.map Int.toNat).sum = m.sum := by
        intros m hm; induction m using Multiset.induction <;> aesop;
      apply hG_sum;
      exact fun x hx => by linarith [ QRuler.gap_pos A x hx ] ;
    convert congr_arg Int.toNat hG_sum using 1;
    exact gap_sum_eq_diam A ▸ rfl
  have hG_count : ∀ d : ℕ, 1 ≤ d → G.count d ≤ floorBudget f d := by
    intro d hd
    have hG_count_le : G.count d ≤ rA A d := by
      rw [ Multiset.count_map ];
      convert QRuler.gap_count_le_rA A d using 1;
      rw [ Multiset.count_eq_card_filter_eq ];
      congr! 1;
      exact Multiset.filter_congr fun x hx => by cases x <;> aesop;
    exact Nat.le_floor <| hA d ( mod_cast hd ) |> le_trans ( mod_cast hG_count_le );
  have := @QRuler.rearrangementB ( floorBudget f ) ( A.card - 1 ) G hG_pos hG_card hG_count; aesop;

/-- A subset of an `f`-ruler is an `f`-ruler. -/
theorem IsFRuler.subset {f : ℕ → ℝ} {A B : Finset ℤ} (hA : IsFRuler f A) (hBA : B ⊆ A) :
    IsFRuler f B := by
  intro d hd
  refine le_trans ?_ (hA d hd)
  exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ (Finset.product_subset_product hBA hBA))

/-- Diameter is monotone under inclusion (as a natural number). -/
theorem diamN_mono {A B : Finset ℤ} (hBA : B ⊆ A) : diamN B ≤ diamN A := by
  by_cases hB : B.Nonempty
  · unfold diamN diam
    split_ifs
    · exact Int.toNat_le_toNat (sub_le_sub (Finset.le_max' _ _ (hBA (Finset.max'_mem _ hB)))
        (Finset.min'_le _ _ (hBA (Finset.min'_mem _ hB))))
    · exact False.elim <| ‹¬A.Nonempty› <| hB.mono hBA
  · unfold diamN; aesop

/-- If `A` is an `f`-ruler with at least `n` marks, then `L_f(n) ≤ diamN A`
(delete surplus marks: any `n`-element subset is again an `f`-ruler with no larger diameter). -/
theorem Lf_le_of_ruler (f : ℕ → ℝ) (n : ℕ) (A : Finset ℤ) (hA : IsFRuler f A) (hn : n ≤ A.card) :
    Lf f n ≤ diamN A := by
  obtain ⟨B, hBsub, hBcard⟩ := Finset.exists_subset_card_eq hn
  refine le_trans (Nat.sInf_le ?_) (diamN_mono hBsub)
  exact ⟨B, hA.subset hBsub, hBcard, rfl⟩

end QRuler
