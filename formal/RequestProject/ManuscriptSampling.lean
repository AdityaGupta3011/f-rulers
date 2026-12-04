import RequestProject.ManuscriptBlocks
import RequestProject.GapWords

/-! # Independent block draws and the finite prefix recurrence -/

open Finset GeneralA
namespace QRuler.Manuscript

noncomputable def probability {h : ℕ} (a : ℝ) (b : Block h) : ℝ := mass a b / totalMass h a

theorem probability_nonneg {h : ℕ} (hh : 4 ≤ h) {a : ℝ} (ha : 1 ≤ a) (b : Block h) :
    0 ≤ probability a b := div_nonneg (mass_nonneg ha b) (totalMass_pos hh ha).le

theorem sum_probability {h : ℕ} (hh : 4 ≤ h) {a : ℝ} (ha : 1 ≤ a) :
    ∑ b : Block h, probability a b = 1 := by
  simp only [probability, ← Finset.sum_div]
  exact div_self (totalMass_pos hh ha).ne'

/-- Expectation over independent draws with replacement, by conditioning on
the first block. The observable sees the concatenated word of gaps. -/
noncomputable def wordMean {h : ℕ} (a : ℝ) : ℕ → (List ℕ → ℝ) → ℝ
  | 0, F => F []
  | n+1, F => ∑ b : Block h, probability a b * wordMean (h := h) a n (fun w => F (word b ++ w))

private theorem wordMean_const_add {h : ℕ} (hh : 4 ≤ h) {a : ℝ} (ha : 1 ≤ a)
    (n : ℕ) (c : ℝ) (F : List ℕ → ℝ) :
    wordMean (h := h) a n (fun w => c + F w) = c + wordMean (h := h) a n F := by
  induction n generalizing F with
  | zero => rfl
  | succ n ih =>
    simp only [wordMean, ih, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
      sum_probability hh ha, one_mul]

theorem wordMean_add {h : ℕ} (a : ℝ) (n : ℕ) (F G : List ℕ → ℝ) :
    wordMean (h := h) a n (fun w => F w + G w) =
      wordMean (h := h) a n F + wordMean (h := h) a n G := by
  induction n generalizing F G with
  | zero => rfl
  | succ n ih =>
    simp only [wordMean, ih, mul_add, Finset.sum_add_distrib]

noncomputable def prefixMean (h : ℕ) (a : ℝ) (n : ℕ) (t : ℤ) : ℝ :=
  wordMean (h := h) a n (fun w => (prefWC w t : ℝ))

theorem wordMean_prefWC_append {h : ℕ} (hh : 4 ≤ h) {a : ℝ} (ha : 1 ≤ a)
    (n : ℕ) (u : List ℕ) (t : ℤ) :
    wordMean (h := h) a n (fun w => (prefWC (u ++ w) t : ℝ)) =
      (prefWC u t : ℝ) + prefixMean h a n (t-u.sum) := by
  simp only [prefWC_append, Nat.cast_add, wordMean_const_add hh ha, prefixMean]

theorem prefixMean_succ {h : ℕ} (hh : 4 ≤ h) {a : ℝ} (ha : 1 ≤ a) (n : ℕ) (t : ℤ) :
    prefixMean h a (n+1) t = ∑ b : Block h, probability a b *
      ((prefWC (word b) t : ℝ) + prefixMean h a n (t-(word b).sum)) := by
  simp only [prefixMean, wordMean, prefWC_append, Nat.cast_add, wordMean_const_add hh ha]

private theorem prefixMean_zero {h : ℕ} (a : ℝ) (t : ℤ) : prefixMean h a 0 t = 0 := by
  simp [prefixMean, wordMean, prefWC]

private theorem prefix_block_zero {h : ℕ} (b : Block h) {t : ℤ} (ht : t ≤ h) :
    prefWC (word b) t = 0 := by
  have hg := guard_gt b
  rw [prefWC, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro i hi
  obtain ⟨hi₁, hi₂⟩ := Finset.mem_Icc.mp hi
  cases b with
  | inl r =>
    simp [word] at hi₂
    have : i = 1 := by omega
    simp [this, word, psum, guard] at *
    omega
  | inr p =>
    simp [word] at hi₂
    dsimp [guard] at hg
    interval_cases i <;> simp [word, psum] <;> omega

theorem prefixMean_zero_of_le {h : ℕ} (hh : 4 ≤ h) {a : ℝ} (ha : 1 ≤ a)
    (n : ℕ) {t : ℤ} (ht : t ≤ h) : prefixMean h a n t = 0 := by
  induction n generalizing t with
  | zero => exact prefixMean_zero a t
  | succ n ih =>
    rw [prefixMean_succ hh ha]
    apply Finset.sum_eq_zero
    intro b _
    rw [prefix_block_zero b ht, ih (by omega)]
    simp

/-- Finite-draw form of the implication from `initialsegmentonedraw` to
`initialsegment`. The one-block estimate suffices for every finite horizon. -/
theorem prefixMean_le_of_one_draw {h : ℕ} (hh : 4 ≤ h) {a : ℝ} (ha : 1 ≤ a)
    {q : ℝ} (hq : 0 ≤ q)
    (hone : ∀ t : ℤ, (∑ b : Block h, probability a b * (prefWC (word b) t : ℝ)) ≤
      ∑ b : Block h, probability a b * (if t-h ≤ ((word b).sum : ℤ) then q else 0))
    (n : ℕ) (t : ℤ) : prefixMean h a n t ≤ q := by
  induction n generalizing t with
  | zero => simpa only [prefixMean_zero] using hq
  | succ n ih =>
    rw [prefixMean_succ hh ha]
    simp only [mul_add, Finset.sum_add_distrib]
    calc
      _ ≤ (∑ b : Block h, probability a b * (if t-h ≤ ((word b).sum : ℤ) then q else 0)) +
          ∑ b : Block h, probability a b * (if t-h ≤ ((word b).sum : ℤ) then 0 else q) := by
        apply add_le_add (hone t)
        apply Finset.sum_le_sum
        intro b _
        apply mul_le_mul_of_nonneg_left _ (probability_nonneg hh ha b)
        split_ifs with hb
        · exact (prefixMean_zero_of_le hh ha _ (by omega)).le
        · exact ih _
      _ = q := by
        rw [← Finset.sum_add_distrib]
        simp_rw [← mul_add]
        simp only [ite_add_ite, add_zero, zero_add, ite_self, ← Finset.sum_mul, sum_probability hh ha,
          one_mul]

end QRuler.Manuscript
