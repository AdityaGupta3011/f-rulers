import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic

/-! # The truncated weighted gap family in the revised manuscript -/

namespace QRuler.Manuscript

/-- Exact integer endpoints for the open interval between `h` and `2h - √h`. -/
def gapInterval (h : ℕ) : Finset ℕ :=
  (Finset.Ioc h (2*h)).filter (fun r => r + h.sqrt < 2*h)

theorem mem_gapInterval {h r : ℕ} :
    r ∈ gapInterval h ↔ h < r ∧ r + h.sqrt < 2*h := by
  simp only [gapInterval, Finset.mem_filter, Finset.mem_Ioc]
  omega

theorem mem_gapInterval_real {h r : ℕ} :
    r ∈ gapInterval h ↔ h < r ∧ (r : ℝ) < 2*h - Real.sqrt h := by
  rw [mem_gapInterval, and_congr_right_iff]
  intro _
  constructor
  · intro hr
    have hstep : (r : ℝ) + h.sqrt + 1 ≤ 2*h := by exact_mod_cast Nat.succ_le_of_lt hr
    linarith [Real.real_sqrt_lt_nat_sqrt_succ (a := h)]
  · intro hr
    exact_mod_cast (show (r : ℝ) + h.sqrt < 2*h by linarith [Real.nat_sqrt_le_real_sqrt (a := h)])

abbrev Gap (h : ℕ) := {r // r ∈ gapInterval h}
abbrev Triple (h : ℕ) := {p : Gap h × Gap h // p.2.val < p.1.val}
abbrev Block (h : ℕ) := Gap h ⊕ Triple h

def word {h : ℕ} : Block h → List ℕ
  | .inl r => [r.val]
  | .inr p => [p.val.1.val, 2*h-p.val.2.val, p.val.1.val]

noncomputable def increment (a : ℝ) (k : ℕ) : ℝ := ((k:ℝ)+1)^a - (k:ℝ)^a

theorem increment_nonneg {a : ℝ} (ha : 0 ≤ a) (k : ℕ) : 0 ≤ increment a k := by
  apply sub_nonneg.mpr
  exact Real.rpow_le_rpow (by positivity) (by linarith) ha

noncomputable def mass {h : ℕ} (a : ℝ) : Block h → ℝ
  | .inl r => (r.val : ℝ)^a - 2*((r.val : ℝ)-h)^a
  | .inr p => increment a (p.val.1.val-p.val.2.val-1)

noncomputable def totalMass (h : ℕ) (a : ℝ) : ℝ := ∑ b : Block h, mass a b

theorem sum_increment (a : ℝ) (ha : 0 < a) (n : ℕ) :
    ∑ k ∈ Finset.range n, increment a k = (n:ℝ)^a := by
  induction n with
  | zero => simp [Real.zero_rpow ha.ne']
  | succ n ih => rw [Finset.sum_range_succ, ih]; simp [increment]

/-- Sum of triple masses with a fixed outer gap in the interval. -/
theorem outer_triple_mass (a : ℝ) (ha : 0 < a) (h r : ℕ) :
    ∑ s ∈ Finset.Ico (h+1) r, increment a (r-s-1) = ((r-h-1 : ℕ) : ℝ)^a := by
  rw [← sum_increment a ha]
  apply Finset.sum_bij (fun s _ => r-s-1)
  · intro s hs
    simp only [Finset.mem_Ico, Finset.mem_range] at *
    omega
  · intro x hx y hy he
    simp only [Finset.mem_Ico] at *
    omega
  · intro k hk
    have := Finset.mem_range.mp hk
    exact ⟨r-k-1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro _ _; rfl

/-- Sum of triple masses with a fixed middle gap and largest outer index `H`. -/
theorem middle_triple_mass (a : ℝ) (ha : 0 < a) (s H : ℕ) :
    ∑ r ∈ Finset.Ioc s H, increment a (r-s-1) = ((H-s : ℕ) : ℝ)^a := by
  rw [← sum_increment a ha]
  apply Finset.sum_bij (fun r _ => r-s-1)
  · intro r hr
    simp only [Finset.mem_Ioc, Finset.mem_range] at *
    omega
  · intro x hx y hy he
    simp only [Finset.mem_Ioc] at *
    omega
  · intro k hk
    have := Finset.mem_range.mp hk
    exact ⟨s+k+1, Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro _ _; rfl

theorem singleton_mass_pos {h : ℕ} (r : Gap h) {a : ℝ} (ha : 1 ≤ a) :
    0 < mass a (.inl r) := by
  obtain ⟨hlo, hhi⟩ := mem_gapInterval.mp r.property
  have hx : 0 ≤ (r.val : ℝ)-h := sub_nonneg.mpr (by exact_mod_cast hlo.le)
  have hlt : (r.val : ℝ)-h < h := by
    have : r.val < 2*h := by omega
    exact sub_lt_iff_lt_add.mpr (by exact_mod_cast (show r.val < h+h by omega))
  have hp := Real.rpow_lt_rpow hx hlt (show 0 < a by linarith)
  have hadd := Real.add_rpow_le_rpow_add (show (0 : ℝ) ≤ h by positivity) hx ha
  rw [show (h : ℝ) + (r.val - h) = r.val by ring] at hadd
  dsimp [mass]
  linarith

theorem mass_nonneg {h : ℕ} {a : ℝ} (ha : 1 ≤ a) (b : Block h) : 0 ≤ mass a b := by
  cases b with
  | inl r => exact (singleton_mass_pos r ha).le
  | inr p => exact increment_nonneg (by linarith) _

theorem totalMass_pos {h : ℕ} (hh : 4 ≤ h) {a : ℝ} (ha : 1 ≤ a) :
    0 < totalMass h a := by
  have hroot : h.sqrt < h-1 := by
    apply Nat.sqrt_lt'.mpr
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hh
    simp only [show 4+j-1 = 3+j by omega]
    nlinarith
  let r : Gap h := ⟨h+1, mem_gapInterval.mpr ⟨by omega, by omega⟩⟩
  exact Finset.sum_pos' (fun b _ => mass_nonneg ha b)
    ⟨Sum.inl r, Finset.mem_univ _, singleton_mass_pos r ha⟩

theorem word_length_le_three {h : ℕ} (b : Block h) : (word b).length ≤ 3 := by
  cases b <;> simp [word]

theorem gap_gt_sqrt {h : ℕ} (b : Block h) {d : ℕ} (hd : d ∈ word b) :
    Real.sqrt h < d := by
  have hs := Real.real_sqrt_lt_nat_sqrt_succ (a := h)
  suffices h.sqrt + 1 ≤ d by exact hs.trans_le (by exact_mod_cast this)
  have := Nat.sqrt_le_self h
  cases b with
  | inl r =>
    have := mem_gapInterval.mp r.property
    simp [word] at hd
    omega
  | inr p =>
    have := mem_gapInterval.mp p.val.1.property
    have := mem_gapInterval.mp p.val.2.property
    simp [word] at hd
    omega

/-- Each block starts and ends with the same guard gap. -/
def guard {h : ℕ} : Block h → ℕ
  | .inl r => r.val
  | .inr p => p.val.1.val

theorem guard_gt {h : ℕ} (b : Block h) : h < guard b := by
  cases b with
  | inl r => exact (mem_gapInterval.mp r.property).1
  | inr p => exact (mem_gapInterval.mp p.val.1.property).1

theorem word_head_last {h : ℕ} (b : Block h) :
    (word b).head? = some (guard b) ∧ (word b).getLast? = some (guard b) := by
  cases b <;> simp [word, guard]

theorem triple_adjacent_gt {h : ℕ} (p : Triple h) :
    2*h < p.val.1.val + (2*h - p.val.2.val) := by
  have := p.property
  have := (mem_gapInterval.mp p.val.2.property).2
  omega

theorem boundary_adjacent_gt {h : ℕ} (b c : Block h) : 2*h < guard b + guard c := by
  have := guard_gt b
  have := guard_gt c
  omega

theorem word_weight_bounds {h : ℕ} (b : Block h) : h < (word b).sum ∧ (word b).sum ≤ 5*h := by
  cases b with
  | inl r =>
    have := mem_gapInterval.mp r.property
    simp [word]
    omega
  | inr p =>
    have := mem_gapInterval.mp p.val.1.property
    have := mem_gapInterval.mp p.val.2.property
    simp [word]
    omega

end QRuler.Manuscript
