import RequestProject.ManuscriptCaps
import RequestProject.RealExponentLower

/-! # The lower bound from one- and two-gap distances -/

namespace QRuler
namespace TwoGaps

/-- Each mark contributes its first and second successors, when present. -/
def pairs : List ℤ → List (ℤ × ℤ)
  | [] => []
  | x :: xs => (xs.take 2).map (Prod.mk x) ++ pairs xs

theorem mem_pairs {xs : List ℤ} {p : ℤ × ℤ} (hs : xs.Pairwise (· < ·)) (hp : p ∈ pairs xs) :
    p.1 ∈ xs ∧ p.2 ∈ xs ∧ p.1 < p.2 := by
  induction xs with
  | nil => simp [pairs] at hp
  | cons x xs ih =>
    rcases List.mem_append.mp hp with hp | hp
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hp
      have hmem := List.mem_of_mem_take hy
      exact ⟨List.mem_cons_self, List.mem_cons_of_mem _ hmem, (List.pairwise_cons.mp hs).1 y hmem⟩
    · obtain ⟨h₁, h₂, hlt⟩ := ih (List.pairwise_cons.mp hs).2 hp
      exact ⟨List.mem_cons_of_mem _ h₁, List.mem_cons_of_mem _ h₂, hlt⟩

theorem pairs_nodup {xs : List ℤ} (hs : xs.Pairwise (· < ·)) : (pairs xs).Nodup := by
  induction xs with
  | nil => simp [pairs]
  | cons x xs ih =>
    obtain ⟨hx, htail⟩ := List.pairwise_cons.mp hs
    have hnd : xs.Nodup := htail.imp fun h => ne_of_lt h
    refine List.Nodup.append ?_ (ih htail) ?_
    · exact (hnd.sublist (List.take_sublist ..)).map (fun _ _ h => (Prod.mk.inj h).2)
    · intro p hp hp'
      obtain ⟨y, _, rfl⟩ := List.mem_map.mp hp
      exact (lt_irrefl x) (hx x (mem_pairs htail hp').1)

theorem length_pairs (xs : List ℤ) :
    (pairs xs).length = (xs.length-1) + (xs.length-2) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [pairs, List.length_append, List.length_map, List.length_take, ih, List.length_cons]
    omega

private def firstGap : List ℤ → ℤ
  | x :: y :: _ => y-x
  | _ => 0

private def total (xs : List ℤ) := ((pairs xs).map (fun p => p.2-p.1)).sum

/-- Removing the first mark telescopes the combined distance sum, with the
first gap recording the endpoint correction. -/
private theorem total_add_firstGap_le (xs : List ℤ) (hs : xs.Pairwise (· < ·)) :
    total xs + firstGap xs ≤ 3 * (xs.zipWith (fun x y => y-x) xs.tail).sum := by
  induction xs with
  | nil => simp [total, pairs, firstGap]
  | cons x xs ih =>
    have htail := (List.pairwise_cons.mp hs).2
    specialize ih htail
    cases xs with
    | nil => simp [total, pairs, firstGap]
    | cons y ys =>
      have hxy := (List.pairwise_cons.mp hs).1 y List.mem_cons_self
      cases ys with
      | nil => simp [total, pairs, firstGap]; omega
      | cons z zs =>
        change (y-x) + ((z-x) + total (y::z::zs)) + (y-x) ≤
          3 * ((y-x) + ((y::z::zs).zipWith (fun x y => y-x) (z::zs)).sum)
        change total (y::z::zs) + (z-y) ≤ _ at ih
        simp only [List.tail_cons] at ih
        omega

theorem selected_differences (A : Finset ℤ) :
    ∃ G : Multiset ℕ, (∀ x ∈ G, 1 ≤ x) ∧ G.card = (A.card-1)+(A.card-2) ∧
      (∀ d : ℕ, 1 ≤ d → G.count d ≤ rA A d) ∧ G.sum ≤ 3 * diamN A := by
  classical
  let xs := A.sort (· ≤ ·)
  have hs : xs.Pairwise (· < ·) := A.sortedLT_sort.pairwise
  let P : Finset (ℤ × ℤ) := ⟨pairs xs, pairs_nodup hs⟩
  let dist (p : ℤ × ℤ) := (p.2-p.1).toNat
  have hmem (p) (hp : p ∈ P) := mem_pairs hs (show p ∈ pairs xs from hp)
  refine ⟨P.val.map dist, ?_, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.mp hx
    have := (hmem p hp).2.2
    dsimp [dist]; omega
  · simpa [P, xs] using length_pairs (A.sort (· ≤ ·))
  · intro d hd
    rw [Multiset.count_map]
    change (P.filter (fun p => d = dist p)).card ≤ _
    apply Finset.card_le_card
    intro p hp
    obtain ⟨hm, he⟩ := Finset.mem_filter.mp hp
    obtain ⟨hx, hy, hlt⟩ := hmem p hm
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_product.mpr ⟨(Finset.mem_sort _).mp hx, (Finset.mem_sort _).mp hy⟩, ?_⟩
    dsimp [dist] at he
    omega
  · have hsum : ((P.val.map dist).sum : ℤ) = total xs := by
      change (((pairs xs).map dist).sum : ℤ) = _
      rw [Nat.cast_list_sum]
      unfold total
      congr 1
      rw [List.map_map]
      apply List.map_congr_left
      intro p hp
      exact Int.toNat_of_nonneg (sub_nonneg.mpr (mem_pairs hs hp).2.2.le)
    have hgap : 0 ≤ firstGap xs := by
      cases e : xs with
      | nil => rfl
      | cons x l =>
        cases l with
        | nil => rfl
        | cons y ys =>
          rw [e] at hs
          exact sub_nonneg.mpr ((List.pairwise_cons.mp hs).1 y List.mem_cons_self).le
    have hb := total_add_firstGap_le xs hs
    have he := gap_sum_eq_diam A
    change (xs.zipWith (fun x y => y-x) xs.tail).sum = diam A at he
    rw [he] at hb
    unfold diamN
    omega

end TwoGaps

open Filter

/-- Filling the finitely many zero entries with one gives a comparison budget
with the same power-law limit for every nonnegative exponent. -/
private theorem delta_comparison_limit {a L : ℝ} (ha : 0 ≤ a) (hL : 0 < L)
    {f : ℕ → ℕ} (hf : Tendsto (fun d : ℕ => (f d : ℝ) / (d:ℝ)^a) atTop (nhds L)) :
    Tendsto (fun n : ℕ => (DeltaB (fun d => max 1 (f d)) n : ℝ) / (n:ℝ)^expoR a)
      atTop (nhds (cfR a L)) := by
  apply DeltaB_asymptotic_real_of_nonneg _ a L ha hL (fun d _ => le_max_left ..)
  apply hf.congr'
  filter_upwards [eventually_pos_cap hL hf] with d hd
  rw [max_eq_right hd]

/-- The one-gap lower bound in the revised manuscript, including exponent zero. -/
theorem lower_bound_one_gap {a L : ℝ} (ha : 0 ≤ a) (hL : 0 < L)
    (f : ℕ → ℕ) (hf : Tendsto (fun d : ℕ => (f d : ℝ) / (d:ℝ)^a) atTop (nhds L))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, cfR a L - ε ≤ (Df f n : ℝ) / (n:ℝ)^expoR a := by
  have hlim := delta_comparison_limit ha hL hf
  filter_upwards [hlim.eventually (eventually_gt_nhds (sub_lt_self _ hε))] with n hn
  obtain ⟨A, hA, hc, hD⟩ := exists_ruler_diam_eq_Df f (eventually_pos_cap hL hf) n
  let b (d : ℕ) := max 1 (f d)
  have hrel : IsFRuler (fun d => (b d : ℝ)) A := by
    intro d hd
    exact (hA d hd).trans (Nat.cast_le.mpr (le_max_right ..))
  have hdiam := diamF_ge_DeltaB _ A hrel
  have hfloor : floorBudget (fun d => (b d : ℝ)) = b := by funext d; simp [floorBudget]
  rw [hfloor, hc, hD] at hdiam
  exact hn.le.trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr hdiam)
    (Real.rpow_nonneg (Nat.cast_nonneg n) _))

/-- Theorem `smallalower`. Taking one- and two-gap distances gives the factor
`2 ^ expoR a / 3` over the one-gap lower bound. -/
theorem lower_bound_two_gaps {a L : ℝ} (ha : 0 ≤ a) (hL : 0 < L)
    (f : ℕ → ℕ) (hf : Tendsto (fun d : ℕ => (f d : ℝ) / (d:ℝ)^a) atTop (nhds L))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, 2 ^ expoR a * cfR a L / 3 - ε ≤ (Df f n : ℝ) / (n:ℝ)^expoR a := by
  let b (d : ℕ) := max 1 (f d)
  let m (n : ℕ) := 2*n-2
  have hm : Tendsto m atTop atTop := by
    refine tendsto_atTop_atTop.mpr fun k => ⟨k+2, fun n hn => ?_⟩
    dsimp [m]; omega
  have hratio : Tendsto (fun n : ℕ => (m n : ℝ) / n) atTop (nhds 2) := by
    have hzero : Tendsto (fun n : ℕ => (2:ℝ)/n) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have h := (tendsto_const_nhds (x := (2:ℝ))).sub hzero
    rw [sub_zero] at h
    apply h.congr'
    filter_upwards [eventually_ge_atTop 2] with n hn
    dsimp [m]
    rw [Nat.cast_sub (by omega : 2 ≤ 2*n)]
    push_cast
    field_simp
  have hprod := ((delta_comparison_limit ha hL hf).comp hm).mul
    (hratio.rpow_const (p := expoR a) (Or.inl (by norm_num)))
  have hlim : Tendsto (fun n : ℕ => (DeltaB b (m n) : ℝ) / (n:ℝ)^expoR a / 3)
      atTop (nhds (2 ^ expoR a * cfR a L / 3)) := by
    rw [mul_comm (2 ^ expoR a)]
    apply (hprod.div_const 3).congr'
    filter_upwards [hm.eventually_gt_atTop 0] with n hn
    dsimp only [Function.comp_apply]
    rw [Real.div_rpow (by positivity) (by positivity), div_mul_div_cancel₀
      (ne_of_gt (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) (expoR a)))]
  filter_upwards [hlim.eventually (eventually_gt_nhds (sub_lt_self _ hε)),
    eventually_ge_atTop 2] with n hn hn2
  obtain ⟨A, hA, hc, hD⟩ := exists_ruler_diam_eq_Df f (eventually_pos_cap hL hf) n
  obtain ⟨G, hpos, hcard, hcount, hsum⟩ := TwoGaps.selected_differences A
  have hbudget (d : ℕ) (hd : 1 ≤ d) : G.count d ≤ b d := by
    have hcap := hA (d:ℤ) (by exact_mod_cast hd)
    simp only [Int.toNat_natCast] at hcap
    exact (hcount d hd).trans ((show rA A d ≤ f d by exact_mod_cast hcap).trans (le_max_right ..))
  have hcard' : G.card = m n - 1 := by dsimp [m]; omega
  have hfin := (rearrangementB b _ G hpos hcard' hbudget).trans hsum
  change DeltaB b (m n) ≤ 3 * diamN A at hfin
  rw [hD] at hfin
  have hscale : 0 < (n:ℝ)^expoR a := Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < n by omega)) _
  apply hn.le.trans
  rw [div_div, div_le_div_iff₀ (by positivity) hscale]
  have hreal : (DeltaB b (m n) : ℝ) ≤ 3*(Df f n : ℝ) := by exact_mod_cast hfin
  nlinarith [mul_le_mul_of_nonneg_right hreal hscale.le]

/-- The two-gap improvement is strict precisely below the manuscript's barrier. -/
theorem two_gap_factor_gt_one_iff {a : ℝ} (ha : 0 ≤ a) :
    1 < (2:ℝ)^expoR a / 3 ↔ a < Real.log 2 / Real.log (3/2) - 1 := by
  have hlog : 0 < Real.log (3/2 : ℝ) := Real.log_pos (by norm_num)
  have hquot : Real.log (3/2 : ℝ) = Real.log 3 - Real.log 2 :=
    Real.log_div (by norm_num) (by norm_num)
  rw [lt_div_iff₀ (by norm_num : (0:ℝ) < 3), one_mul,
    ← Real.log_lt_log_iff (by norm_num) (by positivity), Real.log_rpow (by norm_num),
    lt_sub_iff_add_lt, lt_div_iff₀ hlog, hquot]
  unfold expoR
  rw [div_mul_eq_mul_div, lt_div_iff₀ (by linarith : 0 < a+1)]
  constructor <;> intro h <;> linarith only [h]

/-- In the sublinear range below the barrier, the one-gap constant cannot be
the limit of the normalized minimum diameter. -/
theorem not_tendsto_one_gap_below_barrier {a L : ℝ} (ha : 0 ≤ a) (hL : 0 < L)
    (hab : a < Real.log 2 / Real.log (3/2) - 1) (f : ℕ → ℕ)
    (hf : Tendsto (fun d : ℕ => (f d : ℝ) / (d:ℝ)^a) atTop (nhds L)) :
    ¬Tendsto (fun n : ℕ => (Df f n : ℝ) / (n:ℝ)^expoR a) atTop (nhds (cfR a L)) := by
  have hC : 0 < cfR a L := by unfold cfR cR; positivity
  have hlt := mul_lt_mul_of_pos_right ((two_gap_factor_gt_one_iff ha).mpr hab) hC
  let gap := (2:ℝ)^expoR a * cfR a L / 3 - cfR a L
  have hgap : 0 < gap := by dsimp [gap]; linarith
  intro hconv
  have hl := lower_bound_two_gaps ha hL f hf (gap/3) (by positivity)
  have hu := hconv.eventually (eventually_lt_nhds (show cfR a L < cfR a L + gap/3 by linarith))
  obtain ⟨n, hn, hn'⟩ := (hl.and hu).exists
  dsimp [gap] at hn hn'
  linarith

end QRuler
