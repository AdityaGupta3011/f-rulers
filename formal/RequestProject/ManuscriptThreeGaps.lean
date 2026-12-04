import RequestProject.ManuscriptTwoGaps

/-! # Strict improvement over both lower constants near exponent zero -/

open Filter

namespace QRuler
namespace ThreeGaps

private def pairs : List ℤ → List (ℤ × ℤ)
  | [] => []
  | x :: xs => (xs.take 3).map (Prod.mk x) ++ pairs xs

private theorem mem_pairs {xs : List ℤ} {p : ℤ × ℤ} (hs : xs.Pairwise (· < ·))
    (hp : p ∈ pairs xs) : p.1 ∈ xs ∧ p.2 ∈ xs ∧ p.1 < p.2 := by
  induction xs with
  | nil => simp [pairs] at hp
  | cons x xs ih =>
    rcases List.mem_append.mp hp with hp | hp
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hp
      have hmem := List.mem_of_mem_take hy
      exact ⟨List.mem_cons_self, List.mem_cons_of_mem _ hmem, (List.pairwise_cons.mp hs).1 y hmem⟩
    · obtain ⟨h₁, h₂, hlt⟩ := ih (List.pairwise_cons.mp hs).2 hp
      exact ⟨List.mem_cons_of_mem _ h₁, List.mem_cons_of_mem _ h₂, hlt⟩

private theorem pairs_nodup {xs : List ℤ} (hs : xs.Pairwise (· < ·)) : (pairs xs).Nodup := by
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

private theorem length_pairs (xs : List ℤ) :
    (pairs xs).length = (xs.length-1) + (xs.length-2) + (xs.length-3) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [pairs, List.length_append, List.length_map, List.length_take, ih, List.length_cons]
    omega

private def total (xs : List ℤ) := ((pairs xs).map (fun p => p.2-p.1)).sum

private def correction : List ℤ → ℤ
  | x :: y :: z :: _ => 3*(y-x)+(z-y)
  | [x,y] => 3*(y-x)
  | _ => 0

private theorem correction_nonneg (xs : List ℤ) (hs : xs.Pairwise (· < ·)) :
    0 ≤ correction xs := by
  rcases xs with _ | ⟨x, _ | ⟨y, _ | ⟨z, zs⟩⟩⟩
  · rfl
  · rfl
  · have hxy := (List.pairwise_cons.mp hs).1 y List.mem_cons_self
    simp only [correction]
    omega
  · have hxy := (List.pairwise_cons.mp hs).1 y List.mem_cons_self
    have hyz := (List.pairwise_cons.mp (List.pairwise_cons.mp hs).2).1 z List.mem_cons_self
    simp only [correction]
    omega

private theorem total_add_correction_le (xs : List ℤ) (hs : xs.Pairwise (· < ·)) :
    total xs + correction xs ≤ 6 * (xs.zipWith (fun x y => y-x) xs.tail).sum := by
  induction xs with
  | nil => simp [total, pairs, correction]
  | cons x xs ih =>
    have htail := (List.pairwise_cons.mp hs).2
    specialize ih htail
    cases xs with
    | nil => simp [total, pairs, correction]
    | cons y ys =>
      have hxy := (List.pairwise_cons.mp hs).1 y List.mem_cons_self
      cases ys with
      | nil => simp [total, pairs, correction]; omega
      | cons z zs =>
        have hyz := (List.pairwise_cons.mp htail).1 z List.mem_cons_self
        cases zs with
        | nil => simp [total, pairs, correction]; omega
        | cons w ws =>
          change (y-x) + ((z-x) + ((w-x) + total (y::z::w::ws))) +
              (3*(y-x)+(z-y)) ≤
            6 * ((y-x) + ((y::z::w::ws).zipWith (fun u v => v-u) (z::w::ws)).sum)
          change total (y::z::w::ws) + (3*(z-y)+(w-z)) ≤ _ at ih
          simp only [List.tail_cons] at ih
          omega

private theorem selected_differences (A : Finset ℤ) :
    ∃ G : Multiset ℕ, (∀ x ∈ G, 1 ≤ x) ∧
      G.card = (A.card-1)+(A.card-2)+(A.card-3) ∧
      (∀ d : ℕ, 1 ≤ d → G.count d ≤ rA A d) ∧ G.sum ≤ 6 * diamN A := by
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
    have hgap := correction_nonneg xs hs
    have hb := total_add_correction_le xs hs
    have he := gap_sum_eq_diam A
    change (xs.zipWith (fun x y => y-x) xs.tail).sum = diam A at he
    rw [he] at hb
    unfold diamN
    omega

end ThreeGaps

/-- Using one-, two-, and three-gap distances gives a further lower bound. -/
theorem lower_bound_three_gaps {a L : ℝ} (ha : 0 ≤ a) (hL : 0 < L)
    (f : ℕ → ℕ) (hf : Tendsto (fun d : ℕ => (f d : ℝ) / (d:ℝ)^a) atTop (nhds L))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, 3 ^ expoR a * cfR a L / 6 - ε ≤ (Df f n : ℝ) / (n:ℝ)^expoR a := by
  let b (d : ℕ) := max 1 (f d)
  have hpos := eventually_pos_cap hL hf
  have hbudgetLim := DeltaB_asymptotic_real_of_nonneg b a L ha hL
    (fun d _ => le_max_left 1 (f d)) (hf.congr' (by
      filter_upwards [hpos] with d hd
      simp [b, max_eq_right hd]))
  let m (n : ℕ) := 3*n-5
  have hm : Tendsto m atTop atTop := by
    refine tendsto_atTop_atTop.mpr fun k => ⟨k+2, fun n hn => ?_⟩
    dsimp [m]; omega
  have hratio : Tendsto (fun n : ℕ => (m n : ℝ) / n) atTop (nhds 3) := by
    have hzero : Tendsto (fun n : ℕ => (5:ℝ)/n) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have h := (tendsto_const_nhds (x := (3:ℝ))).sub hzero
    rw [sub_zero] at h
    apply h.congr'
    filter_upwards [eventually_ge_atTop 3] with n hn
    dsimp [m]
    rw [Nat.cast_sub (by omega : 5 ≤ 3*n)]
    push_cast
    field_simp
  have hprod := (hbudgetLim.comp hm).mul
    (hratio.rpow_const (p := expoR a) (Or.inl (by norm_num)))
  have hlim : Tendsto (fun n : ℕ => (DeltaB b (m n) : ℝ) / (n:ℝ)^expoR a / 6)
      atTop (nhds (3 ^ expoR a * cfR a L / 6)) := by
    rw [mul_comm (3 ^ expoR a)]
    apply (hprod.div_const 6).congr'
    filter_upwards [hm.eventually_gt_atTop 0] with n hn
    dsimp only [Function.comp_apply]
    rw [Real.div_rpow (by positivity) (by positivity), div_mul_div_cancel₀
      (ne_of_gt (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) (expoR a)))]
  filter_upwards [hlim.eventually (eventually_gt_nhds (sub_lt_self _ hε)),
    eventually_ge_atTop 3] with n hn hn3
  obtain ⟨A, hA, hc, hD⟩ := exists_ruler_diam_eq_Df f hpos n
  obtain ⟨G, hgpos, hcard, hcount, hsum⟩ := ThreeGaps.selected_differences A
  have hbudget (d : ℕ) (hd : 1 ≤ d) : G.count d ≤ b d := by
    have hcap := hA (d:ℤ) (by exact_mod_cast hd)
    simp only [Int.toNat_natCast] at hcap
    exact (hcount d hd).trans ((show rA A d ≤ f d by exact_mod_cast hcap).trans (le_max_right ..))
  have hcard' : G.card = m n - 1 := by dsimp [m]; omega
  have hfin := (rearrangementB b _ G hgpos hcard' hbudget).trans hsum
  change DeltaB b (m n) ≤ 6 * diamN A at hfin
  rw [hD] at hfin
  have hscale : 0 < (n:ℝ)^expoR a := Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < n by omega)) _
  apply hn.le.trans
  rw [div_div, div_le_div_iff₀ (by positivity) hscale]
  have hreal : (DeltaB b (m n) : ℝ) ≤ 6*(Df f n : ℝ) := by exact_mod_cast hfin
  nlinarith [mul_le_mul_of_nonneg_right hreal hscale.le]

/-- Both manuscript lower-bound constants are strictly improved at sufficiently small exponents. -/
theorem three_gap_factor_strict_near_zero :
    ∃ δ : ℝ, 0 < δ ∧ ∀ a : ℝ, 0 ≤ a → a < δ →
      1 < (3:ℝ)^expoR a / 6 ∧ (2:ℝ)^expoR a / 3 < (3:ℝ)^expoR a / 6 := by
  have hE : Tendsto expoR (nhds 0) (nhds 2) := by
    have H : ContinuousAt expoR 0 := by
      unfold expoR
      fun_prop (disch := norm_num)
    simpa [expoR] using H.tendsto
  have h₃ : Tendsto (fun a : ℝ => (3:ℝ)^expoR a / 6) (nhds 0) (nhds (3/2)) := by
    have H := ((tendsto_const_nhds (x := (3:ℝ))).rpow hE (Or.inl (by norm_num))).div_const 6
    convert H using 1
    norm_num [Real.rpow_two]
  have h₂ : Tendsto (fun a : ℝ => (2:ℝ)^expoR a / 3) (nhds 0) (nhds (4/3)) := by
    have H := ((tendsto_const_nhds (x := (2:ℝ))).rpow hE (Or.inl (by norm_num))).div_const 3
    convert H using 1
    norm_num [Real.rpow_two]
  have hb := (h₂.eventually (eventually_lt_nhds (show (4:ℝ)/3 < 17/12 by norm_num))).and
    (h₃.eventually (eventually_gt_nhds (show (17:ℝ)/12 < 3/2 by norm_num)))
  obtain ⟨δ, hδ, hnear⟩ := Metric.eventually_nhds_iff.mp hb
  refine ⟨δ, hδ, fun a ha had => ?_⟩
  have hdist : dist a 0 < δ := by simpa [Real.dist_eq, abs_of_nonneg ha] using had
  obtain ⟨h₂a, h₃a⟩ := hnear hdist
  exact ⟨(show (1:ℝ) < 17/12 by norm_num).trans h₃a, h₂a.trans h₃a⟩

end QRuler
