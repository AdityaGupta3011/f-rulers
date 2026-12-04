import RequestProject.Lower

/-! # Rearrangement and weighted averages for natural multiplicity budgets -/

open scoped BigOperators

namespace QRuler

/-- `SigB b q = ∑_{s=1}^{q} b s`. -/
def SigB (b : ℕ → ℕ) (q : ℕ) : ℕ := ∑ s ∈ Finset.Icc 1 q, b s

/-- `WSigB b q = ∑_{s=1}^{q} s · b s` (the "weighted" partial sum). -/
def WSigB (b : ℕ → ℕ) (q : ℕ) : ℕ := ∑ s ∈ Finset.Icc 1 q, s * b s

/-- `qGapsB b m` = the largest `q` with `SigB b q ≤ m`. -/
noncomputable def qGapsB (b : ℕ → ℕ) (m : ℕ) : ℕ := Nat.findGreatest (fun q => SigB b q ≤ m) m

/-- `Δ_b(m+1)` for a ruler with `m` consecutive gaps: the minimal possible sum of `m` positive
integers in which value `d` appears at most `b d` times. -/
noncomputable def DeltaGapsB (b : ℕ → ℕ) (m : ℕ) : ℕ :=
  WSigB b (qGapsB b m) + (m - SigB b (qGapsB b m)) * (qGapsB b m + 1)

/-- `Δ_b(n)`, the lower-bound quantity for `n` marks (`n-1` gaps). -/
noncomputable def DeltaB (b : ℕ → ℕ) (n : ℕ) : ℕ := DeltaGapsB b (n - 1)

/-
**Rearrangement lemma (general budget).** If `G` is a multiset of positive integers with `m`
elements in which each value `d ≥ 1` occurs at most `b d` times, then `Δ_b(m) ≤ ∑ G`.
-/
theorem rearrangementB (b : ℕ → ℕ) (m : ℕ) (G : Multiset ℕ)
    (hpos : ∀ x ∈ G, 1 ≤ x) (hcard : G.card = m)
    (hcount : ∀ d : ℕ, 1 ≤ d → G.count d ≤ b d) :
    DeltaGapsB b m ≤ G.sum := by
  refine' le_trans _ ( show G.sum ≥ ∑ t ∈ Finset.Icc 1 ( qGapsB b m + 1 ), ( m - ∑ x ∈ Finset.Ico 1 t, b x ) from _ );
  · -- By definition of `DeltaGapsB`, we can split the sum into two parts.
    have h_split : ∑ t ∈ Finset.Icc 1 (qGapsB b m + 1), (m - ∑ x ∈ Finset.Ico 1 t, b x) = (∑ t ∈ Finset.Icc 1 (qGapsB b m), (m - ∑ x ∈ Finset.Ico 1 t, b x)) + (m - ∑ x ∈ Finset.Ico 1 (qGapsB b m + 1), b x) := by
      exact Finset.sum_Ioc_succ_top ( by norm_num ) _;
    have h_sum_eq : ∑ t ∈ Finset.Icc 1 (qGapsB b m), (m - ∑ x ∈ Finset.Ico 1 t, b x) = ∑ t ∈ Finset.Icc 1 (qGapsB b m), (∑ x ∈ Finset.Ico t (qGapsB b m + 1), b x) + (qGapsB b m) * (m - ∑ x ∈ Finset.Ico 1 (qGapsB b m + 1), b x) := by
      have h_sum_eq : ∀ t ∈ Finset.Icc 1 (qGapsB b m), m - ∑ x ∈ Finset.Ico 1 t, b x = (∑ x ∈ Finset.Ico t (qGapsB b m + 1), b x) + (m - ∑ x ∈ Finset.Ico 1 (qGapsB b m + 1), b x) := by
        intro t ht
        have h_sum_eq : ∑ x ∈ Finset.Ico 1 (qGapsB b m + 1), b x = ∑ x ∈ Finset.Ico 1 t, b x + ∑ x ∈ Finset.Ico t (qGapsB b m + 1), b x := by
          rw [ Finset.sum_Ico_consecutive ] <;> linarith [ Finset.mem_Icc.mp ht ];
        have h_sum_eq : ∑ x ∈ Finset.Ico 1 (qGapsB b m + 1), b x ≤ m := by
          have := Nat.findGreatest_eq_iff.mp ( rfl : qGapsB b m = _ );
          exact if h : qGapsB b m = 0 then by aesop else this.2.1 h;
        omega;
      rw [ Finset.sum_congr rfl h_sum_eq, Finset.sum_add_distrib, Finset.sum_const, Finset.card_eq_sum_ones ] ; norm_num;
    have h_sum_eq : ∑ t ∈ Finset.Icc 1 (qGapsB b m), ∑ x ∈ Finset.Ico t (qGapsB b m + 1), b x = ∑ x ∈ Finset.Icc 1 (qGapsB b m), x * b x := by
      have h_sum_eq : ∀ {n : ℕ}, ∑ t ∈ Finset.Icc 1 n, ∑ x ∈ Finset.Ico t (n + 1), b x = ∑ x ∈ Finset.Icc 1 n, x * b x := by
        intro n; induction' n with n ih <;> simp_all +decide [ Finset.sum_Ioc_succ_top, (Nat.succ_eq_succ ▸ Finset.Icc_succ_left_eq_Ioc) ] ;
        rw [ ← ih, Finset.sum_congr rfl fun x hx => Finset.sum_Ico_succ_top ( by linarith [ Finset.mem_Ioc.mp hx ] ) _ ] ; simp +decide [ Finset.sum_add_distrib, add_mul ] ; ring;
      apply h_sum_eq;
    simp_all +decide [ DeltaGapsB ];
    unfold WSigB SigB ; ring_nf;
    rw [ add_comm 1, Finset.Ico_add_one_right_eq_Icc ] ; ring_nf ; norm_num;
  · -- By definition of $DeltaGapsB$, we know that
    have h_delta_gaps_b : (G.sum : ℕ) ≥ ∑ t ∈ Finset.Icc 1 (qGapsB b m + 1), (Multiset.card (Multiset.filter (fun x => x ≥ t) G)) := by
      have h_delta_gaps_b : (G.sum : ℕ) = ∑ t ∈ Finset.Icc 1 (Multiset.sup G + 1), (Multiset.card (Multiset.filter (fun x => x ≥ t) G)) := by
        have h_delta_gaps_b : ∀ x ∈ G, x = ∑ t ∈ Finset.Icc 1 (Multiset.sup G + 1), (if x ≥ t then 1 else 0) := by
          intro x hx; simp +decide [ Finset.sum_ite ] ;
          rw [ show Finset.filter ( fun y => y ≤ x ) ( Finset.Icc 1 ( Multiset.sup G + 1 ) ) = Finset.Icc 1 x from Finset.ext fun y => by exact ⟨ fun hy => Finset.mem_Icc.mpr ⟨ Finset.mem_Icc.mp ( Finset.mem_filter.mp hy |>.1 ) |>.1, Finset.mem_filter.mp hy |>.2 ⟩, fun hy => Finset.mem_filter.mpr ⟨ Finset.mem_Icc.mpr ⟨ Finset.mem_Icc.mp hy |>.1, by linarith [ Finset.mem_Icc.mp hy |>.2, Multiset.le_sup hx ] ⟩, Finset.mem_Icc.mp hy |>.2 ⟩ ⟩ ] ; simp +arith +decide;
        have h_delta_gaps_b : (G.sum : ℕ) = ∑ x ∈ G.toFinset, (Multiset.count x G) * (∑ t ∈ Finset.Icc 1 (Multiset.sup G + 1), (if x ≥ t then 1 else 0)) := by
          rw [ Finset.sum_multiset_count ];
          exact Finset.sum_congr rfl fun x hx => by rw [ ← h_delta_gaps_b x ( Multiset.mem_toFinset.mp hx ) ] ; simp +decide [ mul_comm ] ;
        rw [ h_delta_gaps_b, Finset.sum_congr rfl fun x hx => by rw [ Finset.mul_sum _ _ _ ] ];
        rw [ Finset.sum_comm, Finset.sum_congr rfl ] ; simp +contextual [ Finset.sum_ite ];
        intro x hx₁ hx₂; rw [ ← Multiset.toFinset_sum_count_eq ] ;
        refine' Finset.sum_bij ( fun y hy => y ) _ _ _ _ <;> simp +contextual [ hx₁, hx₂ ];
      by_cases hq : qGapsB b m + 1 ≤ G.sup + 1;
      · exact h_delta_gaps_b.symm ▸ Finset.sum_le_sum_of_subset ( Finset.Icc_subset_Icc_right hq );
      · rw [ h_delta_gaps_b, ← Finset.sum_subset ( Finset.Icc_subset_Icc_right ( le_of_not_ge hq ) ) ];
        simp +zetaDelta at *;
        exact fun x hx₁ hx₂ hx₃ a ha => lt_of_le_of_lt ( Multiset.le_sup ha ) ( by linarith [ hx₃ hx₁ ] );
    -- By definition of $qGapsB$, we know that for any $t \leq qGapsB b m + 1$, the number of elements in $G$ that are less than $t$ is at most $\sum_{x=1}^{t-1} b x$.
    have h_filter_card : ∀ t ∈ Finset.Icc 1 (qGapsB b m + 1), Multiset.card (Multiset.filter (fun x => x < t) G) ≤ ∑ x ∈ Finset.Ico 1 t, b x := by
      intros t ht
      have h_filter_card : Multiset.card (Multiset.filter (fun x => x < t) G) ≤ ∑ x ∈ Finset.Ico 1 t, Multiset.count x G := by
        have h_filter_card : Multiset.card (Multiset.filter (fun x => x < t) G) = ∑ x ∈ Finset.Ico 1 t, Multiset.count x (Multiset.filter (fun x => x < t) G) := by
          rw [ ← Multiset.toFinset_sum_count_eq ];
          refine' Finset.sum_subset _ _ <;> intro x hx <;> aesop;
        exact h_filter_card.le.trans ( Finset.sum_le_sum fun x hx => Multiset.count_le_of_le _ <| Multiset.filter_le _ _ );
      exact h_filter_card.trans ( Finset.sum_le_sum fun x hx => hcount x <| Finset.mem_Ico.mp hx |>.1 );
    refine' le_trans ( Finset.sum_le_sum fun t ht => _ ) h_delta_gaps_b;
    have h_filter_card : Multiset.card (Multiset.filter (fun x => x < t) G) + Multiset.card (Multiset.filter (fun x => x ≥ t) G) = m := by
      rw [ ← hcard, ← Multiset.card_add ] ; congr ; ext x ; by_cases hx : x < t <;> aesop;
    grind

/-
Defining property of `qGapsB`: `SigB b (qGapsB b m) ≤ m`.
-/
theorem SigB_qGapsB_le (b : ℕ → ℕ) (m : ℕ) : SigB b (qGapsB b m) ≤ m := by
  by_cases h_q : qGapsB b m = 0;
  · unfold SigB; aesop;
  · have := Nat.findGreatest_eq_iff.mp ( show Nat.findGreatest ( fun q => SigB b q ≤ m ) m = qGapsB b m from rfl );
    grind +extAll

/-
If `b(d) ≥ 1` for `d ≥ 1`, then `m < SigB b (qGapsB b m + 1)` for `m ≥ 1`.
-/
theorem lt_SigB_qGapsB_succ (b : ℕ → ℕ) (m : ℕ) (hb1 : ∀ d : ℕ, 1 ≤ d → 1 ≤ b d)
    (hm : 1 ≤ m) : m < SigB b (qGapsB b m + 1) := by
  by_contra h_contra;
  have h_qGapsB : qGapsB b m = m := by
    contrapose! h_contra;
    have := Nat.findGreatest_eq_iff.mp ( show Nat.findGreatest ( fun q => ∑ s ∈ Finset.Icc 1 q, b s ≤ m ) m = qGapsB b m from rfl );
    exact lt_of_not_ge fun h => this.2.2 ( Nat.lt_succ_self _ ) ( Nat.lt_of_le_of_ne this.1 h_contra ) h;
  simp_all +decide [ Finset.sum_Ioc_succ_top, (Nat.succ_eq_succ ▸ Finset.Icc_succ_left_eq_Ioc), SigB ];
  exact absurd h_contra ( by linarith [ show ∑ k ∈ Finset.Ioc 0 m, b k ≥ m by exact le_trans ( by norm_num ) ( Finset.sum_le_sum fun x hx => hb1 x <| Finset.mem_Ioc.mp hx |>.1 ), hb1 ( m + 1 ) <| by linarith ] )

/-
`SigB b q → ∞` as `q → ∞` (when `b(d) ≥ 1`).
-/
theorem SigB_tendsto_atTop (b : ℕ → ℕ) (hb1 : ∀ d : ℕ, 1 ≤ d → 1 ≤ b d) :
    Filter.Tendsto (fun q => SigB b q) Filter.atTop Filter.atTop := by
  refine' Filter.tendsto_atTop_mono ( fun q => _ ) tendsto_natCast_atTop_atTop;
  exact le_trans ( by norm_num ) ( Finset.sum_le_sum fun x hx => hb1 x <| Finset.mem_Icc.mp hx |>.1 )

/-
`qGapsB b m → ∞` as `m → ∞` (when `b(d) ≥ 1`).
-/
theorem qGapsB_tendsto_atTop (b : ℕ → ℕ) (hb1 : ∀ d : ℕ, 1 ≤ d → 1 ≤ b d) :
    Filter.Tendsto (fun m => qGapsB b m) Filter.atTop Filter.atTop := by
  refine' Filter.tendsto_atTop_atTop.mpr fun M => _;
  use SigB b M + 1;
  intro a ha; refine' Nat.le_findGreatest _ _;
  · refine' le_trans _ ha;
    exact Nat.le_succ_of_le ( le_trans ( by norm_num ) ( Finset.sum_le_sum fun _ _ => hb1 _ ( Finset.mem_Icc.mp ‹_› |>.1 ) ) );
  · grind

/-
**Weighted Cesàro / Stolz lemma.** If `v d → L` and the nonnegative weights `w d` have
divergent partial sums, then the weighted averages `(∑ w·v)/(∑ w)` converge to `L`.
-/
theorem weighted_cesaro (w v : ℕ → ℝ) (L : ℝ) (hw : ∀ d, 0 ≤ w d)
    (hwsum : Filter.Tendsto (fun q => ∑ d ∈ Finset.Icc 1 q, w d) Filter.atTop Filter.atTop)
    (hv : Filter.Tendsto v Filter.atTop (nhds L)) :
    Filter.Tendsto (fun q => (∑ d ∈ Finset.Icc 1 q, w d * v d) / (∑ d ∈ Finset.Icc 1 q, w d))
      Filter.atTop (nhds L) := by
  -- By the properties of limits, it suffices to show that the limit of the centered averages tends to 0.
  suffices h_centered : Filter.Tendsto (fun q => (∑ d ∈ Finset.Icc 1 q, w d * (v d - L)) / (∑ d ∈ Finset.Icc 1 q, w d)) Filter.atTop (nhds 0) by
    simp_all +decide [ mul_sub ];
    simpa using h_centered.add_const L |> Filter.Tendsto.congr' ( by filter_upwards [ hwsum.eventually_ne_atTop 0 ] with q hq; simp +decide [ sub_div, mul_div_assoc, ← Finset.sum_mul _ _ _, hq ] );
  -- For any ε > 0, there exists N such that for all q ≥ N, |v q - L| < ε.
  have h_eps : ∀ ε > 0, ∃ N, ∀ q ≥ N, |v q - L| < ε := by
    exact Metric.tendsto_atTop.mp hv;
  -- For any ε > 0, we can find N such that for all q ≥ N, |v q - L| < ε.
  have h_eps_bound : ∀ ε > 0, ∃ N, ∀ q ≥ N, |∑ d ∈ Finset.Icc 1 q, w d * (v d - L)| ≤ (∑ d ∈ Finset.Icc 1 N, w d * |v d - L|) + ε * (∑ d ∈ Finset.Icc 1 q, w d) := by
    intro ε hε; obtain ⟨ N, hN ⟩ := h_eps ε hε; use N; intro q hq; rw [ Finset.mul_sum _ _ _ ] ;
    refine' le_trans ( Finset.abs_sum_le_sum_abs _ _ ) _;
    rw [ ← Finset.sum_sdiff ( Finset.Icc_subset_Icc_right hq ) ];
    rw [ add_comm ];
    exact add_le_add ( Finset.sum_le_sum fun _ _ => by rw [ abs_mul, abs_of_nonneg ( hw _ ) ] ) ( le_trans ( Finset.sum_le_sum fun x hx => show |w x * ( v x - L )| ≤ ε * w x from by rw [ abs_mul, abs_of_nonneg ( hw _ ) ] ; nlinarith [ hw x, hN x ( by linarith [ Finset.mem_Icc.mp ( Finset.mem_sdiff.mp hx |>.1 ), Finset.mem_Icc.mp ( Finset.mem_sdiff.mp hx |>.1 ), show x ≥ N + 1 from Nat.succ_le_of_lt ( lt_of_not_ge fun h => Finset.mem_sdiff.mp hx |>.2 <| Finset.mem_Icc.mpr ⟨ by linarith [ Finset.mem_Icc.mp ( Finset.mem_sdiff.mp hx |>.1 ) ], by linarith [ Finset.mem_Icc.mp ( Finset.mem_sdiff.mp hx |>.1 ) ] ⟩ ) ] ) ] ) ( Finset.sum_le_sum_of_subset_of_nonneg ( Finset.sdiff_subset ) fun _ _ _ => mul_nonneg hε.le ( hw _ ) ) );
  rw [ Metric.tendsto_nhds ];
  intro ε hε; rcases h_eps_bound ( ε / 2 ) ( half_pos hε ) with ⟨ N, hN ⟩ ; filter_upwards [ hwsum.eventually_gt_atTop ( 2 * ( ∑ d ∈ Finset.Icc 1 N, w d * |v d - L| ) / ε ), Filter.eventually_ge_atTop N ] with q hq₁ hq₂; simp_all +decide [ abs_div, div_lt_iff₀ ];
  rw [ div_lt_iff₀ ] <;> cases abs_cases ( ∑ d ∈ Finset.Icc 1 q, w d ) <;> nlinarith [ hN q hq₂, abs_nonneg ( ∑ d ∈ Finset.Icc 1 q, w d * ( v d - L ) ) ]

end QRuler
