import RequestProject.ManuscriptStarts
import RequestProject.ManuscriptConcentration
import RequestProject.LocalIndep

/-! # Sample windows, their means, and their local dependence -/

open GeneralA QRuler.Construction MeasureTheory ProbabilityTheory
namespace QRuler.Manuscript

def sampleTail {h n : ℕ} (ω : Fin n → Block h) (i : ℕ) : List ℕ :=
  ((List.ofFn (fun j => word (ω j))).drop (i+1)).flatten

def sampleStartCount {h n : ℕ} (ω : Fin n → Block h) (i d : ℕ) : ℕ :=
  if hi : i < n then startCount (ω ⟨i,hi⟩) (sampleTail ω i) d else 0

theorem sampleStartCount_cons_zero {h n : ℕ} (b : Block h) (ω : Fin n → Block h) (d : ℕ) :
    sampleStartCount (Fin.cons b ω) 0 d = startCount b (concatSample ω) d := by
  simp [sampleStartCount, sampleTail, concatSample, List.ofFn_succ]

theorem sampleStartCount_cons_succ {h n : ℕ} (b : Block h) (ω : Fin n → Block h) (i d : ℕ) :
    sampleStartCount (Fin.cons b ω) (i+1) d = sampleStartCount ω i d := by
  by_cases hi : i < n
  · have hs : i+1 < n+1 := by omega
    rw [sampleStartCount, dif_pos hs, sampleStartCount, dif_pos hi]
    have he : (⟨i+1,hs⟩ : Fin (n+1)) = (⟨i,hi⟩ : Fin n).succ := Fin.ext rfl
    rw [he, Fin.cons_succ]
    simp only [sampleTail, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, List.drop_succ_cons]
  · have hs : ¬i+1 < n+1 := by omega
    simp [sampleStartCount, hi, hs]

theorem concatSample_gap_gt_sqrt {h n : ℕ} (ω : Fin n → Block h) {d : ℕ}
    (hd : d ∈ concatSample ω) : Real.sqrt h < d := by
  obtain ⟨w, hw, hd⟩ := List.mem_flatten.mp hd
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hw
  exact gap_gt_sqrt (ω i) hd

theorem sampleTail_positive {h n : ℕ} (ω : Fin n → Block h) (i : ℕ) {d : ℕ}
    (hd : d ∈ sampleTail ω i) : 0 < d := by
  obtain ⟨w, hw, hd⟩ := List.mem_flatten.mp hd
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp (List.mem_of_mem_drop hw)
  exact word_positive (ω j) hd

theorem sampleStartCount_le_three {h n : ℕ} (ω : Fin n → Block h) (i d : ℕ) :
    sampleStartCount ω i d ≤ 3 := by
  unfold sampleStartCount
  split_ifs
  · exact startCount_le_three _ _ (fun _ e => sampleTail_positive ω i e) _
  · decide

theorem sum_sampleStartCount {h n : ℕ} (ω : Fin n → Block h) (d : ℕ) :
    ∑ i ∈ Finset.range n, sampleStartCount ω i d = windowCount (concatSample ω) d := by
  induction n with
  | zero => simp [windowCount, concatSample, Finset.filter_singleton]
  | succ n ih =>
    let b := ω 0
    let v (i : Fin n) := ω i.succ
    have he : Fin.cons b v = ω := by
      ext i
      cases i using Fin.cases <;> simp [b,v]
    rw [← he, Finset.sum_range_succ', sampleStartCount_cons_zero, concatSample_cons]
    simp_rw [sampleStartCount_cons_succ]
    rw [ih v, startCount_split, windowCount_append_decomp]
    ring

theorem integral_sampleStartCount {h n : ℕ} (hh : 4 ≤ h) {a : ℝ} (ha : 1 ≤ a)
    (i : ℕ) (hi : i < n) (d : ℕ) :
    ∫ ω, (sampleStartCount ω i d:ℝ) ∂draws hh ha n = startMean h a (n-i-1) d := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    rw [integral_draws_succ hh ha]
    cases i with
    | zero =>
      simp only [sampleStartCount_cons_zero, Nat.sub_zero, Nat.add_sub_cancel]
      rw [← startMean_eq_wordMean hh ha n d]
      apply Finset.sum_congr rfl
      intro b _
      rw [wordMean_eq_integral hh ha n (fun w => (startCount b w d:ℝ))]
    | succ i =>
      simp only [sampleStartCount_cons_succ, ih i (by omega), Nat.succ_sub_succ_eq_sub]
      rw [← Finset.sum_mul, sum_probability hh ha, one_mul]

theorem length_concatSample {h n : ℕ} (ω : Fin n → Block h) :
    (concatSample ω).length = ∑ i : Fin n, (word (ω i)).length := by
  simp [concatSample, List.length_flatten, List.map_ofFn, List.sum_ofFn]

theorem weight_concatSample {h n : ℕ} (ω : Fin n → Block h) :
    (concatSample ω).sum = ∑ i : Fin n, (word (ω i)).sum := by
  simp [concatSample, List.sum_flatten, List.map_ofFn, List.sum_ofFn]

private theorem take_tail_eq_of_agree {h n i k : ℕ} (ω ν : Fin n → Block h)
    (he : ∀ j : Fin n, i+1 ≤ j.val → j.val < i+1+k → ω j = ν j) :
    ((List.ofFn (fun j => word (ω j))).drop (i+1)).take k =
      ((List.ofFn (fun j => word (ν j))).drop (i+1)).take k := by
  apply List.ext_getElem
  · simp
  · intro j hj hk
    have hJ : j < k ∧ i+1+j < n := by
      simp only [List.length_take, List.length_drop, List.length_ofFn] at hj
      omega
    simp only [List.getElem_take, List.getElem_drop, List.getElem_ofFn]
    congr 1
    exact he ⟨i+1+j, hJ.2⟩ (by change i+1 ≤ i+1+j; omega)
      (by change i+1+j < i+1+k; omega)

/-- The residue coloring only needs a window of `rho h d` coordinates. -/
theorem sampleStartCount_local {h n : ℕ} (ω ν : Fin n → Block h) (i d : ℕ)
    (he : ∀ j : Fin n, i ≤ j.val → j.val < i+rho h d → ω j = ν j) :
    sampleStartCount ω i d = sampleStartCount ν i d := by
  by_cases hi : i < n
  · let b := ω ⟨i,hi⟩
    have hb : ω ⟨i,hi⟩ = ν ⟨i,hi⟩ :=
      he ⟨i,hi⟩ le_rfl (by change i < i+rho h d; have := one_le_rho h d; omega)
    simp only [sampleStartCount, dif_pos hi, startCount_split, ← hb]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    let r := rho h d - 1
    let t := (d:ℤ)-sufWt (word b) j
    have ht : t < ((r*(h+1):ℕ):ℤ) := by
      have hp := one_le_sufWt_of_pos (fun _ e => word_positive b e) (Finset.mem_range.mp hj)
      have hd : (d:ℤ) ≤ ((r*(h+1):ℕ):ℤ) := by exact_mod_cast le_rho_pred_mul h d
      exact (sub_lt_self _ (lt_of_lt_of_le (by decide : (0:ℤ)<1) hp)).trans_le hd
    have hcut (v : Fin n → Block h) :
        prefWC (sampleTail v i) t =
          prefWC (((List.ofFn (fun k => word (v k))).drop (i+1)).take r).flatten t := by
      apply prefWC_flatten_take
      · intro w hw
        obtain ⟨k, rfl⟩ := List.mem_ofFn.mp (List.mem_of_mem_drop hw)
        exact (word_weight_bounds (v k)).1
      · exact ht
    rw [hcut ω, hcut ν, take_tail_eq_of_agree]
    intro k h₁ h₂
    exact he k (by omega) (by dsimp [r] at h₂; omega)
  · simp [sampleStartCount, hi]

theorem indep_sampleStartCount_class {h n d : ℕ} (hh : 4 ≤ h) {a : ℝ} (ha : 1 ≤ a)
    (c : Fin (rho h d)) :
    iIndepFun (fun (i : {i : Fin n // color h d i = c}) (ω : Fin n → Block h) =>
      (sampleStartCount ω i.val.val d:ℝ)) (draws hh ha n) := by
  classical
  letI : Nonempty (Block h) := by
    rcases isEmpty_or_nonempty (Block h) with hB | hB
    · letI := hB
      have hp := totalMass_pos hh ha
      simp [totalMass] at hp
    · exact hB
  let F (o : Option (Fin n)) (ω : Fin n → Block h) : ℝ :=
    o.elim 0 (fun i => if color h d i = c then (sampleStartCount ω i.val d:ℝ) else 0)
  have hF : iIndepFun F (draws hh ha n) := by
    unfold draws
    apply iIndepFun_of_owner (ownerOf h d c) F (fun _ => Measurable.of_discrete)
    rintro (_ | i) ω ν he
    · rfl
    · dsimp [F]
      split_ifs with hi
      · rw [sampleStartCount_local ω ν]
        intro j hj₁ hj₂
        exact he j (ownerOf_eq_some c i j hi hj₁ hj₂)
      · rfl
  have hinj : Function.Injective (fun i : {i : Fin n // color h d i = c} => some i.val) :=
    fun _ _ e => Subtype.ext (Option.some.inj e)
  convert hF.precomp hinj using 1
  ext i ω
  simp [F, i.property]

private theorem prefWC_zero_below_gaps (w : List ℕ) (d : ℕ) (hg : ∀ x ∈ w, d < x) :
    prefWC w d = 0 := by
  rw [prefWC, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro i hi
  have hi' := (Finset.mem_Icc.mp hi)
  intro he
  cases w with
  | nil => simp at hi'; omega
  | cons x w =>
    have hx := hg x List.mem_cons_self
    cases i with
    | zero => omega
    | succ i =>
      have he' : ((x + (w.take i).sum : ℕ):ℤ) = d := by
        simpa [psum, Nat.cast_add] using he
      omega

theorem windows_zero_below_sqrt {h n d : ℕ} (ω : Fin n → Block h) (hd : (d:ℝ) < Real.sqrt h) :
    windowCount (concatSample ω) d = 0 := by
  rw [← sum_sampleStartCount]
  apply Finset.sum_eq_zero
  intro i hi
  simp only [sampleStartCount, dif_pos (Finset.mem_range.mp hi), startCount]
  apply Finset.sum_eq_zero
  intro j _
  apply prefWC_zero_below_gaps
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · exact_mod_cast hd.trans (gap_gt_sqrt _ (List.mem_of_mem_drop hx))
  · obtain ⟨w, hw, hmem⟩ := List.mem_flatten.mp hx
    obtain ⟨l, rfl⟩ := List.mem_ofFn.mp (List.mem_of_mem_drop hw)
    exact_mod_cast hd.trans (gap_gt_sqrt (ω l) hmem)

theorem weight_concatSample_upper {h n : ℕ} (ω : Fin n → Block h) :
    (concatSample ω).sum ≤ 5*h*n := by
  rw [weight_concatSample]
  calc
    _ ≤ ∑ _ : Fin n, 5*h := Finset.sum_le_sum fun i _ => (word_weight_bounds (ω i)).2
    _ = _ := by simp [mul_comm]

end QRuler.Manuscript
