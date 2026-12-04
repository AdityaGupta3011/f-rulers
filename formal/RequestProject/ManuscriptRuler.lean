import RequestProject.ManuscriptCaps
import RequestProject.GapWords

/-! # Converting a positive gap word into a ruler -/

open GeneralA QRuler.Construction Filter
namespace QRuler.Manuscript

theorem marks_of_word (w : List ℕ) (hw : ∀ d ∈ w, 0 < d) :
    ∃ A : Finset ℤ, A.card = w.length+1 ∧ diamN A = w.sum ∧
      ∀ d : ℕ, 0 < d → rA A d = windowCount w d := by
  let S := Finset.range (w.length+1)
  let A := S.image (psum w)
  have hmono : StrictMonoOn (psum w) (S : Set ℕ) := by
    intro i hi j hj hij
    exact psum_lt_of_pos hw hij (by have := Finset.mem_range.mp hj; omega)
  have hz : 0 ∈ A := Finset.mem_image.mpr ⟨0, by simp [S], by simp [psum]⟩
  have hN : (w.sum:ℤ) ∈ A := Finset.mem_image.mpr
    ⟨w.length, by simp [S], by simp [psum]⟩
  refine ⟨A, ?_, ?_, ?_⟩
  · dsimp [A]
    rw [Finset.card_image_of_injOn hmono.injOn, Finset.card_range]
  · have hn : A.Nonempty := ⟨0, hz⟩
    have hmin : A.min' hn = 0 := le_antisymm (A.min'_le _ hz) <| by
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (A.min'_mem hn)
      rw [← hi]
      exact Int.natCast_nonneg _
    have hmax : A.max' hn = (w.sum:ℤ) := le_antisymm
      (by
        obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (A.max'_mem hn)
        rw [← hi]
        exact psum_le_sum w i)
      (A.le_max' _ hN)
    rw [diamN, diam, dif_pos hn, hmin, hmax, sub_zero, Int.toNat_natCast]
  · intro d hd
    symm
    unfold windowCount rA
    apply Finset.card_bij (fun p _ => (psum w p.1, psum w p.2))
    · intro p hp
      obtain ⟨hprod, _, hdiff⟩ := Finset.mem_filter.mp hp
      obtain ⟨hi,hj⟩ := Finset.mem_product.mp hprod
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_image_of_mem _ hi, Finset.mem_image_of_mem _ hj⟩, hdiff⟩
    · intro p hp q hq he
      have ⟨hi,hj⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
      have ⟨hi',hj'⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hq).1
      exact Prod.ext (hmono.injOn hi hi' (congrArg Prod.fst he))
        (hmono.injOn hj hj' (congrArg Prod.snd he))
    · intro p hp
      obtain ⟨hprod, hdiff⟩ := Finset.mem_filter.mp hp
      obtain ⟨hx,hy⟩ := Finset.mem_product.mp hprod
      obtain ⟨i,hi,he⟩ := Finset.mem_image.mp hx
      obtain ⟨j,hj,he'⟩ := Finset.mem_image.mp hy
      have hlt : i < j := by
        by_contra! hcontra
        have h := hmono.monotoneOn hj hi hcontra
        omega
      refine ⟨(i,j), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hi,hj⟩, hlt, ?_⟩, Prod.ext he he'⟩
      rwa [he,he']

/-- Four marks with distinct positive differences have diameter at least six. -/
theorem four_mark_golomb_lower {A : Finset ℤ} (hA : IsFRuler (fun _ => ((1:ℕ):ℝ)) A)
    (hc : A.card = 4) :
    6 ≤ diamN A := by
  let P := (A ×ˢ A).filter (fun p => p.1 < p.2)
  let Q := P.image Prod.swap
  have hP (p : ℤ × ℤ) : p ∈ P ↔ p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 < p.2 := by
    simp [P, and_assoc]
  have hQ (p : ℤ × ℤ) : p ∈ Q ↔ p.1 ∈ A ∧ p.2 ∈ A ∧ p.2 < p.1 := by
    rcases p with ⟨x,y⟩
    constructor
    · intro hp
      obtain ⟨q,hq,he⟩ := Finset.mem_image.mp hp
      obtain ⟨hu,hv,hl⟩ := (hP q).mp hq
      have hx : q.2 = x := congrArg Prod.fst he
      have hy : q.1 = y := congrArg Prod.snd he
      exact ⟨hx ▸ hv, hy ▸ hu, hy ▸ hx ▸ hl⟩
    · rintro ⟨hx,hy,hl⟩
      exact Finset.mem_image.mpr ⟨(y,x), (hP (y,x)).mpr ⟨hy,hx,hl⟩, rfl⟩
  have he : P ∪ Q = A.offDiag := by
    ext p
    simp only [Finset.mem_union, hP, hQ, Finset.mem_offDiag]
    constructor
    · rintro (⟨hx,hy,hlt⟩ | ⟨hx,hy,hgt⟩)
      · exact ⟨hx,hy,hlt.ne⟩
      · exact ⟨hx,hy,hgt.ne'⟩
    · rintro ⟨hx,hy,hne⟩
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inl ⟨hx,hy,hlt⟩
      · exact Or.inr ⟨hx,hy,hgt⟩
  have hdisj : Disjoint P Q := Finset.disjoint_left.mpr fun p hp hq =>
    (lt_asymm ((hP p).mp hp).2.2) ((hQ p).mp hq).2.2
  have hcard := Finset.card_union_of_disjoint hdisj
  rw [he, Finset.offDiag_card, hc, show Q.card = P.card from
    Finset.card_image_of_injective P Prod.swap_injective] at hcard
  have hp6 : P.card = 6 := by omega
  have hn : A.Nonempty := Finset.card_pos.mp (by omega)
  have hd : P.card ≤ (Finset.Icc (1:ℤ) (diam A)).card := by
    apply Finset.card_le_card_of_injOn (fun p : ℤ × ℤ => p.2-p.1)
    · intro p hp
      obtain ⟨hx,hy,hlt⟩ := (hP p).mp hp
      change p.2-p.1 ∈ Finset.Icc (1:ℤ) (diam A)
      refine Finset.mem_Icc.mpr ⟨by omega, ?_⟩
      rw [diam, dif_pos hn]
      exact sub_le_sub (A.le_max' _ hy) (A.min'_le _ hx)
    · intro p hp q hq heq
      obtain ⟨hx,hy,hlt⟩ := (hP p).mp hp
      obtain ⟨hu,hv,hlt'⟩ := (hP q).mp hq
      have hb : rA A (p.2-p.1) ≤ 1 := by
        have H := hA (p.2-p.1) (by omega)
        change (rA A (p.2-p.1):ℝ) ≤ ((1:ℕ):ℝ) at H
        exact_mod_cast H
      change p.2-p.1 = q.2-q.1 at heq
      exact Finset.card_le_one_iff.mp hb
        (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx,hy⟩,rfl⟩)
        (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu,hv⟩,heq.symm⟩)
  rw [hp6, Int.card_Icc, add_sub_cancel_right] at hd
  exact hd

/-- The four-mark Golomb ruler exhibited in the manuscript is optimal. -/
theorem four_mark_golomb_diameter : Df (fun _ => 1) 4 = 6 := by
  let A : Finset ℤ := {0,1,4,6}
  have hA : IsFRuler (fun _ => ((1:ℕ):ℝ)) A := by
    intro d hd
    by_cases hd' : d ≤ 6
    · have hcount : rA A d ≤ 1 := by interval_cases d <;> decide
      change (rA A d : ℝ) ≤ ((1:ℕ):ℝ)
      exact_mod_cast hcount
    · have hz : rA A d = 0 := by
        unfold rA
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro p hp he
        have h := Finset.mem_product.mp hp
        simp [A] at h
        omega
      simp [hz]
  have hcard : A.card = 4 := by decide
  have hdiam : diamN A = 6 := by
    have hn : A.Nonempty := Finset.card_pos.mp (by omega)
    have h₁ : A.min' hn = 0 := (A.min'_eq_iff hn 0).mpr ⟨by decide, by
      intro x hx
      simp [A] at hx
      omega⟩
    have h₂ : A.max' hn = 6 := (A.max'_eq_iff hn 6).mpr ⟨by decide, by
      intro x hx
      simp [A] at hx
      omega⟩
    rw [diamN, diam, dif_pos hn, h₁, h₂]
    decide
  apply le_antisymm
  · exact (Lf_le_of_ruler _ _ _ hA hcard.ge).trans hdiam.le
  · obtain ⟨B, hB, hc, hd⟩ := exists_ruler_diam_eq_Df (fun _ => 1) (Eventually.of_forall fun _ => le_rfl) 4
    rw [← hd]
    exact four_mark_golomb_lower hB hc

end QRuler.Manuscript
