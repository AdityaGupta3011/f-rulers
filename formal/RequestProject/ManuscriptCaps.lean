import RequestProject.FDefs

/-!
# Rulers with natural-valued caps

The manuscript permits a cap of zero at any finite set of distances. Dilating a
Golomb ruler past these distances gives a witness for the minimum diameter.
-/

open Filter

namespace QRuler

/-- The manuscript's minimum diameter for a natural-valued cap. -/
noncomputable def Df (f : ℕ → ℕ) : ℕ → ℕ := Lf (fun d => (f d : ℝ))

theorem eventually_pos_cap {f : ℕ → ℕ} {a L : ℝ} (hL : 0 < L)
    (hlim : Tendsto (fun d : ℕ => (f d : ℝ) / (d : ℝ) ^ a) atTop (nhds L)) :
    ∀ᶠ d in atTop, 1 ≤ f d := by
  filter_upwards [hlim.eventually (eventually_gt_nhds hL)] with d hd
  by_contra! hz
  have : f d = 0 := by omega
  simp [this] at hd

/-- Scaling preserves the number of representations of each scaled distance. -/
theorem rA_image_mul (A : Finset ℤ) {k : ℤ} (hk : 0 < k) (d : ℤ) :
    rA (A.image (fun x => k * x)) (k * d) = rA A d := by
  classical
  let scale : ℤ × ℤ → ℤ × ℤ := fun p => (k * p.1, k * p.2)
  have hinj : Function.Injective scale := by
    intro p q heq
    exact Prod.ext (mul_left_cancel₀ hk.ne' (congrArg Prod.fst heq))
      (mul_left_cancel₀ hk.ne' (congrArg Prod.snd heq))
  unfold rA
  conv_rhs => rw [← Finset.card_image_of_injective _ hinj]
  congr 1
  ext ⟨x, y⟩
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_product, Prod.exists]
  constructor
  · rintro ⟨⟨⟨u, hu, rfl⟩, ⟨v, hv, rfl⟩⟩, he⟩
    exact ⟨u, v, ⟨⟨hu, hv⟩, mul_left_cancel₀ hk.ne' (by simpa [mul_sub] using he)⟩, rfl⟩
  · rintro ⟨u, v, ⟨⟨hu, hv⟩, he⟩, hp⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
    exact ⟨⟨⟨u, hu, rfl⟩, ⟨v, hv, rfl⟩⟩, by rw [← mul_sub, he]⟩

theorem diamSetF_nonempty_of_eventually_pos (f : ℕ → ℕ)
    (hf : ∀ᶠ d in atTop, 1 ≤ f d) (n : ℕ) :
    (diamSetF (fun d => (f d : ℝ)) n).Nonempty := by
  classical
  obtain ⟨K, hK⟩ := eventually_atTop.mp hf
  obtain ⟨A, hA, hn⟩ := exists_FRuler (fun _ => 1) (fun _ _ => le_rfl) n
  let k : ℤ := (K : ℤ) + 1
  have hk : 0 < k := by dsimp [k]; omega
  let B := A.image (fun x => k * x)
  refine ⟨diamN B, B, ?_, ?_, rfl⟩
  · intro d hd
    change (rA B d : ℝ) ≤ (f d.toNat : ℝ)
    by_cases hempty : rA B d = 0
    · simp [hempty]
    obtain ⟨⟨x, y⟩, hxy⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hempty)
    rcases Finset.mem_filter.mp hxy with ⟨hmem, he⟩
    rcases Finset.mem_product.mp hmem with ⟨hx, hy⟩
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hy
    change k * v - k * u = d at he
    rw [← mul_sub] at he
    have hdiff : 0 < v - u := pos_of_mul_pos_right (he.symm ▸ (show 0 < d by omega)) hk.le
    have hkd : k ≤ d := he ▸ (by simpa using mul_le_mul_of_nonneg_left (show (1 : ℤ) ≤ v-u by omega) hk.le)
    have hbudget := hK d.toNat (by dsimp [k] at hkd; omega)
    have hcount : (rA B d : ℝ) ≤ 1 := by
      rw [← he, rA_image_mul A hk]
      exact hA _ (by omega)
    exact hcount.trans (by exact_mod_cast hbudget)
  · exact (Finset.card_image_of_injective _ (mul_right_injective₀ hk.ne')).trans hn

/-- An actual ruler attains the manuscript's minimum diameter. -/
theorem exists_ruler_diam_eq_Df (f : ℕ → ℕ) (hf : ∀ᶠ d in atTop, 1 ≤ f d) (n : ℕ) :
    ∃ A : Finset ℤ, IsFRuler (fun d => (f d : ℝ)) A ∧ A.card = n ∧ diamN A = Df f n :=
  Nat.sInf_mem (diamSetF_nonempty_of_eventually_pos f hf n)

end QRuler
