import RequestProject.ManuscriptMoments
import RequestProject.ManuscriptConcentration

/-! # Rounding the sample size and concentrating the two additive statistics -/

open Filter MeasureTheory ProbabilityTheory

namespace QRuler.Manuscript

/-- Number of blocks sampled at density `α = L - 2ε`. -/
noncomputable def drawCount (h : ℕ) (a α : ℝ) : ℕ := ⌊α * totalMass h a⌋₊

theorem totalMass_tendsto_atTop {a : ℝ} (ha : 1 ≤ a) :
    Tendsto (fun h : ℕ => totalMass h a) atTop atTop := by
  have htwo : (4:ℝ) ≤ 2^(a+1) := by
    have H := Real.rpow_le_rpow_of_exponent_le (x := (2:ℝ)) (by norm_num)
      (show (2:ℝ) ≤ a+1 by linarith)
    norm_num at H
    exact H
  have hpos : 0 < ((2:ℝ)^(a+1)-2)/(a+1) := div_pos (by linarith) (by linarith)
  have hpow := (tendsto_rpow_atTop (show 0 < a+1 by linarith)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have H := (totalMass_scaled ha).pos_mul_atTop hpos hpow
  apply H.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with h hh
  exact div_mul_cancel₀ _ (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hh) _).ne'

theorem draw_ratio {a α : ℝ} (ha : 1 ≤ a) (hα : 0 < α) :
    Tendsto (fun h : ℕ => (drawCount h a α : ℝ)/totalMass h a) atTop (nhds α) := by
  have hbig : Tendsto (fun h : ℕ => (1:ℝ)/totalMass h a) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (totalMass_tendsto_atTop ha)
  have herr :
      Tendsto (fun h : ℕ => (α*totalMass h a-(drawCount h a α : ℝ))/totalMass h a)
        atTop (nhds 0) := by
    apply squeeze_zero' _ _ hbig
    · filter_upwards [eventually_ge_atTop 4] with h hh
      have hp := totalMass_pos hh ha
      exact div_nonneg (sub_nonneg.mpr (Nat.floor_le (mul_nonneg hα.le hp.le))) hp.le
    · filter_upwards [eventually_ge_atTop 4] with h hh
      have hp := totalMass_pos hh ha
      unfold drawCount
      exact div_le_div_of_nonneg_right (by linarith [Nat.lt_floor_add_one (α*totalMass h a)]) hp.le
  have H := (tendsto_const_nhds (x := α)).sub herr
  simp only [sub_zero] at H
  apply H.congr'
  filter_upwards [eventually_ge_atTop 4] with h hh
  have hp := totalMass_pos hh ha
  field_simp <;> ring

theorem drawCount_scaled {a α : ℝ} (ha : 1 ≤ a) (hα : 0 < α) :
    Tendsto (fun h : ℕ => (drawCount h a α : ℝ)/(h:ℝ)^(a+1)) atTop
      (nhds (α*((2^(a+1)-2)/(a+1)))) := by
  apply ((draw_ratio ha hα).mul (totalMass_scaled ha)).congr'
  filter_upwards [eventually_ge_atTop 4] with h hh
  exact div_mul_div_cancel₀ (totalMass_pos hh ha).ne'

/-- The exact mean for any additive statistic, defined for every scale. -/
noncomputable def additiveMean (h : ℕ) (a α : ℝ) (F : Block h → ℝ) : ℝ :=
  (drawCount h a α : ℝ) * ((∑ b, mass a b * F b) / totalMass h a)

private theorem additive_mean_scaled {a α p c : ℝ} (ha : 1 ≤ a) (hα : 0 < α)
    (F : (h : ℕ) → Block h → ℝ)
    (hF : Tendsto (fun h : ℕ => (∑ b, mass a b * F h b)/(h:ℝ)^p) atTop (nhds c)) :
    Tendsto (fun h : ℕ => additiveMean h a α (F h)/(h:ℝ)^p) atTop (nhds (α*c)) := by
  refine ((draw_ratio ha hα).mul hF).congr' (Eventually.of_forall fun h => ?_)
  unfold additiveMean
  ring

theorem gap_mean_scaled {a α : ℝ} (ha : 1 ≤ a) (hα : 0 < α) :
    Tendsto (fun h : ℕ => additiveMean h a α (fun b => (word b).length)/(h:ℝ)^(a+1))
      atTop (nhds (α*(2^(a+1)/(a+1)))) :=
  additive_mean_scaled ha hα (fun _ b => (word b).length) (weighted_length_scaled ha)

theorem diameter_mean_scaled {a α : ℝ} (ha : 1 ≤ a) (hα : 0 < α) :
    Tendsto (fun h : ℕ => additiveMean h a α (fun b => (word b).sum)/(h:ℝ)^(a+2))
      atTop (nhds (α*(2^(a+2)/(a+2)))) :=
  additive_mean_scaled ha hα (fun _ b => (word b).sum) (weighted_diameter_scaled ha)

theorem gap_chebyshev {h : ℕ} (hh : 4 ≤ h) {a : ℝ} (ha : 1 ≤ a)
    {α t : ℝ} (ht : 0 < t) :
    draws hh ha (drawCount h a α) {ω | t ≤ |(∑ i : Fin (drawCount h a α), (word (ω i)).length) -
      additiveMean h a α (fun b => (word b).length)|} ≤ ENNReal.ofReal (drawCount h a α/t^2) := by
  have hF (b : Block h) : ((word b).length:ℝ) ∈ Set.Icc 1 3 := by
    cases b <;> norm_num [word, Set.mem_Icc]
  simpa [additiveMean, Nat.cast_sum, show (((3:ℝ)-1)/2)^2 = 1 by norm_num] using
    chebyshev_draw_sum hh ha (drawCount h a α)
    (fun b => ((word b).length:ℝ)) hF ht

theorem diameter_chebyshev {h : ℕ} (hh : 4 ≤ h) {a : ℝ} (ha : 1 ≤ a)
    {α t : ℝ} (ht : 0 < t) :
    draws hh ha (drawCount h a α) {ω | t ≤ |(∑ i : Fin (drawCount h a α), (word (ω i)).sum) -
      additiveMean h a α (fun b => (word b).sum)|} ≤
      ENNReal.ofReal ((drawCount h a α:ℝ)*(2*h)^2/t^2) := by
  have hF (b : Block h) : ((word b).sum:ℝ) ∈ Set.Icc (h:ℝ) (5*h) := by
    obtain ⟨hl, hu⟩ := word_weight_bounds b
    exact ⟨by exact_mod_cast hl.le, by exact_mod_cast hu⟩
  simpa [additiveMean, Nat.cast_sum, show ((5*(h:ℝ))-h)/2 = 2*h by ring] using
    chebyshev_draw_sum hh ha (drawCount h a α) (fun b => ((word b).sum:ℝ)) hF ht

private theorem tail_scale_tendsto {a α γ : ℝ} (ha : 1 ≤ a) (hα : 0 < α) (hγ : 0 < γ) :
    Tendsto (fun h : ℕ =>
      (drawCount h a α:ℝ)/(γ*(h:ℝ)^(a+1))^2) atTop (nhds 0) := by
  have hp := (tendsto_rpow_atTop (show 0 < a+1 by linarith)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hz : Tendsto (fun h : ℕ => (1/γ^2)/(h:ℝ)^(a+1)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hp
  have H := (drawCount_scaled ha hα).mul hz
  simp only [mul_zero] at H
  apply H.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with h hh
  have hH : 0 < (h:ℝ)^(a+1) := Real.rpow_pos_of_pos (by exact_mod_cast hh) _
  field_simp <;> ring

private theorem tail_diameter_scale_tendsto {a α γ : ℝ} (ha : 1 ≤ a) (hα : 0 < α) (hγ : 0 < γ) :
    Tendsto (fun h : ℕ =>
      (drawCount h a α:ℝ)*(2*(h:ℝ))^2/(γ*(h:ℝ)^(a+2))^2) atTop (nhds 0) := by
  have H := (tail_scale_tendsto ha hα hγ).const_mul 4
  simp only [mul_zero] at H
  apply H.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with h hh
  have hH : (0:ℝ) < h := by exact_mod_cast hh
  have hp : 0 < (h:ℝ)^(a+1) := by positivity
  have he : (h:ℝ)^(a+2) = (h:ℝ)^(a+1)*h := by
    rw [show a+2 = a+1+1 by ring, Real.rpow_add_one hH.ne']
  rw [he]
  field_simp
  <;> ring

/-- The product model gives the first two high-probability properties of the
manuscript with the stated constants, at every sufficiently large scale. -/
theorem additive_bad_events_small {a L ε ε' : ℝ} (ha : 1 ≤ a) (he : 0 < ε) (heL : ε < L/4)
    (hε' : 0 < ε') :
    ∀ᶠ h : ℕ in atTop, 4 ≤ h ∧ ∀ hh : 4 ≤ h,
      (draws hh ha (drawCount h a (L-2*ε))).real
        {ω | (∑ i : Fin (drawCount h a (L-2*ε)), ((word (ω i)).length:ℝ)) <
          (L-3*ε)*(2^(a+1)/(a+1))*(h:ℝ)^(a+1)} ≤ ε' ∧
      (draws hh ha (drawCount h a (L-2*ε))).real
        {ω | (L-ε)*(2^(a+2)/(a+2))*(h:ℝ)^(a+2) <
          ∑ i : Fin (drawCount h a (L-2*ε)), ((word (ω i)).sum:ℝ)} ≤ ε' := by
  let α := L-2*ε
  let c := (2:ℝ)^(a+1)/(a+1)
  let c' := (2:ℝ)^(a+2)/(a+2)
  let γ := (ε*c)/2
  let γ' := (ε*c')/2
  have hα : 0 < α := by dsimp [α]; linarith
  have hc : 0 < c := by dsimp [c]; positivity
  have hc' : 0 < c' := by dsimp [c']; positivity
  have hγ : 0 < γ := by dsimp [γ]; positivity
  have hγ' : 0 < γ' := by dsimp [γ']; positivity
  have hlt : (L-3*ε)*c+γ < α*c := by dsimp [γ, α]; nlinarith [mul_pos he hc]
  have hgt : α*c' < (L-ε)*c'-γ' := by dsimp [γ', α]; nlinarith [mul_pos he hc']
  filter_upwards [eventually_ge_atTop 4, (gap_mean_scaled ha hα).eventually (eventually_gt_nhds hlt),
    (diameter_mean_scaled ha hα).eventually (eventually_lt_nhds hgt),
    (tail_scale_tendsto ha hα hγ).eventually (eventually_lt_nhds hε'),
    (tail_diameter_scale_tendsto ha hα hγ').eventually (eventually_lt_nhds hε')]
    with h hh hg hd hgsmall hdsmall
  have hpos : (0:ℝ) < h := by exact_mod_cast (show 0 < h by omega)
  refine ⟨hh, fun hh' => ⟨?_, ?_⟩⟩
  · have hH : 0 < (h:ℝ)^(a+1) := Real.rpow_pos_of_pos hpos _
    have hg' := (lt_div_iff₀ hH).mp hg
    have H := gap_chebyshev hh' ha (α := α) (mul_pos hγ hH)
    let S : Set (Fin (drawCount h a α) → Block h) := {ω |
      γ*(h:ℝ)^(a+1) ≤ |((∑ i : Fin (drawCount h a α), (word (ω i)).length : ℕ):ℝ) -
        additiveMean h a α (fun b => (word b).length)|}
    change draws hh' ha (drawCount h a α) S ≤ _ at H
    refine (measureReal_mono (s₂ := S) (μ := draws hh' ha (drawCount h a α)) ?_ (measure_ne_top _ _)).trans ?_
    · intro ω hω
      change (∑ i : Fin (drawCount h a α), ((word (ω i)).length:ℝ)) <
        (L-3*ε)*c*(h:ℝ)^(a+1) at hω
      rw [← Nat.cast_sum] at hω
      change γ*(h:ℝ)^(a+1) ≤ |((∑ i : Fin (drawCount h a α), (word (ω i)).length : ℕ):ℝ) -
        additiveMean h a α (fun b => (word b).length)|
      rw [abs_of_nonpos (by linarith [mul_pos hγ hH])]
      linarith
    · rw [measureReal_def]
      exact ((ENNReal.toReal_mono ENNReal.ofReal_ne_top H).trans_eq
        (ENNReal.toReal_ofReal (by positivity))).trans hgsmall.le
  · have hH : 0 < (h:ℝ)^(a+2) := Real.rpow_pos_of_pos hpos _
    have hd' := (div_lt_iff₀ hH).mp hd
    have H := diameter_chebyshev hh' ha (α := α) (mul_pos hγ' hH)
    let S : Set (Fin (drawCount h a α) → Block h) := {ω |
      γ'*(h:ℝ)^(a+2) ≤ |((∑ i : Fin (drawCount h a α), (word (ω i)).sum : ℕ):ℝ) -
        additiveMean h a α (fun b => (word b).sum)|}
    change draws hh' ha (drawCount h a α) S ≤ _ at H
    refine (measureReal_mono (s₂ := S) (μ := draws hh' ha (drawCount h a α)) ?_ (measure_ne_top _ _)).trans ?_
    · intro ω hω
      change (L-ε)*c'*(h:ℝ)^(a+2) <
        (∑ i : Fin (drawCount h a α), ((word (ω i)).sum:ℝ)) at hω
      rw [← Nat.cast_sum] at hω
      change γ'*(h:ℝ)^(a+2) ≤ |((∑ i : Fin (drawCount h a α), (word (ω i)).sum : ℕ):ℝ) -
        additiveMean h a α (fun b => (word b).sum)|
      rw [abs_of_nonneg (by linarith [mul_pos hγ' hH])]
      linarith
    · rw [measureReal_def]
      exact ((ENNReal.toReal_mono ENNReal.ofReal_ne_top H).trans_eq
        (ENNReal.toReal_ofReal (by positivity))).trans hdsmall.le

end QRuler.Manuscript
