import RequestProject.ManuscriptCapProbability
import RequestProject.ManuscriptRuler
import RequestProject.ManuscriptAssembly

/-! # The scaled random construction and the manuscript's main theorem -/

open Filter MeasureTheory ProbabilityTheory
namespace QRuler.Manuscript

theorem scale_construction {f : ℕ → ℕ} {a L ε : ℝ} (ha : 1 ≤ a) (hL : 0 < L)
    (he : 0 < ε) (heL : ε < L/4)
    (hlim : Tendsto (fun d : ℕ => (f d:ℝ)/(d:ℝ)^a) atTop (nhds L)) :
    ScaleConstruction f a L ε := by
  filter_upwards [additive_bad_events_small ha he heL (show (0:ℝ) < 1/4 by norm_num),
    cap_bad_event_small ha hL he heL (show (0:ℝ) < 1/4 by norm_num) f hlim]
    with h hsum hcap
  obtain ⟨hh, hx⟩ := hsum
  obtain ⟨hgap, hdiam⟩ := hx hh
  have hgood := hcap.2 hh
  let n := drawCount h a (L-2*ε)
  let μ := draws hh ha n
  letI : IsProbabilityMeasure μ := by dsimp [μ]; infer_instance
  let Eg : Set (Fin n → Block h) := {ω |
    (∑ i : Fin n, ((word (ω i)).length:ℝ)) < (L-3*ε)*(2^(a+1)/(a+1))*(h:ℝ)^(a+1)}
  let Ed : Set (Fin n → Block h) := {ω |
    (L-ε)*(2^(a+2)/(a+2))*(h:ℝ)^(a+2) < (∑ i : Fin n, ((word (ω i)).sum:ℝ))}
  let Ev : Set (Fin n → Block h) := {ω |
    ∃ d : ℕ, 0 < d ∧ f d < GeneralA.windowCount (concatSample ω) d}
  have hg : μ.real Eg ≤ 1/4 := hgap
  have hd : μ.real Ed ≤ 1/4 := hdiam
  have hv : μ.real Ev ≤ 1/4 := hgood
  have hE : ∃ ω : Fin n → Block h, ω ∉ Eg ∧ ω ∉ Ed ∧ ω ∉ Ev := by
    by_contra H
    have hU : (Set.univ : Set (Fin n → Block h)) ⊆ (Eg ∪ Ed) ∪ Ev := by
      intro ω _
      by_cases hω : ω ∈ Eg
      · exact Or.inl (Or.inl hω)
      by_cases hδ : ω ∈ Ed
      · exact Or.inl (Or.inr hδ)
      exact Or.inr (by by_contra hb; exact H ⟨ω,hω,hδ,hb⟩)
    have hu := measureReal_mono (μ := μ) hU (measure_ne_top _ _)
    have hu₁ := measureReal_union_le (μ := μ) (Eg ∪ Ed) Ev
    have hu₂ := measureReal_union_le (μ := μ) Eg Ed
    have hone : μ.real Set.univ = 1 := by simp [μ]
    linarith only [hu, hu₁, hu₂, hone, hg, hd, hv]
  obtain ⟨ω, hgω, hdω, hvω⟩ := hE
  have hpos (x : ℕ) (hx : x ∈ concatSample ω) : 0 < x := by
    exact_mod_cast (Real.sqrt_nonneg (h:ℝ)).trans_lt (concatSample_gap_gt_sqrt ω hx)
  obtain ⟨A, hAcard, hAdiam, hAcount⟩ := marks_of_word (concatSample ω) hpos
  refine ⟨A, ?_, ?_, ?_⟩
  · intro d hd₁
    have hd' : 0 < d.toNat := by omega
    have heq : (d.toNat:ℤ) = d := by omega
    have hb : GeneralA.windowCount (concatSample ω) d.toNat ≤ f d.toNat := by
      by_contra! H
      exact hvω ⟨d.toNat, hd', H⟩
    have H := hAcount d.toNat hd'
    rw [heq] at H
    change (rA A d:ℝ) ≤ (f d.toNat:ℝ)
    rw [H]
    exact Nat.cast_le.mpr hb
  · change ¬ (∑ i : Fin n, ((word (ω i)).length:ℝ)) <
      (L-3*ε)*(2^(a+1)/(a+1))*(h:ℝ)^(a+1) at hgω
    rw [hAcard, length_concatSample, Nat.cast_add, Nat.cast_sum]
    exact (le_of_not_gt hgω).trans (le_add_of_nonneg_right (by positivity))
  · change ¬ (L-ε)*(2^(a+2)/(a+2))*(h:ℝ)^(a+2) <
      (∑ i : Fin n, ((word (ω i)).sum:ℝ)) at hdω
    rw [hAdiam, weight_concatSample, Nat.cast_sum]
    exact le_of_not_gt hdω

/-- The main asymptotic proved using the revised manuscript's random blocks. -/
theorem main_f_nat_manuscript {f : ℕ → ℕ} {a L : ℝ} (ha : 1 ≤ a) (hL : 0 < L)
    (hlim : Tendsto (fun d : ℕ => (f d:ℝ)/(d:ℝ)^a) atTop (nhds L)) :
    Tendsto (fun n : ℕ => (Df f n:ℝ)/(n:ℝ)^expoR a) atTop (nhds (cfR a L)) :=
  main_of_scaled ha hL hlim (fun _ he heL => scale_construction ha hL he heL hlim)

end QRuler.Manuscript
