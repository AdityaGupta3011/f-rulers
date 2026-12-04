import RequestProject.ManuscriptDrawLimits
import RequestProject.ManuscriptWindows
import RequestProject.BoundedDependency

/-! # All distance caps hold with high probability -/

open Filter MeasureTheory ProbabilityTheory GeneralA QRuler.Construction
namespace QRuler.Manuscript

private theorem sqrt_mul_rho_le {h d : ℕ} (hh : 4 ≤ h) (hd : Real.sqrt h ≤ d) :
    (rho h d:ℝ)*Real.sqrt h ≤ 3*d := by
  have hs : 0 < Real.sqrt (h:ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < h by omega))
  have hH : (0:ℝ) < h := by exact_mod_cast (show 0 < h by omega)
  have h₁ : (1:ℝ) ≤ h := by exact_mod_cast (show 1 ≤ h by omega)
  have hsh : Real.sqrt (h:ℝ) ≤ h :=
    (Real.sqrt_le_left hH.le).mpr (by nlinarith [mul_nonneg hH.le (sub_nonneg.mpr h₁)])
  have hu : rho h d * h ≤ d+2*h := by
    unfold rho
    calc
      _ = ((d+h)/(h+1))*h+h := by ring
      _ ≤ ((d+h)/(h+1))*(h+1)+h :=
        Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.le_succ _)) _
      _ ≤ _ := by have := Nat.div_mul_le_self (d+h) (h+1); omega
  have hu' : (rho h d:ℝ)*h ≤ d+2*h := by exact_mod_cast hu
  have hbound : (rho h d:ℝ) ≤ (d:ℝ)/h+2 := by
    have H := (le_div_iff₀ hH).mpr hu'
    rwa [add_div, mul_div_cancel_right₀ _ hH.ne'] at H
  have hr := mul_le_mul_of_nonneg_right hbound hs.le
  have hm : (d:ℝ)/h*Real.sqrt h ≤ d := by
    calc
      _ = (d:ℝ)*(Real.sqrt h/h) := by ring
      _ ≤ _ := mul_le_of_le_one_right (Nat.cast_nonneg d) ((div_le_one hH).mpr hsh)
  nlinarith only [hr, hm, hd]

private theorem one_distance_violation_le {h n d : ℕ} (hh : 4 ≤ h) {a L ε : ℝ}
    (ha : 1 ≤ a) (he : 0 < ε) (heL : ε < L/4) (hd : Real.sqrt h ≤ d)
    {cap : ℝ} (hcap : (L-ε)*(d:ℝ)^a ≤ cap)
    (hmean : (∑ i : Fin n, ∫ ω, (sampleStartCount ω i.val d:ℝ) ∂draws hh ha n) ≤
      (L-3*ε/2)*(d:ℝ)^a) :
    (draws hh ha n).real {ω | cap < (windowCount (concatSample ω) d:ℝ)} ≤
      Real.exp (-(ε^2/(72*L))*Real.sqrt h) := by
  let X (i : Fin n) (ω : Fin n → Block h) := (sampleStartCount ω i.val d:ℝ)
  let μ := draws hh ha n
  let m := ∑ i : Fin n, ∫ ω, X i ω ∂μ
  have hm : 0 ≤ m := Finset.sum_nonneg fun i _ => integral_nonneg fun _ => by positivity
  have hdpos : (0:ℝ) < d := (Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < h by omega))).trans_le hd
  have hdNat : 0 < d := by exact_mod_cast hdpos
  have hP : 0 < (d:ℝ)^a := Real.rpow_pos_of_pos hdpos _
  let t := ε/2*(d:ℝ)^a
  have ht : 0 < t := by dsimp [t]; positivity
  have hL : 0 < L := by linarith
  have hρ : 0 < (rho h d:ℝ) := Nat.cast_pos.mpr (one_le_rho h d)
  have hb := Bennett.boundedDependency_nonneg_bounded_tail_card (μ := μ) (color h d)
    (Y := X) (fun _ => Measurable.of_discrete)
    (indep_sampleStartCount_class hh ha) (show (0:ℝ) < 3 by norm_num)
    (fun _ => Eventually.of_forall fun _ => by positivity)
    (fun i => Eventually.of_forall fun ω => by
      change (sampleStartCount ω i.val d:ℝ) ≤ 3
      exact_mod_cast sampleStartCount_le_three ω i.val d)
    ht m rfl
  simp only [Fintype.card_fin] at hb
  have hWin (ω : Fin n → Block h) :
      (windowCount (concatSample ω) d:ℝ) = ∑ i : Fin n, X i ω := by
    rw [← sum_sampleStartCount, Nat.cast_sum]
    exact Finset.sum_range (fun i => (sampleStartCount ω i d : ℝ))
  have hsub : {ω | cap < (windowCount (concatSample ω) d:ℝ)} ⊆ {ω | m+t ≤ ∑ i : Fin n, X i ω} := by
    intro ω hω
    change cap < (windowCount (concatSample ω) d:ℝ) at hω
    change m+t ≤ ∑ i : Fin n, X i ω
    change m ≤ _ at hmean
    rw [hWin] at hω
    dsimp [t]
    linarith
  refine (measureReal_mono (μ := μ) hsub).trans (hb.trans ?_)
  apply Real.exp_le_exp.mpr
  have hden : 0 < 2*(rho h d:ℝ)*3*(m+t/3) := by positivity
  have hden' : 2*(rho h d:ℝ)*3*(m+t/3) ≤ 6*(rho h d:ℝ)*L*(d:ℝ)^a := by
    have hm' : m+t/3 ≤ L*(d:ℝ)^a := by
      change m ≤ _ at hmean
      dsimp [t]
      nlinarith [mul_pos he hP]
    nlinarith [mul_le_mul_of_nonneg_left hm' (show 0 ≤ 6*(rho h d:ℝ) by positivity)]
  have hd₁ : (1:ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d from hdNat)
  have hdp : (d:ℝ) ≤ (d:ℝ)^a := by simpa using Real.rpow_le_rpow_of_exponent_le hd₁ ha
  have hR : Real.sqrt (h:ℝ)/3 ≤ (d:ℝ)^a/(rho h d:ℝ) := by
    apply (le_div_iff₀ hρ).mpr
    nlinarith only [sqrt_mul_rho_le hh hd, hdp]
  have heq : t^2/(6*(rho h d:ℝ)*L*(d:ℝ)^a) = ε^2/(24*L)*((d:ℝ)^a/(rho h d:ℝ)) := by
    dsimp [t]
    field_simp [ne_of_gt hρ, ne_of_gt hL, ne_of_gt hP]
    <;> ring
  rw [neg_div, neg_mul]
  apply neg_le_neg
  calc
    ε^2/(72*L)*Real.sqrt h = ε^2/(24*L)*(Real.sqrt h/3) := by ring
    _ ≤ ε^2/(24*L)*((d:ℝ)^a/(rho h d:ℝ)) := mul_le_mul_of_nonneg_left hR (by positivity)
    _ = _ := heq.symm
    _ ≤ _ := div_le_div_of_nonneg_left (sq_nonneg t) hden hden'

/-- For fixed slack, the probability of any cap violation goes to zero. -/
theorem cap_bad_event_small {a L ε θ : ℝ} (ha : 1 ≤ a) (hL : 0 < L)
    (he : 0 < ε) (heL : ε < L/4) (hθ : 0 < θ) (f : ℕ → ℕ)
    (hlim : Tendsto (fun d : ℕ => (f d:ℝ)/(d:ℝ)^a) atTop (nhds L)) :
    ∀ᶠ h : ℕ in atTop, 4 ≤ h ∧ ∀ hh : 4 ≤ h,
      (draws hh ha (drawCount h a (L-2*ε))).real
        {ω | ∃ d : ℕ, 0 < d ∧ f d < windowCount (concatSample ω) d} ≤ θ := by
  let α := L-2*ε
  have hα : 0 < α := by dsimp [α]; linarith
  let η := ε/(2*α)
  have hη : 0 < η := by dsimp only [η]; positivity
  let c := ε^2/(72*L)
  have hc : 0 < c := by dsimp [c]; positivity
  let K := α*((2^(a+1)-2)/(a+1))+1
  have hK : 0 < K := by
    have H := Real.rpow_le_rpow_of_exponent_le (x := (2:ℝ)) (by norm_num) (show (2:ℝ) ≤ a+1 by linarith)
    norm_num at H
    dsimp [K]
    have hb : 0 ≤ ((2:ℝ)^(a+1)-2)/(a+1) := div_nonneg (by linarith) (by linarith)
    positivity
  have H := (hlim.eventually (eventually_gt_nhds (show L-ε < L by linarith)))
  obtain ⟨D, hD⟩ := eventually_atTop.mp H
  have hroot := Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hDecay : Tendsto (fun h : ℕ => (5*K)*(h:ℝ)^(a+2)*Real.exp (-c*Real.sqrt h)) atTop (nhds 0) := by
    have H := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (2*(a+2)) c hc).comp hroot).const_mul (5*K)
    simp only [mul_zero] at H
    apply H.congr'
    filter_upwards [] with h
    have heq : (Real.sqrt (h:ℝ))^(2*(a+2)) = (h:ℝ)^(a+2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
      congr 1
      ring
    dsimp only [Function.comp_apply]
    rw [heq]
    ring
  have hKmargin : α*((2^(a+1)-2)/(a+1)) < K := by dsimp [K]; linarith
  filter_upwards [uniform_startMean ha hη, hroot.eventually_ge_atTop (D:ℝ),
    (drawCount_scaled ha hα).eventually (eventually_lt_nhds hKmargin),
    hDecay.eventually (eventually_lt_nhds hθ)] with h Hh hD' hN hdec
  obtain ⟨hh, hm⟩ := Hh
  refine ⟨hh, fun hh' => ?_⟩
  let n := drawCount h a α
  let μ := draws hh' ha n
  letI : IsProbabilityMeasure μ := by dsimp [μ]; infer_instance
  let V (d : ℕ) : Set (Fin n → Block h) := {ω | f d < windowCount (concatSample ω) d}
  have hW := totalMass_pos hh ha
  have hmass : (n:ℝ)/totalMass h a ≤ α := by
    apply (div_le_iff₀ hW).mpr
    exact Nat.floor_le (mul_nonneg hα.le hW.le)
  have hwin (d : ℕ) (hpos : Real.sqrt h ≤ d) : μ.real (V d) ≤ Real.exp (-c * Real.sqrt h) := by
    have hp : (0:ℝ) < d := (Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < h by omega))).trans_le hpos
    have hpd : 0 < (d:ℝ)^a := Real.rpow_pos_of_pos hp _
    have hcap : (L-ε)*(d:ℝ)^a ≤ f d :=
      ((lt_div_iff₀ hpd).mp (hD d (by exact_mod_cast hD'.trans hpos))).le
    have hM : (∑ i : Fin n, ∫ ω, (sampleStartCount ω i.val d:ℝ) ∂μ) ≤
        (L-3*ε/2)*(d:ℝ)^a := by
      calc
        _ ≤ ∑ _ : Fin n, (1+η)*(d:ℝ)^a/totalMass h a := by
          apply Finset.sum_le_sum
          intro i _
          rw [show μ = draws hh' ha n from rfl, integral_sampleStartCount hh' ha i.val i.isLt d]
          exact hm _ _
        _ = ((n:ℝ)/totalMass h a)*((1+η)*(d:ℝ)^a) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
        _ ≤ _ := (mul_le_mul_of_nonneg_right hmass (by positivity)).trans_eq (by
          dsimp [η]
          have Hα : α ≠ 0 := hα.ne'
          field_simp
          dsimp [α]
          ring)
    have Hw := one_distance_violation_le hh' ha he heL hpos hcap hM
    simpa only [μ, V, Nat.cast_lt] using Hw
  have hV (d : ℕ) : μ.real (V d) ≤ Real.exp (-c*Real.sqrt h) := by
    by_cases hs : Real.sqrt h ≤ d
    · exact hwin d hs
    · have heq : V d = ∅ := by
        ext ω
        simp [V, windows_zero_below_sqrt ω (lt_of_not_ge hs)]
      rw [heq, measureReal_empty]
      positivity
  have hsupp : {ω : Fin n → Block h | ∃ d : ℕ, 0 < d ∧ f d < windowCount (concatSample ω) d} ⊆
      ⋃ d ∈ Finset.Icc 1 (5*h*n), V d := by
    intro ω hω
    obtain ⟨d,hd,hbad⟩ := hω
    have hdmax : d ≤ 5*h*n := by
      by_contra! hn
      rw [windowCount_eq_zero_of_gt _ ((weight_concatSample_upper ω).trans_lt hn)] at hbad
      omega
    exact Set.mem_iUnion₂.mpr ⟨d, Finset.mem_Icc.mpr ⟨hd, hdmax⟩, hbad⟩
  change μ.real _ ≤ θ
  refine (measureReal_mono (μ := μ) hsupp (measure_ne_top _ _)).trans
    ((measureReal_biUnion_finset_le (μ := μ) _ _).trans ?_)
  have hp : 0 < (h:ℝ)^(a+1) := Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < h by omega)) _
  have hN' : (n:ℝ) ≤ K*(h:ℝ)^(a+1) := ((div_lt_iff₀ hp).mp hN).le
  have hscale : (h:ℝ)^(a+2) = (h:ℝ)^(a+1)*h := by
    rw [show a+2 = a+1+1 by ring, Real.rpow_add_one]
    positivity
  calc
    _ ≤ ∑ _ ∈ Finset.Icc 1 (5*h*n), Real.exp (-c*Real.sqrt h) :=
      Finset.sum_le_sum fun d _ => hV d
    _ = (5*(h:ℝ)*(n:ℝ))*Real.exp (-c*Real.sqrt h) := by simp
    _ ≤ (5*K)*(h:ℝ)^(a+2)*Real.exp (-c*Real.sqrt h) := by
      rw [hscale]
      apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
      nlinarith [mul_le_mul_of_nonneg_left hN' (show 0 ≤ (h:ℝ) by positivity)]
    _ ≤ θ := hdec.le

end QRuler.Manuscript
