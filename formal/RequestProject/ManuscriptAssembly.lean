import RequestProject.ManuscriptTwoGaps

/-! # Passing from the manuscript's scaled construction to the asymptotic -/

open Filter
namespace QRuler.Manuscript

/-- Mark and diameter guarantees for a given slack in the manuscript construction. -/
def ScaleConstruction (f : ℕ → ℕ) (a L ε : ℝ) : Prop :=
  ∀ᶠ h : ℕ in atTop, ∃ A : Finset ℤ, IsFRuler (fun d => (f d:ℝ)) A ∧
    (L-3*ε)*(2^(a+1)/(a+1))*(h:ℝ)^(a+1) ≤ (A.card:ℝ) ∧
    (diamN A:ℝ) ≤ (L-ε)*(2^(a+2)/(a+2))*(h:ℝ)^(a+2)

noncomputable def upperConstant (a L ε : ℝ) : ℝ :=
  (L-ε)/(a+2)*((a+1)/(L-4*ε))^expoR a

/-- Use the largest integer scale allowed by the inequality in the manuscript. -/
theorem upper_of_scaled {f : ℕ → ℕ} {a L ε : ℝ} (ha : 1 ≤ a)
    (hε : 0 < ε) (heL : ε < L/4) (hcons : ScaleConstruction f a L ε) :
    ∀ᶠ n : ℕ in atTop, (Df f n:ℝ)/(n:ℝ)^expoR a ≤ upperConstant a L ε := by
  let A := a+1
  let K := (2:ℝ)^A/A
  let C := (L-4*ε)*K
  let G := (L-3*ε)*K
  have hA : 0 < A := by dsimp [A]; linarith
  have hK : 0 < K := by dsimp [K]; positivity
  have hC : 0 < C := by dsimp [C]; exact mul_pos (by linarith) hK
  have hG : C < G := by dsimp [G,C]; nlinarith [mul_pos hε hK]
  let root (n : ℕ) := ((n:ℝ)/C)^(1/A)
  let h (n : ℕ) := ⌊root n⌋₊
  have hroot : Tendsto root atTop atTop :=
    (tendsto_rpow_atTop (one_div_pos.mpr hA)).comp (tendsto_natCast_atTop_atTop.atTop_div_const hC)
  have htop : Tendsto h atTop atTop := tendsto_nat_floor_atTop.comp hroot
  have hr : Tendsto (fun n : ℕ => (h n:ℝ)/root n) atTop (nhds 1) :=
    tendsto_nat_floor_div_atTop.comp hroot
  have hrA (n : ℕ) : (root n)^A = (n:ℝ)/C := by
    dsimp [root]
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hA.ne', Real.rpow_one]
  have hGlim : Tendsto (fun n : ℕ => G*(h n:ℝ)^A/(n:ℝ)) atTop (nhds (G/C)) := by
    have H := (hr.rpow_const (p := A) (Or.inl one_ne_zero)).const_mul (G/C)
    simp only [Real.one_rpow, mul_one] at H
    apply H.congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    rw [Real.div_rpow (by positivity) (by dsimp [root]; positivity), hrA]
    have hpos : (0:ℝ) < n := by exact_mod_cast hn
    field_simp
  have hone : (1:ℝ) < G/C := (lt_div_iff₀ hC).mpr (by simpa only [one_mul] using hG)
  have hGevent := hGlim.eventually (eventually_gt_nhds hone)
  filter_upwards [eventually_gt_atTop (0:ℕ), htop.eventually hcons, hGevent] with n hn hc hgn
  obtain ⟨S,hS,hcard,hD⟩ := hc
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hsize : n ≤ S.card := by
    have he := (lt_div_iff₀ hn').mp hgn
    simp only [one_mul] at he
    exact_mod_cast he.le.trans hcard
  have hlf : (Df f n:ℝ) ≤ diamN S := Nat.cast_le.mpr (Lf_le_of_ruler _ _ _ hS hsize)
  have hpow : 0 < (n:ℝ)^expoR a := by positivity
  apply (div_le_div_of_nonneg_right (hlf.trans hD) hpow.le).trans
  have hl : (h n:ℝ) ≤ root n := Nat.floor_le (by dsimp [root]; positivity)
  have hM : (h n:ℝ)^(a+2) ≤ root n^(a+2) :=
    Real.rpow_le_rpow (by positivity) hl (by linarith)
  have hL₁ : 0 < L-ε := by linarith
  have hL₄ : 0 < L-4*ε := by linarith
  have ha₁ : 0 < a+1 := by linarith
  have ha₂ : 0 < a+2 := by linarith
  have hT : 0 ≤ (L-ε)*(2^(a+2)/(a+2)) := by positivity
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hM hT) hpow.le).trans_eq ?_
  have hex : (1/A)*(a+2) = expoR a := by simp [expoR, A, div_eq_mul_inv, mul_comm]
  dsimp only [root]
  rw [← Real.rpow_mul (by positivity), hex, Real.div_rpow hn'.le hC.le]
  have hCpow : C^expoR a = (L-4*ε)^expoR a*(2^(a+2)/(a+1)^expoR a) := by
    dsimp [C,K,A]
    rw [Real.mul_rpow (by linarith) (by positivity), Real.div_rpow (by positivity) (by positivity),
      ← Real.rpow_mul (by norm_num)]
    rw [show (a+1)*expoR a = a+2 by unfold expoR; field_simp (disch := positivity)]
  rw [hCpow, upperConstant, Real.div_rpow (by linarith) (by linarith)]
  field_simp (disch := positivity) <;> ring

private theorem upperConstant_continuous {a L : ℝ} (ha : 1 ≤ a) (hL : 0 < L) :
    Tendsto (upperConstant a L) (nhds 0) (nhds (cfR a L)) := by
  have hid : Tendsto (fun ε : ℝ => ε) (nhds 0) (nhds 0) := tendsto_id
  have hb : Tendsto (fun ε : ℝ => L-4*ε) (nhds 0) (nhds L) := by
    simpa using (tendsto_const_nhds (x := L)).sub (hid.const_mul (4:ℝ))
  have hc := (tendsto_const_nhds (x := (a+1))).div hb hL.ne'
  have hd := hc.rpow_const (p := expoR a) (Or.inl (by positivity))
  have he : Tendsto (fun ε => (L-ε)/(a+2)) (nhds 0) (nhds (L/(a+2))) := by
    simpa using ((tendsto_const_nhds (x := L)).sub hid).div_const (a+2)
  convert he.mul hd using 1
  rw [← cfR_const_identity a L (by linarith) hL]
  ring

theorem main_of_scaled {f : ℕ → ℕ} {a L : ℝ} (ha : 1 ≤ a) (hL : 0 < L)
    (hlim : Tendsto (fun d : ℕ => (f d:ℝ)/(d:ℝ)^a) atTop (nhds L))
    (hcons : ∀ ε : ℝ, 0 < ε → ε < L/4 → ScaleConstruction f a L ε) :
    Tendsto (fun n : ℕ => (Df f n:ℝ)/(n:ℝ)^expoR a) atTop (nhds (cfR a L)) := by
  apply Metric.tendsto_nhds.mpr
  intro e he
  have hu := (upperConstant_continuous ha hL).eventually (eventually_lt_nhds (show cfR a L < cfR a L+e by linarith))
  obtain ⟨δ,hδ,hδ'⟩ := Metric.eventually_nhds_iff.mp hu
  let ε := min (δ/2) (L/8)
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hεL : ε < L/4 := (min_le_right _ _).trans_lt (by linarith)
  have hεclose : dist ε 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hε]
    exact (min_le_left _ _).trans_lt (by linarith)
  filter_upwards [upper_of_scaled ha hε hεL (hcons ε hε hεL),
    lower_bound_one_gap (by linarith : 0 ≤ a) hL f hlim (e/2) (by positivity)] with n hup hlo
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [hδ' hεclose]

end QRuler.Manuscript
