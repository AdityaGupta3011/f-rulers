import RequestProject.ManuscriptConstruction
import Mathlib.Analysis.Polynomial.Basic

/-! # The manuscript theorem and its cap specializations -/

open Filter
namespace QRuler

/-- Theorem `main` for the manuscript's natural-valued cap, including zero caps. -/
theorem main_f_nat (a : ℝ) (ha : 1 ≤ a) (f : ℕ → ℕ) (L : ℝ) (hL : 0 < L)
    (hlim : Tendsto (fun d : ℕ => (f d : ℝ) / (d : ℝ)^a) atTop (nhds L)) :
    Tendsto (fun n : ℕ => (Df f n : ℝ) / (n : ℝ)^expoR a) atTop (nhds (cfR a L)) :=
  Manuscript.main_f_nat_manuscript ha hL hlim

/-- The LM ruler corollary, where distance one is forbidden. -/
theorem lm_ruler_asymptotic :
    Tendsto (fun n : ℕ => (Df (fun d => d-1) n : ℝ) / (n:ℝ)^(3/2 : ℝ))
      atTop (nhds (2 * Real.sqrt 2 / 3)) := by
  have hcap : Tendsto (fun d : ℕ => ((d-1 : ℕ) : ℝ) / (d:ℝ)^(1:ℝ)) atTop (nhds 1) := by
    have h := (tendsto_const_nhds (x := (1:ℝ))).sub tendsto_one_div_atTop_nhds_zero_nat
    rw [sub_zero] at h
    apply h.congr'
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [Nat.cast_sub hn, Real.rpow_one, sub_div, div_self (by positivity)]
    norm_num
  have h := main_f_nat 1 le_rfl (fun d => d-1) 1 zero_lt_one hcap
  have hp : expoR 1 = 3/2 := by norm_num [expoR]
  have hC : cfR 1 1 = 2 * Real.sqrt 2 / 3 := by
    rw [cfR_one, cR]
    norm_num only [show (1:ℝ)+1=2 by norm_num, show (1:ℝ)+2=3 by norm_num]
    rw [show (3/2:ℝ) = 1+1/2 by norm_num, Real.rpow_add (by norm_num : (0:ℝ)<2),
      Real.rpow_one, ← Real.sqrt_eq_rpow]
  simpa only [hp, hC] using h

/-- Natural-valued polynomial caps of positive degree and positive leading coefficient. -/
theorem polynomial_ruler_asymptotic (P : Polynomial ℝ) (hdeg : 1 ≤ P.natDegree)
    (hL : 0 < P.leadingCoeff) (f : ℕ → ℕ)
    (hf : ∀ d : ℕ, 1 ≤ d → (f d : ℝ) = P.eval (d : ℝ)) :
    Tendsto (fun n : ℕ => (Df f n : ℝ) / (n:ℝ)^expoR P.natDegree)
      atTop (nhds (cfR P.natDegree P.leadingCoeff)) := by
  apply main_f_nat _ (by exact_mod_cast hdeg) f _ hL
  have hP : P ≠ 0 := by intro hz; simp [hz] at hL
  let Q : Polynomial ℝ := Polynomial.X ^ P.natDegree
  have heq : P.degree = Q.degree := by simp [Q, Polynomial.degree_eq_natDegree hP]
  have h := (P.div_tendsto_atTop_leadingCoeff_div_of_degree_eq Q heq).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  simp only [Q, Polynomial.leadingCoeff_X_pow, div_one] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 1] with d hd
  simp [Function.comp_apply, hf d hd]

end QRuler
