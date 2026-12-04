import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic

/-! # Scalar estimate for two-gap prefixes of manuscript blocks -/

namespace QRuler

/-- Lemma `algebra` in the revised manuscript. -/
theorem prefix_weight_inequality {a u : ℝ} (ha : 1 ≤ a) (hu : 0 < u) (hu' : u < 1) :
    a * u * (1-u) ^ (a-1) ≤ 1/2 + (a+1)*u^2/4 := by
  have hx : 0 < 1-u := by linarith
  by_cases htwo : a ≤ 2
  · have tangent := rpow_one_add_le_one_add_mul_self (s := -u)
      (by linarith) (p := a-1) (by linarith) (by linarith)
    rw [← sub_eq_add_neg] at tangent
    have h := mul_le_mul_of_nonneg_left tangent (show 0 ≤ a*u by positivity)
    nlinarith [sq_nonneg (1-a*u), mul_nonneg (mul_nonneg (show 0 ≤ 2*a-1 by linarith)
      (sub_nonneg.mpr ha)) (sq_nonneg u)]
  · let t := a/2-1
    have ht : 0 ≤ t := by dsimp [t]; linarith
    have hlog := Real.log_le_sub_one_of_pos hx
    have htan : 1+t*u ≤ (1-u) ^ (-t) := by
      rw [Real.rpow_def_of_pos hx]
      linarith [mul_le_mul_of_nonneg_left hlog ht, Real.add_one_le_exp (Real.log (1-u)*(-t))]
    have hsq := sq_le_sq' (by linarith [Real.rpow_pos_of_pos hx (-t), mul_nonneg ht hu.le] :
      -((1-u)^(-t)) ≤ 1+t*u) htan
    have hpoly : 2*a*u*(1-u) ≤ (1+t*u)^2 := by
      dsimp [t]
      nlinarith [sq_nonneg (1-(a+2)*u/2)]
    have hcancel : (1-u)^(a-1) * ((1-u)^(-t))^2 = 1-u := by
      rw [← Real.rpow_mul_natCast hx.le, ← Real.rpow_add hx]
      rw [show a-1 + -t * ((2 : ℕ) : ℝ) = 1 by dsimp [t]; ring, Real.rpow_one]
    have hfac : 0 < ((1-u)^(-t))^2 := by positivity
    have hhalf : 2*(a*u*(1-u)^(a-1)) ≤ 1 := by
      apply le_of_mul_le_mul_right _ hfac
      calc
        2*(a*u*(1-u)^(a-1))*((1-u)^(-t))^2 = 2*a*u*(1-u) := by
          linear_combination 2*a*u*hcancel
        _ ≤ 1*((1-u)^(-t))^2 := by linarith
    nlinarith [mul_nonneg (show 0 ≤ a+1 by linarith) (sq_nonneg u)]

/-- A unit increment of a convex real power is bounded by the final derivative. -/
theorem rpow_unit_difference_le {a x : ℝ} (ha : 1 ≤ a) (hx : 1 ≤ x) :
    x^a - (x-1)^a ≤ a * x^(a-1) := by
  have hd := (Real.hasDerivAt_rpow_const (x := x) (p := a) (Or.inr ha)).hasDerivWithinAt
    (s := Set.Iio x)
  simpa [slope_def_field, show x-(x-1) = 1 by ring] using
    (convexOn_rpow ha).slope_le_of_hasDerivWithinAt_Iio
      (show x-1 ∈ Set.Ici (0:ℝ) by simpa using sub_nonneg.mpr hx)
      (show x ∈ Set.Ici (0:ℝ) by simpa using (zero_le_one.trans hx))
      (show x-1 < x by linarith) hd

/-- Equal-width increments of a convex real power increase with the left endpoint. -/
theorem rpow_difference_mono {a w : ℝ} (ha : 1 ≤ a) (hw : 0 ≤ w) :
    MonotoneOn (fun x : ℝ => (x+w)^a - x^a) (Set.Ici 0) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
  · apply Continuous.continuousOn
    exact ((continuous_id.add continuous_const).rpow_const (fun _ => Or.inr (by linarith))).sub
      (continuous_id.rpow_const (fun _ => Or.inr (by linarith)))
  · intro x _
    exact ((((hasDerivAt_id x).add_const w).rpow_const (p := a) (Or.inr ha)).sub
      (Real.hasDerivAt_rpow_const (x := x) (p := a) (Or.inr ha))).differentiableAt.differentiableWithinAt
  · intro x hx
    have hx' : 0 ≤ x := interior_subset hx
    have hb : x^(a-1) ≤ (x+w)^(a-1) :=
      Real.rpow_le_rpow hx' (by linarith) (by linarith)
    have hd := ((hasDerivAt_id x).add_const w).rpow_const (p := a) (Or.inr ha)
    have H := hd.sub (Real.hasDerivAt_rpow_const (x := x) (p := a) (Or.inr ha))
    rw [show deriv (fun y : ℝ => (y+w)^a-y^a) x =
      a * (x+w)^(a-1) - a*x^(a-1) by simpa only [id_eq, one_mul] using H.deriv]
    exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left hb (by linarith))

end QRuler
