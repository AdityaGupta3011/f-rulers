import Mathlib

/-! # Difference counts and diameter for finite rulers -/

namespace QRuler

/-- `rA A d` = number of ordered pairs `(x,y) ∈ A×A` with `y - x = d`. -/
def rA (A : Finset ℤ) (d : ℤ) : ℕ :=
  ((A ×ˢ A).filter (fun p => p.2 - p.1 = d)).card

/-- Diameter of a finite set of integers (`0` for the empty set). -/
noncomputable def diam (A : Finset ℤ) : ℤ :=
  if h : A.Nonempty then A.max' h - A.min' h else 0

/-- Diameter as a natural number. -/
noncomputable def diamN (A : Finset ℤ) : ℕ := (diam A).toNat

end QRuler
