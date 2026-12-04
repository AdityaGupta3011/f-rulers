import RequestProject.GapWords
import RequestProject.Grouping

/-! # Residue classes for disjoint coordinate windows -/

namespace QRuler.Construction

/-- Block index `i` gets the colour `i mod ρ_d`. -/
def color (Q d : ℕ) {m : ℕ} (i : Fin m) : Fin (rho Q d) :=
  ⟨(i : ℕ) % rho Q d, Nat.mod_lt _ (one_le_rho Q d)⟩

/-- The colour-`c` index owning `j`: the largest `i ≤ j` with `i ≡ c (mod ρ_d)`.
(For `j < c` the formula degenerates to `j`; that branch is discarded by `ownerOf`.) -/
def startOf (Q d c j : ℕ) : ℕ := if c ≤ j then c + rho Q d * ((j - c) / rho Q d) else j

theorem startOf_le (Q d c j : ℕ) : startOf Q d c j ≤ j := by
  unfold startOf
  split_ifs with h
  · have h1 := Nat.div_mul_le_self (j - c) (rho Q d)
    have h2 : rho Q d * ((j - c) / rho Q d) = ((j - c) / rho Q d) * rho Q d := Nat.mul_comm _ _
    omega
  · exact le_refl j

/-- **Uniqueness of the owner.**  A colour-`c` index `i` whose window contains `j` *is* the
representative computed by `startOf`. -/
theorem startOf_eq (Q d c i j : ℕ) (_hc : c < rho Q d) (hi : i % rho Q d = c)
    (hij : i ≤ j) (hji : j < i + rho Q d) : startOf Q d c j = i := by
  have hρ : 0 < rho Q d := one_le_rho Q d
  have hi' : i = c + rho Q d * (i / rho Q d) := by
    have := Nat.div_add_mod i (rho Q d)
    omega
  have hcj : c ≤ j := by omega
  rw [startOf, if_pos hcj]
  have hjc : j - c = rho Q d * (i / rho Q d) + (j - i) := by omega
  rw [hjc, Nat.mul_add_div hρ, Nat.div_eq_of_lt (by omega : j - i < rho Q d)]
  simp only [Nat.add_zero]
  omega

/-- The owner of `j`, as a block index. -/
def startFin (Q d c : ℕ) {m : ℕ} (j : Fin m) : Fin m :=
  ⟨startOf Q d c j, lt_of_le_of_lt (startOf_le Q d c j) j.isLt⟩

/-- The owner map for colour class `c`: `j` is owned by the unique colour-`c` index whose
dependency window contains it, or by nobody (`none`) when `j` precedes the class. -/
def ownerOf (Q d : ℕ) {m : ℕ} (c : Fin (rho Q d)) (j : Fin m) : Option (Fin m) :=
  if (c : ℕ) ≤ (j : ℕ) then some (startFin Q d (c : ℕ) j) else none

/-- Every index of `i`'s dependency window is owned by `i`. -/
theorem ownerOf_eq_some {Q d m : ℕ} (c : Fin (rho Q d)) (i j : Fin m)
    (hci : color Q d i = c) (hj1 : (i : ℕ) ≤ (j : ℕ)) (hj2 : (j : ℕ) < (i : ℕ) + rho Q d) :
    ownerOf Q d c j = some i := by
  have hi : (i : ℕ) % rho Q d = (c : ℕ) := congrArg Fin.val hci
  have hci' : (c : ℕ) ≤ (i : ℕ) := by
    rw [← hi]; exact Nat.mod_le _ _
  have hcj : (c : ℕ) ≤ (j : ℕ) := le_trans hci' hj1
  rw [ownerOf, if_pos hcj]
  congr 1
  apply Fin.ext
  exact startOf_eq Q d (c : ℕ) (i : ℕ) (j : ℕ) c.isLt hi hj1 hj2

end QRuler.Construction
