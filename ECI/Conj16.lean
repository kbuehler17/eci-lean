import ECI.Table

/-!
# Conjecture 16 of Lindzey: the size statement fails

A Sylow `2`-subgroup of `Sₙ` has `2^(n - s₂(n))` elements (`s₂` the binary digit sum), and so has
each of its double-translates `σ P τ`. If `n + 1 = 2^i + 2^j` and `s₂(n) ≥ 3` (for example
`n = 7, 11, 15, 19, 23`), the largest ECI family has `2^(n-2)` members, more than any Sylow
`2`-subgroup.
-/

open Equiv Function Finset

namespace ECI

lemma card_sylow_perm_digits (n : ℕ) (P : Sylow 2 (Perm (Fin n))) :
    Nat.card P = 2 ^ (n - (Nat.digits 2 n).sum) := by
  rw [card_sylow_perm_fac P, Fintype.card_fin, v2_factorial]

theorem conj16_size (i j n : ℕ) (hi : 1 ≤ i) (hj : 1 ≤ j) (hn : n + 1 = 2 ^ i + 2 ^ j)
    (hs : 3 ≤ (Nat.digits 2 n).sum) :
    (∃ F : Finset (Perm (Fin n)), IsECI F ∧ F.card = 2 ^ (n - 2)) ∧
      ∀ P : Sylow 2 (Perm (Fin n)), Nat.card P < 2 ^ (n - 2) := by
  refine ⟨exists_eci_two_pow i j n hi hj hn, fun P => ?_⟩
  rw [card_sylow_perm_digits]
  have := Nat.digit_sum_le 2 n
  exact Nat.pow_lt_pow_right (by norm_num) (by omega)

/-- The examples `n = 7, 11, 15, 19, 23`. -/
example : 3 ≤ (Nat.digits 2 7).sum ∧ 3 ≤ (Nat.digits 2 11).sum ∧ 3 ≤ (Nat.digits 2 15).sum ∧
    3 ≤ (Nat.digits 2 19).sum ∧ 3 ≤ (Nat.digits 2 23).sum := by norm_num

end ECI
