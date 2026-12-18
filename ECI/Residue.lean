import ECI.EvenNGeneral

/-!
# The residue `2^(n-2) ≡ 2 (mod n)`

Theorem even4 needs `2^(n-2) mod n ≠ 2`. The smallest even `n ≥ 4` where this fails is
`n = 106978`: every even `n` with `4 ≤ n < 106978` passes (checked by the kernel in blocks, using
GMP arithmetic on literals), and `2^106976 mod 106978 = 2`. Hence Theorem even4 applies to every even
`n` with `6 ≤ n < 106978` that is not a power of `2` (`even_le_of_lt`).
-/

open Equiv Function Finset

namespace ECI

/-- Computable test: `n` is odd, or `2^(n-2) mod n ≠ 2`. -/
def okN (n : ℕ) : Bool := n % 2 == 1 || 2 ^ (n - 2) % n != 2

/-- `okN` holds for `s, s+1, …, s+k-1`. -/
def allOk : ℕ → ℕ → Bool
  | _, 0 => true
  | s, k + 1 => okN s && allOk (s + 1) k

lemma allOk_spec {s k : ℕ} (h : allOk s k = true) : ∀ n, s ≤ n → n < s + k → okN n = true := by
  induction k generalizing s with
  | zero => intro n h1 h2; omega
  | succ k ih =>
    simp only [allOk, Bool.and_eq_true] at h
    intro n h1 h2
    rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
    · exact h.1
    · exact ih h.2 n hlt (by omega)

lemma mod_ne_of_okN {n : ℕ} (h : okN n = true) (hev : Even n) : 2 ^ (n - 2) % n ≠ 2 := by
  have h2 : n % 2 = 0 := Nat.even_iff.1 hev
  simp [okN, h2] at h
  exact h

set_option maxRecDepth 100000 in
theorem blk0 : allOk 4 20000 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk1 : allOk 20004 20000 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk2 : allOk 40004 20000 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk3 : allOk 60004 20000 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk4 : allOk 80004 20000 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk5 : allOk 100004 6974 = true := by decide +kernel

/-- Every even `n` with `4 ≤ n < 106978` has `2^(n-2) mod n ≠ 2`. -/
theorem residue_lt (n : ℕ) (h4 : 4 ≤ n) (hlt : n < 106978) (hev : Even n) :
    2 ^ (n - 2) % n ≠ 2 := by
  apply mod_ne_of_okN _ hev
  by_cases h0 : n < 20004
  · exact allOk_spec blk0 n (by omega) (by omega)
  by_cases h1 : n < 40004
  · exact allOk_spec blk1 n (by omega) (by omega)
  by_cases h2 : n < 60004
  · exact allOk_spec blk2 n (by omega) (by omega)
  by_cases h3 : n < 80004
  · exact allOk_spec blk3 n (by omega) (by omega)
  by_cases h4 : n < 100004
  · exact allOk_spec blk4 n (by omega) (by omega)
  exact allOk_spec blk5 n (by omega) (by omega)

/-- `106978` is exceptional: `2^106976 mod 106978 = 2`. -/
theorem residue_106978 : 2 ^ (106978 - 2) % 106978 = 2 := by decide +kernel

/-- **Theorem even4 below `106978`.** -/
theorem even_le_of_lt (n : ℕ) (h6 : 6 ≤ n) (hlt : n < 106978) (hev : Even n)
    (hpow : ∀ k : ℕ, n ≠ 2 ^ k) (F : Finset (Perm (Fin n))) (hF : IsECI F) :
    F.card ≤ 2 ^ (n - 1) - 4 :=
  even_le_two_pow_sub_four n h6 hev hpow (residue_lt n (by omega) hlt hev) F hF

end ECI
