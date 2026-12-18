import ECI.EvenN

/-!
# Even `n`: `M(n) ≤ 2^(n-1) - 4` for every even `n ≥ 6` with `2^(n-2) ≢ 2 (mod n)`, `n` not a power of 2

Write `P = 2^(n-2)`, `m = P - 1` (odd), `P = q n + p` with `p = P % n`, so `m = q n + r`, `r = p - 1`.
In `key_ineq` (EvenN.lean) the right side minus the left side at `|E| = m` equals
`2 r (n - r) - 2 n + 2`, which is positive once `2 ≤ r ≤ n - 2`, i.e. `p ∉ {0, 1, 2}`.
`p ≠ 0` because `n` is not a power of 2, `p ≠ 1` because `P` and `n` are even,
and `p ≠ 2` is the hypothesis. So no ECI family of even permutations has `m` members;
the parity reduction `halve` gives `|F| ≤ 2 (m - 1) = 2^(n-1) - 4`.
-/

open Equiv Finset

namespace ECI

/-- The arithmetic core: the inequality of `key_ineq` fails at `|E| = 2^(n-2) - 1`. -/
lemma even_ineq_false (n P q p : ℕ) (hP : P = 2 ^ (n - 2)) (h6 : 6 ≤ n)
    (hdiv : P = q * n + p) (hp3 : 3 ≤ p) (hpn : p < n) :
    (((P - 1 : ℕ) : ℚ)) * 2 ^ n < (2 : ℚ) ^ n + 2 * (((P - 1 : ℕ) : ℚ) ^ 2 - 1) +
        2 * n * ((2 * ((q : ℤ) : ℚ) + 1) * ((P - 1 : ℕ) : ℚ) - n * (((q : ℤ) : ℚ) *
          (((q : ℤ) : ℚ) + 1)) - 1) := by
  have hP1 : 1 ≤ P := by rw [hP]; exact Nat.one_le_two_pow
  have hN : (2 : ℚ) ^ n = 4 * (P : ℚ) := by
    have : n = (n - 2) + 2 := by omega
    rw [this, pow_add, hP]; push_cast; ring_nf
  have hm : (((P - 1 : ℕ) : ℚ)) = (q : ℚ) * n + ((p : ℚ) - 1) := by
    rw [Nat.cast_sub hP1, hdiv]; push_cast; ring
  rw [hN, hm]
  push_cast
  have hP' : (P : ℚ) = (q : ℚ) * n + p := by rw [hdiv]; push_cast; ring
  rw [hP']
  -- difference = 2 (p-1)(n-p+1) - 2n + 2 = 2 (p-2)(n-p) > 0
  have h1 : (0 : ℚ) < ((p : ℚ) - 2) * ((n : ℚ) - p) := by
    have a : (1 : ℚ) ≤ (p : ℚ) - 2 := by
      have : (3 : ℚ) ≤ p := by exact_mod_cast hp3
      linarith
    have b : (1 : ℚ) ≤ (n : ℚ) - p := by
      have : (p : ℚ) + 1 ≤ n := by exact_mod_cast hpn
      linarith
    nlinarith
  nlinarith [h1]

/-- **General even-`n` bound.** For even `n ≥ 6`, not a power of 2, with `2^(n-2) % n ≠ 2`,
every ECI family in `S_n` has at most `2^(n-1) - 4` members. -/
theorem even_le_two_pow_sub_four (n : ℕ) (h6 : 6 ≤ n) (hev : Even n)
    (hpow : ∀ k : ℕ, n ≠ 2 ^ k) (hmod : 2 ^ (n - 2) % n ≠ 2)
    (F : Finset (Perm (Fin n))) (hF : IsECI F) : F.card ≤ 2 ^ (n - 1) - 4 := by
  set P := 2 ^ (n - 2) with hP
  obtain ⟨E, hE, hA, hFE⟩ := halve F hF (show (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ by
    simp [Fin.ext_iff])
  have hnpos : 0 < n := by omega
  -- p ≠ 0
  have hp0 : P % n ≠ 0 := by
    intro h
    have hd : n ∣ 2 ^ (n - 2) := Nat.dvd_of_mod_eq_zero h
    obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hd
    exact hpow k hk
  -- p ≠ 1 (P even, n even)
  have hPeven : P % 2 = 0 := by
    rw [hP, show n - 2 = (n - 3) + 1 by omega, pow_succ]; simp
  have hp1 : P % n ≠ 1 := by
    intro h
    have h2n : 2 ∣ n := even_iff_two_dvd.1 hev
    have := Nat.mod_mod_of_dvd P h2n
    rw [h, hPeven] at this
    omega
  have hp3 : 3 ≤ P % n := by omega
  have hpn : P % n < n := Nat.mod_lt _ hnpos
  have hdiv : P = (P / n) * n + P % n := by rw [mul_comm]; exact (Nat.div_add_mod P n).symm
  have hodd : Odd (P - 1) := by
    refine ⟨P / 2 - 1, ?_⟩
    have : 4 ≤ P := by
      rw [hP, show n - 2 = (n - 4) + 2 by omega, pow_add]
      have := Nat.one_le_two_pow (n := n - 4); nlinarith
    omega
  have hlt := card_lt_of_ineq_false (by simp; omega) E hE hA (P - 1) hodd ((P / n : ℕ) : ℤ)
    (by rw [Fintype.card_fin]; exact even_ineq_false n P (P / n) (P % n) hP h6 hdiv hp3 hpn)
  have h2 : 2 ^ (n - 1) = 2 * P := by
    rw [hP, show n - 1 = (n - 2) + 1 by omega, pow_succ]; ring
  rw [h2]
  omega

/-- The three instances in `EvenN.lean` also follow from the general theorem. -/
example (F : Finset (Perm (Fin 10))) (hF : IsECI F) : F.card ≤ 508 :=
  even_le_two_pow_sub_four 10 (by norm_num) (by decide)
    (fun k hk => by
      have : k < 4 ∨ 4 ≤ k := by omega
      rcases this with h | h
      · interval_cases k <;> simp at hk
      · have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) h; omega)
    (by norm_num) F hF

example (F : Finset (Perm (Fin 12))) (hF : IsECI F) : F.card ≤ 2044 :=
  even_le_two_pow_sub_four 12 (by norm_num) (by decide)
    (fun k hk => by
      have : k < 4 ∨ 4 ≤ k := by omega
      rcases this with h | h
      · interval_cases k <;> simp at hk
      · have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) h; omega)
    (by norm_num) F hF

example (F : Finset (Perm (Fin 14))) (hF : IsECI F) : F.card ≤ 8188 :=
  even_le_two_pow_sub_four 14 (by norm_num) (by decide)
    (fun k hk => by
      have : k < 4 ∨ 4 ≤ k := by omega
      rcases this with h | h
      · interval_cases k <;> simp at hk
      · have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) h; omega)
    (by norm_num) F hF

end ECI
