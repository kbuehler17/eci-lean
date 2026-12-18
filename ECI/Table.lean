import ECI.GBound
import ECI.EvenNGeneral
import ECI.Gadget7

/-!
# The table of bounds for `n ≤ 32`

`LB n L`: there is an ECI family in `Sₙ` with exactly `L` members. `UB n U`: every ECI family in
`Sₙ` has at most `U` members. `rowN` gives the lower and upper entries of the table in the note for
`n = N`. Every entry is formal except the upper bound `M(6) ≤ 16`: row 6 states Lindzey's `32`.

Lower bounds: a Sylow `2`-subgroup of `Sₙ` (order `2^(n - s₂(n))` by Legendre's formula), the exact
values `n + 1 = 2^i + 2^j`, the gadgets (`n = 13, 14, 21, 22, 29`) and the product lemma
(`n = 27, 30`). Upper bounds: Lindzey (`n` a power of `2`, and `n = 1, 2, 6`), Theorem main (odd `n`),
Theorem even4 (even `n` not a power of `2`; `2^(n-2) mod n ≠ 2` is checked by the kernel).
-/

open Equiv Function Finset

namespace ECI

/-- There is an ECI family in `Sₙ` with exactly `L` members. -/
def LB (n L : ℕ) : Prop := ∃ F : Finset (Perm (Fin n)), IsECI F ∧ F.card = L

/-- Every ECI family in `Sₙ` has at most `U` members. -/
def UB (n U : ℕ) : Prop := ∀ F : Finset (Perm (Fin n)), IsECI F → F.card ≤ U

lemma isECI_mono {ι : Type*} [Fintype ι] [DecidableEq ι] {F E : Finset (Perm ι)} (hF : IsECI F)
    (h : E ⊆ F) : IsECI E :=
  fun a ha b hb hab => hF a (h ha) b (h hb) hab

lemma LB_of_eq {n L : ℕ} (h : ∃ F : Finset (Perm (Fin n)), IsECI F ∧ F.card = L) : LB n L := h

lemma LB_of_le {n L : ℕ} (h : ∃ F : Finset (Perm (Fin n)), IsECI F ∧ L ≤ F.card) : LB n L := by
  obtain ⟨F, hF, hc⟩ := h
  obtain ⟨E, hE, hEc⟩ := Finset.exists_subset_card_eq hc
  exact ⟨E, isECI_mono hF hE, hEc⟩

lemma v2_factorial (n : ℕ) : (Nat.factorial n).factorization 2 = n - (Nat.digits 2 n).sum := by
  have := Nat.sub_one_mul_factorization_factorial (n := n) Nat.prime_two
  simpa using this

/-- **Sylow lower bound** `M(n) ≥ 2^(n - s₂(n))`. -/
lemma LB_sylow (n : ℕ) : LB n (2 ^ (n - (Nat.digits 2 n).sum)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow 2 (Perm (Fin n))))
  have : Fintype P := Fintype.ofFinite _
  have hc : Nat.card P = 2 ^ (n - (Nat.digits 2 n).sum) := by
    rw [card_sylow_perm_fac P, Fintype.card_fin, v2_factorial]
  obtain ⟨hE, hcard⟩ := family_of_two_group _ hc
    (P : Subgroup (Perm (Fin n))).subtype Subtype.val_injective
  exact ⟨_, hE, hcard⟩

lemma LB_sylow_val (n e : ℕ) (h : n - (Nat.digits 2 n).sum = e) : LB n (2 ^ e) := h ▸ LB_sylow n

lemma LB_exact (i j n : ℕ) (hi : 1 ≤ i) (hj : 1 ≤ j) (hn : n + 1 = 2 ^ i + 2 ^ j) :
    LB n (2 ^ (n - 2)) :=
  exists_eci_two_pow i j n hi hj hn

lemma UB_lindzey (n : ℕ) (h1 : 1 ≤ n) : UB n (2 ^ (n - 1)) := fun F hF => lindzey n h1 F hF

lemma UB_odd (n : ℕ) (hodd : Odd n) (h3 : 3 ≤ n) : UB n (2 ^ (n - 2)) :=
  fun F hF => eci_odd n hodd h3 F hF

lemma UB_even (n : ℕ) (h6 : 6 ≤ n) (hev : Even n) (hpow : ∀ k : ℕ, n ≠ 2 ^ k)
    (hmod : 2 ^ (n - 2) % n ≠ 2) : UB n (2 ^ (n - 1) - 4) :=
  fun F hF => even_le_two_pow_sub_four n h6 hev hpow hmod F hF

lemma ne_pow_of (n : ℕ) (h : ∀ k < n, n ≠ 2 ^ k) : ∀ k : ℕ, n ≠ 2 ^ k :=
  fun k hk => h k (hk ▸ Nat.lt_two_pow_self) hk

/-- `M(27) ≥ 2^24`: product of `S₁₆` (`2^15`) and a Sylow family of `S₁₂` (`2^10`). -/
theorem LB27 : LB 27 (2 ^ 24) := by
  obtain ⟨F, hF, hFc⟩ := (exact_pow_two 4).1
  obtain ⟨G, hG, hGc⟩ := LB_sylow_val 12 10 (by norm_num)
  obtain ⟨H, hH, hc⟩ := product_ineq (2 ^ 4) 12 (by norm_num) (by norm_num) F hF G hG
  refine LB_of_le ⟨H, hH, ?_⟩
  rw [hFc, hGc] at hc
  norm_num at hc ⊢
  omega

/-- `M(30) ≥ 2^27`: product of `S₁₆` (`2^15`) and `S₁₅` (`2^13`). -/
theorem LB30 : LB 30 (2 ^ 27) := by
  obtain ⟨F, hF, hFc⟩ := (exact_pow_two 4).1
  obtain ⟨G, hG, hGc⟩ := LB_exact 3 3 15 (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨H, hH, hc⟩ := product_ineq (2 ^ 4) 15 (by norm_num) (by norm_num) F hF G hG
  refine LB_of_le ⟨H, hH, ?_⟩
  rw [hFc, hGc] at hc
  norm_num at hc ⊢
  omega

/-- Row `n = 1`. -/
theorem row1 : LB 1 (2 ^ 0) ∧ UB 1 (2 ^ 0) :=
  ⟨by simpa using LB_sylow_val 1 0 (by norm_num),
   by simpa using UB_lindzey 1 (by norm_num)⟩

/-- Row `n = 2`. -/
theorem row2 : LB 2 (2 ^ 1) ∧ UB 2 (2 ^ 1) :=
  ⟨by simpa using LB_sylow_val 2 1 (by norm_num),
   by simpa using UB_lindzey 2 (by norm_num)⟩

/-- Row `n = 3`. -/
theorem row3 : LB 3 (2 ^ 1) ∧ UB 3 (2 ^ 1) :=
  ⟨by simpa using LB_exact 1 1 3 (by norm_num) (by norm_num) (by norm_num),
   by simpa using UB_odd 3 (by decide) (by norm_num)⟩

/-- Row `n = 4`. -/
theorem row4 : LB 4 (2 ^ 3) ∧ UB 4 (2 ^ 3) :=
  ⟨by simpa using LB_sylow_val 4 3 (by norm_num),
   by simpa using UB_lindzey 4 (by norm_num)⟩

/-- Row `n = 5`. -/
theorem row5 : LB 5 (2 ^ 3) ∧ UB 5 (2 ^ 3) :=
  ⟨by simpa using LB_exact 1 2 5 (by norm_num) (by norm_num) (by norm_num),
   by simpa using UB_odd 5 (by decide) (by norm_num)⟩

/-- Row `n = 6`. -/
theorem row6 : LB 6 (2 ^ 4) ∧ UB 6 (2 ^ 5) :=
  ⟨by simpa using LB_sylow_val 6 4 (by norm_num),
   by simpa using UB_lindzey 6 (by norm_num)⟩

/-- Row `n = 7`. -/
theorem row7 : LB 7 (2 ^ 5) ∧ UB 7 (2 ^ 5) :=
  ⟨by simpa using LB_exact 2 2 7 (by norm_num) (by norm_num) (by norm_num),
   by simpa using UB_odd 7 (by decide) (by norm_num)⟩

/-- Row `n = 8`. -/
theorem row8 : LB 8 (2 ^ 7) ∧ UB 8 (2 ^ 7) :=
  ⟨by simpa using LB_sylow_val 8 7 (by norm_num),
   by simpa using UB_lindzey 8 (by norm_num)⟩

/-- Row `n = 9`. -/
theorem row9 : LB 9 (2 ^ 7) ∧ UB 9 (2 ^ 7) :=
  ⟨by simpa using LB_exact 1 3 9 (by norm_num) (by norm_num) (by norm_num),
   by simpa using UB_odd 9 (by decide) (by norm_num)⟩

/-- Row `n = 10`. -/
theorem row10 : LB 10 (2 ^ 8) ∧ UB 10 (2 ^ 9 - 4) :=
  ⟨by simpa using LB_sylow_val 10 8 (by norm_num),
   by simpa using UB_even 10 (by norm_num) (by decide) (ne_pow_of 10 (by decide)) (by decide +kernel)⟩

/-- Row `n = 11`. -/
theorem row11 : LB 11 (2 ^ 9) ∧ UB 11 (2 ^ 9) :=
  ⟨by simpa using LB_exact 2 3 11 (by norm_num) (by norm_num) (by norm_num),
   by simpa using UB_odd 11 (by decide) (by norm_num)⟩

/-- Row `n = 12`. -/
theorem row12 : LB 12 (2 ^ 10) ∧ UB 12 (2 ^ 11 - 4) :=
  ⟨by simpa using LB_sylow_val 12 10 (by norm_num),
   by simpa using UB_even 12 (by norm_num) (by decide) (ne_pow_of 12 (by decide)) (by decide +kernel)⟩

/-- Row `n = 13`. -/
theorem row13 : LB 13 (3 * 2 ^ 9) ∧ UB 13 (2 ^ 11) :=
  ⟨by simpa using LB_of_eq M13_ge_1536,
   by simpa using UB_odd 13 (by decide) (by norm_num)⟩

/-- Row `n = 14`. -/
theorem row14 : LB 14 (5 * 2 ^ 9) ∧ UB 14 (2 ^ 13 - 4) :=
  ⟨by simpa using LB_of_eq M14_ge_2560,
   by simpa using UB_even 14 (by norm_num) (by decide) (ne_pow_of 14 (by decide)) (by decide +kernel)⟩

/-- Row `n = 15`. -/
theorem row15 : LB 15 (2 ^ 13) ∧ UB 15 (2 ^ 13) :=
  ⟨by simpa using LB_exact 3 3 15 (by norm_num) (by norm_num) (by norm_num),
   by simpa using UB_odd 15 (by decide) (by norm_num)⟩

/-- Row `n = 16`. -/
theorem row16 : LB 16 (2 ^ 15) ∧ UB 16 (2 ^ 15) :=
  ⟨by simpa using LB_sylow_val 16 15 (by norm_num),
   by simpa using UB_lindzey 16 (by norm_num)⟩

/-- Row `n = 17`. -/
theorem row17 : LB 17 (2 ^ 15) ∧ UB 17 (2 ^ 15) :=
  ⟨by simpa using LB_exact 1 4 17 (by norm_num) (by norm_num) (by norm_num),
   by simpa using UB_odd 17 (by decide) (by norm_num)⟩

/-- Row `n = 18`. -/
theorem row18 : LB 18 (2 ^ 16) ∧ UB 18 (2 ^ 17 - 4) :=
  ⟨by simpa using LB_sylow_val 18 16 (by norm_num),
   by simpa using UB_even 18 (by norm_num) (by decide) (ne_pow_of 18 (by decide)) (by decide +kernel)⟩

/-- Row `n = 19`. -/
theorem row19 : LB 19 (2 ^ 17) ∧ UB 19 (2 ^ 17) :=
  ⟨by simpa using LB_exact 2 4 19 (by norm_num) (by norm_num) (by norm_num),
   by simpa using UB_odd 19 (by decide) (by norm_num)⟩

/-- Row `n = 20`. -/
theorem row20 : LB 20 (2 ^ 18) ∧ UB 20 (2 ^ 19 - 4) :=
  ⟨by simpa using LB_sylow_val 20 18 (by norm_num),
   by simpa using UB_even 20 (by norm_num) (by decide) (ne_pow_of 20 (by decide)) (by decide +kernel)⟩

/-- Row `n = 21`. -/
theorem row21 : LB 21 (3 * 2 ^ 17) ∧ UB 21 (2 ^ 19) :=
  ⟨by simpa using LB_of_eq M21_ge,
   by simpa using UB_odd 21 (by decide) (by norm_num)⟩

/-- Row `n = 22`. -/
theorem row22 : LB 22 (5 * 2 ^ 17) ∧ UB 22 (2 ^ 21 - 4) :=
  ⟨by simpa using LB_of_eq M22_ge,
   by simpa using UB_even 22 (by norm_num) (by decide) (ne_pow_of 22 (by decide)) (by decide +kernel)⟩

/-- Row `n = 23`. -/
theorem row23 : LB 23 (2 ^ 21) ∧ UB 23 (2 ^ 21) :=
  ⟨by simpa using LB_exact 3 4 23 (by norm_num) (by norm_num) (by norm_num),
   by simpa using UB_odd 23 (by decide) (by norm_num)⟩

/-- Row `n = 24`. -/
theorem row24 : LB 24 (2 ^ 22) ∧ UB 24 (2 ^ 23 - 4) :=
  ⟨by simpa using LB_sylow_val 24 22 (by norm_num),
   by simpa using UB_even 24 (by norm_num) (by decide) (ne_pow_of 24 (by decide)) (by decide +kernel)⟩

/-- Row `n = 25`. -/
theorem row25 : LB 25 (2 ^ 22) ∧ UB 25 (2 ^ 23) :=
  ⟨by simpa using LB_sylow_val 25 22 (by norm_num),
   by simpa using UB_odd 25 (by decide) (by norm_num)⟩

/-- Row `n = 26`. -/
theorem row26 : LB 26 (2 ^ 23) ∧ UB 26 (2 ^ 25 - 4) :=
  ⟨by simpa using LB_sylow_val 26 23 (by norm_num),
   by simpa using UB_even 26 (by norm_num) (by decide) (ne_pow_of 26 (by decide)) (by decide +kernel)⟩

/-- Row `n = 27`. -/
theorem row27 : LB 27 (2 ^ 24) ∧ UB 27 (2 ^ 25) :=
  ⟨by simpa using LB27,
   by simpa using UB_odd 27 (by decide) (by norm_num)⟩

/-- Row `n = 28`. -/
theorem row28 : LB 28 (2 ^ 25) ∧ UB 28 (2 ^ 27 - 4) :=
  ⟨by simpa using LB_sylow_val 28 25 (by norm_num),
   by simpa using UB_even 28 (by norm_num) (by decide) (ne_pow_of 28 (by decide)) (by decide +kernel)⟩

/-- Row `n = 29`. -/
theorem row29 : LB 29 (3 * 2 ^ 24) ∧ UB 29 (2 ^ 27) :=
  ⟨by simpa using LB_of_eq M29_ge,
   by simpa using UB_odd 29 (by decide) (by norm_num)⟩

/-- Row `n = 30`. -/
theorem row30 : LB 30 (2 ^ 27) ∧ UB 30 (2 ^ 29 - 4) :=
  ⟨by simpa using LB30,
   by simpa using UB_even 30 (by norm_num) (by decide) (ne_pow_of 30 (by decide)) (by decide +kernel)⟩

/-- Row `n = 31`. -/
theorem row31 : LB 31 (2 ^ 29) ∧ UB 31 (2 ^ 29) :=
  ⟨by simpa using LB_exact 4 4 31 (by norm_num) (by norm_num) (by norm_num),
   by simpa using UB_odd 31 (by decide) (by norm_num)⟩

/-- Row `n = 32`. -/
theorem row32 : LB 32 (2 ^ 31) ∧ UB 32 (2 ^ 31) :=
  ⟨by simpa using LB_sylow_val 32 31 (by norm_num),
   by simpa using UB_lindzey 32 (by norm_num)⟩

end ECI
