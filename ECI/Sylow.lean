import ECI.Product
import ECI.Main
import ECI.Lindzey

/-!
# Lower bounds from Sylow `2`-subgroups, and exact values

For `n + 1 = 2^i + 2^j` with `i, j ≥ 1`, the product of a Sylow `2`-subgroup of `Alt(2^i)` and a
Sylow `2`-subgroup of `Sym(2^j)`, sharing one point, is an ECI family of size `2^(n-2)` in `Sₙ`.
With `eci_odd` this gives `M(n) = 2^(n-2)` for these `n` when `n` is odd.
-/

open Equiv Function Finset

set_option linter.unusedSectionVars false

namespace ECI

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A nonidentity permutation with `g^(2^k) = 1` has a cycle of even length. -/
lemma exists_even_of_pow_two (g : Perm ι) (k : ℕ) (hk : g ^ (2 ^ k) = 1) (hg : g ≠ 1) :
    ∃ x, Even (minimalPeriod (⇑g) x) := by
  obtain ⟨x, hx⟩ : ∃ x, g x ≠ x := by
    by_contra h; exact hg (Equiv.ext fun y => by by_contra hy; exact h ⟨y, hy⟩)
  refine ⟨x, ?_⟩
  have hd : minimalPeriod (⇑g) x ∣ 2 ^ k := by
    rw [← isPeriodicPt_iff_minimalPeriod_dvd]
    simp [IsPeriodicPt, IsFixedPt, Perm.iterate_eq_pow, hk]
  obtain ⟨m, -, hm⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hd
  have h1 : minimalPeriod (⇑g) x ≠ 1 := fun h1 =>
    hx (minimalPeriod_eq_one_iff_isFixedPt.1 h1)
  rcases m with _ | m
  · exact absurd hm (by simpa using h1)
  · rw [hm, pow_succ]; exact ⟨2 ^ m, by ring⟩

/-- The image of a finite `2`-group under an injective homomorphism is an ECI family. -/
lemma family_of_two_group {G : Type*} [Group G] [Fintype G] (k : ℕ) (hG : Nat.card G = 2 ^ k)
    (φ : G →* Perm ι) (hφ : Function.Injective φ) :
    IsECI (Finset.univ.image φ) ∧ (Finset.univ.image φ).card = 2 ^ k := by
  refine ⟨?_, by rw [Finset.card_image_of_injective _ hφ, Finset.card_univ,
    ← Nat.card_eq_fintype_card, hG]⟩
  intro a ha b hb hab
  obtain ⟨a', -, rfl⟩ := Finset.mem_image.1 ha
  obtain ⟨b', -, rfl⟩ := Finset.mem_image.1 hb
  refine exists_even_of_pow_two _ k ?_ ?_
  · rw [← map_inv, ← map_mul, ← map_pow, ← hG, pow_card_eq_one', map_one]
  · intro h
    rw [← map_inv, ← map_mul, ← map_one φ] at h
    have h2 : a'⁻¹ * b' = 1 := hφ h
    rw [inv_mul_eq_one] at h2
    exact hab (by rw [h2])

lemma v2_factorial_two_pow (i : ℕ) : (2 ^ i).factorial.factorization 2 = 2 ^ i - 1 := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ', Nat.factorization_factorial_mul Nat.prime_two, ih]
    have : 1 ≤ 2 ^ i := Nat.one_le_two_pow
    omega

/-- A Sylow `2`-subgroup of `Sym(2^i)` has order `2^(2^i - 1)`. -/
lemma card_sylow_perm {α : Type*} [Fintype α] (i : ℕ) (hα : Fintype.card α = 2 ^ i)
    (P : Sylow 2 (Perm α)) : Nat.card P = 2 ^ (2 ^ i - 1) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [P.card_eq_multiplicity, Nat.card_perm, Nat.card_eq_fintype_card, hα, v2_factorial_two_pow]

/-- A Sylow `2`-subgroup of `Alt(2^i)`, `i ≥ 1`, has order `2^(2^i - 2)`. -/
lemma card_sylow_alt {α : Type*} [Fintype α] [DecidableEq α] (i : ℕ) (hi : 1 ≤ i)
    (hα : Fintype.card α = 2 ^ i) (P : Sylow 2 (alternatingGroup α)) :
    Nat.card P = 2 ^ (2 ^ i - 2) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Nontrivial α := by
    rw [← Fintype.one_lt_card_iff_nontrivial, hα]
    exact Nat.one_lt_two_pow (by omega)
  have h2 : 2 ∣ (2 ^ i).factorial := Nat.dvd_factorial two_pos (by
    have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) hi; simpa using this)
  rw [P.card_eq_multiplicity, Nat.card_eq_fintype_card, card_alternatingGroup, hα,
    Nat.factorization_div h2, Finsupp.tsub_apply, v2_factorial_two_pow,
    Nat.Prime.factorization_self Nat.prime_two]
  rw [Nat.sub_sub]

/-- Transport along `X ↪ ι`: cycle lengths are preserved. -/
lemma minimalPeriod_ofSubtype (X : Finset ι) (g : Perm X) (x : X) :
    minimalPeriod (⇑(Perm.ofSubtype g)) (x : ι) = minimalPeriod (⇑g) x := by
  rw [minimalPeriod_eq_minimalPeriod_iff]
  intro k
  simp only [IsPeriodicPt, IsFixedPt, Perm.iterate_eq_pow, ← map_pow, Perm.ofSubtype_apply_coe,
    Subtype.ext_iff]

lemma suppIn_ofSubtype (X : Finset ι) (g : Perm X) : SuppIn (Perm.ofSubtype g) X :=
  fun _ hx => Perm.ofSubtype_apply_of_not_mem g hx

/-- **Lower bound.** If `n + 1 = 2^i + 2^j` with `i, j ≥ 1`, then `Sₙ` has an ECI family of size
`2^(n-2)`. -/
theorem exists_eci_two_pow (i j n : ℕ) (hi : 1 ≤ i) (hj : 1 ≤ j) (hn : n + 1 = 2 ^ i + 2 ^ j) :
    ∃ F : Finset (Perm (Fin n)), IsECI F ∧ F.card = 2 ^ (n - 2) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set a := 2 ^ i with ha
  set b := 2 ^ j with hb
  have ha2 : 2 ≤ a := by
    have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) hi; simpa [ha] using this
  have hb2 : 2 ≤ b := by
    have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) hj; simpa [hb] using this
  set X : Finset (Fin n) := Finset.univ.filter (fun x => x.val < a)
  set Z : Finset (Fin n) := Finset.univ.filter (fun x => a - 1 ≤ x.val)
  have hX : Fintype.card X = a := by
    rw [Fintype.card_coe, Fin.card_filter_val_lt]; omega
  have hZ : Fintype.card Z = b := by
    rw [Fintype.card_coe]
    have h1 : Z = (Finset.univ.filter (fun x : Fin n => x.val < a - 1))ᶜ := by
      ext x; simp [Z]
    rw [h1, Finset.card_compl, Fin.card_filter_val_lt, Fintype.card_fin]; omega
  have hXZ : ∀ x ∈ X, x ∈ Z → x = ⟨a - 1, by omega⟩ := by
    intro x hx hz
    simp only [X, Z, Finset.mem_filter, Finset.mem_univ, true_and] at hx hz
    ext; simp; omega
  -- the alternating factor
  obtain ⟨PA⟩ := (inferInstance : Nonempty (Sylow 2 (alternatingGroup X)))
  have : Fintype PA := Fintype.ofFinite _
  set φA : PA →* Perm (Fin n) := Perm.ofSubtype.comp
    ((alternatingGroup X).subtype.comp (PA : Subgroup (alternatingGroup X)).subtype)
  have hφA : Function.Injective φA :=
    Perm.ofSubtype_injective.comp (Subtype.val_injective.comp Subtype.val_injective)
  obtain ⟨hAE, hAc⟩ := family_of_two_group (2 ^ i - 2) (card_sylow_alt i hi hX PA) φA hφA
  -- the symmetric factor
  obtain ⟨PQ⟩ := (inferInstance : Nonempty (Sylow 2 (Perm Z)))
  have : Fintype PQ := Fintype.ofFinite _
  set φQ : PQ →* Perm (Fin n) := Perm.ofSubtype.comp (PQ : Subgroup (Perm Z)).subtype
  have hφQ : Function.Injective φQ := Perm.ofSubtype_injective.comp Subtype.val_injective
  obtain ⟨hQE, hQc⟩ := family_of_two_group (2 ^ j - 1) (card_sylow_perm j hZ PQ) φQ hφQ
  obtain ⟨hE, hc⟩ := product X Z ⟨a - 1, by omega⟩ hXZ (Finset.univ.image φA)
    (Finset.univ.image φQ) hAE
    (by
      intro g hg
      obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hg
      simp only [φA, MonoidHom.comp_apply, Subgroup.coe_subtype, Perm.sign_ofSubtype]
      exact ((p : alternatingGroup X)).2)
    (by
      intro g hg
      obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hg
      exact suppIn_ofSubtype X _)
    hQE
    (by
      intro g hg
      obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hg
      exact suppIn_ofSubtype Z _)
  refine ⟨_, hE, ?_⟩
  rw [hc, hAc, hQc, ← pow_add]
  congr 1
  omega

/-- **Exact values.** If `n + 1 = 2^i + 2^j` with `i, j ≥ 1`, then `n` is odd and the largest
ECI family in `Sₙ` has exactly `2^(n-2)` members. -/
theorem exact_two_pow (i j n : ℕ) (hi : 1 ≤ i) (hj : 1 ≤ j) (hn : n + 1 = 2 ^ i + 2 ^ j) :
    (∃ F : Finset (Perm (Fin n)), IsECI F ∧ F.card = 2 ^ (n - 2)) ∧
      ∀ F : Finset (Perm (Fin n)), IsECI F → F.card ≤ 2 ^ (n - 2) := by
  refine ⟨exists_eci_two_pow i j n hi hj hn, fun F hF => ?_⟩
  have ha2 : 2 ≤ 2 ^ i := by
    have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) hi; simpa using this
  have hb2 : 2 ≤ 2 ^ j := by
    have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) hj; simpa using this
  have hodd : Odd n := by
    obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    refine ⟨2 ^ i' + 2 ^ j' - 1, ?_⟩
    rw [pow_succ, pow_succ] at hn
    have : 1 ≤ 2 ^ i' := Nat.one_le_two_pow
    omega
  exact eci_odd n hodd (by omega) F hF

/-- `M(11) = 512`. -/
theorem M11 : (∃ F : Finset (Perm (Fin 11)), IsECI F ∧ F.card = 512) ∧
    ∀ F : Finset (Perm (Fin 11)), IsECI F → F.card ≤ 512 :=
  exact_two_pow 2 3 11 (by norm_num) (by norm_num) (by norm_num)

/-- `M(15) = 8192`. -/
theorem M15 : (∃ F : Finset (Perm (Fin 15)), IsECI F ∧ F.card = 8192) ∧
    ∀ F : Finset (Perm (Fin 15)), IsECI F → F.card ≤ 8192 :=
  exact_two_pow 3 3 15 (by norm_num) (by norm_num) (by norm_num)

/-- **Powers of two** (Lindzey). The largest ECI family in `S_(2^m)` has exactly `2^(2^m - 1)`
members. -/
theorem exact_pow_two (m : ℕ) :
    (∃ F : Finset (Perm (Fin (2 ^ m))), IsECI F ∧ F.card = 2 ^ (2 ^ m - 1)) ∧
      ∀ F : Finset (Perm (Fin (2 ^ m))), IsECI F → F.card ≤ 2 ^ (2 ^ m - 1) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine ⟨?_, fun F hF => lindzey _ Nat.one_le_two_pow F hF⟩
  obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow 2 (Perm (Fin (2 ^ m)))))
  have : Fintype P := Fintype.ofFinite _
  obtain ⟨hE, hc⟩ := family_of_two_group (2 ^ m - 1) (card_sylow_perm m (by simp) P)
    (P : Subgroup (Perm (Fin (2 ^ m)))).subtype Subtype.val_injective
  exact ⟨_, hE, hc⟩

end ECI
