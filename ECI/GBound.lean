import ECI.Main
import ECI.Bounds
import ECI.Sylow

/-!
# The one-point gadget number `g(n)`

`g(n)` is the largest family `F ⊆ Sₙ` such that for all distinct `a, b ∈ F` the quotient `a⁻¹ b`
has an even cycle not containing a fixed point `s` (`IsG s F`).

* `g_le`: `g(n) ≤ 2^(n-2)` for `n ≥ 3` (the avoiding cycle is shorter than `n`, so the family is
  properly ECI; apply `card_le_of_proper`).
* `g_of_eci`: from any ECI family `F` one gets a `g`-family of size at least `|F| / 2` (halve to the
  even part; an even permutation with an even cycle has an even cycle avoiding `s`).
* `g_of_embed`: an ECI family on the other `n - 1` points is a `g`-family, so `g(n) ≥ M(n-1)`.
* `g_pow_two`, `g_pow_two_succ`: `g(2^m) = 2^(2^m-2)` and `g(2^m+1) = 2^(2^m-1)`; in particular
  `g8_eq` (`g(8) = 64`) and `g9_eq` (`g(9) = 128`).
-/

open Equiv Function Finset

set_option linter.unusedSectionVars false

namespace ECI

section general

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `F` is a `g`-family for the point `s`. -/
def IsG (s : ι) (F : Finset (Perm ι)) : Prop :=
  ∀ a ∈ F, ∀ b ∈ F, a ≠ b →
    ∃ z, Even (minimalPeriod (⇑(a⁻¹ * b)) z) ∧ ¬ (a⁻¹ * b).SameCycle s z

lemma IsG.mono {s : ι} {F E : Finset (Perm ι)} (hF : IsG s F) (hE : E ⊆ F) : IsG s E :=
  fun a ha b hb hab => hF a (hE ha) b (hE hb) hab

lemma IsG.isECI {s : ι} {F : Finset (Perm ι)} (hF : IsG s F) : IsECI F := by
  intro a ha b hb hab
  obtain ⟨z, hz, -⟩ := hF a ha b hb hab
  exact ⟨z, hz⟩

/-- A cycle avoiding `s` is shorter than `n`. -/
lemma minimalPeriod_ne_card (h : Perm ι) (s z : ι) (hz : ¬ h.SameCycle s z) :
    minimalPeriod (⇑h) z ≠ Fintype.card ι := by
  intro hc
  set S := (Finset.range (Fintype.card ι)).image (fun k => (⇑h)^[k] z) with hSdef
  have hS : S.card = Fintype.card ι := by
    rw [hSdef, Finset.card_image_of_injOn, Finset.card_range]
    intro a ha b hb hab
    have hinj := Function.iterate_injOn_Iio_minimalPeriod (f := ⇑h) (x := z)
    refine hinj ?_ ?_ hab
    · simp only [Set.mem_Iio]; rw [hc]; simpa using ha
    · simp only [Set.mem_Iio]; rw [hc]; simpa using hb
  have hs : s ∈ S := by
    rw [Finset.eq_univ_of_card S hS]; exact Finset.mem_univ _
  obtain ⟨k, -, hk⟩ := Finset.mem_image.mp hs
  apply hz
  refine Perm.SameCycle.symm ⟨(k : ℤ), ?_⟩
  rw [zpow_natCast, ← Perm.iterate_eq_pow]
  exact hk

/-- **`g(n) ≤ 2^(n-2)`.** -/
theorem g_le (h3 : 3 ≤ Fintype.card ι) (s : ι) (F : Finset (Perm ι)) (hF : IsG s F) :
    F.card ≤ 2 ^ (Fintype.card ι - 2) :=
  card_le_of_proper h3 F fun a ha b hb hab => by
    obtain ⟨z, hz, hs⟩ := hF a ha b hb hab
    exact ⟨z, hz, minimalPeriod_ne_card _ s z hs⟩

/-- An ECI family of even permutations is a `g`-family for every point. -/
lemma isG_of_even (E : Finset (Perm ι)) (hE : IsECI E) (hA : ∀ a ∈ E, Perm.sign a = 1)
    (s : ι) : IsG s E := by
  intro a ha b hb hab
  have hsign : Perm.sign (a⁻¹ * b) = 1 := by
    rw [map_mul, map_inv, hA a ha, hA b hb]; rfl
  exact exists_even_avoiding _ hsign (hE a ha b hb hab) s

/-- **`g(n) ≥ M(n)/2`.** -/
theorem g_of_eci (F : Finset (Perm ι)) (hF : IsECI F) {i j : ι} (hij : i ≠ j) (s : ι) :
    ∃ E : Finset (Perm ι), IsG s E ∧ F.card ≤ 2 * E.card := by
  obtain ⟨E, hE, hA, hc⟩ := halve F hF hij
  exact ⟨E, isG_of_even E hE hA s, hc⟩

/-- **`g(n) ≥ M(n-1)`.** An ECI family on the points other than `s` is a `g`-family. -/
theorem g_of_embed {α : Type*} [Fintype α] [DecidableEq α] (s : ι) (f : α ≃ {x : ι // x ≠ s})
    (F : Finset (Perm α)) (hF : IsECI F) :
    IsG s (embedFam f F) ∧ (embedFam f F).card = F.card := by
  refine ⟨?_, card_embedFam f F⟩
  intro a ha b hb hab
  obtain ⟨z, hz⟩ := isECI_embedFam f hF a ha b hb hab
  refine ⟨z, hz, fun hsz => ?_⟩
  have hfix : (a⁻¹ * b) s = s := by
    have hq : SuppIn (a⁻¹ * b) (Finset.univ.filter (fun x => x ≠ s)) :=
      (suppIn_embedFam f F a ha).inv.mul (suppIn_embedFam f F b hb)
    exact hq s (by simp)
  have h1 : minimalPeriod (⇑(a⁻¹ * b)) s = 1 :=
    minimalPeriod_eq_one_iff_isFixedPt.2 hfix
  rw [minimalPeriod_of_sameCycle _ hsz, h1] at hz
  exact absurd hz (by decide)

end general

/-! ### Exact values -/

/-- **`g(2^m) = 2^(2^m - 2)`** for `m ≥ 2`. -/
theorem g_pow_two (m : ℕ) (hm : 2 ≤ m) (s : Fin (2 ^ m)) :
    (∃ E : Finset (Perm (Fin (2 ^ m))), IsG s E ∧ E.card = 2 ^ (2 ^ m - 2)) ∧
      ∀ E : Finset (Perm (Fin (2 ^ m))), IsG s E → E.card ≤ 2 ^ (2 ^ m - 2) := by
  have h4 : 4 ≤ 2 ^ m := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
  have hle : ∀ E : Finset (Perm (Fin (2 ^ m))), IsG s E → E.card ≤ 2 ^ (2 ^ m - 2) := by
    intro E hE
    have := g_le (ι := Fin (2 ^ m)) (by simp; omega) s E hE
    simpa using this
  refine ⟨?_, hle⟩
  obtain ⟨F, hF, hcard⟩ := (exact_pow_two m).1
  have h01 : (⟨0, by omega⟩ : Fin (2 ^ m)) ≠ ⟨1, by omega⟩ := by simp
  obtain ⟨E, hE, hc⟩ := g_of_eci F hF h01 s
  have hge : 2 ^ (2 ^ m - 2) ≤ E.card := by
    have h2 : 2 ^ (2 ^ m - 1) = 2 * 2 ^ (2 ^ m - 2) := by
      rw [← pow_succ']; congr 1; omega
    omega
  obtain ⟨E', hE', hc'⟩ := Finset.exists_subset_card_eq hge
  exact ⟨E', hE.mono hE', hc'⟩

/-- **`g(2^m + 1) = 2^(2^m - 1)`** for `m ≥ 1`. -/
theorem g_pow_two_succ (m : ℕ) (hm : 1 ≤ m) (s : Fin (2 ^ m + 1)) :
    (∃ E : Finset (Perm (Fin (2 ^ m + 1))), IsG s E ∧ E.card = 2 ^ (2 ^ m - 1)) ∧
      ∀ E : Finset (Perm (Fin (2 ^ m + 1))), IsG s E → E.card ≤ 2 ^ (2 ^ m - 1) := by
  have h2 : 2 ≤ 2 ^ m := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
  refine ⟨?_, fun E hE => ?_⟩
  · obtain ⟨F, hF, hcard⟩ := (exact_pow_two m).1
    obtain ⟨hG, hc⟩ := g_of_embed s (finSuccAboveEquiv s) F hF
    exact ⟨_, hG, hc.trans hcard⟩
  · have := g_le (ι := Fin (2 ^ m + 1)) (by simp; omega) s E hE
    simpa using this

/-- **`g(8) = 64`.** -/
theorem g8_eq (s : Fin 8) :
    (∃ E : Finset (Perm (Fin 8)), IsG s E ∧ E.card = 64) ∧
      ∀ E : Finset (Perm (Fin 8)), IsG s E → E.card ≤ 64 :=
  g_pow_two 3 (by norm_num) s

/-- **`g(9) = 128`.** -/
theorem g9_eq (s : Fin 9) :
    (∃ E : Finset (Perm (Fin 9)), IsG s E ∧ E.card = 128) ∧
      ∀ E : Finset (Perm (Fin 9)), IsG s E → E.card ≤ 128 :=
  g_pow_two_succ 3 (by norm_num) s

end ECI
