import ECI.Bounds

/-!
# The 20-member gadget on 7 points: `M(n) ≥ 20 M(n - 6)`, `M(14) ≥ 2560`, `M(22) ≥ 655360`

`gad7` lists 20 permutations of `{0, …, 6}` (file `g7/g7_20.txt`, one-line notation, entered as
`gad` is in `ECI.Gadget`: the `i`-th entry of the first vector is the image of `i`). For distinct
members `a, b` the quotient `a⁻¹ b` has an even cycle and satisfies `P_6`; this is checked by the
kernel (`gad7_check`). The generalised product lemma then gives `gadget20`.

Cycle lengths on 7 points are at most 7, so a point lies in an odd cycle iff it is fixed by
`h^[k]` for some `k ∈ {1, 3, 5, 7}` (`oddAt`).
-/

open Equiv Function Finset

set_option linter.unusedSectionVars false

namespace ECI

/-- Twenty permutations of `{0, …, 6}` (file `g7/g7_20.txt`), given with their inverses. -/
def gad7 : Fin 20 → Perm (Fin 7) := ![
  ⟨![0, 1, 2, 3, 4, 5, 6], ![0, 1, 2, 3, 4, 5, 6], by decide, by decide⟩,
  ⟨![0, 1, 2, 4, 3, 6, 5], ![0, 1, 2, 4, 3, 6, 5], by decide, by decide⟩,
  ⟨![6, 3, 4, 1, 2, 0, 5], ![5, 3, 4, 1, 2, 6, 0], by decide, by decide⟩,
  ⟨![6, 2, 1, 3, 4, 0, 5], ![5, 2, 1, 3, 4, 6, 0], by decide, by decide⟩,
  ⟨![5, 3, 4, 2, 1, 0, 6], ![5, 4, 3, 1, 2, 0, 6], by decide, by decide⟩,
  ⟨![5, 2, 1, 4, 3, 0, 6], ![5, 2, 1, 4, 3, 0, 6], by decide, by decide⟩,
  ⟨![4, 2, 3, 5, 6, 1, 0], ![6, 5, 1, 2, 0, 3, 4], by decide, by decide⟩,
  ⟨![4, 0, 6, 1, 3, 2, 5], ![1, 3, 5, 4, 0, 6, 2], by decide, by decide⟩,
  ⟨![4, 0, 5, 3, 1, 2, 6], ![1, 4, 5, 3, 0, 2, 6], by decide, by decide⟩,
  ⟨![3, 6, 0, 4, 2, 1, 5], ![2, 5, 4, 0, 3, 6, 1], by decide, by decide⟩,
  ⟨![3, 5, 0, 2, 4, 1, 6], ![2, 5, 3, 0, 4, 1, 6], by decide, by decide⟩,
  ⟨![3, 4, 1, 6, 5, 2, 0], ![6, 2, 5, 0, 1, 4, 3], by decide, by decide⟩,
  ⟨![2, 6, 0, 3, 1, 4, 5], ![2, 4, 0, 3, 5, 6, 1], by decide, by decide⟩,
  ⟨![2, 5, 0, 1, 3, 4, 6], ![2, 3, 0, 4, 5, 1, 6], by decide, by decide⟩,
  ⟨![2, 1, 4, 5, 6, 3, 0], ![6, 1, 0, 5, 2, 3, 4], by decide, by decide⟩,
  ⟨![1, 3, 2, 6, 5, 4, 0], ![6, 0, 2, 1, 5, 4, 3], by decide, by decide⟩,
  ⟨![1, 0, 6, 2, 4, 3, 5], ![1, 0, 3, 5, 4, 6, 2], by decide, by decide⟩,
  ⟨![1, 0, 5, 4, 2, 3, 6], ![1, 0, 4, 5, 3, 2, 6], by decide, by decide⟩,
  ⟨![0, 4, 3, 2, 1, 6, 5], ![0, 4, 3, 2, 1, 6, 5], by decide, by decide⟩,
  ⟨![0, 4, 3, 1, 2, 5, 6], ![0, 3, 4, 2, 1, 5, 6], by decide, by decide⟩]

/-- `x` lies in an odd cycle of `h` (on 7 points: `x` is fixed by `h^[1]`, `h^[3]`, `h^[5]` or
`h^[7]`). -/
def oddAt (h : Perm (Fin 7)) (x : Fin 7) : Prop := ∃ k : Fin 4, (⇑h)^[2 * k.val + 1] x = x

instance (h : Perm (Fin 7)) (x : Fin 7) : Decidable (oddAt h x) := by
  unfold oddAt; infer_instance

/-- Computable form of "has an even cycle" on 7 points. -/
def condE7 (h : Perm (Fin 7)) : Prop := ∃ x : Fin 7, ¬ oddAt h x

/-- Computable form of `P_6`. -/
def condP7 (h : Perm (Fin 7)) : Prop :=
  oddAt h 6 ∨ ∃ z : Fin 7, ¬ oddAt h z ∧ ∀ k : Fin 7, (⇑h)^[k.val] 6 ≠ z

instance (h : Perm (Fin 7)) : Decidable (condE7 h) := by unfold condE7; infer_instance
instance (h : Perm (Fin 7)) : Decidable (condP7 h) := by unfold condP7; infer_instance

/-- The 380 ordered pairs of distinct gadget members, checked by the kernel. -/
theorem gad7_check : ∀ i j : Fin 20, i ≠ j →
    condE7 ((gad7 i)⁻¹ * gad7 j) ∧ condP7 ((gad7 i)⁻¹ * gad7 j) := by
  decide +kernel

lemma minimalPeriod_le_seven (h : Perm (Fin 7)) (x : Fin 7) : minimalPeriod (⇑h) x ≤ 7 := by
  simpa using minimalPeriod_le_card (f := ⇑h) (x := x)

lemma odd_of_oddAt (h : Perm (Fin 7)) (x : Fin 7) (hx : oddAt h x) :
    Odd (minimalPeriod (⇑h) x) := by
  obtain ⟨k, hk⟩ := hx
  exact Odd.of_dvd_nat (odd_two_mul_add_one _) (isPeriodicPt_iff_minimalPeriod_dvd.1 hk)

lemma even_of_not_oddAt (h : Perm (Fin 7)) (x : Fin 7) (hx : ¬ oddAt h x) :
    Even (minimalPeriod (⇑h) x) := by
  have h7 := minimalPeriod_le_seven h x
  rcases Nat.even_or_odd (minimalPeriod (⇑h) x) with he | ⟨m, hm⟩
  · exact he
  · exact absurd ⟨⟨m, by omega⟩, by rw [← hm]; exact iterate_minimalPeriod⟩ hx

lemma not_sameCycle_of_iter7 (h : Perm (Fin 7)) (s z : Fin 7)
    (hk : ∀ k : Fin 7, (⇑h)^[k.val] s ≠ z) : ¬ h.SameCycle s z := by
  intro hsc
  obtain ⟨i, -, hi⟩ := hsc.exists_pow_eq'
  have hP := minimalPeriod_perm_pos h s
  have hP7 := minimalPeriod_le_seven h s
  apply hk ⟨i % minimalPeriod (⇑h) s, by have := Nat.mod_lt i hP; omega⟩
  rw [iterate_mod_minimalPeriod_eq, Perm.iterate_eq_pow, hi]

lemma eci_of_condE7 (h : Perm (Fin 7)) (hc : condE7 h) : ∃ x, Even (minimalPeriod (⇑h) x) := by
  obtain ⟨x, hx⟩ := hc
  exact ⟨x, even_of_not_oddAt h x hx⟩

lemma PS_of_condP7 (h : Perm (Fin 7)) (hc : condP7 h) : PS h 6 := by
  rcases hc with hc | ⟨z, hz, hk⟩
  · exact Or.inl (odd_of_oddAt h 6 hc)
  · exact Or.inr ⟨z, even_of_not_oddAt h z hz, not_sameCycle_of_iter7 h 6 z hk⟩

lemma gad7_injective : Function.Injective gad7 := by
  intro i j hij
  by_contra hne
  obtain ⟨x, hx⟩ := (gad7_check i j hne).1
  rw [hij, inv_mul_cancel] at hx
  exact hx ⟨0, by simp⟩

/-- The gadget as a family on `Fin 7`. -/
def gad7Fam : Finset (Perm (Fin 7)) := Finset.univ.image gad7

lemma gad7Fam_card : gad7Fam.card = 20 := by
  rw [gad7Fam, Finset.card_image_of_injective _ gad7_injective]; rfl

lemma gad7Fam_eci : IsECI gad7Fam := by
  intro a ha b hb hab
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ha
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hb
  have hij : i ≠ j := fun h => hab (by rw [h])
  exact eci_of_condE7 _ (gad7_check i j hij).1

lemma gad7Fam_PS : ∀ a ∈ gad7Fam, ∀ b ∈ gad7Fam, a ≠ b → PS (a⁻¹ * b) 6 := by
  intro a ha b hb hab
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ha
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hb
  have hij : i ≠ j := fun h => hab (by rw [h])
  exact PS_of_condP7 _ (gad7_check i j hij).2

/-- **`M(n) ≥ 20 M(n - 6)`.** For `n ≥ 7`, an ECI family `G` on `Fin (n - 6)` gives an ECI family
of size `20 |G|` on `Fin n`. -/
theorem gadget20 (n : ℕ) (hn : 7 ≤ n) (G : Finset (Perm (Fin (n - 6)))) (hG : IsECI G) :
    ∃ H : Finset (Perm (Fin n)), IsECI H ∧ H.card = 20 * G.card := by
  have hXZ : ∀ x ∈ Finset.univ.filter (fun x : Fin n => x.val < 7),
      x ∈ Finset.univ.filter (fun x : Fin n => 6 ≤ x.val) →
        x = ((finLow 7 n hn 6 : {x : Fin n // x.val < 7}) : Fin n) := by
    intro x hx hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hz
    ext; show x.val = 6; omega
  obtain ⟨hH, hc⟩ := product_gen _ _ _ hXZ (embedFam (finLow 7 n hn) gad7Fam)
    (embedFam (finHigh 6 (n - 6) n (by omega)) G)
    (isECI_embedFam _ gad7Fam_eci) (PS_embedFam _ gad7Fam_PS) (suppIn_embedFam _ gad7Fam)
    (isECI_embedFam _ hG) (suppIn_embedFam _ G)
  refine ⟨_, hH, ?_⟩
  rw [hc, card_embedFam, card_embedFam, gad7Fam_card]

/-- **`M(14) ≥ 2560 = 20 · 2^7`** (gadget and a Sylow `2`-subgroup of `S₈`). -/
theorem M14_ge_2560 : ∃ F : Finset (Perm (Fin 14)), IsECI F ∧ F.card = 2560 := by
  obtain ⟨G, hG, hc⟩ := (exact_pow_two 3).1
  obtain ⟨H, hH, hHc⟩ := gadget20 14 (by norm_num) G hG
  exact ⟨H, hH, by rw [hHc, hc]; norm_num⟩

/-- **`M(22) ≥ 655360 = 20 · 2^15 = 5 · 2^17`** (gadget and a Sylow `2`-subgroup of `S₁₆`). -/
theorem M22_ge : ∃ F : Finset (Perm (Fin 22)), IsECI F ∧ F.card = 655360 := by
  obtain ⟨G, hG, hc⟩ := (exact_pow_two 4).1
  obtain ⟨H, hH, hHc⟩ := gadget20 22 (by norm_num) G hG
  exact ⟨H, hH, by rw [hHc, hc]; norm_num⟩

end ECI
