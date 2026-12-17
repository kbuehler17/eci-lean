import ECI.Parity
import ECI.Cycle

/-!
# An 8-member ECI family in `S₅` that is not a double translate of a subgroup

`S5fam` consists of the eight permutations of `{0, …, 4}` with one-line notation
`01234, 41302, 43120, 42031, 40213, 43210, 34201, 10243` (position `i` maps to digit `i`).

* `S5_eci`, `S5_card`: it is ECI with eight members (pairs checked by the kernel).
* `S5_not_double_translate`: it is not of the form `σ Q τ` for a subgroup `Q`. If it were, then
  `1 = σ q₀ τ`, so `τ = q₀⁻¹ σ⁻¹` and `a = σ q₁ τ` gives `a * a = σ (q₁ q₀⁻¹ q₁) τ`, which would
  lie in the family; but for `a = 41302` the square `21043` does not.
-/

open Equiv Function Finset

namespace ECI

/-- The eight permutations, given with their inverses. -/
def s5 : Fin 8 → Perm (Fin 5) := ![
  ⟨![0, 1, 2, 3, 4], ![0, 1, 2, 3, 4], by decide, by decide⟩,
  ⟨![4, 1, 3, 0, 2], ![3, 1, 4, 2, 0], by decide, by decide⟩,
  ⟨![4, 3, 1, 2, 0], ![4, 2, 3, 1, 0], by decide, by decide⟩,
  ⟨![4, 2, 0, 3, 1], ![2, 4, 1, 3, 0], by decide, by decide⟩,
  ⟨![4, 0, 2, 1, 3], ![1, 3, 2, 4, 0], by decide, by decide⟩,
  ⟨![4, 3, 2, 1, 0], ![4, 3, 2, 1, 0], by decide, by decide⟩,
  ⟨![3, 4, 2, 0, 1], ![3, 4, 2, 0, 1], by decide, by decide⟩,
  ⟨![1, 0, 2, 4, 3], ![1, 0, 2, 4, 3], by decide, by decide⟩]

/-- The family, as a finset. -/
def S5fam : Finset (Perm (Fin 5)) := Finset.univ.image s5

/-- The digits as stated: `s5 i x` is digit `x` of the `i`-th one-line word. -/
theorem s5_oneLine : (List.finRange 8).map (fun i => (List.finRange 5).map (s5 i)) =
    [[0, 1, 2, 3, 4], [4, 1, 3, 0, 2], [4, 3, 1, 2, 0], [4, 2, 0, 3, 1],
     [4, 0, 2, 1, 3], [4, 3, 2, 1, 0], [3, 4, 2, 0, 1], [1, 0, 2, 4, 3]] := by
  decide +kernel

/-- Computable form of "has an even cycle" on 5 points (odd cycle lengths `1, 3, 5` divide 15). -/
def condE5 (h : Perm (Fin 5)) : Prop := ∃ x : Fin 5, (⇑h)^[15] x ≠ x

instance (h : Perm (Fin 5)) : Decidable (condE5 h) := by unfold condE5; infer_instance

/-- The 56 ordered pairs of distinct members, checked by the kernel. -/
theorem s5_check : ∀ i j : Fin 8, i ≠ j → condE5 ((s5 i)⁻¹ * s5 j) := by
  decide +kernel

lemma even_of_iter5 (h : Perm (Fin 5)) (x : Fin 5) (hx : (⇑h)^[15] x ≠ x) :
    Even (minimalPeriod (⇑h) x) := by
  have h1 := minimalPeriod_perm_pos h x
  have h2 : minimalPeriod (⇑h) x ≤ 5 := by
    simpa using minimalPeriod_le_card (f := ⇑h) (x := x)
  have h3 : ¬ minimalPeriod (⇑h) x ∣ 15 := fun hd => hx (isPeriodicPt_iff_minimalPeriod_dvd.2 hd)
  generalize minimalPeriod (⇑h) x = P at *
  interval_cases P <;> first | decide | exact absurd (by norm_num) h3

lemma s5_inj : Function.Injective s5 := by
  intro i j hij
  by_contra hne
  obtain ⟨x, hx⟩ := s5_check i j hne
  rw [hij, inv_mul_cancel] at hx
  exact hx (by simp)

theorem S5_card : S5fam.card = 8 := by
  rw [S5fam, Finset.card_image_of_injective _ s5_inj]; rfl

theorem S5_eci : IsECI S5fam := by
  intro a ha b hb hab
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ha
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hb
  have hij : i ≠ j := fun h => hab (by rw [h])
  obtain ⟨x, hx⟩ := s5_check i j hij
  exact ⟨x, even_of_iter5 _ x hx⟩

/-- The identity is a member. -/
lemma one_mem_S5fam : (1 : Perm (Fin 5)) ∈ S5fam := by decide +kernel

/-- `41302` is a member, its square `21043` is not. -/
lemma S5_not_closed : s5 1 ∈ S5fam ∧ s5 1 * s5 1 ∉ S5fam := by decide +kernel

/-- **Not a double translate.** No subgroup `Q` and `σ, τ` give `S5fam = σ Q τ`. -/
theorem S5_not_double_translate : ∀ (Q : Subgroup (Perm (Fin 5))) (σ τ : Perm (Fin 5)),
    (S5fam : Set (Perm (Fin 5))) ≠ {g | ∃ q ∈ Q, g = σ * q * τ} := by
  intro Q σ τ h
  have mem : ∀ g, g ∈ S5fam ↔ ∃ q ∈ Q, g = σ * q * τ := fun g => by
    have := Set.ext_iff.1 h g
    simpa using this
  obtain ⟨q0, hq0, h0⟩ := (mem 1).1 one_mem_S5fam
  have hτ : τ = q0⁻¹ * σ⁻¹ := by
    calc τ = (σ * q0)⁻¹ * (σ * q0 * τ) := by group
      _ = q0⁻¹ * σ⁻¹ := by rw [← h0]; group
  obtain ⟨q1, hq1, h1⟩ := (mem (s5 1)).1 S5_not_closed.1
  apply S5_not_closed.2
  refine (mem _).2 ⟨q1 * q0⁻¹ * q1, Q.mul_mem (Q.mul_mem hq1 (Q.inv_mem hq0)) hq1, ?_⟩
  rw [h1, hτ]
  group

end ECI
