import ECI.Gadget

/-!
# A 16-member ECI family in `S₆` that is not a double-translate of a subgroup

Remark on Conjecture 16: "A similar family of size `16` exists in `S₆`." The family (one-line
notation on `{0, …, 5}`)

`012345 054321 324051 241503 230514 315042 503214 541230 102345 504321 234051 421503 320514 135042 053214 451230`

is ECI, has `16` members (the maximum, `M(6) = 16`, by computer check), contains the identity and
is not closed under composition (`s6 2` squared is not a member), so it is not `σ Q τ` for any
subgroup `Q`.
-/

open Equiv Function Finset

namespace ECI

/-- The sixteen permutations, given with their inverses. -/
def s6 : Fin 16 → Perm (Fin 6) := ![
  ⟨![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 4, 5], by decide, by decide⟩,
  ⟨![0, 5, 4, 3, 2, 1], ![0, 5, 4, 3, 2, 1], by decide, by decide⟩,
  ⟨![3, 2, 4, 0, 5, 1], ![3, 5, 1, 0, 2, 4], by decide, by decide⟩,
  ⟨![2, 4, 1, 5, 0, 3], ![4, 2, 0, 5, 1, 3], by decide, by decide⟩,
  ⟨![2, 3, 0, 5, 1, 4], ![2, 4, 0, 1, 5, 3], by decide, by decide⟩,
  ⟨![3, 1, 5, 0, 4, 2], ![3, 1, 5, 0, 4, 2], by decide, by decide⟩,
  ⟨![5, 0, 3, 2, 1, 4], ![1, 4, 3, 2, 5, 0], by decide, by decide⟩,
  ⟨![5, 4, 1, 2, 3, 0], ![5, 2, 3, 4, 1, 0], by decide, by decide⟩,
  ⟨![1, 0, 2, 3, 4, 5], ![1, 0, 2, 3, 4, 5], by decide, by decide⟩,
  ⟨![5, 0, 4, 3, 2, 1], ![1, 5, 4, 3, 2, 0], by decide, by decide⟩,
  ⟨![2, 3, 4, 0, 5, 1], ![3, 5, 0, 1, 2, 4], by decide, by decide⟩,
  ⟨![4, 2, 1, 5, 0, 3], ![4, 2, 1, 5, 0, 3], by decide, by decide⟩,
  ⟨![3, 2, 0, 5, 1, 4], ![2, 4, 1, 0, 5, 3], by decide, by decide⟩,
  ⟨![1, 3, 5, 0, 4, 2], ![3, 0, 5, 1, 4, 2], by decide, by decide⟩,
  ⟨![0, 5, 3, 2, 1, 4], ![0, 4, 3, 2, 5, 1], by decide, by decide⟩,
  ⟨![4, 5, 1, 2, 3, 0], ![5, 2, 3, 4, 0, 1], by decide, by decide⟩]

/-- The family, as a finset. -/
def S6fam : Finset (Perm (Fin 6)) := Finset.univ.image s6

/-- The digits as stated. -/
theorem s6_oneLine : (List.finRange 16).map (fun i => (List.finRange 6).map (s6 i)) =
    [[0, 1, 2, 3, 4, 5], [0, 5, 4, 3, 2, 1], [3, 2, 4, 0, 5, 1], [2, 4, 1, 5, 0, 3], [2, 3, 0, 5, 1, 4], [3, 1, 5, 0, 4, 2], [5, 0, 3, 2, 1, 4], [5, 4, 1, 2, 3, 0], [1, 0, 2, 3, 4, 5], [5, 0, 4, 3, 2, 1], [2, 3, 4, 0, 5, 1], [4, 2, 1, 5, 0, 3], [3, 2, 0, 5, 1, 4], [1, 3, 5, 0, 4, 2], [0, 5, 3, 2, 1, 4], [4, 5, 1, 2, 3, 0]] := by
  decide +kernel

/-- The 240 ordered pairs of distinct members, checked by the kernel (`condE` from `ECI.Gadget`:
odd cycle lengths `1, 3, 5` divide `15`). -/
theorem s6_check : ∀ i j : Fin 16, i ≠ j → condE ((s6 i)⁻¹ * s6 j) := by
  decide +kernel

lemma s6_inj : Function.Injective s6 := by
  intro i j hij
  by_contra hne
  obtain ⟨x, hx⟩ := s6_check i j hne
  rw [hij, inv_mul_cancel] at hx
  exact hx (by simp)

theorem S6_card : S6fam.card = 16 := by
  rw [S6fam, Finset.card_image_of_injective _ s6_inj]; rfl

theorem S6_eci : IsECI S6fam := by
  intro a ha b hb hab
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ha
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hb
  have hij : i ≠ j := fun h => hab (by rw [h])
  exact eci_of_condE _ (s6_check i j hij)

lemma one_mem_S6fam : (1 : Perm (Fin 6)) ∈ S6fam := by decide +kernel

lemma S6_not_closed : s6 2 ∈ S6fam ∧ s6 2 * s6 2 ∉ S6fam := by decide +kernel

/-- **Not a double translate.** -/
theorem S6_not_double_translate : ∀ (Q : Subgroup (Perm (Fin 6))) (σ τ : Perm (Fin 6)),
    (S6fam : Set (Perm (Fin 6))) ≠ {g | ∃ q ∈ Q, g = σ * q * τ} := by
  intro Q σ τ h
  have mem : ∀ g, g ∈ S6fam ↔ ∃ q ∈ Q, g = σ * q * τ := fun g => by
    have := Set.ext_iff.1 h g
    simpa using this
  obtain ⟨q0, hq0, h0⟩ := (mem 1).1 one_mem_S6fam
  have hτ : τ = q0⁻¹ * σ⁻¹ := by
    calc τ = (σ * q0)⁻¹ * (σ * q0 * τ) := by group
      _ = q0⁻¹ * σ⁻¹ := by rw [← h0]; group
  obtain ⟨q1, hq1, h1⟩ := (mem (s6 2)).1 S6_not_closed.1
  apply S6_not_closed.2
  refine (mem _).2 ⟨q1 * q0⁻¹ * q1, Q.mul_mem (Q.mul_mem hq1 (Q.inv_mem hq0)) hq1, ?_⟩
  rw [h1, hτ]
  group

end ECI
