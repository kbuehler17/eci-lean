import ECI.Table
import ECI.M6Exact

/-!
# Doubling: `M(2m) ≥ 2^m M(m)`

Replace each point `i` by a pair `(i, b)`, `b : Bool`. For a permutation `σ` of the points and a
bit vector `x`, the permutation `L σ x` sends `(i, b)` to `(σ i, b xor x i)`. If `F` is ECI, then
`{L σ x : σ ∈ F, x}` is ECI with `2^m |F|` members: for `σ ≠ π` the quotient projects onto
`σ⁻¹ π`, and a cycle of the quotient lies over a cycle of `σ⁻¹ π` whose length divides its own; for
`σ = π` and `x ≠ y` the quotient swaps the two points over some `i`.
-/

open Equiv Function Finset

set_option linter.unusedSectionVars false

namespace ECI

/-- If `h` semiconjugates `f` to `g` and `g` has an even cycle at `h x`, then `f` has an even cycle
at `x`. -/
lemma even_of_semiconj {α β : Type*} (f : α → α) (g : β → β) (h : α → β) (hs : Semiconj h f g)
    (x : α) (he : Even (minimalPeriod g (h x))) : Even (minimalPeriod f x) := by
  have hp : IsPeriodicPt f (minimalPeriod f x) x := isPeriodicPt_minimalPeriod f x
  have hq : IsPeriodicPt g (minimalPeriod f x) (h x) := hp.map hs
  exact (hq.minimalPeriod_dvd).even he

section Lift

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The lift `(i, b) ↦ (σ i, b xor x i)`. -/
def L (σ : Perm ι) (x : ι → Bool) : Perm (ι × Bool) where
  toFun q := (σ q.1, xor q.2 (x q.1))
  invFun q := (σ⁻¹ q.1, xor q.2 (x (σ⁻¹ q.1)))
  left_inv q := by
    rcases q with ⟨i, b⟩
    simp
  right_inv q := by
    rcases q with ⟨i, b⟩
    simp

@[simp] lemma L_apply (σ : Perm ι) (x : ι → Bool) (i : ι) (b : Bool) :
    L σ x (i, b) = (σ i, xor b (x i)) := rfl

lemma L_injective : Injective (fun p : Perm ι × (ι → Bool) => L p.1 p.2) := by
  rintro ⟨σ, x⟩ ⟨π, y⟩ h
  have h' : ∀ i, L σ x (i, false) = L π y (i, false) := fun i => by
    simpa using congrArg (fun f : Perm (ι × Bool) => f (i, false)) h
  simp only [L_apply, Prod.mk.injEq, Bool.false_xor] at h'
  have h1 : σ = π := Equiv.ext fun i => (h' i).1
  have h2 : x = y := funext fun i => (h' i).2
  rw [h1, h2]

lemma L_quot (σ π : Perm ι) (x y : ι → Bool) :
    (L σ x)⁻¹ * L π y = L (σ⁻¹ * π) (fun i => xor (y i) (x ((σ⁻¹ * π) i))) := by
  rw [inv_mul_eq_iff_eq_mul]
  ext ⟨i, b⟩ <;> simp

lemma L_semiconj (g : Perm ι) (z : ι → Bool) : Semiconj Prod.fst (L g z) g := by
  intro q; rfl

/-- **Doubling** on `ι × Bool`. -/
theorem doubling_prod (F : Finset (Perm ι)) (hF : IsECI F) :
    ∃ G : Finset (Perm (ι × Bool)), IsECI G ∧ G.card = 2 ^ Fintype.card ι * F.card := by
  refine ⟨(F ×ˢ (univ : Finset (ι → Bool))).image (fun p => L p.1 p.2), ?_, ?_⟩
  · intro a ha b hb hab
    obtain ⟨⟨σ, x⟩, hσ, rfl⟩ := mem_image.1 ha
    obtain ⟨⟨π, y⟩, hπ, rfl⟩ := mem_image.1 hb
    simp only [mem_product, mem_univ, and_true] at hσ hπ
    rw [L_quot]
    by_cases hσπ : σ = π
    · subst hσπ
      have hxy : x ≠ y := by
        rintro rfl; exact hab rfl
      obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
        by_contra hc; push Not at hc; exact hxy (funext hc)
      refine ⟨(i, false), ?_⟩
      have hz : xor (y i) (x i) = true := by
        revert hi; cases x i <;> cases y i <;> simp
      rw [inv_mul_cancel]
      apply Nat.even_iff.2
      have h2 : minimalPeriod (⇑(L 1 fun j => xor (y j) (x ((1 : Perm ι) j)))) (i, false) = 2 := by
        have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
        apply minimalPeriod_eq_prime
        · show (⇑(L 1 fun j => xor (y j) (x ((1 : Perm ι) j))))^[2] (i, false) = (i, false)
          simp [hz]
        · intro hfix
          have := congrArg Prod.snd hfix
          simp [hz] at this
      rw [h2]
    · obtain ⟨i, hi⟩ := hF σ hσ π hπ hσπ
      exact ⟨(i, false), even_of_semiconj _ _ Prod.fst (L_semiconj _ _) _ hi⟩
  · rw [card_image_of_injective _ L_injective, card_product, card_univ, Fintype.card_fun,
      Fintype.card_bool, mul_comm]

end Lift

/-- ECI is preserved by transporting along an equivalence. -/
lemma isECI_permCongr {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (e : α ≃ β) (F : Finset (Perm α)) (hF : IsECI F) :
    IsECI (F.image e.permCongr) ∧ (F.image e.permCongr).card = F.card := by
  refine ⟨?_, card_image_of_injective _ e.permCongr.injective⟩
  intro a ha b hb hab
  obtain ⟨a, ha0, rfl⟩ := mem_image.1 ha
  obtain ⟨b, hb0, rfl⟩ := mem_image.1 hb
  have hinv : ∀ z, (e.permCongr a).symm z = e (a.symm (e.symm z)) := fun z => by
    apply (e.permCongr a).injective; simp [Equiv.permCongr_apply]
  have hab' : a ≠ b := by rintro rfl; exact hab rfl
  obtain ⟨x, hx⟩ := hF a ha0 b hb0 hab'
  refine ⟨e x, even_of_semiconj _ _ e.symm ?_ _ (by simpa using hx)⟩
  intro y
  simp [Equiv.permCongr_apply, hinv]

/-- **Doubling** (Theorem 2 of the note): an ECI family in `Sₘ` gives one in `S_{2m}` with `2^m`
times as many members. -/
theorem doubling (m n : ℕ) (hn : n = 2 * m) (F : Finset (Perm (Fin m))) (hF : IsECI F) :
    ∃ G : Finset (Perm (Fin n)), IsECI G ∧ G.card = 2 ^ m * F.card := by
  subst hn
  obtain ⟨G, hG, hc⟩ := doubling_prod F hF
  let e : Fin m × Bool ≃ Fin (2 * m) :=
    ((Equiv.refl (Fin m)).prodCongr finTwoEquiv.symm).trans
      (finProdFinEquiv.trans (finCongr (Nat.mul_comm m 2)))
  obtain ⟨h1, h2⟩ := isECI_permCongr e G hG
  exact ⟨_, h1, by rw [h2, hc, Fintype.card_fin]⟩

lemma LB_double {m L : ℕ} (h : LB m L) (n : ℕ) (hn : n = 2 * m) : LB n (2 ^ m * L) := by
  obtain ⟨F, hF, hc⟩ := h
  obtain ⟨G, hG, hG'⟩ := doubling m n hn F hF
  exact ⟨G, hG, by rw [hG', hc]⟩

lemma LB5 : LB 5 (2 ^ 3) := (exact_two_pow 1 2 5 (by norm_num) (by norm_num) (by norm_num)).1
lemma LB6 : LB 6 (2 ^ 4) := by
  obtain ⟨F, h1, h2⟩ := M6_eq_16.1
  exact ⟨F, h1, by rw [h2]; norm_num⟩
lemma LB7 : LB 7 (2 ^ 5) := (exact_two_pow 2 2 7 (by norm_num) (by norm_num) (by norm_num)).1
lemma LB9 : LB 9 (2 ^ 7) := (exact_two_pow 1 3 9 (by norm_num) (by norm_num) (by norm_num)).1
lemma LB11 : LB 11 (2 ^ 9) := (exact_two_pow 2 3 11 (by norm_num) (by norm_num) (by norm_num)).1
lemma LB15 : LB 15 (2 ^ 13) := (exact_two_pow 3 3 15 (by norm_num) (by norm_num) (by norm_num)).1

theorem M10_ge_256 : LB 10 (2 ^ 8) := by simpa using LB_double LB5 10 rfl
theorem M12_ge_1024 : LB 12 (2 ^ 10) := by simpa using LB_double LB6 12 rfl
/-- `M(14) ≥ 4096`, new in version 9 (doubling the `32`-member family in `S₇`). -/
theorem M14_ge_4096 : LB 14 (2 ^ 12) := by simpa using LB_double LB7 14 rfl
theorem M18_ge : LB 18 (2 ^ 16) := by simpa using LB_double LB9 18 rfl
theorem M20_ge : LB 20 (2 ^ 18) := by simpa using LB_double M10_ge_256 20 rfl
/-- `M(22) ≥ 2^20`, new in version 9. -/
theorem M22_ge_2pow20 : LB 22 (2 ^ 20) := by simpa using LB_double LB11 22 rfl
theorem M24_ge : LB 24 (2 ^ 22) := by simpa using LB_double M12_ge_1024 24 rfl
/-- `M(28) ≥ 2^26`, new in version 9. -/
theorem M28_ge : LB 28 (2 ^ 26) := by simpa using LB_double M14_ge_4096 28 rfl
/-- `M(30) ≥ 2^28`, new in version 9. -/
theorem M30_ge : LB 30 (2 ^ 28) := by simpa using LB_double LB15 30 rfl
/-- `M(26) ≥ 3·2^22`, new in version 9 (doubling the `1536`-member family in `S₁₃`). -/
theorem M26_ge : LB 26 (3 * 2 ^ 22) := by
  have := LB_double row13.1 26 rfl
  simpa [show 2 ^ 13 * (3 * 2 ^ 9) = 3 * 2 ^ 22 by norm_num] using this

end ECI
