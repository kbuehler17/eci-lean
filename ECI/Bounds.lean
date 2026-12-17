import ECI.Gadget

/-!
# Recursive lower bounds

* `product_ineq`: `M(a + b - 1) ≥ ½ M(a) M(b)` for `a ≥ 2`, `b ≥ 1` (halve the first family to
  its even part, then apply the product lemma with one shared point).
* `gadget12`: `M(n) ≥ 12 M(n - 5)` for `n ≥ 6` (the 12-member gadget on 6 points with the
  generalised product lemma).
* `M21_ge`, `M29_ge`: `M(21) ≥ 12 · 2^15 = 393216` and `M(29) ≥ 12 · 2^22 = 50331648`.

Families on `Fin a` are moved into `Fin m` with `Perm.extendDomain` (`embedFam`).
-/

open Equiv Function Finset

set_option linter.unusedSectionVars false

namespace ECI

/-! ### Moving a family along `α ≃ Subtype p` -/

section embed

variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]
  {p : ι → Prop} [DecidablePred p] (f : α ≃ Subtype p)

/-- The family `F` on `α`, moved into `ι` along `f`. -/
def embedFam (F : Finset (Perm α)) : Finset (Perm ι) :=
  F.map ⟨fun g => g.extendDomain f, fun _ _ h => Perm.extendDomainHom_injective f h⟩

lemma mem_embedFam {F : Finset (Perm α)} {g : Perm ι} :
    g ∈ embedFam f F ↔ ∃ a ∈ F, a.extendDomain f = g := by
  unfold embedFam; rw [Finset.mem_map]; rfl

lemma card_embedFam (F : Finset (Perm α)) : (embedFam f F).card = F.card :=
  Finset.card_map _

lemma isECI_embedFam {F : Finset (Perm α)} (hF : IsECI F) : IsECI (embedFam f F) := by
  intro a ha b hb hab
  obtain ⟨a', ha', rfl⟩ := (mem_embedFam f).1 ha
  obtain ⟨b', hb', rfl⟩ := (mem_embedFam f).1 hb
  have hne : a' ≠ b' := fun h => hab (by rw [h])
  obtain ⟨x, hx⟩ := hF a' ha' b' hb' hne
  refine ⟨f x, ?_⟩
  rw [Perm.extendDomain_inv, Perm.extendDomain_mul, minimalPeriod_extendDomain]
  exact hx

lemma sign_embedFam {F : Finset (Perm α)} (hF : ∀ a ∈ F, Perm.sign a = 1) :
    ∀ g ∈ embedFam f F, Perm.sign g = 1 := by
  intro g hg
  obtain ⟨a, ha, rfl⟩ := (mem_embedFam f).1 hg
  rw [Perm.sign_extendDomain]
  exact hF a ha

lemma suppIn_embedFam (F : Finset (Perm α)) :
    ∀ g ∈ embedFam f F, SuppIn g (Finset.univ.filter p) := by
  intro g hg x hx
  obtain ⟨a, -, rfl⟩ := (mem_embedFam f).1 hg
  apply Perm.extendDomain_apply_not_subtype
  simpa using hx

lemma PS_embedFam {F : Finset (Perm α)} {s : α}
    (hP : ∀ a ∈ F, ∀ b ∈ F, a ≠ b → PS (a⁻¹ * b) s) :
    ∀ a ∈ embedFam f F, ∀ b ∈ embedFam f F, a ≠ b → PS (a⁻¹ * b) (f s : ι) := by
  intro a ha b hb hab
  obtain ⟨a', ha', rfl⟩ := (mem_embedFam f).1 ha
  obtain ⟨b', hb', rfl⟩ := (mem_embedFam f).1 hb
  have hne : a' ≠ b' := fun h => hab (by rw [h])
  rw [Perm.extendDomain_inv, Perm.extendDomain_mul]
  exact PS_extendDomain f _ s (hP a' ha' b' hb' hne)

end embed

/-- `Fin a` as the first `a` points of `Fin m`. -/
def finLow (a m : ℕ) (h : a ≤ m) : Fin a ≃ {x : Fin m // x.val < a} where
  toFun x := ⟨⟨x.val, by have := x.2; omega⟩, x.2⟩
  invFun x := ⟨x.1.val, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- `Fin b` as the points `c, …, c + b - 1` of `Fin m`, `m = c + b`. -/
def finHigh (c b m : ℕ) (h : c + b = m) : Fin b ≃ {x : Fin m // c ≤ x.val} where
  toFun k := ⟨⟨c + k.val, by have := k.2; omega⟩, by show c ≤ c + k.val; omega⟩
  invFun x := ⟨x.1.val - c, by have := x.1.2; have := x.2; omega⟩
  left_inv k := by ext; simp
  right_inv x := by
    apply Subtype.ext; apply Fin.ext
    have := x.2
    show c + (x.1.val - c) = x.1.val
    omega

/-! ### `M(a + b - 1) ≥ ½ M(a) M(b)` -/

/-- **Product, exact form.** An ECI family `E` of even permutations of `Fin a` and an ECI family
`G` on `Fin b`, sharing the point `a - 1`, give an ECI family of size `|E| |G|` on
`Fin (a + b - 1)`. -/
theorem product_fin (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (E : Finset (Perm (Fin a))) (hE : IsECI E) (hEs : ∀ e ∈ E, Perm.sign e = 1)
    (G : Finset (Perm (Fin b))) (hG : IsECI G) :
    ∃ H : Finset (Perm (Fin (a + b - 1))), IsECI H ∧ H.card = E.card * G.card := by
  have hXZ : ∀ x ∈ Finset.univ.filter (fun x : Fin (a + b - 1) => x.val < a),
      x ∈ Finset.univ.filter (fun x : Fin (a + b - 1) => a - 1 ≤ x.val) →
        x = ⟨a - 1, by omega⟩ := by
    intro x hx hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hz
    ext; simp; omega
  obtain ⟨hH, hc⟩ := product _ _ _ hXZ (embedFam (finLow a (a + b - 1) (by omega)) E)
    (embedFam (finHigh (a - 1) b (a + b - 1) (by omega)) G)
    (isECI_embedFam _ hE) (sign_embedFam _ hEs) (suppIn_embedFam _ E)
    (isECI_embedFam _ hG) (suppIn_embedFam _ G)
  refine ⟨_, hH, ?_⟩
  rw [hc, card_embedFam, card_embedFam]

/-- **`M(a + b - 1) ≥ ½ M(a) M(b)`.** For `a ≥ 2`, `b ≥ 1`, ECI families `F` on `Fin a` and `G`
on `Fin b` give an ECI family `H` on `Fin (a + b - 1)` with `|F| |G| ≤ 2 |H|`. -/
theorem product_ineq (a b : ℕ) (ha : 2 ≤ a) (hb : 1 ≤ b)
    (F : Finset (Perm (Fin a))) (hF : IsECI F) (G : Finset (Perm (Fin b))) (hG : IsECI G) :
    ∃ H : Finset (Perm (Fin (a + b - 1))), IsECI H ∧ F.card * G.card ≤ 2 * H.card := by
  obtain ⟨E, hE, hEs, hFE⟩ :=
    halve F hF (i := ⟨0, by omega⟩) (j := ⟨1, by omega⟩) (by simp [Fin.ext_iff])
  obtain ⟨H, hH, hc⟩ := product_fin a b (by omega) hb E hE hEs G hG
  refine ⟨H, hH, ?_⟩
  rw [hc, ← mul_assoc]
  exact Nat.mul_le_mul_right _ hFE

/-! ### `M(n) ≥ 12 M(n - 5)` -/

lemma gad_injective : Function.Injective gad := by
  intro i j hij
  by_contra hne
  obtain ⟨x, hx⟩ := (gad_check i j hne).1
  rw [hij, inv_mul_cancel] at hx
  exact hx (by simp)

/-- The gadget as a family on `Fin 6`. -/
def gadFam : Finset (Perm (Fin 6)) := Finset.univ.image gad

lemma gadFam_card : gadFam.card = 12 := by
  rw [gadFam, Finset.card_image_of_injective _ gad_injective]; rfl

lemma gadFam_eci : IsECI gadFam := by
  intro a ha b hb hab
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ha
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hb
  have hij : i ≠ j := fun h => hab (by rw [h])
  exact eci_of_condE _ (gad_check i j hij).1

lemma gadFam_PS : ∀ a ∈ gadFam, ∀ b ∈ gadFam, a ≠ b → PS (a⁻¹ * b) 5 := by
  intro a ha b hb hab
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ha
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hb
  have hij : i ≠ j := fun h => hab (by rw [h])
  exact PS_of_condP _ (gad_check i j hij).2

/-- **`M(n) ≥ 12 M(n - 5)`.** For `n ≥ 6`, an ECI family `G` on `Fin (n - 5)` gives an ECI family
of size `12 |G|` on `Fin n`. -/
theorem gadget12 (n : ℕ) (hn : 6 ≤ n) (G : Finset (Perm (Fin (n - 5)))) (hG : IsECI G) :
    ∃ H : Finset (Perm (Fin n)), IsECI H ∧ H.card = 12 * G.card := by
  have hXZ : ∀ x ∈ Finset.univ.filter (fun x : Fin n => x.val < 6),
      x ∈ Finset.univ.filter (fun x : Fin n => 5 ≤ x.val) →
        x = ((finLow 6 n hn 5 : {x : Fin n // x.val < 6}) : Fin n) := by
    intro x hx hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hz
    ext; show x.val = 5; omega
  obtain ⟨hH, hc⟩ := product_gen _ _ _ hXZ (embedFam (finLow 6 n hn) gadFam)
    (embedFam (finHigh 5 (n - 5) n (by omega)) G)
    (isECI_embedFam _ gadFam_eci) (PS_embedFam _ gadFam_PS) (suppIn_embedFam _ gadFam)
    (isECI_embedFam _ hG) (suppIn_embedFam _ G)
  refine ⟨_, hH, ?_⟩
  rw [hc, card_embedFam, card_embedFam, gadFam_card]

/-! ### `M(21)` and `M(29)` -/

/-- A Sylow `2`-subgroup of `Sym(α)` has order `2^(v₂(|α|!))`. -/
lemma card_sylow_perm_fac {α : Type*} [Fintype α] [DecidableEq α] (P : Sylow 2 (Perm α)) :
    Nat.card P = 2 ^ ((Fintype.card α).factorial.factorization 2) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [P.card_eq_multiplicity, Nat.card_perm, Nat.card_eq_fintype_card]

lemma v2_factorial_24 : (24 : ℕ).factorial.factorization 2 = 22 := by
  have h3 : (3 : ℕ).factorial.factorization 2 = 1 := by
    rw [show (3 : ℕ).factorial = 2 * 3 from rfl,
      Nat.factorization_mul (by norm_num) (by norm_num), Finsupp.add_apply,
      Nat.prime_two.factorization_self, Nat.factorization_eq_zero_of_not_dvd (by decide)]
  rw [show (24 : ℕ) = 2 * 12 from rfl, Nat.factorization_factorial_mul Nat.prime_two,
    show (12 : ℕ) = 2 * 6 from rfl, Nat.factorization_factorial_mul Nat.prime_two,
    show (6 : ℕ) = 2 * 3 from rfl, Nat.factorization_factorial_mul Nat.prime_two, h3]

/-- **`M(21) ≥ 393216 = 12 · 2^15`** (gadget and a Sylow `2`-subgroup of `S₁₆`). -/
theorem M21_ge : ∃ F : Finset (Perm (Fin 21)), IsECI F ∧ F.card = 393216 := by
  obtain ⟨G, hG, hc⟩ := (exact_pow_two 4).1
  obtain ⟨H, hH, hHc⟩ := gadget12 21 (by norm_num) G hG
  exact ⟨H, hH, by rw [hHc, hc]; norm_num⟩

/-- **`M(29) ≥ 50331648 = 12 · 2^22 = 3 · 2^24`** (gadget and a Sylow `2`-subgroup of `S₂₄`). -/
theorem M29_ge : ∃ F : Finset (Perm (Fin 29)), IsECI F ∧ F.card = 50331648 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow 2 (Perm (Fin 24))))
  have : Fintype P := Fintype.ofFinite _
  have hP : Nat.card P = 2 ^ 22 := by
    rw [card_sylow_perm_fac, Fintype.card_fin, v2_factorial_24]
  obtain ⟨hG, hc⟩ := family_of_two_group 22 hP (P : Subgroup (Perm (Fin 24))).subtype
    Subtype.val_injective
  obtain ⟨H, hH, hHc⟩ := gadget12 29 (by norm_num) _ hG
  exact ⟨H, hH, by rw [hHc, hc]; norm_num⟩

end ECI
