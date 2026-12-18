import ECI.Lindzey
import ECI.Parity

/-!
# Even `n`: no ECI family of even permutations has exactly `2^(n-2) - 1` members (n = 10, 12, 14)

Unprojected version of the Lindzey Gram argument. For a family `E` of permutations and a column
set `T`, put `Cpair E T = ∑_{a,b ∈ E} pminor (pm (a⁻¹ b)) T`. Then
* `|T|! · Cpair E T = ∑_f (∑_a featU a T f)^2 ≥ 0` (Cauchy–Binet);
* `∑_T Cpair E T = ∑_{a,b} det (1 + pm (a⁻¹ b)) = |E| · 2^n` for ECI `E`;
* `pminor (pm g) T = ±1` if `g` preserves `T` and `0` otherwise, so for `|E|` odd,
  `Cpair E T` is an odd integer, hence `≥ 1`;
* for `E` of even permutations, `Cpair` at `∅` and `univ` is `|E|^2`, and at `{j}` and `{j}ᶜ`
  it is `∑_i N(i,j)^2` with `N(i,j) = #{a ∈ E : a j = i}`.
-/

open Matrix BigOperators Finset Equiv Function

set_option linter.unusedSectionVars false

namespace ECI

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### `det (1 + pm g)` -/

/-- an even cycle gives a `(-1)`-eigenvector of `pm h` -/
theorem det_one_add_pm_eq_zero (h : Perm ι) (x : ι) (hL : Even (minimalPeriod h x)) :
    det (1 + pm h) = 0 := by
  set y : ι → ℚ := orbSum h x (fun m => (-1) ^ m)
  have hy : ∀ j, y (h j) = - y j := by
    intro j
    show orbSum h x (fun m => (-1 : ℚ) ^ m) (h j) = - orbSum h x (fun m => (-1 : ℚ) ^ m) j
    rw [orbSum_apply h x (fun m => (-1 : ℚ) ^ m) (-1) (fun m => by rw [pow_succ]; ring)
      (by simp only [hL.neg_one_pow, pow_zero])]
    ring
  refine (exists_mulVec_eq_zero_iff).1 ⟨y, fun h0 => ?_, ?_⟩
  · have := congrFun h0 x
    simp [y, orbSum_self] at this
  · rw [Matrix.add_mulVec, Matrix.one_mulVec, pm_mulVec]
    ext i
    have := hy (h⁻¹ i)
    rw [show h (h⁻¹ i) = i by simp] at this
    simp only [Pi.add_apply, Pi.zero_apply, this]
    ring

lemma det_one_add_pm_one : det (1 + pm (1 : Perm ι)) = 2 ^ Fintype.card ι := by
  rw [pm_one, ← two_smul ℚ (1 : Matrix ι ι ℚ), det_smul, det_one, mul_one]

/-! ### Unprojected features and the pair sums -/

/-- columns `T` of `pm g` -/
noncomputable def colsU (g : Perm ι) (T : Finset ι) : Matrix ι T ℚ :=
  Matrix.of fun i t => pm g i t.1

/-- unprojected feature of `g` at `(T, f)` -/
noncomputable def featU (g : Perm ι) (T : Finset ι) (f : T → ι) : ℚ := det (rows (colsU g T) f)

/-- the pair sum of `E` on the column set `T` -/
noncomputable def Cpair (E : Finset (Perm ι)) (T : Finset ι) : ℚ :=
  ∑ a ∈ E, ∑ b ∈ E, pminor (pm (a⁻¹ * b)) T

lemma colsU_gram (a b : Perm ι) (T : Finset ι) :
    (colsU a T)ᵀ * colsU b T = (pm (a⁻¹ * b)).submatrix Subtype.val Subtype.val := by
  rw [← pm_transpose_mul]; ext s t; simp [colsU, Matrix.mul_apply]

/-- the Gram identity for the unprojected features (mirrors `inner_feat_all`) -/
lemma inner_featU_all (a b : Perm ι) :
    ∑ k : K ι, wtAll k * (featU a k.1 k.2 * featU b k.1 k.2) = det (1 + pm (a⁻¹ * b)) := by
  have h1 := det_one_add_smul_eq_sum (pm (a⁻¹ * b)) (1 : ℚ)
  rw [one_smul] at h1
  rw [h1, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun T _ => ?_
  simp only [wtAll, featU]
  rw [← Finset.mul_sum, sum_det_rows_mul, Fintype.card_coe, colsU_gram, ← pminor]
  have : (T.card.factorial : ℚ) ≠ 0 := by positivity
  field_simp
  simp

lemma factorial_mul_Cpair (E : Finset (Perm ι)) (T : Finset ι) :
    (T.card.factorial : ℚ) * Cpair E T = ∑ f : T → ι, (∑ a ∈ E, featU a T f) ^ 2 := by
  have hsq : ∀ f : T → ι, (∑ a ∈ E, featU a T f) ^ 2 =
      ∑ a ∈ E, ∑ b ∈ E, featU a T f * featU b T f := by
    intro f; rw [sq, Finset.sum_mul_sum]
  simp_rw [hsq]
  conv_rhs => rw [Finset.sum_comm]
  simp only [Cpair, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [featU]
  rw [sum_det_rows_mul, Fintype.card_coe, colsU_gram, pminor]

lemma Cpair_nonneg (E : Finset (Perm ι)) (T : Finset ι) : 0 ≤ Cpair E T := by
  have hf : (0 : ℚ) < T.card.factorial := by exact_mod_cast Nat.factorial_pos _
  have h : (T.card.factorial : ℚ) * 0 ≤ (T.card.factorial : ℚ) * Cpair E T := by
    rw [factorial_mul_Cpair, mul_zero]; positivity
  exact le_of_mul_le_mul_left h hf

/-- **(A)** the total of the pair sums -/
lemma sum_Cpair (E : Finset (Perm ι)) (hE : IsECI E) :
    ∑ T : Finset ι, Cpair E T = E.card * 2 ^ Fintype.card ι := by
  simp only [Cpair]
  rw [Finset.sum_comm]
  have key : ∀ a ∈ E, ∑ T : Finset ι, ∑ b ∈ E, pminor (pm (a⁻¹ * b)) T =
      2 ^ Fintype.card ι := by
    intro a ha
    rw [Finset.sum_comm]
    have hb : ∀ b, ∑ T : Finset ι, pminor (pm (a⁻¹ * b)) T = det (1 + pm (a⁻¹ * b)) := by
      intro b
      have h1 := det_one_add_smul_eq_sum (pm (a⁻¹ * b)) (1 : ℚ)
      rw [one_smul] at h1
      rw [h1]; simp
    simp_rw [hb]
    rw [← Finset.add_sum_erase E _ ha, inv_mul_cancel, det_one_add_pm_one,
      Finset.sum_eq_zero, add_zero]
    intro b hb'
    obtain ⟨x, hx⟩ := hE a ha b (Finset.mem_of_mem_erase hb') (Finset.ne_of_mem_erase hb').symm
    exact det_one_add_pm_eq_zero _ x hx
  rw [Finset.sum_congr rfl key]
  simp

/-! ### Principal minors of permutation matrices -/

lemma iff_of_mapsTo (g : Perm ι) (T : Finset ι) (hT : ∀ t ∈ T, g t ∈ T) (x : ι) :
    g x ∈ T ↔ x ∈ T := by
  have hsub : T.image g ⊆ T := by
    intro y hy
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hy
    exact hT t ht
  have heq : T.image g = T :=
    Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_image_of_injective _ g.injective])
  calc g x ∈ T ↔ g x ∈ T.image g := by rw [heq]
    _ ↔ x ∈ T := g.injective.mem_finset_image

/-- signed indicator that `g` preserves `T` -/
def sgnT (g : Perm ι) (T : Finset ι) : ℤ :=
  if h : ∀ x, g x ∈ T ↔ x ∈ T then ((Perm.sign (g.subtypePerm h) : ℤˣ) : ℤ) else 0

lemma pminor_pm (g : Perm ι) (T : Finset ι) : pminor (pm g) T = (sgnT g T : ℚ) := by
  unfold pminor sgnT
  split_ifs with h
  · have hM : (pm g).submatrix (Subtype.val : T → ι) Subtype.val =
        ((g.subtypePerm h).permMatrix ℚ)ᵀ := by
      ext s t
      simp [pm, Equiv.toPEquiv_apply, Subtype.ext_iff]
    rw [hM, det_transpose, det_permutation]
  · have hex : ∃ t ∈ T, g t ∉ T := by
      by_contra hc
      push Not at hc
      exact h (iff_of_mapsTo g T hc)
    obtain ⟨t, ht, hgt⟩ := hex
    rw [Int.cast_zero]
    refine det_eq_zero_of_column_eq_zero ⟨t, ht⟩ fun s => ?_
    simp only [submatrix_apply, pm, of_apply]
    split_ifs with heq
    · exact absurd (by rw [heq]; exact s.2) hgt
    · rfl

lemma sgnT_zmod (g : Perm ι) (T : Finset ι) :
    ((sgnT g T : ℤ) : ZMod 2) = if (∀ x, g x ∈ T ↔ x ∈ T) then 1 else 0 := by
  unfold sgnT
  split_ifs with h
  · rcases Int.units_eq_one_or (Perm.sign (g.subtypePerm h)) with h1 | h1 <;> rw [h1]
    · simp
    · simp
  · simp

lemma sgnT_eq_one_of (g : Perm ι) (T : Finset ι) (hg : Perm.sign g = 1)
    (h : ∀ x, g x ∈ T ↔ x ∈ T) (h2 : ∀ x, g x ≠ x → x ∈ T) : sgnT g T = 1 := by
  unfold sgnT
  split_ifs
  have h' := (Perm.sign_subtypePerm g h h2).trans hg
  convert congrArg (fun u : ℤˣ => (u : ℤ)) h'

lemma sgnT_univ (g : Perm ι) (hg : Perm.sign g = 1) : sgnT g Finset.univ = 1 :=
  sgnT_eq_one_of g _ hg (fun x => by simp) (fun x _ => Finset.mem_univ x)

lemma sgnT_compl (g : Perm ι) (j : ι) (hg : Perm.sign g = 1) :
    sgnT g ({j}ᶜ) = if g j = j then 1 else 0 := by
  split_ifs with hgj
  · refine sgnT_eq_one_of g _ hg (fun x => ?_) (fun x hx => ?_)
    · simp only [Finset.mem_compl, Finset.mem_singleton]
      exact not_congr ⟨fun h => g.injective (h.trans hgj.symm), fun h => by rw [h, hgj]⟩
    · simp only [Finset.mem_compl, Finset.mem_singleton]
      rintro rfl
      exact hx hgj
  · unfold sgnT
    split_ifs with h
    swap
    · rfl
    exfalso
    have h1 := h (g⁻¹ j)
    rw [show g (g⁻¹ j) = j by simp] at h1
    simp only [Finset.mem_compl, Finset.mem_singleton, not_true_eq_false, false_iff,
      not_not] at h1
    rw [Perm.inv_eq_iff_eq] at h1
    exact hgj h1.symm

lemma pminor_pm_empty (g : Perm ι) : pminor (pm g) ∅ = 1 := by
  unfold pminor
  exact det_isEmpty

lemma pminor_pm_singleton (g : Perm ι) (j : ι) :
    pminor (pm g) {j} = if g j = j then 1 else 0 := by
  have : Unique (({j} : Finset ι) : Type _) :=
    ⟨⟨⟨j, Finset.mem_singleton_self j⟩⟩, fun x => Subtype.ext (Finset.mem_singleton.1 x.2)⟩
  unfold pminor
  rw [det_unique]
  have hdef : ((default : ({j} : Finset ι)) : ι) = j :=
    Finset.mem_singleton.1 (default : ({j} : Finset ι)).2
  simp only [submatrix_apply, pm, of_apply, hdef]

/-! ### Counting pairs in fibres -/

lemma pair_count {α β : Type*} [DecidableEq β] (E : Finset α) (φ : α → β) :
    ∑ a ∈ E, ∑ b ∈ E, (if φ a = φ b then 1 else 0 : ℕ) =
      ∑ S ∈ E.image φ, (E.filter (fun a => φ a = S)).card ^ 2 := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := E) (t := E.image φ) (g := φ)
    (fun a ha => Finset.mem_image_of_mem φ ha)]
  refine Finset.sum_congr rfl fun S _ => ?_
  have hc : ∀ a ∈ E.filter (fun a => φ a = S), ∑ b ∈ E, (if φ a = φ b then 1 else 0 : ℕ) =
      (E.filter (fun b => φ b = S)).card := by
    intro a ha
    rw [(Finset.mem_filter.1 ha).2, Finset.card_filter]
    exact Finset.sum_congr rfl fun b _ => by simp only [@eq_comm _ S]
  rw [Finset.sum_congr rfl hc, Finset.sum_const, smul_eq_mul, sq]

lemma sq_sum_lower {β : Type*} (I : Finset β) (c : β → ℕ) (q : ℤ) (n : ℕ) (hI : I.card ≤ n) :
    (2 * q + 1) * (∑ S ∈ I, (c S : ℤ)) - n * (q * (q + 1)) ≤ ∑ S ∈ I, (c S : ℤ) ^ 2 := by
  have h1 : ∀ S ∈ I, 0 ≤ ((c S : ℤ) - q) * ((c S : ℤ) - q - 1) := by
    intro S _
    rcases le_or_gt ((c S : ℤ)) q with h | h
    · exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    · have : q + 1 ≤ (c S : ℤ) := by omega
      exact mul_nonneg (by linarith) (by linarith)
  have h2 := Finset.sum_nonneg h1
  have h3 : ∑ S ∈ I, ((c S : ℤ) - q) * ((c S : ℤ) - q - 1) =
      ∑ S ∈ I, (c S : ℤ) ^ 2 - (2 * q + 1) * ∑ S ∈ I, (c S : ℤ) + I.card * (q * (q + 1)) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.card_eq_sum_ones, Nat.cast_sum,
      Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun S _ => ?_
    push_cast
    ring
  have hq : 0 ≤ q * (q + 1) := by
    rcases le_or_gt 0 q with h | h
    · exact mul_nonneg h (by linarith)
    · exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by omega)
  have h4 : (I.card : ℤ) * (q * (q + 1)) ≤ n * (q * (q + 1)) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hI) hq
  linarith

/-! ### Values of the pair sums -/

/-- **(B1)** for `|E|` odd every pair sum is at least `1` -/
lemma one_le_Cpair (E : Finset (Perm ι)) (hm : Odd E.card) (T : Finset ι) : 1 ≤ Cpair E T := by
  set z : ℤ := ∑ a ∈ E, ∑ b ∈ E, sgnT (a⁻¹ * b) T with hz
  have hCz : Cpair E T = z := by
    simp only [Cpair, z, pminor_pm]
    push_cast
    rfl
  set φ : Perm ι → Finset ι := fun a => Finset.univ.filter (fun y => a⁻¹ y ∈ T)
  have hφ : ∀ a b : Perm ι, (∀ x, (a⁻¹ * b) x ∈ T ↔ x ∈ T) ↔ φ a = φ b := by
    intro a b
    simp only [φ, Finset.ext_iff, Finset.mem_filter, Finset.mem_univ, true_and, Perm.mul_apply]
    constructor
    · intro h y
      simpa using h (b⁻¹ y)
    · intro h x
      simpa using h (b x)
  have h2 : ((∑ a ∈ E, ∑ b ∈ E, (if φ a = φ b then 1 else 0 : ℕ) : ℕ) : ZMod 2) =
      (E.card : ZMod 2) := by
    rw [pair_count, Nat.cast_sum]
    conv_rhs => rw [Finset.card_eq_sum_card_image φ E, Nat.cast_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Nat.cast_pow, ZMod.pow_card]
  have hz2 : (z : ZMod 2) = 1 := by
    rw [ZMod.natCast_eq_one_iff_odd.2 hm] at h2
    rw [← h2, hz]
    push_cast
    simp only [sgnT_zmod, hφ]
  have hz0 : 0 ≤ z := by
    have := Cpair_nonneg E T
    rw [hCz] at this
    exact_mod_cast this
  have hz1 : z ≠ 0 := by
    intro h0
    rw [h0] at hz2
    simp at hz2
  have : (1 : ℤ) ≤ z := by omega
  rw [hCz]
  exact_mod_cast this

lemma Cpair_empty (E : Finset (Perm ι)) : Cpair E ∅ = (E.card : ℚ) ^ 2 := by
  simp [Cpair, pminor_pm_empty, sq]

lemma Cpair_univ (E : Finset (Perm ι)) (hA : ∀ a ∈ E, Perm.sign a = 1) :
    Cpair E Finset.univ = (E.card : ℚ) ^ 2 := by
  have : ∀ a ∈ E, ∀ b ∈ E, pminor (pm (a⁻¹ * b)) Finset.univ = 1 := by
    intro a ha b hb
    rw [pminor_pm, sgnT_univ _ (by rw [Perm.sign_mul, Perm.sign_inv, hA a ha, hA b hb]; rfl)]
    simp
  simp only [Cpair]
  rw [Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => this a ha b hb]
  simp [sq]

/-- the pair count at column `j`: `∑_i N(i,j)^2` -/
def pcol (E : Finset (Perm ι)) (j : ι) : ℕ := ∑ a ∈ E, ∑ b ∈ E, (if a j = b j then 1 else 0 : ℕ)

lemma inv_mul_fix_iff (a b : Perm ι) (j : ι) : (a⁻¹ * b) j = j ↔ a j = b j := by
  rw [Perm.mul_apply, Perm.inv_eq_iff_eq, eq_comm]

lemma Cpair_singleton (E : Finset (Perm ι)) (j : ι) : Cpair E {j} = pcol E j := by
  simp only [Cpair, pcol, pminor_pm_singleton, inv_mul_fix_iff]
  push_cast
  rfl

lemma Cpair_compl (E : Finset (Perm ι)) (hA : ∀ a ∈ E, Perm.sign a = 1) (j : ι) :
    Cpair E ({j}ᶜ) = pcol E j := by
  have : ∀ a ∈ E, ∀ b ∈ E, pminor (pm (a⁻¹ * b)) ({j}ᶜ) = if a j = b j then 1 else 0 := by
    intro a ha b hb
    rw [pminor_pm, sgnT_compl _ _ (by rw [Perm.sign_mul, Perm.sign_inv, hA a ha, hA b hb]; rfl)]
    simp only [inv_mul_fix_iff]
    split_ifs <;> simp
  simp only [Cpair, pcol]
  rw [Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => this a ha b hb]
  push_cast
  rfl

/-- **(B3)** integer lower bound for the column pair count -/
lemma pcol_lower (E : Finset (Perm ι)) (j : ι) (q : ℤ) :
    (2 * (q : ℚ) + 1) * E.card - Fintype.card ι * (q * (q + 1)) ≤ pcol E j := by
  have h := sq_sum_lower (E.image fun a => a j) (fun i => (E.filter fun a => a j = i).card) q
    (Fintype.card ι) (Finset.card_le_univ _)
  have hsum : ∑ S ∈ E.image (fun a => a j), ((E.filter fun a => a j = S).card : ℤ) = E.card := by
    exact_mod_cast (Finset.card_eq_sum_card_image (fun a => a j) E).symm
  have hp : (pcol E j : ℤ) = ∑ S ∈ E.image (fun a => a j),
      ((E.filter fun a => a j = S).card : ℤ) ^ 2 := by
    rw [pcol, pair_count E (fun a => a j)]
    push_cast
    rfl
  rw [hsum, ← hp] at h
  exact_mod_cast h

/-! ### The inequality -/

theorem key_ineq (h3 : 3 ≤ Fintype.card ι) (E : Finset (Perm ι)) (hE : IsECI E)
    (hA : ∀ a ∈ E, Perm.sign a = 1) (hm : Odd E.card) (q : ℤ) :
    (2 : ℚ) ^ Fintype.card ι + 2 * ((E.card : ℚ) ^ 2 - 1) +
        2 * Fintype.card ι *
          ((2 * (q : ℚ) + 1) * E.card - Fintype.card ι * (q * (q + 1)) - 1) ≤
      E.card * 2 ^ Fintype.card ι := by
  set n := Fintype.card ι with hn
  set L : ℚ := (2 * (q : ℚ) + 1) * E.card - n * (q * (q + 1))
  set D : Finset ι → ℚ := fun T => Cpair E T - 1 with hD
  have hD0 : ∀ T, 0 ≤ D T := fun T => by
    have := one_le_Cpair E hm T
    simp only [D]
    linarith
  have hsumD : ∑ T : Finset ι, Cpair E T = 2 ^ n + ∑ T : Finset ι, D T := by
    simp only [D, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_finset,
      nsmul_eq_mul, mul_one]
    push_cast
    ring
  set A1 : Finset (Finset ι) := Finset.univ.image (fun j => ({j} : Finset ι))
  set A2 : Finset (Finset ι) := Finset.univ.image (fun j => ({j}ᶜ : Finset ι))
  set A0 : Finset (Finset ι) := {∅, Finset.univ}
  have hc1 : ∀ T ∈ A1, T.card = 1 := by
    intro T hT
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hT
    simp
  have hc2 : ∀ T ∈ A2, T.card = n - 1 := by
    intro T hT
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hT
    rw [Finset.card_compl, Finset.card_singleton]
  have hc0 : ∀ T ∈ A0, T.card = 0 ∨ T.card = n := by
    intro T hT
    rcases Finset.mem_insert.1 hT with h | h
    · left; rw [h]; simp
    · right; rw [Finset.mem_singleton.1 h]; simp [n]
  have d12 : Disjoint A1 A2 := Finset.disjoint_left.2 fun T h1 h2 => by
    have := hc1 T h1; have := hc2 T h2; omega
  have d0 : Disjoint (A1 ∪ A2) A0 := Finset.disjoint_left.2 fun T h h0 => by
    have := hc0 T h0
    rcases Finset.mem_union.1 h with h | h
    · have := hc1 T h; omega
    · have := hc2 T h; omega
  have hne : (∅ : Finset ι) ≠ Finset.univ := fun h => by
    have := congrArg Finset.card h
    simp only [Finset.card_empty, Finset.card_univ] at this
    omega
  have hsub : ∑ T ∈ (A1 ∪ A2) ∪ A0, D T ≤ ∑ T : Finset ι, D T :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun T _ _ => hD0 T)
  rw [Finset.sum_union d0, Finset.sum_union d12] at hsub
  have e1 : ∑ T ∈ A1, D T = ∑ j, D {j} :=
    Finset.sum_image (fun x _ y _ h => Finset.singleton_injective h)
  have e2 : ∑ T ∈ A2, D T = ∑ j, D ({j}ᶜ) :=
    Finset.sum_image (fun x _ y _ h => Finset.singleton_injective (compl_injective h))
  have e0 : ∑ T ∈ A0, D T = D ∅ + D Finset.univ := Finset.sum_pair hne
  have v0 : D ∅ = (E.card : ℚ) ^ 2 - 1 := by simp only [D, Cpair_empty]
  have vu : D Finset.univ = (E.card : ℚ) ^ 2 - 1 := by simp only [D, Cpair_univ E hA]
  have s1 : (n : ℚ) * (L - 1) ≤ ∑ j, D {j} := by
    have := Finset.sum_le_sum (fun j (_ : j ∈ (Finset.univ : Finset ι)) => (by
      simp only [D, Cpair_singleton]
      linarith [pcol_lower E j q] : L - 1 ≤ D {j}))
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
    exact this
  have s2 : (n : ℚ) * (L - 1) ≤ ∑ j, D ({j}ᶜ) := by
    have := Finset.sum_le_sum (fun j (_ : j ∈ (Finset.univ : Finset ι)) => (by
      simp only [D, Cpair_compl E hA]
      linarith [pcol_lower E j q] : L - 1 ≤ D ({j}ᶜ)))
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
    exact this
  have htot := sum_Cpair E hE
  linarith

/-- If the inequality fails for `m` odd, every ECI family of even permutations has fewer than
`m` members. -/
theorem card_lt_of_ineq_false (h3 : 3 ≤ Fintype.card ι) (E : Finset (Perm ι)) (hE : IsECI E)
    (hA : ∀ a ∈ E, Perm.sign a = 1) (m : ℕ) (hm : Odd m) (q : ℤ)
    (hfalse : (m : ℚ) * 2 ^ Fintype.card ι < (2 : ℚ) ^ Fintype.card ι + 2 * ((m : ℚ) ^ 2 - 1) +
        2 * Fintype.card ι *
          ((2 * (q : ℚ) + 1) * m - Fintype.card ι * (q * (q + 1)) - 1)) :
    E.card < m := by
  by_contra h
  push Not at h
  obtain ⟨E', hE'E, hcard⟩ := Finset.exists_subset_card_eq h
  have hE' : IsECI E' := fun a ha b hb hab => hE a (hE'E ha) b (hE'E hb) hab
  have := key_ineq h3 E' hE' (fun a ha => hA a (hE'E ha)) (by rw [hcard]; exact hm) q
  rw [hcard] at this
  linarith

theorem M10_le_508 (F : Finset (Perm (Fin 10))) (hF : IsECI F) : F.card ≤ 508 := by
  obtain ⟨E, hE, hA, hFE⟩ := halve F hF (show (0 : Fin 10) ≠ 1 by decide)
  have := card_lt_of_ineq_false (by simp) E hE hA 255 ⟨127, by norm_num⟩ 25
    (by rw [Fintype.card_fin]; norm_num)
  omega

theorem M12_le_2044 (F : Finset (Perm (Fin 12))) (hF : IsECI F) : F.card ≤ 2044 := by
  obtain ⟨E, hE, hA, hFE⟩ := halve F hF (show (0 : Fin 12) ≠ 1 by decide)
  have := card_lt_of_ineq_false (by simp) E hE hA 1023 ⟨511, by norm_num⟩ 85
    (by rw [Fintype.card_fin]; norm_num)
  omega

theorem M14_le_8188 (F : Finset (Perm (Fin 14))) (hF : IsECI F) : F.card ≤ 8188 := by
  obtain ⟨E, hE, hA, hFE⟩ := halve F hF (show (0 : Fin 14) ≠ 1 by decide)
  have := card_lt_of_ineq_false (by simp) E hE hA 4095 ⟨2047, by norm_num⟩ 292
    (by rw [Fintype.card_fin]; norm_num)
  omega

end ECI
