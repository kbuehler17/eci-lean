import ECI.Equality

/-!
# Equality in the odd-`n` bound `|F| ≤ 2^(n-2)`

In the Gram argument of `card_le_of_proper` the weights `wt k` vanish for `|T|` odd, so the
equality analysis of `Equality.lean` does not give regularity (and regularity is false: `n` odd
never divides `2^(n-2)`, yet `2^(n-2)` is attained). What equality does force is `Xₖ = 0` for every
index `k = (T, f)` with `|T|` even and nonempty. For `|T| = 2` this is the counting identity
`n (N(i₁,i₂) - N(i₂,i₁)) = T(i₁,j₁) + T(i₂,j₂) - T(i₁,j₂) - T(i₂,j₁)`, where
`T(i,j) = #{a : a j = i}` and `N(i₁,i₂) = #{a : a j₁ = i₁ ∧ a j₂ = i₂}`.
-/

open Matrix BigOperators Finset Equiv Function

namespace ECI

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The two sides of the Gram argument for odd `n`: `∑ₖ wₖ Xₖ² ≤ |F| 2^(n-2)`. -/
lemma odd_gram_le (hodd : Odd (Fintype.card ι)) (h3 : 3 ≤ Fintype.card ι)
    (F : Finset (Perm ι)) (hF : IsECI F) :
    ∑ k : K ι, wt k * ((∑ a ∈ F, feat a k) * (∑ a ∈ F, feat a k)) ≤
      F.card * 2 ^ (Fintype.card ι - 2) := by
  set n := Fintype.card ι
  have hn : (n : ℚ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  set d : ℚ := 2 ^ (n - 2)
  have hdiag : ∀ a : Perm ι, ∑ k : K ι, wt k * (feat a k * feat a k) = d := by
    intro a
    rw [inner_feat, Mg_gram a a hn, inv_mul_cancel, pm_one, Matrix.one_mul,
      det_one_add_P (by omega), det_one_sub_P (by omega)]
    obtain ⟨m, hm⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    have e1 : Fintype.card ι - 1 = m + 1 := by omega
    have e2 : n - 2 = m := by omega
    simp only [d, e2]
    rw [e1, pow_succ]
    ring
  have hoff : ∀ a ∈ F, ∀ b ∈ F, a ≠ b → ∑ k : K ι, wt k * (feat a k * feat b k) ≤ 0 := by
    intro a ha b hb hab
    obtain ⟨x, hx⟩ := hF a ha b hb hab
    have hxn : minimalPeriod (⇑(a⁻¹ * b)) x ≠ n := by
      intro h
      rw [h] at hx
      exact (Nat.not_even_iff_odd.2 hodd) hx
    rw [inner_feat, Mg_gram a b hn, det_one_add_pm_mul_P_eq_zero _ x hx,
      det_one_sub_pm_mul_P_eq_zero _ x ?_ hn]
    · simp
    · intro h
      exact hxn (by exact_mod_cast h)
  have hexp : ∑ k : K ι, wt k * ((∑ a ∈ F, feat a k) * (∑ a ∈ F, feat a k)) =
      ∑ a ∈ F, ∑ b ∈ F, ∑ k : K ι, wt k * (feat a k * feat b k) := by
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun k _ => by ring
  have hupper : ∑ a ∈ F, ∑ b ∈ F, ∑ k : K ι, wt k * (feat a k * feat b k) ≤ F.card * d := by
    have : ∀ a ∈ F, ∑ b ∈ F, ∑ k : K ι, wt k * (feat a k * feat b k) ≤ d := by
      intro a ha
      rw [← Finset.add_sum_erase F _ ha, hdiag]
      have : ∑ b ∈ F.erase a, ∑ k : K ι, wt k * (feat a k * feat b k) ≤ 0 :=
        Finset.sum_nonpos fun b hb => hoff a ha b (Finset.mem_of_mem_erase hb)
          (Finset.ne_of_mem_erase hb).symm
      linarith
    calc _ ≤ ∑ _a ∈ F, d := Finset.sum_le_sum this
      _ = _ := by simp
  rw [hexp]; exact hupper

/-- **Equality kills the even part.** For odd `n ≥ 3`, an ECI family with `|F| = 2^(n-2)` has
`Xₖ = ∑_{a ∈ F} feat a k = 0` for every index `k = (T, f)` with `|T|` even and `T ≠ ∅`. -/
theorem odd_eq_feat_zero (hodd : Odd (Fintype.card ι)) (h3 : 3 ≤ Fintype.card ι)
    (F : Finset (Perm ι)) (hF : IsECI F) (heq : F.card = 2 ^ (Fintype.card ι - 2))
    (k : K ι) (hk : Even k.1.card) (hne : k.1.Nonempty) :
    ∑ a ∈ F, feat a k = 0 := by
  set n := Fintype.card ι
  have hle := odd_gram_le hodd h3 F hF
  set X : K ι → ℚ := fun k => ∑ a ∈ F, feat a k
  have hk0 : (k0 : K ι) ≠ k := by
    intro h
    have := congrArg Sigma.fst h
    simp only [k0] at this
    exact hne.ne_empty this.symm
  have hsub : wt (k0 : K ι) * (X k0 * X k0) + wt k * (X k * X k) ≤
      ∑ k : K ι, wt k * (X k * X k) := by
    rw [← Finset.sum_pair hk0 (f := fun k => wt k * (X k * X k))]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun k _ _ => mul_nonneg (wt_nonneg k) (mul_self_nonneg _))
  have hX0 : X k0 = F.card := by simp [X, feat_k0]
  have hw : 0 < wt k := by
    simp only [wt, hk, ite_true]; positivity
  have hc : (F.card : ℚ) = 2 ^ (n - 2) := by rw [heq]; push_cast; rfl
  rw [wt_k0, hX0] at hsub
  have h2 : wt k * (X k * X k) ≤ 0 := by
    have : (F.card : ℚ) * F.card + wt k * (X k * X k) ≤ F.card * 2 ^ (n - 2) := by
      simpa [X] using le_trans hsub hle
    rw [← hc] at this; linarith
  have hsq : X k * X k ≤ 0 := by
    by_contra h
    rw [not_le] at h
    linarith [mul_pos hw h]
  exact mul_self_eq_zero.1 (le_antisymm hsq (mul_self_nonneg _))

omit [Fintype ι] in
/-- determinant of a matrix indexed by a two-element finset -/
lemma det_pair {j1 j2 : ι} (hj : j1 ≠ j2)
    (A : Matrix ({j1, j2} : Finset ι) ({j1, j2} : Finset ι) ℚ) :
    det A = A ⟨j1, by simp⟩ ⟨j1, by simp⟩ * A ⟨j2, by simp⟩ ⟨j2, by simp⟩ -
      A ⟨j1, by simp⟩ ⟨j2, by simp⟩ * A ⟨j2, by simp⟩ ⟨j1, by simp⟩ := by
  let e : Fin 2 ≃ ({j1, j2} : Finset ι) :=
    { toFun := ![⟨j1, by simp⟩, ⟨j2, by simp⟩]
      invFun := fun t => if t.1 = j1 then 0 else 1
      left_inv := by intro x; fin_cases x <;> simp [hj.symm]
      right_inv := by
        rintro ⟨t, ht⟩
        rcases Finset.mem_insert.1 ht with rfl | ht
        · simp
        · rw [Finset.mem_singleton] at ht
          subst ht
          simp [hj.symm] }
  rw [← det_reindex_self e.symm A, det_fin_two]
  simp [e]

/-- the index `({j₁, j₂}, j₁ ↦ i₁, j₂ ↦ i₂)` -/
def kpair (i1 i2 j1 j2 : ι) : K ι := ⟨{j1, j2}, fun t => if t.1 = j1 then i1 else i2⟩

lemma feat_kpair (g : Perm ι) {j1 j2 : ι} (hj : j1 ≠ j2) (i1 i2 : ι) :
    feat g (kpair i1 i2 j1 j2) = Mg g i1 j1 * Mg g i2 j2 - Mg g i1 j2 * Mg g i2 j1 := by
  simp only [feat, kpair]
  refine (det_pair hj _).trans ?_
  simp [rows, cols, hj.symm]

/-- **The `|T| = 2` identity.** For odd `n ≥ 3`, an ECI family with `|F| = 2^(n-2)`, distinct
`j₁, j₂` and any `i₁, i₂`:
`n (#{a : a j₁ = i₁ ∧ a j₂ = i₂} - #{a : a j₁ = i₂ ∧ a j₂ = i₁})
  = #{a j₁ = i₁} + #{a j₂ = i₂} - #{a j₂ = i₁} - #{a j₁ = i₂}`. -/
theorem odd_eq_pair_count (hodd : Odd (Fintype.card ι)) (h3 : 3 ≤ Fintype.card ι)
    (F : Finset (Perm ι)) (hF : IsECI F) (heq : F.card = 2 ^ (Fintype.card ι - 2))
    {j1 j2 : ι} (hj : j1 ≠ j2) (i1 i2 : ι) :
    (Fintype.card ι : ℤ) * ((F.filter fun a => a j1 = i1 ∧ a j2 = i2).card -
        (F.filter fun a => a j1 = i2 ∧ a j2 = i1).card) =
      (F.filter fun a => a j1 = i1).card + (F.filter fun a => a j2 = i2).card -
        (F.filter fun a => a j2 = i1).card - (F.filter fun a => a j1 = i2).card := by
  have hn : (Fintype.card ι : ℚ) ≠ 0 := by exact_mod_cast (by omega : Fintype.card ι ≠ 0)
  have h0 := odd_eq_feat_zero hodd h3 F hF heq (kpair i1 i2 j1 j2)
    (by simp [kpair, Finset.card_pair hj]) (by simp [kpair])
  simp only [feat_kpair _ hj, Mg_apply] at h0
  have hexp : ∀ a : Perm ι,
      ((if a j1 = i1 then (1 : ℚ) else 0) - 1 / (Fintype.card ι : ℚ)) * ((if a j2 = i2 then 1 else 0) - 1 / (Fintype.card ι : ℚ)) -
        ((if a j2 = i1 then 1 else 0) - 1 / (Fintype.card ι : ℚ)) * ((if a j1 = i2 then 1 else 0) - 1 / (Fintype.card ι : ℚ)) =
      ((if a j1 = i1 ∧ a j2 = i2 then 1 else 0) - (if a j1 = i2 ∧ a j2 = i1 then 1 else 0)) -
        1 / (Fintype.card ι : ℚ) * ((if a j1 = i1 then 1 else 0) + (if a j2 = i2 then 1 else 0) -
          (if a j2 = i1 then 1 else 0) - (if a j1 = i2 then 1 else 0)) := by
    intro a
    split_ifs <;> first | ring1 | (exfalso; tauto)
  simp only [hexp, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_add_distrib,
    Finset.sum_boole] at h0
  have hq : (Fintype.card ι : ℚ) * ((F.filter fun a => a j1 = i1 ∧ a j2 = i2).card -
        (F.filter fun a => a j1 = i2 ∧ a j2 = i1).card) =
      (F.filter fun a => a j1 = i1).card + (F.filter fun a => a j2 = i2).card -
        (F.filter fun a => a j2 = i1).card - (F.filter fun a => a j1 = i2).card := by
    field_simp at h0; linarith
  exact_mod_cast hq

/-- **`Fin n` form.** For odd `n ≥ 3` and an ECI family `F ⊆ Sₙ` with `|F| = 2^(n-2)`. -/
theorem eci_odd_eq_pair_count (n : ℕ) (hodd : Odd n) (h3 : 3 ≤ n)
    (F : Finset (Perm (Fin n))) (hF : IsECI F) (heq : F.card = 2 ^ (n - 2))
    {j1 j2 : Fin n} (hj : j1 ≠ j2) (i1 i2 : Fin n) :
    (n : ℤ) * ((F.filter fun a => a j1 = i1 ∧ a j2 = i2).card -
        (F.filter fun a => a j1 = i2 ∧ a j2 = i1).card) =
      (F.filter fun a => a j1 = i1).card + (F.filter fun a => a j2 = i2).card -
        (F.filter fun a => a j2 = i1).card - (F.filter fun a => a j1 = i2).card := by
  have := odd_eq_pair_count (ι := Fin n) (by simpa using hodd) (by simpa using h3) F hF
    (by simpa using heq) hj i1 i2
  simpa using this

end ECI
