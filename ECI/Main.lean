import ECI.CauchyBinet
import ECI.Minors
import ECI.Cycle
import ECI.Diag

/-!
# Even-cycle-intersecting families of permutations of odd degree

If `n ≥ 3` is odd and `F ⊆ Sₙ` is such that `a⁻¹ b` has a cycle of even length for all
distinct `a, b ∈ F`, then `|F| ≤ 2^(n-2)`.
-/

open Matrix BigOperators Finset Equiv Function

namespace ECI

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `P · pm g` -/
noncomputable def Mg (g : Perm ι) : Matrix ι ι ℚ := P * pm g

lemma Mg_gram (a b : Perm ι) (hn : (Fintype.card ι : ℚ) ≠ 0) :
    (Mg a)ᵀ * Mg b = pm (a⁻¹ * b) * P := by
  simp only [Mg, transpose_mul, P_transpose]
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc P P, P_mul_P hn, ← pm_mul_P, ← Matrix.mul_assoc,
    pm_transpose_mul]

/-- columns `T` of `Mg g` -/
noncomputable def cols (g : Perm ι) (T : Finset ι) : Matrix ι T ℚ :=
  Matrix.of fun i t => Mg g i t.1

/-- index set of the feature vectors -/
abbrev K (ι : Type*) [Fintype ι] [DecidableEq ι] := Σ T : Finset ι, (T → ι)

/-- feature vector of `g` -/
noncomputable def feat (g : Perm ι) (k : K ι) : ℚ := det (rows (cols g k.1) k.2)

/-- weights -/
noncomputable def wt (k : K ι) : ℚ :=
  if Even k.1.card then 1 / (k.1.card.factorial : ℚ) else 0

lemma wt_nonneg (k : K ι) : 0 ≤ wt k := by
  unfold wt; split_ifs <;> positivity

lemma inner_feat (a b : Perm ι) :
    ∑ k : K ι, wt k * (feat a k * feat b k) =
      (det (1 + (Mg a)ᵀ * Mg b) + det (1 - (Mg a)ᵀ * Mg b)) / 2 := by
  rw [det_add_det_sub_eq, Fintype.sum_sigma]
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun T _ => ?_
  simp only [wt, feat]
  rw [← Finset.mul_sum, sum_det_rows_mul, Fintype.card_coe]
  have hsub : (cols a T)ᵀ * cols b T = ((Mg a)ᵀ * Mg b).submatrix Subtype.val Subtype.val := by
    ext s t; simp [cols, Matrix.mul_apply]
  rw [hsub, ← pminor]
  have : (T.card.factorial : ℚ) ≠ 0 := by positivity
  split_ifs
  · field_simp
  · simp

/-- the empty index -/
def k0 : K ι := ⟨∅, fun t => absurd t.2 (Finset.notMem_empty _)⟩

lemma feat_k0 (g : Perm ι) : feat g k0 = 1 := by
  simp only [feat, k0]
  exact det_isEmpty

lemma wt_k0 : wt (k0 : K ι) = 1 := by simp [wt, k0]

/-- **Properly ECI families, any `n ≥ 3`.** If for all distinct `a, b ∈ F` the permutation
`a⁻¹ b` has a cycle of even length `L < n`, then `|F| ≤ 2^(n-2)`. -/
theorem card_le_of_proper (h3 : 3 ≤ Fintype.card ι)
    (F : Finset (Perm ι))
    (hF : ∀ a ∈ F, ∀ b ∈ F, a ≠ b → ∃ x, Even (minimalPeriod (⇑(a⁻¹ * b)) x) ∧
      minimalPeriod (⇑(a⁻¹ * b)) x ≠ Fintype.card ι) :
    F.card ≤ 2 ^ (Fintype.card ι - 2) := by
  set n := Fintype.card ι
  have hn : (n : ℚ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  set d : ℚ := 2 ^ (n - 2)
  -- inner products
  have hdiag : ∀ a : Perm ι, ∑ k : K ι, wt k * (feat a k * feat a k) = d := by
    intro a
    rw [inner_feat, Mg_gram a a hn, inv_mul_cancel, pm_one, Matrix.one_mul, det_one_add_P (by omega),
      det_one_sub_P (by omega)]
    obtain ⟨m, hm⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    have e1 : Fintype.card ι - 1 = m + 1 := by omega
    have e2 : n - 2 = m := by omega
    simp only [d, e2]
    rw [e1, pow_succ]
    ring
  have hoff : ∀ a ∈ F, ∀ b ∈ F, a ≠ b → ∑ k : K ι, wt k * (feat a k * feat b k) ≤ 0 := by
    intro a ha b hb hab
    obtain ⟨x, hx, hxn⟩ := hF a ha b hb hab
    rw [inner_feat, Mg_gram a b hn, det_one_add_pm_mul_P_eq_zero _ x hx,
      det_one_sub_pm_mul_P_eq_zero _ x ?_ hn]
    · simp
    · intro h
      exact hxn (by exact_mod_cast h)
  -- the Gram argument
  set X : K ι → ℚ := fun k => ∑ a ∈ F, feat a k
  have hX0 : X k0 = F.card := by simp [X, feat_k0]
  have hexp : ∑ k : K ι, wt k * (X k * X k) =
      ∑ a ∈ F, ∑ b ∈ F, ∑ k : K ι, wt k * (feat a k * feat b k) := by
    simp only [X, Finset.sum_mul, Finset.mul_sum]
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
  have hlower : (F.card : ℚ) * F.card ≤ ∑ k : K ι, wt k * (X k * X k) := by
    have := Finset.single_le_sum (f := fun k : K ι => wt k * (X k * X k))
      (fun k _ => mul_nonneg (wt_nonneg k) (mul_self_nonneg _)) (Finset.mem_univ k0)
    simpa [wt_k0, hX0] using this
  have key : (F.card : ℚ) * F.card ≤ F.card * d := by linarith
  have hd : (F.card : ℚ) ≤ d := by
    rcases Nat.eq_zero_or_pos F.card with h0 | hpos
    · rw [h0]; simp [d]
    · exact le_of_mul_le_mul_left key (by exact_mod_cast hpos)
  have hd' : ((F.card : ℕ) : ℚ) ≤ ((2 ^ (n - 2) : ℕ) : ℚ) := by simpa [d] using hd
  exact_mod_cast hd'

theorem card_le_of_eci (hodd : Odd (Fintype.card ι)) (h3 : 3 ≤ Fintype.card ι)
    (F : Finset (Perm ι))
    (hF : ∀ a ∈ F, ∀ b ∈ F, a ≠ b → ∃ x, Even (minimalPeriod (⇑(a⁻¹ * b)) x)) :
    F.card ≤ 2 ^ (Fintype.card ι - 2) := by
  refine card_le_of_proper h3 F fun a ha b hb hab => ?_
  obtain ⟨x, hx⟩ := hF a ha b hb hab
  refine ⟨x, hx, fun h => ?_⟩
  rw [h] at hx
  exact (Nat.not_even_iff_odd.2 hodd) hx

/-- **Main theorem.** For odd `n ≥ 3`, an even-cycle-intersecting family in `Sₙ` has at most
`2^(n-2)` members. -/
theorem eci_odd (n : ℕ) (hodd : Odd n) (h3 : 3 ≤ n) (F : Finset (Perm (Fin n)))
    (hF : ∀ a ∈ F, ∀ b ∈ F, a ≠ b → ∃ x, Even (minimalPeriod (⇑(a⁻¹ * b)) x)) :
    F.card ≤ 2 ^ (n - 2) := by
  have := card_le_of_eci (ι := Fin n) (by simpa using hodd) (by simpa using h3) F hF
  simpa using this

/-- **Properly ECI, `Sₙ`.** For `n ≥ 3`, if for all distinct `a, b ∈ F` the permutation `a⁻¹ b`
has a cycle of even length `L < n`, then `|F| ≤ 2^(n-2)`. -/
theorem proper_eci (n : ℕ) (h3 : 3 ≤ n) (F : Finset (Perm (Fin n)))
    (hF : ∀ a ∈ F, ∀ b ∈ F, a ≠ b → ∃ x, Even (minimalPeriod (⇑(a⁻¹ * b)) x) ∧
      minimalPeriod (⇑(a⁻¹ * b)) x < n) :
    F.card ≤ 2 ^ (n - 2) := by
  have := card_le_of_proper (ι := Fin n) (by simpa using h3) F fun a ha b hb hab => by
    obtain ⟨x, hx, hlt⟩ := hF a ha b hb hab
    exact ⟨x, hx, by rw [Fintype.card_fin]; omega⟩
  simpa using this

/-- **Reversing families.** For `n ≥ 3`, if for all distinct `a, b ∈ F` the permutation `a⁻¹ b`
has a `2`-cycle, then `|F| ≤ 2^(n-2)`. -/
theorem reversing (n : ℕ) (h3 : 3 ≤ n) (F : Finset (Perm (Fin n)))
    (hF : ∀ a ∈ F, ∀ b ∈ F, a ≠ b → ∃ x, minimalPeriod (⇑(a⁻¹ * b)) x = 2) :
    F.card ≤ 2 ^ (n - 2) :=
  proper_eci n h3 F fun a ha b hb hab => by
    obtain ⟨x, hx⟩ := hF a ha b hb hab
    exact ⟨x, by rw [hx]; decide, by omega⟩

end ECI
