import ECI.Main

/-!
# Lindzey's bound `|F| ≤ 2^(n-1)` for every `n ≥ 1`

The proof of `card_le_of_proper` with all `k` in place of even `k`: the diagonal term is
`det (1 + P) = 2^(n-1)` and the off-diagonal terms `det (1 + pm (a⁻¹ b) P)` vanish whenever
`a⁻¹ b` has an even cycle.
-/

open Matrix BigOperators Finset Equiv Function

namespace ECI

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- weights for all `k` -/
noncomputable def wtAll (k : K ι) : ℚ := 1 / (k.1.card.factorial : ℚ)

lemma wtAll_nonneg (k : K ι) : 0 ≤ wtAll k := by unfold wtAll; positivity

lemma inner_feat_all (a b : Perm ι) :
    ∑ k : K ι, wtAll k * (feat a k * feat b k) = det (1 + (Mg a)ᵀ * Mg b) := by
  have h1 := det_one_add_smul_eq_sum ((Mg a)ᵀ * Mg b) (1 : ℚ)
  rw [one_smul] at h1
  rw [h1, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun T _ => ?_
  simp only [wtAll, feat]
  rw [← Finset.mul_sum, sum_det_rows_mul, Fintype.card_coe]
  have hsub : (cols a T)ᵀ * cols b T = ((Mg a)ᵀ * Mg b).submatrix Subtype.val Subtype.val := by
    ext s t; simp [cols, Matrix.mul_apply]
  rw [hsub, ← pminor]
  have : (T.card.factorial : ℚ) ≠ 0 := by positivity
  field_simp
  simp

lemma wtAll_k0 : wtAll (k0 : K ι) = 1 := by simp [wtAll, k0]

/-- **Lindzey's bound.** If `a⁻¹ b` has a cycle of even length for all distinct `a, b ∈ F`,
then `|F| ≤ 2^(n-1)`. -/
theorem card_le_lindzey (h1 : 1 ≤ Fintype.card ι)
    (F : Finset (Perm ι))
    (hF : ∀ a ∈ F, ∀ b ∈ F, a ≠ b → ∃ x, Even (minimalPeriod (⇑(a⁻¹ * b)) x)) :
    F.card ≤ 2 ^ (Fintype.card ι - 1) := by
  set n := Fintype.card ι
  have hn : (n : ℚ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  set d : ℚ := 2 ^ (n - 1)
  have hdiag : ∀ a : Perm ι, ∑ k : K ι, wtAll k * (feat a k * feat a k) = d := by
    intro a
    rw [inner_feat_all, Mg_gram a a hn, inv_mul_cancel, pm_one, Matrix.one_mul,
      det_one_add_P h1]
  have hoff : ∀ a ∈ F, ∀ b ∈ F, a ≠ b → ∑ k : K ι, wtAll k * (feat a k * feat b k) ≤ 0 := by
    intro a ha b hb hab
    obtain ⟨x, hx⟩ := hF a ha b hb hab
    rw [inner_feat_all, Mg_gram a b hn, det_one_add_pm_mul_P_eq_zero _ x hx]
  set X : K ι → ℚ := fun k => ∑ a ∈ F, feat a k
  have hX0 : X k0 = F.card := by simp [X, feat_k0]
  have hexp : ∑ k : K ι, wtAll k * (X k * X k) =
      ∑ a ∈ F, ∑ b ∈ F, ∑ k : K ι, wtAll k * (feat a k * feat b k) := by
    simp only [X, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun k _ => by ring
  have hupper : ∑ a ∈ F, ∑ b ∈ F, ∑ k : K ι, wtAll k * (feat a k * feat b k) ≤ F.card * d := by
    have : ∀ a ∈ F, ∑ b ∈ F, ∑ k : K ι, wtAll k * (feat a k * feat b k) ≤ d := by
      intro a ha
      rw [← Finset.add_sum_erase F _ ha, hdiag]
      have : ∑ b ∈ F.erase a, ∑ k : K ι, wtAll k * (feat a k * feat b k) ≤ 0 :=
        Finset.sum_nonpos fun b hb => hoff a ha b (Finset.mem_of_mem_erase hb)
          (Finset.ne_of_mem_erase hb).symm
      linarith
    calc _ ≤ ∑ _a ∈ F, d := Finset.sum_le_sum this
      _ = _ := by simp
  have hlower : (F.card : ℚ) * F.card ≤ ∑ k : K ι, wtAll k * (X k * X k) := by
    have := Finset.single_le_sum (f := fun k : K ι => wtAll k * (X k * X k))
      (fun k _ => mul_nonneg (wtAll_nonneg k) (mul_self_nonneg _)) (Finset.mem_univ k0)
    simpa [wtAll_k0, hX0] using this
  have key : (F.card : ℚ) * F.card ≤ F.card * d := by linarith
  have hd : (F.card : ℚ) ≤ d := by
    rcases Nat.eq_zero_or_pos F.card with h0 | hpos
    · rw [h0]; simp [d]
    · exact le_of_mul_le_mul_left key (by exact_mod_cast hpos)
  have hd' : ((F.card : ℕ) : ℚ) ≤ ((2 ^ (n - 1) : ℕ) : ℚ) := by simpa [d] using hd
  exact_mod_cast hd'

/-- **Lindzey's theorem, `Sₙ`.** -/
theorem lindzey (n : ℕ) (h1 : 1 ≤ n) (F : Finset (Perm (Fin n)))
    (hF : ∀ a ∈ F, ∀ b ∈ F, a ≠ b → ∃ x, Even (minimalPeriod (⇑(a⁻¹ * b)) x)) :
    F.card ≤ 2 ^ (n - 1) := by
  have := card_le_lindzey (ι := Fin n) (by simpa using h1) F hF
  simpa using this

end ECI
