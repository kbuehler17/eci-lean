import ECI.PermMat

open Matrix BigOperators Finset Equiv

namespace ECI

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma pm_one : pm (1 : Perm ι) = 1 := by
  ext i j; simp [pm, Matrix.one_apply, eq_comm]

lemma one_sub_P : (1 : Matrix ι ι ℚ) - P = (1 / (Fintype.card ι : ℚ)) • J := by
  simp [P]

lemma det_one_sub_P (h2 : 2 ≤ Fintype.card ι) : det ((1 : Matrix ι ι ℚ) - P) = 0 := by
  rw [one_sub_P, det_smul]
  obtain ⟨a, b, hab⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card ι)
  rw [det_zero_of_row_eq hab (by ext; simp [J]), mul_zero]

lemma det_one_add_P (h1 : 1 ≤ Fintype.card ι) :
    det ((1 : Matrix ι ι ℚ) + P) = 2 ^ (Fintype.card ι - 1) := by
  have hn : (Fintype.card ι : ℚ) ≠ 0 := by exact_mod_cast (by omega : Fintype.card ι ≠ 0)
  set u : ι → ℚ := fun _ => -1 / (2 * Fintype.card ι)
  set v : ι → ℚ := fun _ => 1
  have heq : (1 : Matrix ι ι ℚ) + P =
      (2 : ℚ) • (1 + replicateCol Unit u * replicateRow Unit v) := by
    ext i j
    simp only [Matrix.add_apply, P_apply, Matrix.smul_apply, Matrix.mul_apply, replicateCol_apply,
      replicateRow_apply, Finset.univ_unique, Finset.sum_singleton, u, v, Matrix.one_apply,
      smul_eq_mul]
    split_ifs <;> field_simp <;> ring
  rw [heq, det_smul, det_one_add_replicateCol_mul_replicateRow]
  simp only [u, v, dotProduct, one_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have : (Fintype.card ι : ℚ) * (-1 / (2 * Fintype.card ι)) = -1 / 2 := by field_simp
  rw [this]
  obtain ⟨k, hk⟩ : ∃ k, Fintype.card ι = k + 1 := ⟨Fintype.card ι - 1, by omega⟩
  rw [hk, pow_succ]; simp; ring

end ECI
