import Mathlib

/-!
# Permutation matrices, the projector onto sum-zero vectors, and two eigenvectors
-/

open Matrix BigOperators Finset Equiv Function

namespace ECI

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- permutation matrix: column `j` has its `1` in row `g j` -/
def pm (g : Perm ι) : Matrix ι ι ℚ := Matrix.of fun i j => if g j = i then 1 else 0

lemma pm_mulVec (g : Perm ι) (y : ι → ℚ) : pm g *ᵥ y = fun i => y (g⁻¹ i) := by
  ext i
  simp only [pm, mulVec, dotProduct, Matrix.of_apply, ite_mul, one_mul, zero_mul]
  simp_rw [← Perm.eq_inv_iff_eq]
  simp

lemma pm_transpose_mul (a b : Perm ι) : (pm a)ᵀ * pm b = pm (a⁻¹ * b) := by
  ext i j
  simp only [pm, Matrix.mul_apply, transpose_apply, Matrix.of_apply, mul_ite, mul_one, mul_zero,
    Perm.mul_apply]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_univ, if_true]
  have : (a i = b j) ↔ (a⁻¹ (b j) = i) := by
    rw [Perm.inv_eq_iff_eq, eq_comm]
  simp only [this]
  congr

/-- the all-ones matrix -/
def J : Matrix ι ι ℚ := Matrix.of fun _ _ => 1

/-- orthogonal projector onto sum-zero vectors -/
noncomputable def P : Matrix ι ι ℚ := 1 - (1 / (Fintype.card ι : ℚ)) • J

lemma J_mulVec (y : ι → ℚ) : J *ᵥ y = fun _ => ∑ j, y j := by
  ext i; simp [J, mulVec, dotProduct]

lemma P_mulVec (y : ι → ℚ) :
    P *ᵥ y = fun i => y i - (1 / (Fintype.card ι : ℚ)) * ∑ j, y j := by
  ext i
  simp [P, J, mulVec, dotProduct, sub_mul, Finset.sum_sub_distrib, Matrix.one_apply,
    Finset.mul_sum]

lemma P_mulVec_of_sum_zero (y : ι → ℚ) (h : ∑ j, y j = 0) : P *ᵥ y = y := by
  rw [P_mulVec]; ext i; simp [h]

lemma P_apply (i j : ι) :
    (P : Matrix ι ι ℚ) i j = (if i = j then 1 else 0) - 1 / (Fintype.card ι : ℚ) := by
  simp [P, J, Matrix.one_apply]

lemma P_transpose : (P : Matrix ι ι ℚ)ᵀ = P := by
  ext i j; simp only [transpose_apply, P_apply, eq_comm]

lemma pm_mul_P (g : Perm ι) : pm g * P = P * pm g := by
  ext i j
  simp only [Matrix.mul_apply, pm, Matrix.of_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_one,
    mul_zero]
  simp_rw [← Perm.eq_inv_iff_eq]
  rw [Finset.sum_ite_eq']
  simp_rw [Perm.eq_inv_iff_eq]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_univ, if_true, P_apply]
  have : (g⁻¹ i = j) ↔ (i = g j) := by rw [Perm.inv_eq_iff_eq]
  simp only [this]

lemma P_mul_P (hn : (Fintype.card ι : ℚ) ≠ 0) : (P : Matrix ι ι ℚ) * P = P := by
  ext i j
  simp only [Matrix.mul_apply, P_apply, sub_mul, mul_sub, Finset.sum_sub_distrib]
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  field_simp
  ring

end ECI
