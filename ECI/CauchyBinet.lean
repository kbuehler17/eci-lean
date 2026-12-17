import Mathlib

/-!
# A symmetrised Cauchy–Binet identity

For `A B : Matrix ι κ R` (with `κ` finite) and `f : κ → ι`, let `rows A f` be the square
matrix `i j ↦ A (f i) j`. Then
`∑ f, det (rows A f) * det (rows B f) = (card κ)! * det (Aᵀ * B)`.
-/

open Matrix BigOperators Finset Equiv

namespace ECI

variable {ι κ R : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [CommRing R]

/-- the square matrix formed by the rows `f` of `A` -/
def rows (A : Matrix ι κ R) (f : κ → ι) : Matrix κ κ R := Matrix.of fun i j => A (f i) j

lemma rows_comp_perm (A : Matrix ι κ R) (f : κ → ι) (τ : Perm κ) :
    det (rows A (f ∘ τ)) = (Perm.sign τ : R) * det (rows A f) := by
  have : rows A (f ∘ τ) = (rows A f).submatrix τ id := by ext i j; rfl
  rw [this, det_permute]

/-- first step: `det (Aᵀ B) = ∑ f, (∏ i, B (f i) i) * det (rows A f)` -/
lemma det_transpose_mul_eq_sum (A B : Matrix ι κ R) :
    det (Aᵀ * B) = ∑ f : κ → ι, (∏ i, B (f i) i) * det (rows A f) := by
  simp only [det_apply', Matrix.mul_apply, transpose_apply, prod_univ_sum, mul_sum,
    Fintype.piFinset_univ]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ => ?_
  refine Fintype.sum_equiv (Equiv.inv (Perm κ)) _ _ fun σ => ?_
  simp only [Equiv.inv_apply, rows, Matrix.of_apply, prod_mul_distrib, Perm.sign_inv]
  have : (∏ i, A (f i) (σ i)) = ∏ i, A (f (σ⁻¹ i)) i := by
    exact (Fintype.prod_equiv (σ⁻¹ : Perm κ) _ _ (fun i => by simp)).symm
  rw [this]; ring

/-- symmetrised Cauchy–Binet -/
theorem sum_det_rows_mul (A B : Matrix ι κ R) :
    ∑ f : κ → ι, det (rows A f) * det (rows B f) =
      ((Fintype.card κ).factorial : R) * det (Aᵀ * B) := by
  rw [det_transpose_mul_eq_sum]
  -- average the expansion over all reorderings τ
  have key : ∀ τ : Perm κ, ∑ f : κ → ι, (∏ i, B (f i) i) * det (rows A f) =
      ∑ f : κ → ι, (Perm.sign τ : R) * ((∏ i, B (f (τ i)) i) * det (rows A f)) := by
    intro τ
    refine (Fintype.sum_equiv (Equiv.arrowCongr τ.symm (Equiv.refl ι)) _ _ fun f => ?_).symm
    have h1 : (Equiv.arrowCongr τ.symm (Equiv.refl ι)) f = f ∘ τ := by
      ext i; simp [Equiv.arrowCongr_apply]
    rw [h1, rows_comp_perm]
    simp only [Function.comp_apply]
    ring
  have hsum : ((Fintype.card κ).factorial : R) *
      ∑ f : κ → ι, (∏ i, B (f i) i) * det (rows A f) =
      ∑ τ : Perm κ, ∑ f : κ → ι, (Perm.sign τ : R) * ((∏ i, B (f (τ i)) i) * det (rows A f)) := by
    rw [← Finset.sum_congr rfl (fun τ _ => key τ), Finset.sum_const, Finset.card_univ,
      Fintype.card_perm, nsmul_eq_mul]
  rw [hsum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [mul_comm, det_apply' (rows B f), Finset.sum_mul]
  refine Finset.sum_congr rfl fun τ _ => ?_
  simp only [rows, Matrix.of_apply]
  ring

end ECI
