import Mathlib

/-!
# A Gram-matrix (Delsarte-type) bound

Let `R a` (`a ∈ F`) be orthogonal real matrices, `Q` a symmetric idempotent and
`v ≠ 0` a vector with `Q v = v` and `R a v = v` for all `a ∈ F`.
If `tr (Q (R a)ᵀ (R b)) ≤ 0` for all distinct `a, b ∈ F`, then `|F| ≤ tr Q`.
-/

open Matrix BigOperators Finset

namespace ECI

variable {ι α : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
lemma trace_transpose_mul_self (M : Matrix ι ι ℚ) : trace (Mᵀ * M) = ∑ i, ∑ j, M i j ^ 2 := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
  rw [Finset.sum_comm]
  simp [sq]

omit [DecidableEq ι] in
/-- `‖M v‖² ≤ tr(Mᵀ M) ‖v‖²` (Cauchy–Schwarz row by row). -/
lemma sq_mulVec_le (M : Matrix ι ι ℚ) (v : ι → ℚ) :
    (M *ᵥ v) ⬝ᵥ (M *ᵥ v) ≤ trace (Mᵀ * M) * (v ⬝ᵥ v) := by
  rw [trace_transpose_mul_self, Finset.sum_mul]
  simp only [dotProduct, mulVec]
  refine Finset.sum_le_sum fun i _ => ?_
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι) (fun j => M i j) v
  simpa [sq] using h

theorem card_le_trace [DecidableEq α] (F : Finset α) (R : α → Matrix ι ι ℚ) (Q : Matrix ι ι ℚ) (v : ι → ℚ)
    (hQt : Qᵀ = Q) (hQQ : Q * Q = Q) (hQv : Q *ᵥ v = v) (hv : v ≠ 0)
    (hR : ∀ a ∈ F, (R a)ᵀ * R a = 1) (hRv : ∀ a ∈ F, R a *ᵥ v = v)
    (hoff : ∀ a ∈ F, ∀ b ∈ F, a ≠ b → trace (Q * ((R a)ᵀ * R b)) ≤ 0) :
    (F.card : ℚ) ≤ trace Q := by
  set A : Matrix ι ι ℚ := ∑ a ∈ F, R a with hA
  set M : Matrix ι ι ℚ := A * Q with hM
  -- `M v = |F| v`
  have hMv : M *ᵥ v = (F.card : ℚ) • v := by
    rw [hM, ← mulVec_mulVec, hQv, hA, Matrix.sum_mulVec]
    rw [Finset.sum_congr rfl (fun a ha => hRv a ha)]
    ext i; simp
  -- `tr(Mᵀ M) = ∑_{a,b} tr(Q Raᵀ Rb)`
  have hMM : trace (Mᵀ * M) = ∑ a ∈ F, ∑ b ∈ F, trace (Q * ((R a)ᵀ * R b)) := by
    have : Mᵀ * M = Q * (Aᵀ * A) * Q := by
      rw [hM, transpose_mul, hQt]; simp only [Matrix.mul_assoc]
    rw [this, trace_mul_comm, ← Matrix.mul_assoc, hQQ, hA, transpose_sum,
      Finset.sum_mul, Matrix.mul_sum, trace_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Matrix.mul_sum, Matrix.mul_sum, trace_sum]
  -- bound the double sum by `|F| tr Q`
  have hsum : ∑ a ∈ F, ∑ b ∈ F, trace (Q * ((R a)ᵀ * R b)) ≤ (F.card : ℚ) * trace Q := by
    have : ∀ a ∈ F, ∑ b ∈ F, trace (Q * ((R a)ᵀ * R b)) ≤ trace Q := by
      intro a ha
      rw [← Finset.add_sum_erase F _ ha, hR a ha, Matrix.mul_one]
      have : ∑ b ∈ F.erase a, trace (Q * ((R a)ᵀ * R b)) ≤ 0 :=
        Finset.sum_nonpos fun b hb => hoff a ha b (Finset.mem_of_mem_erase hb)
          (Finset.ne_of_mem_erase hb).symm
      linarith
    calc _ ≤ ∑ _a ∈ F, trace Q := Finset.sum_le_sum this
      _ = _ := by simp
  have hvv : 0 < v ⬝ᵥ v := by
    rcases Function.ne_iff.mp hv with ⟨i, hi⟩
    have : 0 < v i * v i := mul_self_pos.mpr hi
    exact lt_of_lt_of_le this (by
      simp only [dotProduct]
      exact Finset.single_le_sum (f := fun j => v j * v j) (fun j _ => mul_self_nonneg _)
        (Finset.mem_univ i))
  have key := sq_mulVec_le M v
  rw [hMv, hMM] at key
  simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul] at key
  have h2 : (F.card : ℚ) * (F.card : ℚ) ≤ (F.card : ℚ) * trace Q := by
    have := le_trans key (mul_le_mul_of_nonneg_right hsum hvv.le)
    nlinarith
  by_cases h0 : (F.card : ℚ) = 0
  · rw [h0]
    have : trace Q = trace (Qᵀ * Q) := by rw [hQt, hQQ]
    rw [this, trace_transpose_mul_self]
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  · have hpos : 0 < (F.card : ℚ) := lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm h0)
    exact le_of_mul_le_mul_left h2 hpos

end ECI
