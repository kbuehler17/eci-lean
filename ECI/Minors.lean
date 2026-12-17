import Mathlib

/-!
# `det (1 + r • N)` as a sum of principal minors, and the even part
-/

open Matrix BigOperators Finset Polynomial

namespace ECI

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

/-- principal minor on `s` -/
noncomputable def pminor (N : Matrix ι ι R) (s : Finset ι) : R :=
  (N.submatrix (Subtype.val : s → ι) (Subtype.val : s → ι)).det

lemma det_one_add_smul_eq_sum (N : Matrix ι ι R) (r : R) :
    det (1 + r • N) = ∑ s : Finset ι, r ^ s.card * pminor N s := by
  set p : R[X] := det (1 + (X : R[X]) • N.map C) with hp
  have hev : p.eval r = det (1 + r • N) := by
    rw [hp, ← Polynomial.coe_evalRingHom, RingHom.map_det]
    congr 1
    ext i j
    simp [Matrix.one_apply]
    split_ifs <;> simp [mul_comm]
  have hdeg : p.natDegree < Fintype.card ι + 1 := by
    refine Nat.lt_succ_of_le ((natDegree_le_iff_coeff_eq_zero).2 fun k hk => ?_)
    rw [hp, coeff_det_one_add_X_smul_eq_sum_minors]
    rw [Finset.powersetCard_eq_empty.2 (by simpa using hk), Finset.sum_empty]
  rw [← hev, eval_eq_sum_range' hdeg]
  simp_rw [hp, coeff_det_one_add_X_smul_eq_sum_minors]
  rw [← Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Finset ι)))
    (t := range (Fintype.card ι + 1)) (g := Finset.card)
    (fun s _ => Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.card_le_univ s)))]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_mul, Finset.powersetCard_eq_filter, Finset.powerset_univ]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [(Finset.mem_filter.1 hs).2, pminor, mul_comm]

end ECI

namespace ECI

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

lemma det_add_det_sub_eq (N : Matrix ι ι R) :
    det (1 + N) + det (1 - N) =
      ∑ s : Finset ι, (if Even s.card then 2 else 0) * pminor N s := by
  have h1 := det_one_add_smul_eq_sum N 1
  have h2 := det_one_add_smul_eq_sum N (-1)
  rw [one_smul] at h1
  rw [neg_one_smul, ← sub_eq_add_neg] at h2
  rw [h1, h2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rcases Nat.even_or_odd s.card with h | h
  · rw [if_pos h, h.neg_one_pow]; ring
  · rw [if_neg (Nat.not_even_iff_odd.2 h), h.neg_one_pow]; ring

end ECI
