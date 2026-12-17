import ECI.PermMat

/-!
# Eigenvectors supported on one cycle
-/

open Matrix BigOperators Finset Equiv Function

namespace ECI

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma minimalPeriod_perm_pos (h : Perm ι) (x : ι) : 0 < minimalPeriod h x := by
  refine IsPeriodicPt.minimalPeriod_pos (orderOf_pos h) ?_
  show (⇑h)^[orderOf h] x = x
  rw [Equiv.Perm.iterate_eq_pow, pow_orderOf_eq_one]; rfl

/-- `∑_{m < L} [h^m x = j] c m`, with `L` the period of `x` -/
noncomputable def orbSum (h : Perm ι) (x : ι) (c : ℕ → ℚ) (j : ι) : ℚ :=
  ∑ m ∈ range (minimalPeriod h x), if (h ^ m) x = j then c m else 0

lemma pow_period_apply (h : Perm ι) (x : ι) : (h ^ minimalPeriod h x) x = x := by
  rw [← Equiv.Perm.iterate_eq_pow]; exact iterate_minimalPeriod

lemma orbSum_apply (h : Perm ι) (x : ι) (c : ℕ → ℚ) (s : ℚ)
    (hc : ∀ m, c (m + 1) = s * c m) (hL : c (minimalPeriod h x) = c 0) (j : ι) :
    orbSum h x c (h j) = s * orbSum h x c j := by
  set L := minimalPeriod h x
  set F : ℕ → ℚ := fun m => if (h ^ m) x = h j then c m else 0 with hF
  have h1 := Finset.sum_range_succ F L
  have h2 := Finset.sum_range_succ' F L
  have hFL : F L = F 0 := by simp only [hF, L, pow_period_apply, hL, pow_zero, Perm.one_apply]
  have : ∑ m ∈ range L, F m = ∑ m ∈ range L, F (m + 1) := by linarith
  unfold orbSum
  rw [this, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [hF, pow_succ', Perm.mul_apply, EmbeddingLike.apply_eq_iff_eq, hc, mul_ite, mul_zero]

lemma orbSum_self (h : Perm ι) (x : ι) (c : ℕ → ℚ) : orbSum h x c x = c 0 := by
  unfold orbSum
  rw [Finset.sum_eq_single 0]
  · simp
  · intro m hm hm0
    have hlt := Finset.mem_range.1 hm
    have : ¬ IsPeriodicPt h m x := not_isPeriodicPt_of_pos_of_lt_minimalPeriod hm0 hlt
    rw [if_neg]
    intro heq; apply this
    show (⇑h)^[m] x = x
    rw [Equiv.Perm.iterate_eq_pow]; exact heq
  · intro h0; exact absurd (Finset.mem_range.2 (minimalPeriod_perm_pos h x)) h0

lemma sum_orbSum (h : Perm ι) (x : ι) (c : ℕ → ℚ) :
    ∑ j, orbSum h x c j = ∑ m ∈ range (minimalPeriod h x), c m := by
  unfold orbSum
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.sum_ite_eq]; simp

lemma sum_range_neg_one_pow_of_even {L : ℕ} (hL : Even L) :
    ∑ m ∈ range L, ((-1 : ℚ) ^ m) = 0 := by
  obtain ⟨k, rfl⟩ := hL
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show k + 1 + (k + 1) = (k + k) + 1 + 1 by ring, Finset.sum_range_succ,
      Finset.sum_range_succ, ih]
    rw [pow_succ, (Even.neg_one_pow ⟨k, rfl⟩)]; ring

/-- an even cycle gives a `(-1)`-eigenvector in the sum-zero space -/
theorem det_one_add_pm_mul_P_eq_zero (h : Perm ι) (x : ι) (hL : Even (minimalPeriod h x)) :
    det (1 + pm h * P) = 0 := by
  set y : ι → ℚ := orbSum h x (fun m => (-1) ^ m)
  have hy : ∀ j, y (h j) = - y j := by
    intro j
    show orbSum h x (fun m => (-1 : ℚ) ^ m) (h j) = - orbSum h x (fun m => (-1 : ℚ) ^ m) j
    rw [orbSum_apply h x (fun m => (-1 : ℚ) ^ m) (-1) (fun m => by rw [pow_succ]; ring)
      (by simp only [hL.neg_one_pow, pow_zero])]
    ring
  have hsum : ∑ j, y j = 0 := by
    rw [sum_orbSum]; exact sum_range_neg_one_pow_of_even hL
  refine (exists_mulVec_eq_zero_iff).1 ⟨y, fun h0 => ?_, ?_⟩
  · have := congrFun h0 x
    simp [y, orbSum_self] at this
  · rw [Matrix.add_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec, P_mulVec_of_sum_zero y hsum,
      pm_mulVec]
    ext i
    have := hy (h⁻¹ i)
    rw [show h (h⁻¹ i) = i by simp] at this
    simp only [Pi.add_apply, Pi.zero_apply, this]
    ring

/-- a cycle of length `≠ n` gives a fixed vector in the sum-zero space -/
theorem det_one_sub_pm_mul_P_eq_zero (h : Perm ι) (x : ι)
    (hL : (minimalPeriod h x : ℚ) ≠ Fintype.card ι) (hn : (Fintype.card ι : ℚ) ≠ 0) :
    det (1 - pm h * P) = 0 := by
  set L : ℚ := (minimalPeriod h x : ℚ)
  set z : ι → ℚ := fun j => orbSum h x (fun _ => 1) j - L / Fintype.card ι
  have hz : ∀ j, z (h j) = z j := by
    intro j
    simp only [z]
    rw [orbSum_apply h x (fun _ => (1 : ℚ)) 1 (fun m => by simp) rfl]
    ring
  have hsum : ∑ j, z j = 0 := by
    simp only [z, Finset.sum_sub_distrib, sum_orbSum, Finset.sum_const, Finset.card_range,
      Finset.card_univ, nsmul_eq_mul, mul_one]
    field_simp
    simp [L]
  refine (exists_mulVec_eq_zero_iff).1 ⟨z, fun h0 => ?_, ?_⟩
  · have := congrFun h0 x
    simp only [z, orbSum_self, Pi.zero_apply] at this
    apply hL
    field_simp at this
    linarith
  · rw [Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec,
      P_mulVec_of_sum_zero z hsum, pm_mulVec]
    ext i
    have := hz (h⁻¹ i)
    rw [show h (h⁻¹ i) = i by simp] at this
    simp only [Pi.sub_apply, Pi.zero_apply, this, sub_self]

end ECI
