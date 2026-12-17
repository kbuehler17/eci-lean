import ECI.Lindzey
import ECI.Parity

/-!
# Equality in Lindzey's bound, and `M(10) ≤ 510`

In the Gram argument of `card_le_lindzey`, the lower bound `|F|² ≤ ∑ₖ wₖ Xₖ²` keeps only the
term `k = k0`. If `|F| = 2^(n-1)`, every other term vanishes. For the index `k = ({j}, i)` the
feature of `g` is `Mg g i j = [g j = i] - 1/n`, so `Xₖ = #{a ∈ F : a j = i} - |F|/n = 0`:
the family is regular and `n ∣ |F| = 2^(n-1)`, so `n` is a power of `2`.
-/

open Matrix BigOperators Finset Equiv Function

namespace ECI

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The two sides of the Gram argument: `∑ₖ wₖ Xₖ² ≤ |F| 2^(n-1)`. -/
lemma lindzey_gram_le (h1 : 1 ≤ Fintype.card ι) (F : Finset (Perm ι)) (hF : IsECI F) :
    ∑ k : K ι, wtAll k * ((∑ a ∈ F, feat a k) * (∑ a ∈ F, feat a k)) ≤
      F.card * 2 ^ (Fintype.card ι - 1) := by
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
  have hexp : ∑ k : K ι, wtAll k * ((∑ a ∈ F, feat a k) * (∑ a ∈ F, feat a k)) =
      ∑ a ∈ F, ∑ b ∈ F, ∑ k : K ι, wtAll k * (feat a k * feat b k) := by
    simp only [Finset.sum_mul, Finset.mul_sum]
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
  rw [hexp]; exact hupper

/-- the index `({j}, i)` -/
def kij (i j : ι) : K ι := ⟨{j}, fun _ => i⟩

lemma Mg_apply (g : Perm ι) (i j : ι) :
    Mg g i j = (if g j = i then 1 else 0) - 1 / (Fintype.card ι : ℚ) := by
  simp only [Mg, Matrix.mul_apply, pm, Matrix.of_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, P_apply]
  simp only [eq_comm]

lemma feat_kij (g : Perm ι) (i j : ι) :
    feat g (kij i j) = (if g j = i then 1 else 0) - 1 / (Fintype.card ι : ℚ) := by
  simp only [feat, kij]
  have hc : Fintype.card ({j} : Finset ι) = 1 := by simp
  refine (det_eq_elem_of_card_eq_one hc ⟨j, Finset.mem_singleton_self j⟩).trans ?_
  simp [rows, cols, Mg_apply]

/-- **Equality forces regularity.** If `F` is ECI and `|F| = 2^(n-1)`, then for all `i, j` the
number of members sending `j` to `i` is `|F|/n`. -/
theorem lindzey_eq_regular (h1 : 1 ≤ Fintype.card ι) (F : Finset (Perm ι)) (hF : IsECI F)
    (heq : F.card = 2 ^ (Fintype.card ι - 1)) (i j : ι) :
    Fintype.card ι * (F.filter fun a => a j = i).card = F.card := by
  set n := Fintype.card ι
  have hn : (n : ℚ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hle := lindzey_gram_le h1 F hF
  set X : K ι → ℚ := fun k => ∑ a ∈ F, feat a k
  have hne : (k0 : K ι) ≠ kij i j := by
    intro h
    have := congrArg Sigma.fst h
    simp only [k0, kij] at this
    exact (Finset.singleton_nonempty j).ne_empty this.symm
  have hsub : wtAll (k0 : K ι) * (X k0 * X k0) + wtAll (kij i j) * (X (kij i j) * X (kij i j)) ≤
      ∑ k : K ι, wtAll k * (X k * X k) := by
    rw [← Finset.sum_pair hne (f := fun k => wtAll k * (X k * X k))]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun k _ _ => mul_nonneg (wtAll_nonneg k) (mul_self_nonneg _))
  have hX0 : X k0 = F.card := by simp [X, feat_k0]
  have hw1 : wtAll (kij i j) = 1 := by simp [wtAll, kij]
  have hc : (F.card : ℚ) = 2 ^ (n - 1) := by rw [heq]; push_cast; rfl
  rw [wtAll_k0, hX0, hw1] at hsub
  have hsq : X (kij i j) * X (kij i j) ≤ 0 := by
    have : (F.card : ℚ) * F.card + X (kij i j) * X (kij i j) ≤ F.card * 2 ^ (n - 1) := by
      simpa [X] using le_trans hsub hle
    rw [← hc] at this; linarith
  have hX1 : X (kij i j) = 0 := mul_self_eq_zero.1 (le_antisymm hsq (mul_self_nonneg _))
  have hX1' : X (kij i j) = (F.filter fun a => a j = i).card - F.card / n := by
    simp only [X, feat_kij, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      Finset.sum_boole]
    ring
  rw [hX1'] at hX1
  have : (n : ℚ) * (F.filter fun a => a j = i).card = F.card := by
    field_simp at hX1; linarith
  exact_mod_cast this

/-- **Strict Lindzey bound.** If `n ≥ 1` is not a power of `2`, every ECI family in `Sₙ` has
fewer than `2^(n-1)` members. -/
theorem lindzey_lt (n : ℕ) (h1 : 1 ≤ n) (hn : ¬ ∃ m : ℕ, n = 2 ^ m)
    (F : Finset (Perm (Fin n))) (hF : IsECI F) :
    F.card < 2 ^ (n - 1) := by
  have hle := lindzey n h1 F hF
  rcases lt_or_eq_of_le hle with h | h
  · exact h
  · exfalso
    have hreg := lindzey_eq_regular (ι := Fin n) (by simpa using h1) F hF (by simpa using h)
      ⟨0, by omega⟩ ⟨0, by omega⟩
    rw [Fintype.card_fin, h] at hreg
    have hdvd : n ∣ 2 ^ (n - 1) := ⟨_, hreg.symm⟩
    obtain ⟨m, -, hm⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hdvd
    exact hn ⟨m, hm⟩

/-- **`|F| ≤ 2^(n-1) - 2`.** If `n ≥ 1` is not a power of `2`, every ECI family in `Sₙ` has at
most `2^(n-1) - 2` members: halving gives an even ECI family `E` with `|F| ≤ 2|E|`, doubling
gives an ECI family of size `2|E|`, and `2|E| < 2^(n-1)` by `lindzey_lt`. -/
theorem le_two_pow_sub_two (n : ℕ) (h1 : 1 ≤ n) (hn : ¬ ∃ m : ℕ, n = 2 ^ m)
    (F : Finset (Perm (Fin n))) (hF : IsECI F) :
    F.card ≤ 2 ^ (n - 1) - 2 := by
  have h2 : 2 ≤ n := by
    by_contra h
    exact hn ⟨0, by omega⟩
  obtain ⟨E, hE, hA, hFE⟩ := halve F hF (i := ⟨0, by omega⟩) (j := ⟨1, by omega⟩)
    (by simp [Fin.ext_iff])
  obtain ⟨hD, hDc⟩ := double E hE hA (i := (⟨0, by omega⟩ : Fin n)) (j := ⟨1, by omega⟩)
    (by simp [Fin.ext_iff])
  have hlt := lindzey_lt n h1 hn _ hD
  rw [hDc] at hlt
  have hp : 2 ^ (n - 1) = 2 * 2 ^ (n - 2) := by
    rw [← pow_succ']; congr 1; omega
  omega

lemma not_two_pow_of_lt {n k : ℕ} (hlo : 2 ^ k < n) (hhi : n < 2 ^ (k + 1)) :
    ¬ ∃ m : ℕ, n = 2 ^ m := by
  rintro ⟨m, rfl⟩
  have h1 : k < m := (Nat.pow_lt_pow_iff_right (by norm_num)).1 hlo
  have h2 : m < k + 1 := (Nat.pow_lt_pow_iff_right (by norm_num)).1 hhi
  omega

/-- **`M(10) ≤ 510`.** Every ECI family in `S₁₀` has at most `510` members. -/
theorem M10_le (F : Finset (Perm (Fin 10))) (hF : IsECI F) : F.card ≤ 510 :=
  le_two_pow_sub_two 10 (by norm_num) (not_two_pow_of_lt (k := 3) (by norm_num) (by norm_num))
    F hF

/-- **`M(12) ≤ 2046`.** -/
theorem M12_le (F : Finset (Perm (Fin 12))) (hF : IsECI F) : F.card ≤ 2046 :=
  le_two_pow_sub_two 12 (by norm_num) (not_two_pow_of_lt (k := 3) (by norm_num) (by norm_num))
    F hF

/-- **`M(14) ≤ 8190`.** -/
theorem M14_le (F : Finset (Perm (Fin 14))) (hF : IsECI F) : F.card ≤ 8190 :=
  le_two_pow_sub_two 14 (by norm_num) (not_two_pow_of_lt (k := 3) (by norm_num) (by norm_num))
    F hF

end ECI
