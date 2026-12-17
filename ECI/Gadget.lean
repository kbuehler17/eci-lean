import ECI.Sylow

/-!
# The generalised product lemma and `M(13) ≥ 1536`

Let `X, Z` be sets of points with `X ∩ Z ⊆ {s}`. Let `A` be an ECI family supported in `X` such
that for all distinct `a₁, a₂ ∈ A` the quotient `h = a₁⁻¹ a₂` satisfies `P_s(h)`: either `s` lies
in an odd cycle of `h`, or `h` has an even cycle not containing `s`. If `Q` is an ECI family
supported in `Z`, then `A Q = {a q}` is ECI with `|A| |Q|` members.

The new ingredient is the merged cycle: if `h` is supported in `X` and `r` in `Z`, the cycle of
`h r` through `s` has length `L + M - 1`, where `L, M` are the cycle lengths of `s` under `h`
and `r` (`minimalPeriod_mul_merge`).

The instance: a 12-member mixed-parity gadget on 6 points (`gad`, checked by `decide`) and a
Sylow `2`-subgroup of `Sym(8)` sharing one point give an ECI family of size `1536` in `S₁₃`.
-/

open Equiv Function Finset

set_option linter.unusedSectionVars false

namespace ECI

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `P_s(h)`: `s` is in an odd cycle of `h`, or `h` has an even cycle not containing `s`. -/
def PS (h : Perm ι) (s : ι) : Prop :=
  Odd (minimalPeriod (⇑h) s) ∨ ∃ z, Even (minimalPeriod (⇑h) z) ∧ ¬ h.SameCycle s z

lemma pow_succ_apply (g : Perm ι) (k : ℕ) (x : ι) : (g ^ (k + 1)) x = g ((g ^ k) x) := by
  rw [pow_succ', Perm.mul_apply]

lemma SuppIn.pow {g : Perm ι} {X : Finset ι} (hg : SuppIn g X) (k : ℕ) : SuppIn (g ^ k) X := by
  induction k with
  | zero => intro x _; rfl
  | succ k ih => rw [pow_succ]; exact ih.mul hg

/-- A point moved by `g^k`, with `g` supported in `Z`, lies in `Z`. -/
lemma mem_of_pow_ne {g : Perm ι} {Z : Finset ι} (hg : SuppIn g Z) {s : ι} (k : ℕ)
    (hk : (g ^ k) s ≠ s) : (g ^ k) s ∈ Z := by
  by_contra hz
  exact hk ((g ^ k).injective ((hg.pow k) _ hz))

lemma pow_ne_of_lt (g : Perm ι) (x : ι) (k : ℕ) (h0 : 0 < k) (hk : k < minimalPeriod (⇑g) x) :
    (g ^ k) x ≠ x := by
  intro h
  apply not_isPeriodicPt_of_pos_of_lt_minimalPeriod (Nat.pos_iff_ne_zero.1 h0) hk
  show (⇑g)^[k] x = x
  rw [Perm.iterate_eq_pow]; exact h

lemma minimalPeriod_eq_of_pow (g : Perm ι) (x : ι) (N : ℕ) (hN : 0 < N) (hper : (g ^ N) x = x)
    (hnot : ∀ n, 0 < n → n < N → (g ^ n) x ≠ x) : minimalPeriod (⇑g) x = N := by
  have hp : IsPeriodicPt (⇑g) N x := by
    show (⇑g)^[N] x = x
    rw [Perm.iterate_eq_pow]; exact hper
  apply le_antisymm (hp.minimalPeriod_le hN)
  by_contra hlt
  push Not at hlt
  exact hnot _ (minimalPeriod_perm_pos g x) hlt (pow_period_apply g x)

/-- **Merged cycle.** If `h` is supported in `X`, `r` in `Z` and `X ∩ Z ⊆ {s}`, then the cycle of
`h r` through `s` has length `L + M - 1`, where `L` and `M` are the lengths of the cycles of `h`
and `r` through `s`. (Walk `r`'s cycle from `s`, then `h`'s cycle back to `s`.) -/
theorem minimalPeriod_mul_merge {X Z : Finset ι} {s : ι} (hXZ : ∀ x ∈ X, x ∈ Z → x = s)
    {h r : Perm ι} (hX : SuppIn h X) (hZ : SuppIn r Z) :
    minimalPeriod (⇑(h * r)) s = minimalPeriod (⇑h) s + minimalPeriod (⇑r) s - 1 := by
  set L := minimalPeriod (⇑h) s
  set M := minimalPeriod (⇑r) s
  have hL : 0 < L := minimalPeriod_perm_pos h s
  have hM : 0 < M := minimalPeriod_perm_pos r s
  have hLs : (h ^ L) s = s := pow_period_apply h s
  have hMs : (r ^ M) s = s := pow_period_apply r s
  -- `h` fixes the points of `r`'s cycle other than `s`, and vice versa
  have hA : ∀ k, 0 < k → k < M → h ((r ^ k) s) = (r ^ k) s := by
    intro k h0 hk
    have hne := pow_ne_of_lt r s k h0 hk
    have hz := mem_of_pow_ne hZ k hne
    exact hX _ fun hx => hne (hXZ _ hx hz)
  have hB : ∀ j, 0 < j → j < L → r ((h ^ j) s) = (h ^ j) s := by
    intro j h0 hj
    have hne := pow_ne_of_lt h s j h0 hj
    have hx := mem_of_pow_ne hX j hne
    exact hZ _ fun hz => hne (hXZ _ hx hz)
  -- first `M - 1` steps follow `r`
  have h1 : ∀ k, k < M → ((h * r) ^ k) s = (r ^ k) s := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      rw [pow_succ_apply, ih (by omega), Perm.mul_apply, ← pow_succ_apply r k s,
        hA _ (by omega) hk]
  -- then `h`
  have h2 : ∀ j, 1 ≤ j → j ≤ L → ((h * r) ^ (M - 1 + j)) s = (h ^ j) s := by
    intro j
    induction j with
    | zero => intro h0; omega
    | succ j ih =>
      intro _ hj
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · rw [show M - 1 + (0 + 1) = (M - 1) + 1 by omega, pow_succ_apply, h1 (M - 1) (by omega),
          Perm.mul_apply, ← pow_succ_apply r, show M - 1 + 1 = M by omega, hMs, zero_add,
          pow_one]
      · rw [show M - 1 + (j + 1) = (M - 1 + j) + 1 by omega, pow_succ_apply,
          ih hj0 (by omega), Perm.mul_apply, hB j hj0 (by omega), ← pow_succ_apply]
  apply minimalPeriod_eq_of_pow
  · omega
  · rw [show L + M - 1 = M - 1 + L by omega, h2 L hL le_rfl, hLs]
  · intro n hn0 hn
    by_cases hnM : n < M
    · rw [h1 n hnM]; exact pow_ne_of_lt r s n hn0 hnM
    · rw [show n = M - 1 + (n - (M - 1)) by omega, h2 _ (by omega) (by omega)]
      exact pow_ne_of_lt h s _ (by omega) (by omega)

/-- If `g` agrees with `f` at every moved point of `f` off the cycle of `s`, an even cycle of `f`
avoiding `s` is an even cycle of `g`. -/
lemma even_of_agree_off (f g : Perm ι) (s z : ι) (hz : Even (minimalPeriod (⇑f) z))
    (hzs : ¬ f.SameCycle s z) (hag : ∀ w, ¬ f.SameCycle s w → f w ≠ w → g w = f w) :
    Even (minimalPeriod (⇑g) z) := by
  have : minimalPeriod (⇑g) z = minimalPeriod (⇑f) z := by
    refine minimalPeriod_eq_of_agree f g z fun k => hag _ (by rwa [Perm.sameCycle_pow_right]) ?_
    apply apply_ne_of_even
    rwa [show (f ^ k) z = (⇑f)^[k] z from (Perm.iterate_eq_pow f k ▸ rfl),
      minimalPeriod_apply_iterate
        (minimalPeriod_pos_iff_mem_periodicPts.1 (minimalPeriod_perm_pos f z))]
  rwa [this]

/-- **Generalised product lemma.** -/
theorem product_gen (X Z : Finset ι) (s : ι) (hXZ : ∀ x ∈ X, x ∈ Z → x = s)
    (A Q : Finset (Perm ι)) (hA : IsECI A) (hAP : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → PS (a⁻¹ * b) s)
    (hAX : ∀ a ∈ A, SuppIn a X) (hQ : IsECI Q) (hQZ : ∀ q ∈ Q, SuppIn q Z) :
    IsECI ((A ×ˢ Q).image fun p => p.1 * p.2) ∧
      ((A ×ˢ Q).image fun p => p.1 * p.2).card = A.card * Q.card := by
  constructor
  · intro a ha b hb hab
    obtain ⟨⟨α1, q1⟩, hp1, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨⟨α2, q2⟩, hp2, rfl⟩ := Finset.mem_image.1 hb
    obtain ⟨hα1, hq1⟩ := Finset.mem_product.1 hp1
    obtain ⟨hα2, hq2⟩ := Finset.mem_product.1 hp2
    dsimp only at hab ⊢
    by_cases hα : α1 = α2
    · subst hα
      have hq : q1 ≠ q2 := fun h => hab (by rw [h])
      have : (α1 * q1)⁻¹ * (α1 * q2) = q1⁻¹ * q2 := by group
      rw [this]
      exact hQ q1 hq1 q2 hq2 hq
    set hh := α1⁻¹ * α2
    set r := q2 * q1⁻¹
    have hconj : (α1 * q1)⁻¹ * (α2 * q2) = q1⁻¹ * (hh * r) * q1⁻¹⁻¹ := by
      simp only [hh, r]; group
    rw [hconj]
    apply exists_even_conj
    have hhX : SuppIn hh X := (hAX α1 hα1).inv.mul (hAX α2 hα2)
    have hrZ : SuppIn r Z := (hQZ q2 hq2).mul (hQZ q1 hq1).inv
    by_cases hq : q1 = q2
    · have : hh * r = hh := by simp [r, hq]
      rw [this]
      exact hA α1 hα1 α2 hα2 hα
    have hrE : ∃ y, Even (minimalPeriod (⇑r) y) := by
      have := exists_even_conj q1 _ (hQ q1 hq1 q2 hq2 hq)
      rwa [show q1 * (q1⁻¹ * q2) * q1⁻¹ = r by simp only [r]; group] at this
    -- off `s`, a point moved by one factor is fixed by the other
    have offZ : ∀ w, hh w ≠ w → w ≠ s → r w = w := by
      intro w hw hws
      have hwX : w ∈ X := by by_contra hwX; exact hw (hhX w hwX)
      exact hrZ w fun hwZ => hws (hXZ w hwX hwZ)
    have offX : ∀ w, r w ≠ w → w ≠ s → hh w = w := by
      intro w hw hws
      have hwZ : w ∈ Z := by by_contra hwZ; exact hw (hrZ w hwZ)
      exact hhX w fun hwX => hws (hXZ w hwX hwZ)
    rcases hAP α1 hα1 α2 hα2 hα with hodd | ⟨z, hz, hzs⟩
    · by_cases hy : ∃ y, Even (minimalPeriod (⇑r) y) ∧ ¬ r.SameCycle s y
      · -- an even cycle of `r` avoiding `s` survives
        obtain ⟨y, hy, hys⟩ := hy
        refine ⟨y, even_of_agree_off r (hh * r) s y hy hys fun w hw hmov => ?_⟩
        rw [Perm.mul_apply]
        apply offX
        · intro h'; exact hmov (r.injective h')
        · intro h'; apply hw
          rw [← Perm.sameCycle_apply_right, h']
      · -- `s` is in an odd cycle of `hh` and an even cycle of `r`: they merge into an even cycle
        push Not at hy
        obtain ⟨y, hyE⟩ := hrE
        have hsE : Even (minimalPeriod (⇑r) s) := by
          rwa [minimalPeriod_of_sameCycle r (hy y hyE)] at hyE
        refine ⟨s, ?_⟩
        rw [minimalPeriod_mul_merge hXZ hhX hrZ]
        obtain ⟨a, ha⟩ := hodd
        obtain ⟨b, hb⟩ := hsE
        rw [ha, hb]
        exact ⟨a + b, by omega⟩
    · -- an even cycle of `hh` avoiding `s` survives
      refine ⟨z, even_of_agree_off hh (hh * r) s z hz hzs fun w hw hmov => ?_⟩
      rw [Perm.mul_apply, offZ w hmov fun h' => hw (h' ▸ Perm.SameCycle.refl _ _)]
  · rw [Finset.card_image_of_injOn, Finset.card_product]
    rintro ⟨α1, q1⟩ hp1 ⟨α2, q2⟩ hp2 heq
    obtain ⟨hα1, hq1⟩ := Finset.mem_product.1 (Finset.mem_coe.1 hp1)
    obtain ⟨hα2, hq2⟩ := Finset.mem_product.1 (Finset.mem_coe.1 hp2)
    dsimp only at heq
    have hg : α2⁻¹ * α1 = q2 * q1⁻¹ := by
      calc α2⁻¹ * α1 = α2⁻¹ * (α1 * q1) * q1⁻¹ := by group
        _ = α2⁻¹ * (α2 * q2) * q1⁻¹ := by rw [heq]
        _ = q2 * q1⁻¹ := by group
    have h1 : α2⁻¹ * α1 = 1 := eq_one_of_suppIn hXZ ((hAX α2 hα2).inv.mul (hAX α1 hα1))
      (hg ▸ (hQZ q2 hq2).mul (hQZ q1 hq1).inv)
    have hα : α1 = α2 := by
      rw [inv_mul_eq_one] at h1; exact h1.symm
    have hq : q1 = q2 := by
      rw [h1, eq_comm, mul_inv_eq_one] at hg; exact hg.symm
    rw [hα, hq]

/-! ### Transport along `extendDomain` -/

section transport

variable {α : Type*} [Fintype α] [DecidableEq α] {p : ι → Prop} [DecidablePred p]
  (f : α ≃ Subtype p)

lemma minimalPeriod_extendDomain (g : Perm α) (x : α) :
    minimalPeriod (⇑(g.extendDomain f)) (f x : ι) = minimalPeriod (⇑g) x := by
  rw [minimalPeriod_eq_minimalPeriod_iff]
  intro k
  simp only [IsPeriodicPt, IsFixedPt, Perm.iterate_eq_pow, ← Perm.extendDomain_pow,
    Perm.extendDomain_apply_image, Subtype.coe_inj, f.injective.eq_iff]

lemma PS_extendDomain (g : Perm α) (s : α) (h : PS g s) : PS (g.extendDomain f) (f s : ι) := by
  rcases h with h | ⟨z, hz, hzs⟩
  · left; rwa [minimalPeriod_extendDomain]
  · right; exact ⟨f z, by rwa [minimalPeriod_extendDomain], by rwa [Perm.sameCycle_extendDomain]⟩

end transport

/-! ### The gadget on 6 points -/

/-- Twelve permutations of `{0, …, 5}` (file `ext/gad6_12.txt`), given with their inverses. -/
def gad : Fin 12 → Perm (Fin 6) := ![
  ⟨![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 4, 5], by decide, by decide⟩,
  ⟨![4, 3, 2, 0, 1, 5], ![3, 4, 2, 1, 0, 5], by decide, by decide⟩,
  ⟨![5, 1, 3, 2, 0, 4], ![4, 1, 3, 2, 5, 0], by decide, by decide⟩,
  ⟨![3, 2, 1, 5, 4, 0], ![5, 2, 1, 0, 4, 3], by decide, by decide⟩,
  ⟨![2, 4, 0, 3, 5, 1], ![2, 5, 0, 3, 1, 4], by decide, by decide⟩,
  ⟨![0, 5, 4, 1, 2, 3], ![0, 3, 4, 5, 2, 1], by decide, by decide⟩,
  ⟨![5, 3, 1, 4, 2, 0], ![5, 2, 4, 1, 3, 0], by decide, by decide⟩,
  ⟨![4, 5, 0, 2, 3, 1], ![2, 5, 3, 4, 0, 1], by decide, by decide⟩,
  ⟨![3, 4, 5, 1, 0, 2], ![4, 3, 5, 0, 1, 2], by decide, by decide⟩,
  ⟨![2, 0, 4, 5, 1, 3], ![1, 4, 0, 5, 2, 3], by decide, by decide⟩,
  ⟨![1, 2, 3, 0, 5, 4], ![3, 0, 1, 2, 5, 4], by decide, by decide⟩,
  ⟨![1, 0, 5, 4, 3, 2], ![1, 0, 5, 4, 3, 2], by decide, by decide⟩]

/-- Computable form of "has an even cycle" on 6 points (cycle lengths are at most 6, so a cycle
is odd iff its length divides 15). -/
def condE (h : Perm (Fin 6)) : Prop := ∃ x : Fin 6, (⇑h)^[15] x ≠ x

/-- Computable form of `P_5`. -/
def condP (h : Perm (Fin 6)) : Prop :=
  (⇑h)^[15] 5 = 5 ∨ ∃ z : Fin 6, (⇑h)^[15] z ≠ z ∧ ∀ k : Fin 6, (⇑h)^[k.val] 5 ≠ z

instance (h : Perm (Fin 6)) : Decidable (condE h) := by unfold condE; infer_instance
instance (h : Perm (Fin 6)) : Decidable (condP h) := by unfold condP; infer_instance

/-- The 132 ordered pairs of distinct gadget members, checked by the kernel. -/
theorem gad_check : ∀ i j : Fin 12, i ≠ j →
    condE ((gad i)⁻¹ * gad j) ∧ condP ((gad i)⁻¹ * gad j) := by
  decide +kernel

lemma minimalPeriod_le_six (h : Perm (Fin 6)) (x : Fin 6) : minimalPeriod (⇑h) x ≤ 6 := by
  simpa using minimalPeriod_le_card (f := ⇑h) (x := x)

lemma even_of_iter (h : Perm (Fin 6)) (x : Fin 6) (hx : (⇑h)^[15] x ≠ x) :
    Even (minimalPeriod (⇑h) x) := by
  have h1 := minimalPeriod_perm_pos h x
  have h2 := minimalPeriod_le_six h x
  have h3 : ¬ minimalPeriod (⇑h) x ∣ 15 := fun hd => hx (isPeriodicPt_iff_minimalPeriod_dvd.2 hd)
  generalize minimalPeriod (⇑h) x = P at *
  interval_cases P <;> first | decide | exact absurd (by norm_num) h3

lemma odd_of_iter (h : Perm (Fin 6)) (x : Fin 6) (hx : (⇑h)^[15] x = x) :
    Odd (minimalPeriod (⇑h) x) :=
  Odd.of_dvd_nat (by decide) (isPeriodicPt_iff_minimalPeriod_dvd.1 hx)

lemma not_sameCycle_of_iter (h : Perm (Fin 6)) (s z : Fin 6)
    (hk : ∀ k : Fin 6, (⇑h)^[k.val] s ≠ z) : ¬ h.SameCycle s z := by
  intro hsc
  obtain ⟨i, -, hi⟩ := hsc.exists_pow_eq'
  have hP := minimalPeriod_perm_pos h s
  have hP6 := minimalPeriod_le_six h s
  apply hk ⟨i % minimalPeriod (⇑h) s, by have := Nat.mod_lt i hP; omega⟩
  rw [iterate_mod_minimalPeriod_eq, Perm.iterate_eq_pow, hi]

lemma eci_of_condE (h : Perm (Fin 6)) (hc : condE h) : ∃ x, Even (minimalPeriod (⇑h) x) := by
  obtain ⟨x, hx⟩ := hc
  exact ⟨x, even_of_iter h x hx⟩

lemma PS_of_condP (h : Perm (Fin 6)) (hc : condP h) : PS h 5 := by
  rcases hc with hc | ⟨z, hz, hk⟩
  · exact Or.inl (odd_of_iter h 5 hc)
  · exact Or.inr ⟨z, even_of_iter h z hz, not_sameCycle_of_iter h 5 z hk⟩

/-- `Fin 6` as the first six points of `Fin 13`. -/
def f6 : Fin 6 ≃ {b : Fin 13 // b.val < 6} where
  toFun x := ⟨⟨x.val, by omega⟩, x.2⟩
  invFun b := ⟨b.1.val, b.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- **Lower bound `M(13) ≥ 1536`.** `S₁₃` has an ECI family of size `1536 = 12 · 2^7`. -/
theorem M13_ge_1536 : ∃ F : Finset (Perm (Fin 13)), IsECI F ∧ F.card = 1536 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set X : Finset (Fin 13) := Finset.univ.filter (fun x => x.val < 6)
  set Z : Finset (Fin 13) := Finset.univ.filter (fun x => 5 ≤ x.val)
  have hZ : Fintype.card Z = 2 ^ 3 := by rw [Fintype.card_coe]; rfl
  have hXZ : ∀ x ∈ X, x ∈ Z → x = 5 := by
    intro x hx hz
    simp only [X, Z, Finset.mem_filter, Finset.mem_univ, true_and] at hx hz
    ext; simp; omega
  -- the gadget factor
  set e : Fin 12 → Perm (Fin 13) := fun i => (gad i).extendDomain f6
  have he : ∀ i j, (e i)⁻¹ * e j = ((gad i)⁻¹ * gad j).extendDomain f6 := by
    intro i j; simp only [e, Perm.extendDomain_inv, Perm.extendDomain_mul]
  have hinj : Function.Injective e := by
    intro i j hij
    by_contra hne
    obtain ⟨x, hx⟩ := (gad_check i j hne).1
    have h1 : (gad i)⁻¹ * gad j = 1 := by
      rw [← Perm.extendDomain_eq_one_iff (f := f6), ← he, hij, inv_mul_cancel]
    rw [h1] at hx
    exact hx (by simp)
  set A := Finset.univ.image e
  have hAc : A.card = 12 := by
    rw [Finset.card_image_of_injective _ hinj]; rfl
  have hs : ((f6 5 : {b : Fin 13 // b.val < 6}) : Fin 13) = 5 := rfl
  have hAE : IsECI A := by
    intro a ha b hb hab
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hb
    have hij : i ≠ j := fun h => hab (by rw [h])
    obtain ⟨x, hx⟩ := eci_of_condE _ (gad_check i j hij).1
    exact ⟨f6 x, by rw [he, minimalPeriod_extendDomain]; exact hx⟩
  have hAP : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → PS (a⁻¹ * b) 5 := by
    intro a ha b hb hab
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hb
    have hij : i ≠ j := fun h => hab (by rw [h])
    rw [he, ← hs]
    exact PS_extendDomain f6 _ 5 (PS_of_condP _ (gad_check i j hij).2)
  have hAX : ∀ a ∈ A, SuppIn a X := by
    intro a ha x hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ha
    apply Perm.extendDomain_apply_not_subtype
    simpa [X] using hx
  -- the Sylow factor on `Z`
  obtain ⟨PQ⟩ := (inferInstance : Nonempty (Sylow 2 (Perm Z)))
  have : Fintype PQ := Fintype.ofFinite _
  set φQ : PQ →* Perm (Fin 13) := Perm.ofSubtype.comp (PQ : Subgroup (Perm Z)).subtype
  have hφQ : Function.Injective φQ := Perm.ofSubtype_injective.comp Subtype.val_injective
  obtain ⟨hQE, hQc⟩ := family_of_two_group (2 ^ 3 - 1) (card_sylow_perm 3 hZ PQ) φQ hφQ
  obtain ⟨hE, hc⟩ := product_gen X Z 5 hXZ A (Finset.univ.image φQ) hAE hAP hAX hQE
    (by
      intro g hg
      obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hg
      exact suppIn_ofSubtype Z _)
  refine ⟨_, hE, ?_⟩
  rw [hc, hAc, hQc]
  norm_num

end ECI
