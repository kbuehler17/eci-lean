import ECI.Parity
import ECI.Cycle

/-!
# The product lemma

Let `X, Z` be sets of points with `X ∩ Z = {s}`. If `A` is an ECI family of even permutations
supported in `X` and `Q` is an ECI family supported in `Z`, then `A Q = {α q}` is ECI and has
`|A| |Q|` members.
-/

open Equiv Function Finset

set_option linter.unusedSectionVars false

namespace ECI

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- If `g` agrees with `f` along the `f`-orbit of `z`, the cycle lengths at `z` agree. -/
lemma minimalPeriod_eq_of_agree (f g : Perm ι) (z : ι)
    (hag : ∀ k : ℕ, g ((f ^ k) z) = f ((f ^ k) z)) :
    minimalPeriod (⇑g) z = minimalPeriod (⇑f) z := by
  have hit : ∀ k : ℕ, (g ^ k) z = (f ^ k) z := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ', Perm.mul_apply, ih, hag, pow_succ', Perm.mul_apply]
  rw [minimalPeriod_eq_minimalPeriod_iff]
  intro k
  simp only [IsPeriodicPt, IsFixedPt, Perm.iterate_eq_pow, hit]

lemma minimalPeriod_cycleOf (h : Perm ι) (s : ι) :
    minimalPeriod (⇑(h.cycleOf s)) s = minimalPeriod (⇑h) s := by
  rw [minimalPeriod_eq_minimalPeriod_iff]
  intro k
  simp only [IsPeriodicPt, IsFixedPt, Perm.iterate_eq_pow, Perm.cycleOf_pow_apply_self]

lemma minimalPeriod_of_sameCycle (h : Perm ι) {s x : ι} (hx : h.SameCycle s x) :
    minimalPeriod (⇑h) x = minimalPeriod (⇑h) s := by
  obtain ⟨i, -, rfl⟩ := hx.exists_pow_eq'
  rw [← Perm.iterate_eq_pow]
  exact minimalPeriod_apply_iterate
    (minimalPeriod_pos_iff_mem_periodicPts.1 (minimalPeriod_perm_pos h s)) i

lemma apply_ne_of_even {h : Perm ι} {x : ι} (hx : Even (minimalPeriod (⇑h) x)) : h x ≠ x := by
  intro hfix
  have : minimalPeriod (⇑h) x = 1 := minimalPeriod_eq_one_iff_isFixedPt.2 hfix
  rw [this] at hx
  exact absurd hx (by decide)

/-- An even permutation with an even cycle has an even cycle avoiding the cycle of any given
point `s`. -/
lemma exists_even_avoiding (h : Perm ι) (hsign : Perm.sign h = 1)
    (hx : ∃ x, Even (minimalPeriod (⇑h) x)) (s : ι) :
    ∃ z, Even (minimalPeriod (⇑h) z) ∧ ¬ h.SameCycle s z := by
  obtain ⟨x, hx⟩ := hx
  by_cases hsx : h.SameCycle s x
  swap
  · exact ⟨x, hx, hsx⟩
  -- the cycle through `s` is even
  have hs : Even (minimalPeriod (⇑h) s) := by rwa [← minimalPeriod_of_sameCycle h hsx]
  set c := h.cycleOf s
  have hcyc : c.IsCycle := Perm.isCycle_cycleOf h (apply_ne_of_even hs)
  have hcs : Even (minimalPeriod (⇑c) s) := by rwa [minimalPeriod_cycleOf]
  have hord : Even (orderOf c) := by
    refine (even_iff_two_dvd.1 hcs).trans ?_ |> even_iff_two_dvd.2
    rw [← isPeriodicPt_iff_minimalPeriod_dvd]
    simp [IsPeriodicPt, IsFixedPt, Perm.iterate_eq_pow, pow_orderOf_eq_one]
  have hsc : Perm.sign c = -1 := by
    rw [hcyc.sign, ← hcyc.orderOf, hord.neg_one_pow]
  set h2 := c⁻¹ * h
  have hs2 : Perm.sign h2 = -1 := by
    rw [map_mul, map_inv, hsc, hsign]; decide
  obtain ⟨y, hy⟩ := exists_even_of_sign h2 hs2
  -- off the cycle of `s`, `h2` agrees with `h`
  have hoff : ∀ w, ¬ h.SameCycle s w → h2 w = h w := by
    intro w hw
    have hw' : ¬ h.SameCycle s (h w) := by rwa [Perm.sameCycle_apply_right]
    have : c (h w) = h w := by rw [Perm.cycleOf_apply]; simp [hw']
    simp only [h2, Perm.mul_apply]
    rw [Perm.inv_eq_iff_eq, this]
  have hyoff : ¬ h.SameCycle s y := by
    intro hsy
    have : h2 y = y := by
      simp only [h2, Perm.mul_apply]
      rw [Perm.inv_eq_iff_eq, hsy.cycleOf_apply]
    exact apply_ne_of_even hy this
  refine ⟨y, ?_, hyoff⟩
  have hagree : minimalPeriod (⇑h2) y = minimalPeriod (⇑h) y :=
    minimalPeriod_eq_of_agree h h2 y fun k =>
      hoff _ (by rwa [Perm.sameCycle_pow_right])
  rwa [← hagree]

/-- `g` fixes every point outside `X`. -/
def SuppIn (g : Perm ι) (X : Finset ι) : Prop := ∀ x, x ∉ X → g x = x

lemma SuppIn.inv {g : Perm ι} {X : Finset ι} (hg : SuppIn g X) : SuppIn g⁻¹ X := by
  intro x hx
  rw [Perm.inv_eq_iff_eq, hg x hx]

lemma SuppIn.mul {g g' : Perm ι} {X : Finset ι} (hg : SuppIn g X) (hg' : SuppIn g' X) :
    SuppIn (g * g') X := by
  intro x hx
  rw [Perm.mul_apply, hg' x hx, hg x hx]

/-- A permutation supported in `X` and in `Z`, with `X ∩ Z ⊆ {s}`, is the identity. -/
lemma eq_one_of_suppIn {g : Perm ι} {X Z : Finset ι} {s : ι} (hXZ : ∀ x ∈ X, x ∈ Z → x = s)
    (hX : SuppIn g X) (hZ : SuppIn g Z) : g = 1 := by
  have hfix : ∀ w, w ≠ s → g w = w := by
    intro w hw
    by_cases hwX : w ∈ X
    · exact hZ w fun hwZ => hw (hXZ w hwX hwZ)
    · exact hX w hwX
  ext w
  by_cases hw : w = s
  · subst hw
    by_contra hne
    have := hfix (g w) hne
    exact hne (g.injective this)
  · simpa using hfix w hw

/-- **Product lemma.** -/
theorem product (X Z : Finset ι) (s : ι) (hXZ : ∀ x ∈ X, x ∈ Z → x = s)
    (A Q : Finset (Perm ι)) (hA : IsECI A) (hAs : ∀ a ∈ A, Perm.sign a = 1)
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
    -- `a⁻¹ b` is conjugate to `h r`
    set hh := α1⁻¹ * α2
    set r := q2 * q1⁻¹
    have hconj : (α1 * q1)⁻¹ * (α2 * q2) = q1⁻¹ * (hh * r) * q1⁻¹⁻¹ := by
      simp only [hh, r]; group
    rw [hconj]
    apply exists_even_conj
    have hhsign : Perm.sign hh = 1 := by
      simp only [hh, map_mul, map_inv, hAs α1 hα1, hAs α2 hα2]; decide
    have hhX : SuppIn hh X := (hAX α1 hα1).inv.mul (hAX α2 hα2)
    have hrZ : SuppIn r Z := (hQZ q2 hq2).mul (hQZ q1 hq1).inv
    obtain ⟨z, hz, hzs⟩ := exists_even_avoiding hh hhsign (hA α1 hα1 α2 hα2 hα) s
    refine ⟨z, ?_⟩
    have hag : ∀ k : ℕ, (hh * r) ((hh ^ k) z) = hh ((hh ^ k) z) := by
      intro k
      set w := (hh ^ k) z
      have hwz : ¬ hh.SameCycle s w := by rwa [Perm.sameCycle_pow_right]
      have hws : w ≠ s := fun h => hwz (h ▸ Perm.SameCycle.refl _ _)
      have hwmoved : hh w ≠ w := by
        apply apply_ne_of_even
        rwa [show w = (⇑hh)^[k] z from (Perm.iterate_eq_pow hh k ▸ rfl),
          minimalPeriod_apply_iterate
            (minimalPeriod_pos_iff_mem_periodicPts.1 (minimalPeriod_perm_pos hh z))]
      have hwX : w ∈ X := by
        by_contra hwX; exact hwmoved (hhX w hwX)
      have hwZ : w ∉ Z := fun hwZ => hws (hXZ w hwX hwZ)
      rw [Perm.mul_apply, hrZ w hwZ]
    rwa [minimalPeriod_eq_of_agree hh (hh * r) z hag]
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

end ECI
