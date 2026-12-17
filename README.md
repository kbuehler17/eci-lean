# Even-cycle-intersecting families of permutations (Lean 4)

A family `F ⊆ Sₙ` is *even-cycle-intersecting* (ECI) if `a⁻¹b` has a cycle of even length for all
distinct `a, b ∈ F`. Let `M(n)` be the largest size of an ECI family in `Sₙ`. Lindzey
(arXiv:2601.12613) proved `M(n) ≤ 2^(n-1)`, with equality when `n` is a power of 2.

This repository formally proves, in Lean 4 with Mathlib:

- **Odd degree.** `M(n) ≤ 2^(n-2)` for every odd `n ≥ 3`.
- **Exact values.** `M(n) = 2^(n-2)` for every odd `n` such that `n + 1 = 2^i + 2^j` (`i, j ≥ 1`),
  for example `n = 11, 15, 19, 23, 31`; and `M(n) = 2^(n-1)` for `n` a power of 2.
- **Properly ECI and reversing families.** `|F| ≤ 2^(n-2)` for every `n ≥ 3` when every quotient has
  an even cycle shorter than `n`; in particular for reversing families.
- **Equality in Lindzey's bound.** `M(n) = 2^(n-1)` is attained only when `n` is a power of 2, so
  `M(n) ≤ 2^(n-1) - 2` otherwise (for example `M(10) ≤ 510`, `M(12) ≤ 2046`, `M(14) ≤ 8190`).
- **Lindzey's bound** `M(n) ≤ 2^(n-1)`, the **parity reduction** `M(n) = 2 M_A(n)` and the
  **product lemma** `M(a+b-1) ≥ ½ M(a) M(b)`.
- **A generalised product lemma** and `M(n) ≥ 12 M(n-5)`, giving `M(13) ≥ 1536`,
  `M(21) ≥ 3·2^17` and `M(29) ≥ 3·2^24`.
- An extremal ECI family in `S₅` that is not a double-translate `σQτ` of any subgroup `Q`.

The accompanying note (`eci-v8.pdf`, Zenodo) gives the paper proofs.

The v7 source is unchanged in the v7 repository at tag v1.0 (<https://github.com/kbuehler17/eci-odd-lean/tree/v1.0>). The v7 preprint is at <https://doi.org/10.5281/zenodo.25304727>.

```lean
def IsECI (F : Finset (Perm ι)) : Prop :=
  ∀ a ∈ F, ∀ b ∈ F, a ≠ b → ∃ x, Even (minimalPeriod (⇑(a⁻¹ * b)) x)

theorem ECI.eci_odd (n : ℕ) (hodd : Odd n) (h3 : 3 ≤ n) (F : Finset (Perm (Fin n)))
    (hF : ∀ a ∈ F, ∀ b ∈ F, a ≠ b → ∃ x, Even (minimalPeriod (⇑(a⁻¹ * b)) x)) :
    F.card ≤ 2 ^ (n - 2)

theorem ECI.exact_two_pow (i j n : ℕ) (hi : 1 ≤ i) (hj : 1 ≤ j) (hn : n + 1 = 2 ^ i + 2 ^ j) :
    (∃ F : Finset (Perm (Fin n)), IsECI F ∧ F.card = 2 ^ (n - 2)) ∧
    ∀ F : Finset (Perm (Fin n)), IsECI F → F.card ≤ 2 ^ (n - 2)
```

`minimalPeriod σ x` is the length of the cycle of `σ` through `x`.

## Build

Requires [elan](https://github.com/leanprover/elan). The toolchain is `leanprover/lean4:v4.37.0-rc2`,
and Mathlib is pinned at commit `0c200c9b54fe785fbaeea52be8f47c60245788bc`.

```
lake exe cache get      # download prebuilt Mathlib
lake build
lake env lean AxCheck.lean
```

Expected axiom output for every result: `[propext, Classical.choice, Quot.sound]`. There is no
`sorry` and no `native_decide`. Small explicit families are checked with `decide +kernel`.

## Main results

| Result | Lean name | File |
|---|---|---|
| `M(n) ≤ 2^(n-2)`, odd `n ≥ 3` | `ECI.eci_odd` | `Main.lean` |
| Properly ECI / reversing, all `n ≥ 3` | `ECI.proper_eci`, `ECI.reversing` | `Main.lean` |
| Lindzey's bound `M(n) ≤ 2^(n-1)` | `ECI.lindzey` | `Lindzey.lean` |
| `M(n) = 2 M_A(n)` | `ECI.double`, `ECI.halve` | `Parity.lean` |
| Equality in Lindzey's bound only at powers of 2; `M(n) ≤ 2^(n-1) - 2` otherwise | `ECI.lindzey_eq_regular`, `ECI.lindzey_lt`, `ECI.le_two_pow_sub_two` | `Equality.lean` |
| `M(10) ≤ 510`, `M(12) ≤ 2046`, `M(14) ≤ 8190` | `ECI.M10_le`, `ECI.M12_le`, `ECI.M14_le` | `Equality.lean` |
| Product lemma | `ECI.product`, `ECI.product_ineq` | `Product.lean`, `Bounds.lean` |
| Exact values | `ECI.exact_two_pow`, `ECI.exact_pow_two`, `ECI.M11`, `ECI.M15` | `Sylow.lean` |
| Generalised product lemma | `ECI.product_gen` | `Gadget.lean` |
| `M(13) ≥ 1536` | `ECI.M13_ge_1536` | `Gadget.lean` |
| `M(n) ≥ 12 M(n-5)`; `n = 21, 29` | `ECI.gadget12`, `ECI.M21_ge`, `ECI.M29_ge` | `Bounds.lean` |
| `S₅` family, not a double-translate | `ECI.S5_eci`, `ECI.S5_not_double_translate` | `S5.lean` |

Supporting files: `CauchyBinet.lean`, `Minors.lean`, `PermMat.lean`, `Cycle.lean`, `Diag.lean`,
`Gram.lean` (the determinant and Gram machinery behind the upper bounds).

## Supporting computations (`checks/`)

These are not part of the formal proofs; the note reports their results and they can be rerun.

| File | Run | Checks |
|---|---|---|
| `hooks.py` | `python3 checks/hooks.py` | `Ψ(1) = 2^(n-2)` and `Ψ = 0` on every class with an even cycle, odd `n ≤ 15` (exact, Murnaghan–Nakayama) |
| `delsarte.py` | `python3 checks/delsarte.py 7` | Delsarte LP bound and exact rational dual certificate (needs `scipy`) |
| `eci.c` | `cc -O2 -o eci checks/eci.c && ./eci 6` | Exact maximum ECI family for small `n` (branch and bound) |
| `sat_check.py` | `python3 checks/sat_check.py 5 9` | Independent SAT check, `n ≤ 5` (needs `python-sat`) |
| `check_family.py` | `python3 checks/check_family.py checks/n13_1536.txt` | ECI property of a listed family (all ordered pairs) |

Listed families (one-line notation on `{0, …, n-1}`): `s5_family.txt` (8, the `S₅` family above),
`n11_512.txt`, `n13_1536.txt`, `n15_8192.txt`, and `gadget6_12.txt` (the 12 permutations on 6 points
used for `M(n) ≥ 12 M(n-5)`). For the `S₇` family of 32, take the list from Alexander Wilms's
repository (https://github.com/8xp4jtb47i5h/eventown7-lean) and run `check_family.py` on it.

## Authors

Kevin Buehler (GitHub: Kbuehler17), with AI assistance. An AI mathematics assistant found the proofs
and wrote this formalisation under the author's direction. The author is responsible for the
content.
