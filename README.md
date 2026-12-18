# Even-cycle-intersecting families of permutations (Lean 4)

A family `F ⊆ Sₙ` is *even-cycle-intersecting* (ECI) if `a⁻¹b` has a cycle of even length for all
distinct `a, b ∈ F`. Let `M(n)` be the largest size of an ECI family in `Sₙ`. Lindzey
(arXiv:2601.12613) proved `M(n) ≤ 2^(n-1)`, with equality when `n` is a power of 2.

Version 9 of the accompanying note (`eci-v9.pdf`, Zenodo) proves `M(n) ≤ 2^(n-2)` for every `n ≥ 3`
that is not a power of 2 (formalised here as `ECI.thmA`) and
`M(2m) ≥ 2^m M(m)` (formalised here). Together these give 26 of the 32 values `M(1), …, M(32)`.

This repository formally proves, in Lean 4 with Mathlib:

- **Theorem 1 of the note (v9).** `M(n) ≤ 2^(n-2)` for every `n ≥ 3` that is not a power of 2
  (`ECI.thmA`, `ThmA.lean`).
- **Odd degree.** `M(n) ≤ 2^(n-2)` for every odd `n ≥ 3`.
- **Exact values.** `M(n) = 2^(n-2)` for every odd `n` such that `n + 1 = 2^i + 2^j` (`i, j ≥ 1`),
  for example `n = 11, 15, 19, 23, 31`; `M(n) = 2^(n-1)` for `n` a power of 2; and `M(6) = 16`
  (kernel-checked search, `ECI.M6_eq_16`).
- **Doubling (v9).** `M(2m) ≥ 2^m M(m)` (`ECI.doubling`), giving the lower bounds `2^(n-2)` at
  `n = 10, 12, 14, 18, 20, 22, 24, 28, 30` and `M(26) ≥ 3·2^22` (`ECI.M10_ge_256`, …, `ECI.M30_ge`).
- **Properly ECI and reversing families.** `|F| ≤ 2^(n-2)` for every `n ≥ 3` when every quotient has
  an even cycle shorter than `n`; in particular for reversing families.
- **Equality in Lindzey's bound.** `M(n) = 2^(n-1)` is attained only when `n` is a power of 2.
- **Lindzey's bound** `M(n) ≤ 2^(n-1)`, the **parity reduction** `M(n) = 2 M_A(n)` and the
  **product lemma** `M(a+b-1) ≥ ½ M(a) M(b)`.
- **A generalised product lemma**, `M(n) ≥ 12 M(n-5)` (so `M(13) ≥ 1536`, `M(21) ≥ 3·2^17`) and
  `M(n) ≥ 20 M(n-6)`.
- Extremal ECI families in `S₅` (8 members) and `S₆` (16 members) that are not double-translates
  `σQτ` of any subgroup `Q`.
- Two even-degree bounds now superseded by the note's Theorem 1 (`M(n) ≤ 2^(n-1) - 2` and
  `≤ 2^(n-1) - 4`). `ECI/Table.lean` records the v9 draft table before Theorem 1 and doubling; the
  note's Table 1 is current.

The v8 source is at tag v8 of this repository; the v7 source is unchanged in the v7 repository at tag
v1.0 (<https://github.com/kbuehler17/eci-odd-lean/tree/v1.0>). Preprints: v7
<https://doi.org/10.5281/zenodo.25304727>, v8 <https://doi.org/10.5281/zenodo.25330514>.

Axiom checks: `lake env lean AxCheck.lean` and the other `Ax*.lean` files; their outputs are in
`AXIOMS-*.txt`. `checks/` holds the explicit families (including the 4096-member family in `S₁₄`,
`n14_4096.txt`) and the scripts, including `cliff.py`, the computation check of Theorem 1.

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
| `S₆` family, not a double-translate | `ECI.S6_eci`, `ECI.S6_not_double_translate` | `S6.lean` |
| Theorem 1: `M(n) ≤ 2^(n-2)`, `n ≥ 3` not a power of 2 | `ECI.thmA` | `ThmA.lean` |
| Doubling `M(2m) ≥ 2^m M(m)`; lower bounds `n = 10, …, 30` | `ECI.doubling`, `ECI.M10_ge_256`, …, `ECI.M30_ge` | `Doubling.lean` |
| `M(6) = 16` (kernel-checked search) | `ECI.M6_eq_16` | `M6Exact.lean` |
| `M(n) ≥ 20 M(n-6)` | `ECI.gadget20` | `Gadget7.lean` |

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
| `gclq.c` | `cc -O2 -o gclq checks/gclq.c && ./gclq 7` | Exact `g(n)` of the generalised product lemma: `g(4..7) = 4, 8, 12, 20` |
| `s6_16_lean.py` | `python3 checks/s6_16_lean.py` | The `S₆` family of `S6.lean`: ECI, 16 members, not a double-translate |
| `stab_w32.py` | `python3 checks/stab_w32.py w32.txt` | Two-sided stabiliser of a family in `S₇` (run on the list of 32 from Wilms's repository) |

Listed families (one-line notation on `{0, …, n-1}`): `s5_family.txt` (8, the `S₅` family above),
`n11_512.txt`, `n13_1536.txt`, `n15_8192.txt`, and `gadget6_12.txt` (the 12 permutations on 6 points
used for `M(n) ≥ 12 M(n-5)`), `gadget7_20.txt` (the 20 on 7 points for `M(n) ≥ 20 M(n-6)`) and
`n14_4096.txt`. For the `S₇` family of 32, take the list from Alexander Wilms's
repository (https://github.com/8xp4jtb47i5h/eventown7-lean) and run `check_family.py` on it.

## Notes on the source

- Two docstrings use older paths: `ext/gad6_12.txt` (`Gadget.lean`) is `checks/gadget6_12.txt`, and
  `g7/g7_20.txt` (`Gadget7.lean`) is `checks/gadget7_20.txt`.
- The header of `Table.lean` says the upper bound `M(6) ≤ 16` is not formal. It is: `ECI.M6_eq_16`.
- Axiom outputs: `AXIOMS-Check.txt` (`AxCheck.lean`), `AXIOMS-M6.txt` (`AxM6.lean`) and one
  `AXIOMS-*.txt` per other `Ax*.lean` file.

## Authors

Kevin Buehler (GitHub: Kbuehler17), with AI assistance. An AI mathematics assistant found the proofs
and wrote this formalisation under the author's direction. The author is responsible for the
content.
