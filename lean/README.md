# Lean formalisation of `../article/further-comments.org`

Lean 4 / Mathlib. Done 2026-11-26 on jts-mex, at Jan's request, in five steps ("formalise
Proposition 2 and the identity (a) = (b)", "try Lemma 3 next", "do formula (5) next", "do the
difference formula (4) next, then attempt Lemma 4", "do the rest!"). About 2800 lines.

**Toolchain (since 2026-11-27):** Lean `v4.35.0-rc2`, Mathlib pinned in `lakefile.toml` to the
tag `v4.35.0-rc2` (commit `065356127b1dc0016f66b7283ce0ce2c4055aa55`, whose own `lean-toolchain`
is the same). Every `.lean` file uses the module system. Build:
`~/.elan/bin/lake exe cache get` once, then `~/.elan/bin/lake build` (the library, `Challenge`
and `Solution`), and `~/.elan/bin/lake build YoungNative` for the second library.

## The statement file: `Challenge.lean`, `Solution.lean`, `comparator.json`

Added 2026-11-27 for the Palomar registry; the port is described in
`status/2026-11-27-palomar-port.md`.

- `Challenge.lean` imports Mathlib only. In the namespace `FurtherComments` it repeats the
  definitions that the statements need, verbatim, and states seven theorems with `sorry`:
  `theorem_one` (`average_asymp`), `formula_two_eq_three` (`Ba_succ_eq_Bb`), `proposition_two`
  (`Ba_two`), `proposition_two_growth` (`Gconst_two_columns`), `proposition_five`
  (`ppExact_asymp`), `corollary_six` (`azam_richmond`), `count_one_row`
  (`ppExact_one_eq_card_partition`). These are the only `sorry` in the directory.
- `Solution.lean` imports the library and not `Challenge`. It declares the same definitions,
  proves each equal to the library's by `rfl`, and proves the seven theorems.
- `comparator.json` names the seven theorems and the three standard axioms. To run the
  comparison (needs `bwrap`; `lake`, `lean` on the `PATH`), follow Palomar's
  `scripts/verify-comparator.sh`; in short `lake comparator --config <file>`, where the file is
  `comparator.json` with the toolchain's `nanoda_bin` and `con-ron` added as `external_kernels`.
- `~/.elan/bin/lake env lean CheckStatements.lean` checks that the statements and definitions of
  `Solution.lean` are the library's with only the namespace changed.

## What is proved

| Manuscript | Lean | File |
|---|---|---|
| Theorem 1, first part: A = G n^((m−1)k) (1 + O(1/n)) | `average_asymp` | `Asymptotics.lean` |
| Theorem 1, formula (2) = formula (3) | `Ba_succ_eq_Bb` | `Bijection.lean` |
| Proposition 2: B⁽ᵐ⁾₂ = C(2m, m)/4ᵐ | `Ba_two` | `TwoColumns.lean` |
| Proposition 2, second formula: G⁽ᵐ⁾₂ = 2 C(2m, m)/(4ᵐ (2m−1)!) | `Gconst_two_columns` | `TwoColumnsG.lean` |
| Lemma 3: Stanley's formula for the rectangle | `stanley_rectangle` | `Stanley.lean` |
| Formula (4): exactly k parts as a difference | `ppExact_add_ppCount` | `Exact.lean` |
| Lemma 4: coefficients of xᵉ/∏(1 − x^(a_t)) | `coeff_asymp` | `Coeff.lean` |
| Formula (5): generating function by first-row sum | `ppCount_series` | `FirstRow.lean` |
| Proposition 5: C = B n^(mk−1)/(mk−1)! + O(n^(mk−2)) | `ppExact_asymp` | `Asymptotics.lean` |
| Corollary 6: Azam–Richmond's Theorem 3 with error term | `azam_richmond`, `Ba_two_rows` | `AzamRichmond.lean` |
| c_{k,n} is the number of partitions of n with k parts | `ppExact_one_eq_card_partition` | `Partitions.lean` |

| Example: B⁽³⁾₂ = 5/16 (both formulas), G⁽³⁾₂ = 1/192 | `example_Ba`, `example_Bb`, `example_G` | `Example.lean` |

All in the namespace `YoungMultichains`. Every theorem (178 of them) depends only on `propext`,
`Classical.choice`, `Quot.sound`: run `~/.elan/bin/lake env lean CheckAxioms.lean` after a
build (since 2026-11-27 it also covers `Solution.lean` and reports 256 constants, 195 of them
theorems: 178 of the library and 17 of `Solution.lean`). No `sorry`, `admit`, `native_decide`, `axiom` or `unsafe` anywhere in this library.

## The second library, `YoungNative`: the example's enumerations, by compiled code

Added 2026-11-27 on Jan's decision ("option 1, use native_decide in a separate library").
Kernel evaluation was tried first: the five tableaux take 3 min 49 s and much memory, and the
count 45 did not finish under a 16 GB cap. `YoungNative` imports the main library and is never
imported by it; it is not a default target. Build: `~/.elan/bin/lake build YoungNative`. Its
theorems trust the Lean compiler in addition to the kernel; the manuscript marks them with an
orange disc.

| Example of the manuscript | Lean (`YoungNative/Example.lean`) |
|---|---|
| C⁽³⁾₂,₄ = 45 = 25 + 20 | `count_four`, `triples_31`, `triples_22`, `count_four_split` |
| The tableaux of shape (2³) are the five listed | `syt_three_two`, `table_nodup` |
| Table 2, one row each: a₁…a₆, D(T), weight, T′, s | `row₁` … `row₅` |
| Tableaux of shape (2²); a₁…a₄, S(T′) and the contributions 7/16, 3/16 | `syt_two_two`, `adm₁`, `adm₂` |
| ∑ C̃ xⁿ = (1 + 2x + 4x² + 2x³ + x⁴)/((1 − x)⁶(1 + x)⁵) | `series_tilde` |
| ∑ C xⁿ, numerator x²(6 + 8x + x² − 6x³ − 2x⁴ + 2x⁵ + x⁶) | `series_exact` |

The two series are identities of formal power series, deduced from `ppCount_series` and
`ppExact_add_ppCount`; only the list of tableaux and their data are compiled. Both are stated
multiplied by the denominator. `~/.elan/bin/lake env lean CheckAxiomsNative.lean` lists every
theorem of this library as standard or compiled and fails loudly if a theorem of the main
library is compiled (2026-11-27: main 178, native 25, none bad). Not formalised: c₂,ₙ = ⌊n/2⌋ and
the numerical ratios at the end of the example. Handover: `status/2026-11-27-native-example.md`.

## What the formal statements say, and what they do not

- **Counts.** `ppCount m k n` is the number of plane partitions on the rectangle with m rows of
  length k whose first row has sum n (the paper's C̃); `ppExact m k n` adds that the first row
  has no zero (the paper's C). The average is `ppExact m k n / ppExact 1 k n`.
- **Asymptotic statements** are `IsBigO` at infinity: for Theorem 1,
  average − `Gconst m k` · n^((m−1)k) = O(n^((m−1)k − 1)). They are stated for m + 1 rows and
  k + 1 columns, so no side conditions.
- **Not formalised: that a plane partition with m rows is a multichain λ ⊇ μ¹ ⊇ ⋯ ⊇ μᵐ⁻¹ in
  Young's lattice.** The paper takes this as the definition (rows of the array), and nothing
  here relates `ppExact` to Mathlib's `YoungDiagram`. For m = 2 this is the statement that the
  count is ∑_λ #[∅, λ]. Only the one-row case is tied to Mathlib (`Nat.Partition`).
- **Not formalised:** Remark 7 (at most k parts; `ppCount_asymp` in `Asymptotics.lean` is its content for the
  numerator), and the first proofs of Proposition 2 and Lemma 4 (see below).

## How it was done

- For each step the coordinating session wrote the definitions and statements first and tested
  them by evaluation where they are computable (the constants against the paper's table and
  Azam–Richmond's G₃ = 49/6480; the counts against brute force; `desc` against Table 2). Each
  skeleton was committed before any proof (5b78f02e, c4ede921, 43009a51, 391bec2d, de4284ba).
- One fresh agent per file proved it. Each file was then checked by the coordinating session:
  full rebuild, scan for forbidden tokens, diff against the skeleton (only `sorry` lines may
  disappear), `#print axioms`.
- `status/*.md` are the agents' handovers: route, declaration lists, and what the printed
  proofs leave implicit.

## Routes, compared with the manuscript

- `Ba_succ_eq_Bb`: the printed bijection T ↔ (T′, s), with closed counting formulas for both
  maps. It had to supply the injectivity of the reconstructed tableau.
- `Ba_two`: **not** the printed Dyck-path proof. A recursion on ballot words (`G_succ`), a closed
  form (`G_eq`) and a bijection between tableaux and words. Printed as a second proof.
- `stanley_rectangle`: the printed combinatorics (sort by value, ties row by row), but no
  geometric series: the indicator series of the arrays compatible with a tableau is multiplied
  by the factors 1 − u_t one at a time (`F_peel`).
- `ppCount_series`: through `stanley_rectangle`, with a coefficientwise partial evaluation
  `spec`. Setting variables to 1 is not a ring homomorphism of power series; the manuscript's
  justification of that step was rewritten after this.
- `ppExact_add_ppCount`: the printed argument. Needs at least one row.
- `coeff_asymp`: **not** the printed partial-fractions proof. Two-sided bounds
  n^s/(s! P) ≤ c(n) ≤ (n + S)^s/(s! P) by induction over the factors. Printed as a second proof.
- `ppExact_asymp`, `average_asymp`: the printed assembly. Details the text passes over: the
  case of zero columns in the subtracted term; only the denominator's leading constant needs to
  be positive; the division needs an eventual lower bound on the denominator.
- `azam_richmond`: `average_asymp` for two rows, plus uniqueness of the one-row tableau and the
  reversal s ↦ λ.

## Conventions

0-based throughout: cells are `Fin m × Fin k`, row 0 is the first row, a tableau is a function to
`Fin (m * k)`, and the entry `t` stands for the paper's `t + 1`. `Bb m k` is formula (3) for
m + 1 rows.
