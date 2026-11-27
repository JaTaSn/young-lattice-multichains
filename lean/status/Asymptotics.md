# Status: `YoungMultichains/Asymptotics.lean` (`ppExact_asymp`, `average_asymp`)

2026-11-26 22:08, Claude Fable 5.2 (jts-mex).

**Finished. No `sorry`.** `~/.elan/bin/lake env lean YoungMultichains/Asymptotics.lean` exits 0
with no errors and no warnings. `Gconst` and the statements of `ppExact_asymp` and `average_asymp`
are unchanged: the only removed lines in `git diff` are the two `sorry`s. No other file was
touched. Everything is in the one file (295 lines); the only new file is the scratch copy
`scratch/AsymptoticsCopy.lean`.

Not done: no `lake build` was run (forbidden while the other agent works), so the `.olean` of
`Asymptotics` in `.lake` is still the one of the skeleton. `YoungMultichains.lean`,
`CheckAxioms.lean` and `README.md` were not updated.

## Axioms

```
$ ~/.elan/bin/lake env lean scratch/AsymptoticsCopy.lean
'YoungMultichains.ppExact_asymp' depends on axioms: [propext, Classical.choice, Quot.sound]
'YoungMultichains.average_asymp' depends on axioms: [propext, Classical.choice, Quot.sound]
'YoungMultichains.Ba_one_row' depends on axioms: [propext, Classical.choice, Quot.sound]
```

No `sorry`, `admit`, `native_decide`, `axiom`, `unsafe`, `implemented_by` (checked with `grep`).

## Route taken

The route of the task description, with N = (m+1)(k+1).

1. Tableau facts. A tableau is bijective (injective between finite types of equal size), so some
   cell has entry 0; by `rowZero_mem` it is in row 0. Hence every `firstRowCount T t ≥ 1`, and at
   `t = 0` it is exactly 1 (injectivity). These are the hypotheses of `coeff_asymp`.
2. `ppCount_asymp`: take the coefficient of x^n in `ppCount_series`, write the difference
   `ppCount − Ba · n^(N−1)/(N−1)!` as a finite sum over the tableaux of the differences of
   `coeff_asymp`, and add the estimates (`IsBigO.fun_sum`).
3. `ppCount_prev`: `ppCount (m+1) k n = O(n^(N−2))`. For k = 0 the count is 0 for n ≥ 1 (the
   empty row has sum 0). For k = k'+1, step 2 with k' columns, the main term being
   O(n^(N'−1)) with N' = (m+1)(k'+1) and N' − 1 ≤ N − 2, by `zpow_isBigO_of_le`.
4. `ppExact_asymp`: subtract, using `ppExact_add_ppCount`.
5. `Ba_one_row : Ba 1 n = 1 / n!`. A one-row tableau has entry j in column j (`oneRow_val`:
   a strictly monotone map `Fin n → Fin n` is the identity, from `StrictMono.le_apply` applied to
   the map and to its order dual), so there is exactly one tableau; its first-row counts are
   t + 1 (`oneRow_firstRowCount`, by bijectivity onto `Finset.Iic t`).
6. `div_asymp`, the division lemma on real sequences: if u(n) − α n^(q+d) = O(n^(q+d−1)) and
   v(n) − β n^q = O(n^(q−1)) with β > 0, then u(n)/v(n) − (α/β) n^d = O(n^(d−1)), integer
   exponents on the O side. Proof: eventually v(n) ≥ (β/2) n^q (explicit threshold
   n ≥ max(1, ⌈2C/β⌉)), hence 1/v = O(n^(−q)); and
   u/v − (α/β) n^d = β⁻¹ · (β(u − α n^(q+d)) − α(v − β n^q) n^d) · v⁻¹.
7. `average_asymp`: `div_asymp` with u = ppExact (m+1) (k+1), v = ppExact 1 (k+1), q = k,
   d = m(k+1), α = Ba (m+1) (k+1)/(N−1)!, β = 1/((k+1)! k!), using N − 1 = k + m(k+1).

## Declarations (all fully proved)

- `isSYT_bijective`, `firstRowCount_pos`, `firstRowCount_zero` -- step 1.
- `ppCount_asymp` -- step 2.
- `zpow_isBigO_of_le` -- n^a = O(n^b) for integers a ≤ b.
- `ppCount_prev` -- step 3.
- `ppExact_asymp` -- Proposition 5.
- `oneRow_val`, `oneRow_firstRowCount`, `Ba_one_row` -- step 5.
- `div_asymp` -- step 6.
- `average_asymp` -- Theorem 1, first part.

Remaining `sorry`: none.

## Where the formal proof needed more than the paper says

- Subtracted term. The estimate ppCount (m+1) k n = O(n^(N−2)) needs a case split the paper does
  not make: for one column less than one (k = 0 here, i.e. the paper's k = 1) formula (5) has an
  empty rectangle and Lemma 4 does not apply (there is no a_t = 1); the count is simply 0 for
  n ≥ 1. For more columns the exponent comparison is (m+1)k − 1 ≤ (m+1)(k+1) − 2, with slack m.
- Positivity. Only the denominator's leading constant has to be positive, and it is known
  exactly, 1/((k+1)! k!), from `Ba_one_row`. Positivity of `Ba (m+1) (k+1)` is never used: the
  statement holds whatever the numerator's leading constant is.
- `Ba 1 k = 1/k!` is used silently in the paper (the leading term of the partition count). It
  needs the uniqueness of the one-row tableau.
- Division. "(1 + O(1/n))" hides the lower bound v(n) ≥ (β/2) n^q for large n, which is what
  makes 1/v an O(n^(−q)); the rest is algebra. The quotient is only controlled eventually, and
  the statement, being an O at infinity, does not care about the finitely many n with
  `ppExact 1 (k+1) n = 0` (n ≤ k), where Lean's division by zero gives 0.
- Hypothesis of Lemma 4. "Some a_t equals 1" is a_1 = 1: the cell with entry 0 is in row 0 and
  is the only cell with entry at most 0. The paper states this; the formal proof needs
  bijectivity of the tableau to produce that cell.

Nothing in the paper's Proposition 5 or Theorem 1 (first part) is wrong.

## What could be done next

- Run `lake build` once the other agent is done (its `AzamRichmond.lean` imports this file and
  currently sees the skeleton's `.olean`), add both theorems to `CheckAxioms.lean`, import the
  file in `YoungMultichains.lean`, update the README.
- `div_asymp` and `zpow_isBigO_of_le` are general and could move to a small utilities file.
- Optional: `0 < Ba m k` for m, k ≥ 1 (so that G > 0), which the paper asserts implicitly when
  it calls G a growth constant; not needed for the statements proved here.
