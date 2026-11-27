# Status: `YoungMultichains/Exact.lean` (`ppExact_add_ppCount`)

2026-11-26 21:45, Claude Fable 5.2 (jts-mex).

**Finished. No `sorry`.** `~/.elan/bin/lake env lean YoungMultichains/Exact.lean` exits 0 with no
errors and no warnings. `ppExact` and the statement of `ppExact_add_ppCount` are unchanged; no
other file was touched.

## Axioms

```
'YoungMultichains.ppExact_add_ppCount' depends on axioms: [propext, Classical.choice, Quot.sound]
```

(Checked on a copy of the final file with `#print axioms` appended, `scratch/ExactCopy.lean`.)
No `sorry`, `admit`, `native_decide`, `axiom`, `unsafe`, `implemented_by`.

## Route taken

The route of the task description, with no detour.

1. Split the filter set of `ppCount (m + 1) (k + 1) n` by the predicate "every row-0 entry is
   positive" (`Finset.card_filter_add_card_filter_not`). The positive part is the filter set of
   `ppExact` after `Finset.filter_filter` and `and_assoc`.
2. The other part is in bijection with the filter set of `ppCount (m + 1) k n`
   (`Finset.card_bij'`), by deleting the last column (`dropCol`), with inverse adding a zero
   column (`zeroCol`).
3. The row-0 sum is turned into a sum over columns (`rowZero_sum`) and the last column is split
   off with `Fin.sum_univ_castSucc`.

## Declarations (all proved)

- `rowZero_sum` (lemma): the sum over the cells of row 0 of `Cell (m + 1) k` equals
  `∑ j : Fin k, f (0, j)`.
- `dropCol` (def): `π ↦ fun c => π (c.1, c.2.castSucc)`.
- `zeroCol` (def): `ρ ↦ fun c => if h : c.2 < k then ρ (c.1, ⟨c.2, h⟩) else 0`.
- `card_zero_part` (lemma): the plane partitions on `(m + 1) × (k + 1)` with row-0 sum `n` and
  not all row-0 entries positive number `ppCount (m + 1) k n`. Contains the local fact `hlast`:
  for such a plane partition the whole last column is 0.
- `ppExact_add_ppCount` (theorem): the goal.

## Remarks on the mathematics

Nothing beyond the paper's argument was needed. The one step that is slightly more than "the last
entry of row 0 is zero" is `hlast`: from *some* zero in row 0 one gets the whole last column zero
in one application of the south-east monotonicity (the cell `(i, last)` is south-east of every
row-0 cell). The hypothesis "at least one row" (`m + 1`) is used: with no rows both `ppExact` and
`ppCount` are 1 at `n = 0`, so the identity would read 1 + 1 = 1.

## Next

Nothing open in this file.
