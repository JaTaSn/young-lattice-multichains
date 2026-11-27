# Status: `YoungMultichains/Bijection.lean`

2026-11-26 21:06, Claude Fable 5.2 (jts-mex).

## Result

`theorem Ba_succ_eq_Bb (m k : ℕ) : Ba (m + 1) k = Bb m k` is fully proved. No `sorry` remains.
The statement line and `Defs.lean` are unchanged. Everything is in the one file
`YoungMultichains/Bijection.lean` (514 lines); no helper files were added.

Check: `~/.elan/bin/lake env lean YoungMultichains/Bijection.lean` gives no output (no errors,
no warnings).

    #print axioms YoungMultichains.Ba_succ_eq_Bb
    'YoungMultichains.Ba_succ_eq_Bb' depends on axioms: [propext, Classical.choice, Quot.sound]

(run on `scratch/BijectionAxioms.lean`, which is the file plus that one line). A grep of the file
for `sorry|admit|native_decide|axiom|unsafe|implemented_by|decide` finds nothing.

## Route taken

The paper's bijection T ↔ (T', s), through `Finset.sum_sigma'`, `Finset.mul_sum` and
`Finset.sum_bij'`, with both maps given by closed counting formulas, so that no order isomorphism
and no inverse function is ever constructed.

Forward (`fwdT`, `fwdS`), with `restBelow T e` = number of cells outside row 0 with entry < e and
`rowBelow T e` = number of row-0 cells with entry < e:

- `fwdT T (r, c) = restBelow T (T (r+1, c))`
- `fwdS T i = #{ j : T (0, j) ≤ i + j }`

Backward (`bwd`), with `cnt s j = #{ i : s i ≤ j }`:

- `bwd T' s (0, j) = j + cnt s j`
- `bwd T' s (r+1, c) = T' (r, c) + s (T' (r, c))`

The backward formulas are the ones in the task description; they are correct as given. The forward
formula for `s` differs in form from the task's ("s (T'(r,c)) = #{ j : T (0, j) < e }", which
defines s only through T'): the direct formula `#{ j : T (0, j) ≤ i + j }` defines `s i` for each
`i` without inverting T', and `rowBelow_eq_fwdS` proves the two agree.

The facts everything rests on:

- `restBelow_add_rowBelow`: for injective T and e ≤ (m+1)k, `restBelow T e + rowBelow T e = e`.
- `restBelow_row0`: `restBelow T (T (0, j)) + j = T (0, j)`.
- `row0_le_iff`: `T (0, j) ≤ restBelow T (T (r+1, c)) + j ↔ T (0, j) < T (r+1, c)`.
- `lt_card_filter_iff`: for a down-closed predicate p on `Fin n`, `j < #{p} ↔ p j`. Used twice,
  giving the two halves of the duality `j < s i ↔ T (0, j) − j ≤ i`.
- `cnt_le_iff`: for weakly increasing s, `cnt s j ≤ i ↔ j < s i`; hence `bwd_cross_iff`,
  `bwd_cross_ne` (a row-0 entry and another entry of `bwd T' s` are never equal, and which is
  smaller is decided by `j < s i`).

## Declarations (all fully proved)

General: `card_filter_val_lt`, `lt_card_filter_iff`, `prod_cells` / `sum_cells`,
`card_filter_cells`.

Forward: defs `rowBelow`, `restBelow`, `fwdT`, `fwdS`; lemmas `bijective_of_injective`,
`restBelow_add_rowBelow`, `restBelow_le`, `restBelow_mono`, `restBelow_lt`, `restBelow_lt_card`,
`row0_lt`, `row0_lt_iff`, `rowBelow_row0`, `restBelow_row0`, `row0_le_iff`, `rowBelow_eq_fwdS`,
`firstRowCount_eq`, `firstRowCount_row0`, `firstRowCount_rest`, `fwdT_isSYT`, `fwdS_mem`,
`prod_inv_succ`, `weight_eq`.

Backward: defs `cnt`, `bwd`; lemmas `cnt_le`, `bwd_zero`, `bwd_succ`, `cnt_le_iff`,
`bwd_cross_iff`, `bwd_cross_ne`, `lt_s_of_le`, `bwd_isSYT`.

Inverses: `fwdS_bwd`, `fwdT_bwd`, `row0_le`, `bwd_fwd`.

Main: `Ba_succ_eq_Bb`.

## Remarks on the paper's proof

Nothing in it turned out to be wrong. Two points that the prose passes over and the
formalisation had to supply:

1. That the map (T', s) ↦ T lands in tableaux needs **injectivity** of T as well as monotonicity
   (`IsSYT` asks for both, and monotonicity alone does not separate incomparable cells). The
   case that matters is a row-0 entry against an entry elsewhere: `j + cnt s j ≠ i + s i` for all
   i, j, which uses only that s is weakly increasing (`bwd_cross_ne`).
2. The condition `s i ≥ firstRowCount T' i` is used in exactly one place: to show that
   `bwd T' s (0, j) < bwd T' s (r+1, c)` when j ≤ c (`lt_s_of_le`). The bound `s i ≤ k` is used
   for the entries to lie in range and for `#{ j < k : j < s i } = s i`.

The degenerate cases m = 0 and k = 0 need no separate treatment. Division by zero never has to be
discussed: the weight identity `weight_eq` holds term by term as an identity in ℚ with Lean's
`1 / 0 = 0`, since the factors on the two sides are equal as natural numbers before inversion.

## What is not done

- `lake build YoungMultichains.Bijection` was not run (the file was checked with
  `lake env lean` only, which writes no `.olean`), to keep clear of the agent working on
  `TwoColumns.lean` in the same directory. Run it before importing this file elsewhere.
- Nothing was committed.
