# Status: `YoungMultichains/Partitions.lean` and `YoungMultichains/AzamRichmond.lean`

2026-11-26 22:06, Claude Fable 5.2 (jts-mex).

**Finished. No `sorry` in either file.** `~/.elan/bin/lake env lean YoungMultichains/Partitions.lean`
and `… YoungMultichains/AzamRichmond.lean` both exit 0 with no errors and no warnings. `ARsum` and
the three theorem statements are unchanged (the diff against the skeleton removes only the three
`sorry` lines); no other file was touched.

## Axioms

```
'YoungMultichains.ppExact_one_eq_card_partition' depends on axioms: [propext, Classical.choice, Quot.sound]
'YoungMultichains.Ba_two_rows' depends on axioms: [propext, Classical.choice, Quot.sound]
'YoungMultichains.azam_richmond' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
```

(Checked on copies with `#print axioms` appended: `scratch/PartAx.lean`, `scratch/ARAx.lean`.)
The `sorryAx` of `azam_richmond` comes only from `average_asymp` in `Asymptotics.lean`, which is
used as a black box and was still `sorry` in the compiled import at the time of the check. It
will disappear, with no change here, once `average_asymp` is proved and the import is rebuilt;
re-run the axiom check then.

## Route taken

The route of the task description.

### `Partitions.lean` (all proved)

- `rowPart` (def): the `Nat.Partition n` whose parts are the multiset of entries
  `Multiset.map (fun j => π (0, j)) univ.val` of a one-row array with positive entries and sum `n`.
- `antitone_eq_of_map_eq` (lemma): two weakly decreasing `f g : Fin k → ℕ` with the same multiset
  of values are equal. Via `Fin.univ_val_map` (the multiset is `List.ofFn f`),
  `List.pairwise_ofFn`, `List.Perm.eq_of_pairwise` and `List.ofFn_injective`.
- `ppExact_one_eq_card_partition` (theorem): `Finset.card_bij` with `rowPart`. Injective by the
  lemma above. Surjective: sort the parts in decreasing order with `Multiset.sort`, `subst` the
  number of parts `k` by the length of the sorted list (so no cast is needed), and take
  `π c = L.get c.2`; `List.ofFn_get` gives back the multiset. The row-0 sum is turned into a sum
  over columns by `rowZero_sum (m := 0)` from `Exact.lean`.

### `AzamRichmond.lean` (all proved)

- `rowT` (def): the single-row tableau, `c ↦ Fin.cast (one_mul k).symm c.2`.
- `SYT_one` (lemma): `SYT 1 k = {rowT k}`. A tableau with one row gives a strictly monotone
  self-map of `Fin k`, which is the identity by `StrictMono.eq_id`.
- `firstRowCount_rowT` (lemma): `firstRowCount (rowT k) t = t + 1`, by a bijection with
  `Finset.Iic t` and `Fin.card_Iic`.
- `Ba_two_rows` (theorem): `Ba_succ_eq_Bb 1 k`, `SYT_one`, then `Finset.sum_bij'` with the
  reversal `l i = s (Fin.cast _ (Fin.rev i))` and its inverse; the products agree by
  `Fintype.prod_equiv (Fin.revPerm.trans (finCongr _))`.
- `Gconst_two` (lemma): `Gconst 2 (k + 1) = k! / (2k+1)! * ARsum (k + 1)`, by `Ba_two_rows` and
  `field_simp`.
- `azam_richmond` (theorem): `average_asymp 1 k`, `Gconst_two`, `simpa`.

## Remarks on the paper's Corollary 6

Nothing mathematically beyond what the paper says was needed. Two things the sentence "one tableau
T′, a single row, and r_i = i; then s ∈ S(T′) exactly when (s_k, …, s_1) ∈ I_k" leaves implicit,
each a few lines in Lean:

- uniqueness of the single-row tableau (a strictly increasing self-map of a finite chain is the
  identity);
- the reversal turns "s_i ≥ i" into "λ_i ≥ k + 1 − i" (0-based: `k ≤ l i + i`) and weakly
  increasing into weakly decreasing; the upper bound `≤ k` is built into the types on both sides.

The only real nuisance was the type `Fin (1 * k)` against `Fin k`, handled with `Fin.cast`.

## Next

Nothing for these two files. Once `average_asymp` is proved, re-run `scratch/ARAx.lean` (or
`CheckAxioms.lean`) to confirm that `azam_richmond` no longer depends on `sorryAx`.
