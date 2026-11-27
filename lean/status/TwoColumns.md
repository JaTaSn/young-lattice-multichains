# Status: `YoungMultichains/TwoColumns.lean` (`Ba_two`)

2026-11-26 21:08, Claude Fable 5.2 (jts-mex).

**Finished. No `sorry`.** `~/.elan/bin/lake env lean YoungMultichains/TwoColumns.lean` exits 0
with no errors and no warnings. The statement line of `Ba_two` is unchanged; `Defs.lean` and
`Bijection.lean` were not touched. Everything is in the one file (462 lines), in the namespace
`YoungMultichains.TwoCol`, except `Ba_two` itself.

## Axioms

```
'YoungMultichains.Ba_two' depends on axioms: [propext, Classical.choice, Quot.sound]
```

(Checked on a copy of the file with `#print axioms` appended, `scratch/TC_check.lean`.)
No `sorry`, `admit`, `native_decide`, `axiom`, `unsafe`, `implemented_by`. The string `decide`
occurs only as the function `decide : Prop → Bool` in the definition of `word` and in lemma names
(`decide_eq_true_iff` …), never as a tactic.

## Route taken

Not the Dyck-path/arch-reflection proof of the paper, and not quite the backward recursion
W(p, q) suggested in the task either: a *forward* transfer recursion on words.

1. **Words.** For `w : Fin n → Bool`: `cT w k` = number of `true` among the first `k` letters;
   `Bal w` = `∀ k ≤ n, 2 * cT w k ≤ k` (ballot condition); `wt w` = product over positions `t` of
   1/2 if `1 ≤ cT w (t + 1)` (a `true` at or before `t`), else 1;
   `G n q` = total `wt` of the ballot words of length `n` with `q` letters `true`.
2. **Recursion** (`G_succ`), by splitting off the last letter with `Fin.snoc`:
   `G (n+1) q = [2q ≤ n+1] · (G n q · (1/2 if q ≥ 1 else 1) + [q ≥ 1] · G n (q−1) · 1/2)`, `G 0 q = [q = 0]`.
3. **Closed form** (`G_eq`): `G n q = H n q / 2^n` with
   `H n q = ∑ i ∈ Ico q (n + 1 − q), n.choose i`, i.e. the sum of binom(n, i) for q ≤ i ≤ n − q.
   One formula covers q = 0 (giving 2^n) and q ≥ 1 alike; it follows from Pascal's rule
   (`H_succ_succ`, `H_succ_zero`, `H_of_lt`). At n = 2m, q = m the sum has the single term
   binom(2m, m) (`G_central`). The formula was checked by `#eval` for n ≤ 6, q ≤ 4 before proving.
4. **Bridge** (`Ba_two_eq_G : Ba m 2 = G (m * 2) m`), by `Finset.sum_bij'`:
   - `word T t = decide (∃ i, T (i, 1) = t)`;
   - `tab w` puts `Finset.orderEmbOfFin` of the positions of `false` in column 0 and of `true` in
     column 1;
   - `Bal_word`: the cells `(i, c)` with `T (i, 1) < k` inject into `range k`;
   - `key_lt` (the only real counting argument): for a ballot word the i-th `false` precedes the
     i-th `true`;
   - `tab_word` uses `Finset.orderEmbOfFin_unique`; `word_tab`, `tab_isSYT` are case checks;
   - `weight_eq`: `firstRowCount T t = if T (0,1) ≤ t then 2 else 1`, using surjectivity of `T`
     only to see that `T (0,0) ≤ t`.

## Declarations (all fully proved)

Definitions: `cT`, `Bal` (+ `DecidablePred` instance), `wt`, `G`, `H`, `word`, `S`, `tab`.

Word side: `cT_snoc_of_le`, `cT_snoc_last`, `wt_snoc`, `Bal_snoc`, `G_eq_sum`, `sum_snoc`,
`G_zero`, `G_succ`, `H_zero`, `H_succ_zero`, `H_succ_succ`, `H_of_lt`, `G_eq`, `G_central`.

Bridge: `cT_word`, `col_lt`, `Bal_word`, `cT_word_top`, `card_S_true`, `card_S_false`, `w_emb`,
`exists_emb`, `key_lt`, `tab_isSYT`, `word_tab`, `word_true`, `word_false`, `tab_word`,
`weight_eq`, `Ba_two_eq_G`.

Final: `YoungMultichains.Ba_two`.

## Relation to the paper's argument

Nothing in the paper's statement turned out wrong: the proposition holds as stated, for all m
including m = 0. The formal proof does not check the paper's *proof*, though: it never uses the
number N(j) of Dyck paths starting with exactly j up-steps, the equality of that with the number
of Dyck paths with j returns, or the identity ∑_j 2^j N(j) = binom(2m, m) by reflecting arches.
Those three steps remain unformalised. What the formal proof does confirm from the paper is the
weight claim: the weight of a tableau is 1 / 2^(2m − j) where j is the (0-based) entry of cell
(0, 1) — in the form "factor 1/2 for each entry t ≥ T(0,1)".

A by-product that may be worth a remark in the paper: the partial sums have the closed form
(total weight of ballot prefixes with p letters U and q letters D, q ≤ p)
= 2^−(p+q) · ∑_{i=q}^{p} binom(p+q, i).

## What could be done next (optional)

- Nothing is required. If the Dyck-path proof itself should be formalised, `G`/`Bal` could be
  connected to Mathlib's `DyckWord`, but that is a separate project.
- The file imports only `YoungMultichains.Defs` (hence all of Mathlib); the imports could be
  narrowed.
