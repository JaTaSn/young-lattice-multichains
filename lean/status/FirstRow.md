# Status: `YoungMultichains/FirstRow.lean` (`ppCount_series`)

2026-11-26 21:35, Claude Fable 5.2 (jts-mex).

**Finished. No `sorry`.** `~/.elan/bin/lake env lean YoungMultichains/FirstRow.lean` exits 0 with
no errors and no warnings. `ppCount`, `eExp` and the statement of `ppCount_series` are unchanged
(the only removed line in `git diff` is the `sorry`). `Defs.lean`, `Stanley.lean`,
`Bijection.lean`, `TwoColumns.lean` were not touched. Everything is in the one file (309 lines),
between `eExp` and the theorem. No new files except the scratch copy.

Not done: `lake build YoungMultichains.FirstRow` was not run (only `lake env lean` on the file),
and `YoungMultichains.lean` / `CheckAxioms.lean` / `README.md` were not updated.

## Axioms

```
'YoungMultichains.ppCount_series' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Checked on a copy of the file with `#print axioms` appended (`scratch/FirstRowCopy.lean`).
No `sorry`, `admit`, `native_decide`, `axiom`, `unsafe`, `implemented_by`, no `decide` tactic.

## Route taken

A variant of (B), which turned out shorter than (A): a coefficientwise "partial evaluation" map
applied to the identities already proved in `Stanley.lean`, including `stanley_rectangle` itself.

For a finite type `σ` and a set `R` of cells (the cells whose variable becomes `x`; all other
variables become 1):

- `wt R π` = sum of `π` over `R`. Additive (`wt_add`, `wt_sub`, `wt_sum`, `wt_mono`).
- `box n` = the exponent vectors with all entries ≤ `n` (a `Finset.Icc` in `σ →₀ ℕ`).
- `spec R f` = the univariate series whose coefficient at `n` is the sum of the coefficients of
  `f` over `{π ∈ box n | wt R π = n}`. Only a function, additive (`spec_sub`, `spec_sum`);
  **not** multiplicative in general.
- `Good R π`: every entry of `π` is ≤ `wt R π`. This is the finiteness condition.
- `spec_mul_monomial`: if `f` is supported on good exponents and `e` is good, then
  `spec R (f * x^e) = spec R f * X^(wt R e)`. By `Finset.sum_bij_ne_zero` with `π ↦ π - e`;
  goodness is what puts `π - e` back into the smaller box.
- `spec_monomial`: `spec R (x^ρ) = X^(wt R ρ)` for good `ρ`.

For a bijection `T : σ → Fin n` with the cell of entry 0 in `R` (hypothesis `hR`):

- `cond_good`: `Cond T D A π` implies `Good R π` (entries are antitone along `T`, the largest is
  at the cell with entry 0, which lies in `R`).
- `E_good`: `E T t` is good and `wt R (E T t) ≠ 0`.
- `spec_F`: `spec R (F T D A) = spec R (F T D ∅) * ∏_{t ∈ A} (1 - X^(wt R (E T t)))`, by induction
  on `A` from `F_peel` and `spec_mul_monomial`.
- `spec_F_empty`: `spec R (F T D ∅) = X^(∑_{t ∈ D} wt R (E T t)) * ∏_t (1 - X^(wt R (E T t)))⁻¹`,
  from `spec_F` at `A = univ`, `F_univ`, `cond_sum_E`, and `PowerSeries.mul_inv_cancel`.

For the rectangle, `R` = row 0:

- `rowZero_mem`: in a tableau the cell with entry 0 is in row 0.
- `wt_E_eq_firstRowCount`: `wt R (E T t) = firstRowCount T t`.
- `ppCount_eq_spec`: `mk (ppCount m k ·) = spec R (ppSeries m k)`; the bridge between functions
  into `Fin (n + 1)` and `Cell m k →₀ ℕ` in `box n`, by `Finset.card_bij`.

Assembly (`ppCount_series`): rewrite the left side with `ppCount_eq_spec`, then with
`stanley_rectangle`, distribute `spec` over the sum (`spec_sum`), turn each summand into
`F T (desc T) ∅` by `u_eq` and `F_eq`, and apply `spec_F_empty`. The uniqueness of the tableau
(`Tπ`, `eq_Tπ`, …) is not redone; it enters only through `stanley_rectangle`.
The cases `m = 0` and `k = 0` need no separate treatment (`Fin (m * k)` and `Cell m k` are empty,
so every hypothesis about the cell with entry 0 is vacuous).

## Declarations (all fully proved)

Spec: `wt`, `wt_add`, `wt_mono`, `wt_sub`, `wt_sum`, `box`, `mem_box`, `Good`, `spec`,
`coeff_spec`, `spec_sub`, `spec_sum`, `spec_monomial`, `spec_mul_monomial`, `cond_good`, `E_good`,
`spec_F`, `spec_F_empty`.

RectSpec: `rowZero_mem`, `wt_E_eq_firstRowCount`, `ppCount_eq_spec`.

Then `ppCount_series`. Remaining `sorry`: none.

## Remarks on the paper's justification of the substitution

The one line "the coefficients on the left are finite, and on the right u_t becomes x^(a_t) with
a_t ≥ 1" is true but is not by itself an argument: finiteness of the coefficients on both sides
does not make a non-continuous substitution commute with products and inverses. What the
formalisation actually uses:

1. The substitution is applied not to the final formula with its inverses but to the
   polynomial-multiplier identities `F_T · ∏_{t ∈ A} (1 − u_t) = F_{T,A}` (one factor at a time),
   and only afterwards is the univariate product inverted. So no inverse of a multivariate series
   is ever specialised.
2. Multiplicativity is needed only for "series × monomial", and holds when the series is supported
   on exponents π all of whose entries are bounded by the first-row sum, and the monomial exponent
   has the same property. For the series in question this follows from compatibility with `T`
   (largest entry at the cell with entry 0, which is in row 0), for `u_t` from a_t ≥ 1. So the
   condition a_t ≥ 1 is used, but together with a support condition on the left factor, which is
   the real content of "the coefficients are finite": every intermediate series `F_{T,A}`, not
   only the plane partition series, has finite first-row fibres.
3. The fact behind both: in a tableau the entry 0 sits in row 0 (`rowZero_mem`). For m ≥ 1 it is
   the cell (0,0); the formal proof needs only the row.

Nothing in the paper is wrong.

## What could be done next

- Import `YoungMultichains.FirstRow` in `YoungMultichains.lean`, add the `#print axioms` line to
  `CheckAxioms.lean`, run `lake build`, and update the README.
- `spec` could be packaged as a ℚ-linear map; not needed here.
