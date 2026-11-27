# Status: `YoungMultichains/Stanley.lean` (`stanley_rectangle`)

2026-11-26 21:26, Claude Fable 5.2 (jts-mex).

**Finished. No `sorry`.** `~/.elan/bin/lake env lean YoungMultichains/Stanley.lean` exits 0 with
no errors and no warnings; `lake build YoungMultichains.Stanley` succeeds. The definitions `IsPP`,
`ppSeries`, `desc`, `u` and the statement of `stanley_rectangle` are unchanged (the only removed
line in `git diff` is the `sorry`). `Defs.lean`, `Bijection.lean`, `TwoColumns.lean` were not
touched. Everything is in the one file (578 lines), between the definitions and the theorem.

Note: `YoungMultichains.lean` (the library root) does not import `YoungMultichains.Stanley`, so
`CheckAxioms.lean` does not see it yet. Adding the import is left to the owner of those files.

## Axioms

```
'YoungMultichains.stanley_rectangle' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Checked twice: on a copy with `#print axioms` appended (`scratch/StanleyCopy.lean`), and through
the built module (`scratch/StanleyAxioms.lean`). No `sorry`, `admit`, `native_decide`, `axiom`,
`unsafe`, `implemented_by`; no `decide` tactic.

## Route taken

The suggested route without infinite sums, by peeling one factor at a time.

**Algebraic part** (section `General`; any finite type `σ`, any bijection `T : σ → Fin n`, any set
`D : Finset (Fin n)` -- nothing about tableaux or descents is used here).

- `val T π s` = ∑ of `π c` over the cells with `(T c : ℕ) = s`. For injective `T` this is the value
  of `π` at the cell with entry `s`, and it is 0 for `s ≥ n`; written as a sum so that no inverse of
  `T` has to be chosen and the index `s + 1` makes sense in ℕ.
- `E T t` = exponent vector of `u_t` (indicator of the cells with entry ≤ `t`).
- `Cond T D A π`: for all `t : Fin n`, `val (t+1) + [t ∈ D] ≤ val t`, with equality when `t ∈ A`.
- `F T D A` = indicator series of `Cond T D A`.
- `F_peel`: for `t ∉ A`, `F T D A * (1 - x^{E t}) = F T D (insert t A)`. Coefficientwise through
  `MvPowerSeries.coeff_mul_monomial`, and three implications between `Cond` for `π` and `π - E t`
  (`cond_of_sub`, `sub_of_cond`, `not_sub_of_cond_insert`), each settled by `omega` after
  `val (π - E t) s = val π s - [s ≤ t]` (`val_sub_E`).
- `F_mul_prod`: induction on `A`. `F_univ`: `F T D univ = x^{∑_{t ∈ D} E t}`, from
  `cond_sum_E` (that vector satisfies all equalities) and `cond_univ_unique` (downward induction).
- `F_eq`: `F T D ∅ = (∏_{t ∈ D} x^{E t}) * ∏_t (1 - x^{E t})⁻¹`, by `MvPowerSeries.mul_inv_cancel`
  (constant coefficient 1, since `E t ≠ 0`).

**Combinatorial part** (section `Rect`).

- `ckey π c := toLex (toDual (π c), toLex (c.1, c.2))` in `ℕᵒᵈ ×ₗ (Fin m ×ₗ Fin k)`; the linear
  order comes from Mathlib. `rk π c` = number of cells with smaller key; `Tπ π c := ⟨rk π c, _⟩`.
- `Tπ_isSYT`, `Tπ_cond`: for a plane partition `π`, `Tπ π` is a tableau and `π` is compatible.
- `row_le`: if `π` is compatible with the tableau `T`, `T c ≤ T d` and `π c = π d`, then
  `c.1 ≤ d.1` (induction on `T d - T c`: no descent can occur on a constant stretch).
- `lt_of_ckey_lt`: compatibility forces `T` to be increasing in the key; `eq_Tπ`: hence `T = Tπ π`.
- `pp_of_cond`: a `π` compatible with some tableau is a plane partition.

**Assembly** (`stanley_rectangle`): each summand is `F T (desc T) ∅` by `u_eq` and `F_eq`; the
coefficient at `π` of the sum is then `Finset.sum_eq_single (Tπ π)` or `Finset.sum_eq_zero`.
The cases `m = 0` or `k = 0` need no separate treatment.

## Declarations (all fully proved)

General: `val`, `val_eq`, `val_ge`, `val_sub`, `val_sum`, `E`, `E_apply`, `val_E`, `E_le_iff`,
`Cond`, `Cond.succ_le`, `Cond.antitone`, `val_sub_E`, `cond_of_sub`, `sub_of_cond`,
`not_sub_of_cond_insert`, `F`, `coeff_F`, `F_peel`, `F_mul_prod`, `prod_monomial`, `cond_sum_E`,
`cond_univ_unique`, `F_univ`, `F_eq`.

Rect: `IsSYT.bijective`, `mem_desc_iff`, `u_eq`, `pp_of_cond`, `ckey`, `ckey_lt_iff`,
`ckey_injective`, `row_le`, `lt_of_ckey_lt`, `rk`, `rk_lt`, `rk_lt_rk`, `Tπ`, `Tπ_lt_iff`,
`Tπ_injective`, `Tπ_isSYT`, `Tπ_cond`, `eq_Tπ`.

Then `stanley_rectangle`. Remaining `sorry`: none.

## Remarks on the paper proof

Nothing in it is wrong. Three points where the formalisation had to say more than the paper:

1. **Uniqueness of the tableau.** "Conversely any T and any d with d_t ≥ 1 on desc T give a plane
   partition π with T(π) = T" hides an induction: on a stretch of positions where π is constant
   there are no descents, so the row index weakly increases along the stretch, and then the
   tableau condition within a row orders equal-row cells by column. This is `row_le` and
   `lt_of_ckey_lt`; it uses the tableau property of `T`, not only bijectivity.
2. **The tie-break.** The proof needs only that ties are broken by (row, then column), and that a
   descent is exactly "next cell in a strictly higher row". The explicit ω(i, j) = i·k + j never
   appears; the lexicographic order on (row, column) is used directly. With a column-major
   tie-break the same `desc` would be wrong, so the pairing of `desc` with row-major order is the
   convention-sensitive spot.
3. **The last position.** d_{mk−1} = π(w_{mk−1}) is handled by the convention `val = 0` beyond the
   last entry, so the last factor needs no separate case; and `mk − 1 ∉ desc T` automatically,
   because no cell has entry `mk`.

The algebraic identity holds for an arbitrary set `D` and an arbitrary bijection, as formalised.

## What could be done next

- Import `YoungMultichains.Stanley` in `YoungMultichains.lean` and add the `#print axioms` line to
  `CheckAxioms.lean`; update the README line that lists Lemma 3 as not yet formalised.
- The names `ite_eq_left` / `ite_eq_right` are used where older Mathlib had `if_pos` / `if_neg`
  (deprecated in this toolchain, same signatures).
