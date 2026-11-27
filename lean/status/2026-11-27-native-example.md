# Status: `YoungNative/Example.lean` (`series_tilde`, `series_exact`)

2026-11-27 08:21, Claude Fable 5.2 (jts-mex).

**Finished. No `sorry`.** `~/.elan/bin/lake build YoungNative` completes with no errors and no
warnings. No existing definition or statement was changed; nothing under `YoungMultichains/` was
touched. Not committed.

## Axioms

```
'YoungNative.series_tilde' depends on axioms: [propext, Classical.choice, Quot.sound,
 YoungNative.syt_three_two._native.native_decide.ax_1_1,
 YoungNative.table_eExp._native.native_decide.ax_1_1,
 YoungNative.table_firstRowCount._native.native_decide.ax_1_1,
 YoungNative.table_nodup._native.native_decide.ax_1_1]
'YoungNative.series_exact' depends on axioms: [propext, Classical.choice, Quot.sound,
 YoungNative.syt_three_one_card._native.native_decide.ax_1_1,
 YoungNative.syt_three_one_data._native.native_decide.ax_1_1,
 YoungNative.syt_three_two._native.native_decide.ax_1_1,
 YoungNative.table_eExp._native.native_decide.ax_1_1,
 YoungNative.table_firstRowCount._native.native_decide.ax_1_1,
 YoungNative.table_nodup._native.native_decide.ax_1_1]
```

(Checked with `scratch/NatAx.lean`.) So the compiled inputs are exactly: the list of tableaux of
shape (2³) and its distinctness, their exponents and first-row sequences, and the same data for
shape (1³). Everything else is kernel-checked.

## Route taken

The route of the task description, with no detour.

1. `ppCount_three_two_series`: rewrite with `ppCount_series 3 2`; `SYT 3 2` becomes
   `[T₁, …, T₅].toFinset` (from `syt_three_two`), and `List.sum_toFinset` with `table_nodup`
   gives five terms. The product over `Fin (3 * 2)` is expanded with `Fin.prod_univ_six` (stated
   once at the type `Fin (3 * 2)`, which is `Fin 6` by reduction), the data substituted, and
   `simp; ring` collects the result as
   x a³b³ + x³a²b⁴ + x²ab⁵ + x a²b⁴ + ab⁵, with a = (1 - x)⁻¹, b = (1 - x²)⁻¹.
2. `inv_pow_mul i j`: aⁱ bʲ (1 - x)ⁱ (1 - x²)ʲ = 1, from `PowerSeries.inv_mul_cancel` (constant
   coefficient 1) and `mul_pow`.
3. `series_tilde`: one `linear_combination` with the instances (3,3), (2,4), (1,5), (2,4), (1,5)
   and the cofactors x(1+x)², x³(1+x), x², x(1+x), 1.
4. `ppCount_three_one_series`: `ppCount_series 3 1`; every term of the sum equals a³ by
   `syt_three_one_data`, and the sum has one term by `syt_three_one_card`. The tableau of shape
   (1³) is never named, so no new definition was needed.
5. `series_exact`: coefficientwise, `ppExact_add_ppCount 2 1 n` gives
   mk(ppExact 3 2 ·) = mk(ppCount 3 2 ·) - mk(ppCount 3 1 ·); then `series_tilde` and
   `linear_combination (-(1 - x)³(1 + x)⁵) * inv_pow_mul 3 0`.

## Declarations added

All in `YoungNative/Example.lean`, in the section "The two generating functions", before
`series_tilde`.

- `table_eExp` (native_decide): eExp of T₁ … T₅ is 1, 3, 2, 1, 0.
- `table_firstRowCount` (native_decide): firstRowCount of T₁ … T₅ is `![1,1,1,2,2,2]`,
  `![1,1,2,2,2,2]`, `![1,2,2,2,2,2]`, `![1,1,2,2,2,2]`, `![1,2,2,2,2,2]`.
- `syt_three_one_card` (native_decide): `(SYT 3 1).card = 1`.
- `syt_three_one_data` (native_decide): every T in `SYT 3 1` has `eExp T = 0` and
  `firstRowCount T = ![1, 1, 1]`.
- `inv_one_sub_X_mul`: (1 - X)⁻¹ * (1 - X) = 1.
- `inv_one_sub_X_sq_mul`: (1 - X²)⁻¹ * (1 - X²) = 1.
- `inv_pow_mul i j`: (1 - X)⁻¹ ^ i * (1 - X²)⁻¹ ^ j * ((1 - X) ^ i * (1 - X²) ^ j) = 1.
- `ppCount_three_two_series`: mk(ppCount 3 2 ·) as the five-term sum of step 1.
- `ppCount_three_one_series`: mk(ppCount 3 1 ·) = (1 - X)⁻¹ ^ 3.

## What the paper's computation leaves implicit

- **The exponents e(T).** Table 2 prints D(T) and a₁ … a₆ but not e(T) = ∑_{t ∈ D(T)} a_t; the
  values 1, 3, 2, 1, 0 are read off by the reader. Here they are a separate compiled fact
  (`table_eExp`). They agree with the table: a₃ = 1; a₂ + a₄ = 1 + 2; a₄ = 2; a₂ = 1; empty sum.
- **The common denominator.** The five terms have denominators (1-x)³(1-x²)³, (1-x)²(1-x²)⁴ and
  (1-x)(1-x²)⁵; the printed (1-x)⁶(1+x)⁵ = (1-x)(1-x²)⁵ is their least common multiple, and the
  numerator 1 + 2x + 4x² + 2x³ + x⁴ is x(1+x)² + x³(1+x) + x² + x(1+x) + 1.
- **The case k = 1 for the second series.** The difference formula needs ∑ C̃_{1,n} xⁿ, i.e.
  formula (5) for the shape (1³): one tableau, no descents, a = 1, 1, 1, giving (1 - x)⁻³. The
  example does not display this; here it is `ppCount_three_one_series`, with its own two
  compiled facts. The numerator of the second series is then
  (1 + 2x + 4x² + 2x³ + x⁴) - (1 - x)³(1 + x)⁵.
- The statements are in the cleared-denominator form (series times (1-x)⁶(1+x)⁵ equals a
  polynomial), so no division of power series appears in them.
