# Status: `YoungMultichains/Coeff.lean` (Lemma 4, `coeff_asymp`)

Date: 2026-11-26 21:49, jts-mex, Claude Fable 5.2.

**Finished. 0 `sorry`.** The statement of `coeff_asymp` is unchanged (`git diff` removes only
the `sorry` line). The file imports only Mathlib; no other project file was touched.

```
$ ~/.elan/bin/lake build YoungMultichains.Coeff     # success, no warnings
$ ~/.elan/bin/lake env lean scratch/CoeffAx.lean
'YoungMultichains.coeff_asymp' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Route taken

Elementary, no partial fractions, no lattice points, no explicit sums: everything goes through a
*coefficient recursion* and a two-sided polynomial bound proved by strong induction on the index.

1. Power-series bookkeeping. With h = f · (1 − X^a)⁻¹ and a ≥ 1, h · (1 − X^a) = f, hence
   coeff_n h = coeff_n f + (coeff_(n−a) h if a ≤ n, else 0). In particular coeff_n (1 − X)⁻¹ = 1.
2. Analytic estimate on plain sequences ℕ → ℝ (`step`). If c′(n) = c(n) + [a ≤ n]·c′(n − a) and
   for all n
       n^r / (r!·P) ≤ c(n) ≤ (n + S)^r / (r!·P),
   then for all n
       n^(r+1) / ((r+1)!·P·a) ≤ c′(n) ≤ (n + S + a)^(r+1) / ((r+1)!·P·a).
   Strong induction on n; the two cases a ≤ n and n < a both reduce to
       y^(r+1) + (r+1)·a·y^r ≤ (y + a)^(r+1) ≤ y^(r+1) + (r+1)·a·(y + a)^r   (y, a ≥ 0),
   (`pow_lower`, `pow_upper`, each by induction on r).
3. Invariant (`bounds`), by `Finset.induction_on` over a finset s of indices, for the series
   (1 − X)⁻¹ · ∏_{t∈s} (1 − X^(a_t))⁻¹:
       n^|s| / (|s|!·∏_{t∈s} a_t) ≤ coeff_n ≤ (n + ∑_{t∈s} a_t)^|s| / (|s|!·∏_{t∈s} a_t)  for all n.
   The hand-sketched guess (M + S)^r with S the sum of the *other* a_t closes as is.
4. Packaging. Single out t₀ with a_{t₀} = 1, s = univ.erase t₀, so |s| = N − 1 and ∏_{t∈s} a_t =
   ∏_t a_t. `coeff_X_pow_mul'` handles x^e (n = e + m). N = 0 is impossible; N = 1: the bounds
   coincide, the difference is 0 for n ≥ e (`IsBigO.of_bound 0`). N = k + 2: `final_bound` gives
       |c − n^(k+1)/D| ≤ ((k+1)·S·(1+S)^k + (k+1)·e)/D · n^k,   D = (k+1)!·∏ a_t,  n ≥ e + 1,
   using `pow_upper` twice (once with (m, e), once with (n, S)) and (n + S)^k ≤ n^k (1 + S)^k.

## Declarations (all fully proved)

In namespace `YoungMultichains.CoeffAux`:

- `pow_lower`, `pow_upper` -- the two power inequalities.
- `step` -- the induction step on plain real sequences (part 2 of the task's sketch).
- `coeff_mul_inv` -- coefficient recursion for multiplication by (1 − X^a)⁻¹ (part 1).
- `coeff_inv_one_sub_X` -- coefficients of (1 − X)⁻¹ are 1 (part 1).
- `bounds` -- the invariant for every finset of factors (parts 1+2 glued).
- `final_bound` -- from two-sided bounds to an explicit error constant (part 3).

In namespace `YoungMultichains`:

- `coeff_asymp` -- the theorem (part 3, `IsBigO.of_bound` + `filter_upwards`).

## Remaining `sorry`

None.

## Difference from the paper's proof

The paper uses partial fractions over ℂ (only the pole at x = 1 has order N). The Lean proof
never leaves ℚ/ℝ and never mentions roots of unity: the hypothesis "some a_t = 1" is used only to
have the factor (1 − X)⁻¹ as the base of the induction (coefficients identically 1), which is
what makes the bounds hold for *all* n rather than on average over residue classes. It yields an
explicit constant but not the finer quasi-polynomial structure of the error term.

## What could be done next (optional)

- Nothing is required. If wanted: `bounds` and `step` hold for any index type and could be moved
  to a `CoeffBounds.lean`; the theorem could be restated with an explicit constant and threshold
  (n ≥ e + 1), which `final_bound` already provides.
- Scratch file used for the axiom check: `scratch/CoeffAx.lean`.
