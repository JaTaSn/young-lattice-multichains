/-
Statements of the main results of "The Growth Constant for Multichains in Young's Lattice:
Further Comments on a Paper by Azam and Richmond"
(`../article/further-comments.org`), for the Palomar registry. This file imports Mathlib only.
The definitions are copied verbatim from `YoungMultichains/`; `Solution.lean` proves that the
copies equal the originals, and proves the theorems.
2026-11-27 - Claude Fable 5.2 (jts-mex): created.
-/
module

public import Mathlib

@[expose] public section

/-!
# Multichains in Young's lattice: the advertised statements

Fix `m` rows and `k` columns. A *plane partition on the `m × k` rectangle* is an array of
natural numbers `π(r, c)` that is weakly decreasing along rows and down columns. Its rows are
partitions `λ ⊇ μ¹ ⊇ … ⊇ μ^(m-1)` with at most `k` parts each, so a plane partition whose first
row sums to `n` and has no zero entry is a multichain `λ ⊇ μ¹ ⊇ … ⊇ μ^(m-1)` in Young's lattice,
where `λ` is a partition of `n` with exactly `k` parts. **This identification is by definition;
it is not formalised**: nothing below mentions Mathlib's `YoungDiagram`. Only the one-row case is
tied to Mathlib's `Nat.Partition` (`count_one_row`).

Everything is 0-based. A cell is a pair (row, column) in `Fin m × Fin k`, and row 0 is the first
row. A tableau is a function from cells to `Fin (m * k)`; its entry `t` stands for the entry
`t + 1` of the paper.

The definitions, in plain words:

* `Cell m k`: the cells of the rectangle.
* `IsSYT T`, `SYT m k`: `T` is a standard Young tableau of shape `(k^m)`; the set of these.
* `firstRowCount T t`: how many entries of the first row of `T` are at most `t` (the paper's
  `a_{t+1}(T)`).
* `weight T`: the product of `1 / a_t(T)` over all `t`.
* `Ba m k`: formula (2) of the paper, `B^{(m)}_k`, the sum of the weights of the tableaux.
* `Adm T'`: the paper's set `S(T')` of weakly increasing sequences `s` with `a_i(T') ≤ s_i ≤ k`.
* `Bb m k`: formula (3) of the paper for `m + 1` rows, a sum over the tableaux with `m` rows.
* `ppExact m k n`: the paper's `C^{(m)}_{k,n}`, the number of plane partitions on the rectangle
  whose first row sums to `n` and has no zero entry. The number of partitions of `n` with exactly
  `k` parts is `ppExact 1 k n`, and the average number of multichains is
  `ppExact m k n / ppExact 1 k n`.
* `Gconst m k`: the growth constant `G^{(m)}_k = k! (k-1)! / (mk-1)! · B^{(m)}_k`.
* `ARsum k`: Azam and Richmond's sum of `∏ 1/λ_i` over the interval `[(k, k-1, …, 1), (k^k)]`.

The asymptotic statements are `f =O[atTop] g` for functions of `n : ℕ`, and are stated for
`m + 1` rows and `k + 1` columns, so that they need no side conditions.
-/

namespace FurtherComments

open Asymptotics Filter Finset

/-- Cells of the rectangle with `m` rows of length `k`: (row, column), both 0-based. -/
abbrev Cell (m k : ℕ) := Fin m × Fin k

/-- `T` is a standard Young tableau of shape `(k^m)`: injective (hence bijective), and
strictly increasing from north-west to south-east, in particular along rows and down columns. -/
def IsSYT {m k : ℕ} (T : Cell m k → Fin (m * k)) : Prop :=
  Function.Injective T ∧ ∀ c d : Cell m k, c.1 ≤ d.1 → c.2 ≤ d.2 → c ≠ d → T c < T d

instance {m k : ℕ} : DecidablePred (IsSYT (m := m) (k := k)) := fun T => by
  unfold IsSYT; infer_instance

/-- The standard Young tableaux of shape `(k^m)`. -/
def SYT (m k : ℕ) : Finset (Cell m k → Fin (m * k)) := Finset.univ.filter IsSYT

/-- The number of cells of the first row whose entry is at most `t`. With the paper's 1-based
entries this is `a_{t+1}(T)`. -/
def firstRowCount {m k : ℕ} (T : Cell m k → Fin (m * k)) (t : Fin (m * k)) : ℕ :=
  (Finset.univ.filter fun c : Cell m k => (c.1 : ℕ) = 0 ∧ T c ≤ t).card

/-- The weight `∏_t 1 / a_t(T)` of a tableau. -/
def weight {m k : ℕ} (T : Cell m k → Fin (m * k)) : ℚ :=
  ∏ t : Fin (m * k), (1 : ℚ) / (firstRowCount T t : ℚ)

/-- Formula (2) of the paper: `Ba m k` is `B^{(m)}_k`, the sum of the weights of the tableaux of
shape `(k^m)`. -/
def Ba (m k : ℕ) : ℚ := ∑ T ∈ SYT m k, weight T

/-- The set `S(T')` of the paper: the weakly increasing sequences `s` with values at most `k`
and `s i ≥ a_i(T')`, where `a_i(T')` is `firstRowCount T' i`. -/
def Adm {m k : ℕ} (T' : Cell m k → Fin (m * k)) : Finset (Fin (m * k) → Fin (k + 1)) :=
  Finset.univ.filter fun s =>
    (∀ i j : Fin (m * k), i ≤ j → s i ≤ s j) ∧ ∀ i : Fin (m * k), firstRowCount T' i ≤ (s i : ℕ)

/-- Formula (3) of the paper, with the number of rows shifted: `Bb m k` is the right-hand side
for `B^{(m+1)}_k`, a sum over the tableaux `T'` of shape `(k^m)`. -/
def Bb (m k : ℕ) : ℚ :=
  (1 / (k.factorial : ℚ)) *
    ∑ T' ∈ SYT m k, ∑ s ∈ Adm T', ∏ i : Fin (m * k), (1 : ℚ) / ((s i : ℕ) : ℚ)

/-- The number of plane partitions on the rectangle with `m` rows of length `k` whose first row
has sum `n` and no zero entry, i.e. is a partition of `n` with exactly `k` parts (the first row
is weakly decreasing, so this is the condition that its last entry is positive). For `m ≥ 1`
this is the paper's `C^{(m)}_{k,n}`. -/
def ppExact (m k n : ℕ) : ℕ :=
  (univ.filter fun π : Cell m k → Fin (n + 1) =>
    (∀ c d : Cell m k, c.1 ≤ d.1 → c.2 ≤ d.2 → π d ≤ π c) ∧
      ∑ c ∈ univ.filter (fun c : Cell m k => (c.1 : ℕ) = 0), (π c : ℕ) = n ∧
        ∀ c : Cell m k, (c.1 : ℕ) = 0 → 0 < (π c : ℕ)).card

/-- The growth constant `G^{(m)}_k = k! (k-1)! / (mk-1)! · B^{(m)}_k` of Theorem 1. -/
def Gconst (m k : ℕ) : ℚ :=
  ((k.factorial : ℚ) * ((k - 1).factorial : ℚ)) / ((m * k - 1).factorial : ℚ) * Ba m k

/-- Azam and Richmond's sum `∑_{λ ∈ I_k} ∏_i 1/λ_i` over the interval
`I_k = [(k, k-1, …, 1), (k^k)]`: the weakly decreasing `l_0 ≥ … ≥ l_{k-1}` with values at most
`k` and `l_i ≥ k - i` (0-based `i`). -/
def ARsum (k : ℕ) : ℚ :=
  ∑ l ∈ univ.filter (fun l : Fin k → Fin (k + 1) =>
      (∀ i j : Fin k, i ≤ j → l j ≤ l i) ∧ ∀ i : Fin k, k ≤ (l i : ℕ) + (i : ℕ)),
    ∏ i : Fin k, (1 : ℚ) / ((l i : ℕ) : ℚ)

/-! ### The statements -/

/-- **Theorem 1 of the paper, first part.** For `m + 1` rows and partitions with exactly `k + 1`
parts, the average number of multichains `C_{k+1,n} / c_{k+1,n}` is `G n^(m(k+1)) (1 + O(1/n))`
with `G = Gconst (m + 1) (k + 1)`; stated as average `- G n^(m(k+1)) = O(n^(m(k+1) - 1))` as
`n → ∞`. -/
theorem theorem_one (m k : ℕ) :
    (fun n : ℕ => (ppExact (m + 1) (k + 1) n : ℝ) / (ppExact 1 (k + 1) n : ℝ) -
        ((Gconst (m + 1) (k + 1) : ℚ) : ℝ) * (n : ℝ) ^ (m * (k + 1)))
      =O[atTop] fun n : ℕ => (n : ℝ) ^ (((m * (k + 1) : ℕ) : ℤ) - 1) := by
  sorry

/-- **Theorem 1 of the paper, formula (2) = formula (3).** The two expressions for
`B^{(m+1)}_k` agree: the sum over the tableaux of shape `(k^(m+1))` equals the sum over the
tableaux `T'` of shape `(k^m)` and the sequences `s ∈ S(T')`. -/
theorem formula_two_eq_three (m k : ℕ) : Ba (m + 1) k = Bb m k := by
  sorry

/-- **Proposition 2 of the paper, first formula.** `B^{(m)}_2 = binom(2m, m) / 4^m`. -/
theorem proposition_two (m : ℕ) : Ba m 2 = (Nat.centralBinom m : ℚ) / 4 ^ m := by
  sorry

/-- **Proposition 2 of the paper, second formula.** `G^{(m)}_2 = 2 binom(2m, m) / (4^m (2m-1)!)`.
(True also for `m = 0` with truncated subtraction, so there is no side condition.) -/
theorem proposition_two_growth (m : ℕ) :
    Gconst m 2 = 2 * (Nat.centralBinom m : ℚ) / (4 ^ m * ((2 * m - 1).factorial : ℚ)) := by
  sorry

/-- **Proposition 5 of the paper.** For `m + 1` rows and `k + 1` columns, with
`N = (m+1)(k+1)`: `C_{k+1,n} = B n^(N-1) / (N-1)! + O(n^(N-2))` as `n → ∞`, where
`B = Ba (m + 1) (k + 1)`. -/
theorem proposition_five (m k : ℕ) :
    (fun n : ℕ => (ppExact (m + 1) (k + 1) n : ℝ) -
        ((Ba (m + 1) (k + 1) : ℚ) : ℝ) * (n : ℝ) ^ ((m + 1) * (k + 1) - 1) /
          ((((m + 1) * (k + 1) - 1).factorial : ℕ) : ℝ))
      =O[atTop] fun n : ℕ => (n : ℝ) ^ ((((m + 1) * (k + 1) : ℕ) : ℤ) - 2) := by
  sorry

/-- **Corollary 6 of the paper** (Azam and Richmond's Theorem 3, with an error term). For
partitions with exactly `k + 1` parts, the average size of the interval `[∅, λ]` of Young's
lattice is `G n^(k+1) (1 + O(1/n))` with `G = k! / (2k+1)! · ARsum (k + 1)`. -/
theorem corollary_six (k : ℕ) :
    (fun n : ℕ => (ppExact 2 (k + 1) n : ℝ) / (ppExact 1 (k + 1) n : ℝ) -
        (((k.factorial : ℚ) / ((2 * k + 1).factorial : ℚ) * ARsum (k + 1) : ℚ) : ℝ) *
          (n : ℝ) ^ (k + 1))
      =O[atTop] fun n : ℕ => (n : ℝ) ^ (k : ℤ) := by
  sorry

/-- **The denominator `c_{k,n}` of the paper** (defined in the Introduction; not a numbered
statement). The one-row count `ppExact 1 k n` is the number of partitions of `n` with exactly
`k` parts, in the sense of Mathlib's `Nat.Partition`. -/
theorem count_one_row (k n : ℕ) :
    ppExact 1 k n =
      (Finset.univ.filter fun p : Nat.Partition n => Multiset.card p.parts = k).card := by
  sorry

end FurtherComments
