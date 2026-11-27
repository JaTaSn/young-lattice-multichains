/-
Definitions for the formalisation of two results of `../article/further-comments.org`:
the identity (2) = (3) of Theorem 1 (`Ba_succ_eq_Bb`) and Proposition 2 (`Ba_two`).

Conventions. Everything is 0-based. A cell of the rectangle with `m` rows of length `k` is a pair
(row, column) in `Fin m × Fin k`; row 0 is the first row (the row of λ). A tableau is a function
from cells to `Fin (m * k)`; the entry `t : Fin (m * k)` stands for the entry `t + 1` of the paper.

Written 2026-11-26 by Claude Fable 5.2 (jts-mex). The statements were fixed before any proof.
-/
module

public import Mathlib

@[expose] public section

namespace YoungMultichains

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

end YoungMultichains
