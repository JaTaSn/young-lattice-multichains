/-
Formula (4) of `../article/further-comments.org`: plane partitions whose first row has
exactly `k` positive parts, counted as a difference.
Definitions and statement fixed 2026-11-26 by Claude Fable 5.2 (jts-mex); do not change them.
-/
module

public import YoungMultichains.FirstRow

@[expose] public section

namespace YoungMultichains

open Finset

/-- The number of plane partitions on the rectangle with `m` rows of length `k` whose first row
has sum `n` and no zero entry, i.e. is a partition of `n` with exactly `k` parts (the first row
is weakly decreasing, so this is the condition that its last entry is positive). For `m ≥ 1`
this is the paper's `C^{(m)}_{k,n}`. -/
def ppExact (m k n : ℕ) : ℕ :=
  (univ.filter fun π : Cell m k → Fin (n + 1) =>
    (∀ c d : Cell m k, c.1 ≤ d.1 → c.2 ≤ d.2 → π d ≤ π c) ∧
      ∑ c ∈ univ.filter (fun c : Cell m k => (c.1 : ℕ) = 0), (π c : ℕ) = n ∧
        ∀ c : Cell m k, (c.1 : ℕ) = 0 → 0 < (π c : ℕ)).card

/-- The sum over the cells of row 0 is a sum over the columns. -/
lemma rowZero_sum {m k : ℕ} (f : Cell (m + 1) k → ℕ) :
    ∑ c ∈ univ.filter (fun c : Cell (m + 1) k => (c.1 : ℕ) = 0), f c = ∑ j : Fin k, f (0, j) := by
  rw [Finset.sum_filter, Fintype.sum_prod_type, Fin.sum_univ_succ]
  simp

/-- Deleting the last column. -/
def dropCol {m k n : ℕ} (π : Cell m (k + 1) → Fin (n + 1)) : Cell m k → Fin (n + 1) :=
  fun c => π (c.1, c.2.castSucc)

/-- Adding a last column of zeros. -/
def zeroCol {m k n : ℕ} (ρ : Cell m k → Fin (n + 1)) : Cell m (k + 1) → Fin (n + 1) :=
  fun c => if h : (c.2 : ℕ) < k then ρ (c.1, ⟨c.2, h⟩) else 0

/-- The plane partitions whose first row has a zero entry are those with one column fewer. -/
lemma card_zero_part (m k n : ℕ) :
    ((univ.filter fun π : Cell (m + 1) (k + 1) → Fin (n + 1) =>
      (∀ c d : Cell (m + 1) (k + 1), c.1 ≤ d.1 → c.2 ≤ d.2 → π d ≤ π c) ∧
        ∑ c ∈ univ.filter (fun c : Cell (m + 1) (k + 1) => (c.1 : ℕ) = 0), (π c : ℕ) = n).filter
      fun π => ¬ ∀ c : Cell (m + 1) (k + 1), (c.1 : ℕ) = 0 → 0 < (π c : ℕ)).card =
      ppCount (m + 1) k n := by
  unfold ppCount
  -- the last column of such a plane partition is zero
  have hlast : ∀ π : Cell (m + 1) (k + 1) → Fin (n + 1),
      (∀ c d : Cell (m + 1) (k + 1), c.1 ≤ d.1 → c.2 ≤ d.2 → π d ≤ π c) →
      (¬ ∀ c : Cell (m + 1) (k + 1), (c.1 : ℕ) = 0 → 0 < (π c : ℕ)) →
      ∀ i : Fin (m + 1), π (i, Fin.last k) = 0 := by
    intro π hpp hz i
    push Not at hz
    obtain ⟨c, hc0, hc⟩ := hz
    have h1 : π (i, Fin.last k) ≤ π c :=
      hpp c (i, Fin.last k) (Fin.le_def.2 (by simp [hc0])) (Fin.le_last _)
    have h2 := Fin.le_def.1 h1
    exact Fin.ext (by simp only [Fin.val_zero]; omega)
  refine Finset.card_bij' (fun π _ => dropCol π) (fun ρ _ => zeroCol ρ) ?_ ?_ ?_ ?_
  · intro π hπ
    obtain ⟨hπ', hz⟩ := mem_filter.1 hπ
    obtain ⟨hpp, hsum⟩ := (mem_filter.1 hπ').2
    refine mem_filter.2 ⟨mem_univ _, ?_, ?_⟩
    · intro c d hc hd
      exact hpp _ _ hc (Fin.castSucc_le_castSucc_iff.2 hd)
    · rw [rowZero_sum] at hsum ⊢
      rw [Fin.sum_univ_castSucc, hlast π hpp hz 0] at hsum
      simpa [dropCol] using hsum
  · intro ρ hρ
    obtain ⟨hpp, hsum⟩ := (mem_filter.1 hρ).2
    refine mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, ?_, ?_⟩, ?_⟩
    · intro c d hc hd
      unfold zeroCol
      by_cases h : (d.2 : ℕ) < k
      · have h' : (c.2 : ℕ) < k := lt_of_le_of_lt (Fin.le_def.1 hd) h
        rw [dite_eq_left h, dite_eq_left h']
        exact hpp _ _ hc (Fin.le_def.2 (Fin.le_def.1 hd))
      · rw [dite_eq_right h]
        exact Fin.zero_le _
    · rw [rowZero_sum] at hsum ⊢
      rw [Fin.sum_univ_castSucc]
      simpa [zeroCol] using hsum
    · intro h
      have := h (0, Fin.last k) rfl
      simp [zeroCol] at this
  · intro π hπ
    obtain ⟨hπ', hz⟩ := mem_filter.1 hπ
    obtain ⟨hpp, -⟩ := (mem_filter.1 hπ').2
    funext c
    obtain ⟨i, j⟩ := c
    unfold zeroCol dropCol
    by_cases h : (j : ℕ) < k
    · rw [dite_eq_left h]
      rfl
    · rw [dite_eq_right h]
      have hj : j = Fin.last k := Fin.ext (by have := j.isLt; simp only [Fin.val_last]; omega)
      rw [hj, hlast π hpp hz i]
  · intro ρ _
    funext c
    simp [zeroCol, dropCol]

/-- Formula (4) of the paper, written without subtraction, for at least one row:
`C_{k+1,n} + C̃_{k,n} = C̃_{k+1,n}`. -/
theorem ppExact_add_ppCount (m k n : ℕ) :
    ppExact (m + 1) (k + 1) n + ppCount (m + 1) k n = ppCount (m + 1) (k + 1) n := by
  rw [← card_zero_part m k n]
  unfold ppExact ppCount
  have h := Finset.card_filter_add_card_filter_not
    (s := univ.filter fun π : Cell (m + 1) (k + 1) → Fin (n + 1) =>
      (∀ c d : Cell (m + 1) (k + 1), c.1 ≤ d.1 → c.2 ≤ d.2 → π d ≤ π c) ∧
        ∑ c ∈ univ.filter (fun c : Cell (m + 1) (k + 1) => (c.1 : ℕ) = 0), (π c : ℕ) = n)
    (fun π : Cell (m + 1) (k + 1) → Fin (n + 1) =>
      ∀ c : Cell (m + 1) (k + 1), (c.1 : ℕ) = 0 → 0 < (π c : ℕ))
  rw [Finset.filter_filter] at h
  simp only [and_assoc] at h
  exact h

end YoungMultichains
