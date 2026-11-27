/-
Corollary 6 of `../article/further-comments.org`: Azam and Richmond's Theorem 3, with an
error term. Definitions and statements fixed 2026-11-26 by Claude Fable 5.2 (jts-mex); do not
change them.
-/
module

public import YoungMultichains.Asymptotics
public import YoungMultichains.Bijection

@[expose] public section

namespace YoungMultichains

open Asymptotics Filter Finset

/-- Azam and Richmond's sum `∑_{λ ∈ I_k} ∏_i 1/λ_i` over the interval
`I_k = [(k, k-1, …, 1), (k^k)]`: the weakly decreasing `l_0 ≥ … ≥ l_{k-1}` with values at most
`k` and `l_i ≥ k - i` (0-based `i`). -/
def ARsum (k : ℕ) : ℚ :=
  ∑ l ∈ univ.filter (fun l : Fin k → Fin (k + 1) =>
      (∀ i j : Fin k, i ≤ j → l j ≤ l i) ∧ ∀ i : Fin k, k ≤ (l i : ℕ) + (i : ℕ)),
    ∏ i : Fin k, (1 : ℚ) / ((l i : ℕ) : ℚ)

/-- The one tableau with a single row of length `k`: the entry of the cell `(0, j)` is `j`. -/
def rowT (k : ℕ) : Cell 1 k → Fin (1 * k) := fun c => Fin.cast (one_mul k).symm c.2

/-- There is exactly one standard Young tableau with a single row. -/
lemma SYT_one (k : ℕ) : SYT 1 k = {rowT k} := by
  ext T
  simp only [SYT, mem_filter, mem_univ, true_and, mem_singleton]
  constructor
  · intro hT
    have hg : StrictMono (fun j : Fin k => Fin.cast (one_mul k) (T (0, j))) := by
      intro i j hij
      have h := hT.2 (0, i) (0, j) le_rfl hij.le (by simp [hij.ne])
      exact Fin.lt_def.2 (Fin.lt_def.1 h)
    have hid := hg.eq_id
    funext c
    obtain ⟨i, j⟩ := c
    obtain rfl : i = 0 := Subsingleton.elim _ _
    have h := congrArg Fin.val (congrFun hid j)
    exact Fin.ext (by simpa [rowT] using h)
  · rintro rfl
    refine ⟨?_, ?_⟩
    · intro c d h
      obtain ⟨i, j⟩ := c
      obtain ⟨i', j'⟩ := d
      obtain rfl : i = 0 := Subsingleton.elim _ _
      obtain rfl : i' = 0 := Subsingleton.elim _ _
      have h' := congrArg Fin.val h
      simp only [rowT, Fin.val_cast] at h'
      rw [Fin.ext h']
    · intro c d _ hcd hne
      obtain ⟨i, j⟩ := c
      obtain ⟨i', j'⟩ := d
      obtain rfl : i = 0 := Subsingleton.elim _ _
      obtain rfl : i' = 0 := Subsingleton.elim _ _
      have hjj : j ≠ j' := fun h => hne (by rw [h])
      exact Fin.lt_def.2 (by
        simp only [rowT, Fin.val_cast]
        exact Fin.lt_def.1 (lt_of_le_of_ne hcd hjj))

/-- For the single-row tableau, `r_i = i + 1` (0-based `i`). -/
lemma firstRowCount_rowT (k : ℕ) (t : Fin (1 * k)) : firstRowCount (rowT k) t = (t : ℕ) + 1 := by
  unfold firstRowCount
  rw [← Fin.card_Iic]
  refine Finset.card_bij' (fun c _ => rowT k c) (fun j _ => ((0 : Fin 1), Fin.cast (one_mul k) j))
    ?_ ?_ ?_ ?_
  · intro c hc
    exact Finset.mem_Iic.2 (mem_filter.1 hc).2.2
  · intro j hj
    refine mem_filter.2 ⟨mem_univ _, rfl, ?_⟩
    exact Fin.le_def.2 (by simpa [rowT] using Fin.le_def.1 (Finset.mem_Iic.1 hj))
  · intro c _
    obtain ⟨i, j⟩ := c
    obtain rfl : i = 0 := Subsingleton.elim _ _
    rfl
  · intro j _
    rfl

/-- For two rows, `B^{(2)}_k = (1/k!) ∑_{λ ∈ I_k} ∏ 1/λ_i`. -/
theorem Ba_two_rows (k : ℕ) : Ba 2 k = (1 / (k.factorial : ℚ)) * ARsum k := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, Ba_succ_eq_Bb 1 k]
  unfold Bb ARsum
  rw [SYT_one, sum_singleton]
  congr 1
  refine Finset.sum_bij'
    (fun s _ => fun i : Fin k => s (Fin.cast (one_mul k).symm (Fin.rev i)))
    (fun l _ => fun t : Fin (1 * k) => l (Fin.rev (Fin.cast (one_mul k) t))) ?_ ?_ ?_ ?_ ?_
  · intro s hs
    obtain ⟨h1, h2⟩ := (mem_filter.1 hs).2
    refine mem_filter.2 ⟨mem_univ _, ?_, ?_⟩
    · intro i j hij
      apply h1
      exact Fin.le_def.2 (by simpa using Fin.le_def.1 (Fin.rev_le_rev.2 hij))
    · intro i
      have h := h2 (Fin.cast (one_mul k).symm (Fin.rev i))
      rw [firstRowCount_rowT] at h
      simp only [Fin.val_cast, Fin.val_rev] at h
      have := i.isLt
      show k ≤ (s (Fin.cast (one_mul k).symm (Fin.rev i)) : ℕ) + (i : ℕ)
      omega
  · intro l hl
    obtain ⟨h1, h2⟩ := (mem_filter.1 hl).2
    refine mem_filter.2 ⟨mem_univ _, ?_, ?_⟩
    · intro i j hij
      apply h1
      exact Fin.rev_le_rev.2 (Fin.le_def.2 (by simpa using Fin.le_def.1 hij))
    · intro t
      rw [firstRowCount_rowT]
      have h := h2 (Fin.rev (Fin.cast (one_mul k) t))
      simp only [Fin.val_cast, Fin.val_rev] at h
      have := t.isLt
      show (t : ℕ) + 1 ≤ (l (Fin.rev (Fin.cast (one_mul k) t)) : ℕ)
      omega
  · intro s _
    funext t
    exact Fin.ext (by simp)
  · intro l _
    funext i
    exact Fin.ext (by simp)
  · intro s _
    exact (Fintype.prod_equiv (Fin.revPerm.trans (finCongr (one_mul k).symm))
      (fun i : Fin k => (1 : ℚ) / ((s (Fin.cast (one_mul k).symm (Fin.rev i)) : ℕ) : ℚ))
      (fun t : Fin (1 * k) => (1 : ℚ) / ((s t : ℕ) : ℚ)) (fun _ => rfl)).symm

/-- The constant of Theorem 1 for two rows is Azam and Richmond's. -/
lemma Gconst_two (k : ℕ) :
    Gconst 2 (k + 1) = (k.factorial : ℚ) / ((2 * k + 1).factorial : ℚ) * ARsum (k + 1) := by
  unfold Gconst
  rw [Ba_two_rows, show 2 * (k + 1) - 1 = 2 * k + 1 by omega, Nat.add_sub_cancel]
  have h1 : ((k + 1).factorial : ℚ) ≠ 0 := by exact_mod_cast (k + 1).factorial_ne_zero
  have h2 : ((2 * k + 1).factorial : ℚ) ≠ 0 := by exact_mod_cast (2 * k + 1).factorial_ne_zero
  field_simp

/-- Corollary 6: for partitions with exactly `k + 1` parts, the average size of the interval
`[∅, λ]` is `G n^(k+1) (1 + O(1/n))` with Azam and Richmond's constant
`G_{k+1} = k! / (2k+1)! · ∑_{λ ∈ I_{k+1}} ∏ 1/λ_i`. -/
theorem azam_richmond (k : ℕ) :
    (fun n : ℕ => (ppExact 2 (k + 1) n : ℝ) / (ppExact 1 (k + 1) n : ℝ) -
        (((k.factorial : ℚ) / ((2 * k + 1).factorial : ℚ) * ARsum (k + 1) : ℚ) : ℝ) *
          (n : ℝ) ^ (k + 1))
      =O[atTop] fun n : ℕ => (n : ℝ) ^ (k : ℤ) := by
  have h := average_asymp 1 k
  rw [Gconst_two] at h
  simpa using h

end YoungMultichains
