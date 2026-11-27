/-
The one-row count `ppExact 1 k n` is the number of partitions of `n` with exactly `k` parts, in
the sense of Mathlib's `Nat.Partition`.
Statement fixed 2026-11-26 by Claude Fable 5.2 (jts-mex); do not change it.
-/
module

public import YoungMultichains.Exact

@[expose] public section

namespace YoungMultichains

/-- The partition whose parts are the entries of a one-row array with positive entries. -/
def rowPart {k n : ℕ} (π : Cell 1 k → Fin (n + 1)) (h1 : ∑ j : Fin k, (π (0, j) : ℕ) = n)
    (h2 : ∀ j : Fin k, 0 < (π (0, j) : ℕ)) : Nat.Partition n where
  parts := Multiset.map (fun j : Fin k => (π (0, j) : ℕ)) Finset.univ.val
  parts_pos := by
    intro i hi
    obtain ⟨j, -, rfl⟩ := Multiset.mem_map.1 hi
    exact h2 j
  parts_sum := h1

/-- A weakly decreasing sequence is determined by the multiset of its values. -/
lemma antitone_eq_of_map_eq {k : ℕ} {f g : Fin k → ℕ} (hf : ∀ i j : Fin k, i ≤ j → f j ≤ f i)
    (hg : ∀ i j : Fin k, i ≤ j → g j ≤ g i)
    (h : Multiset.map f Finset.univ.val = Multiset.map g Finset.univ.val) : f = g := by
  rw [Fin.univ_val_map, Fin.univ_val_map] at h
  have hp : (List.ofFn f).Perm (List.ofFn g) := Multiset.coe_eq_coe.1 h
  apply List.ofFn_injective
  refine hp.eq_of_pairwise (le := fun a b => b ≤ a) ?_ ?_ ?_
  · intro a b _ _ hab hba
    exact le_antisymm hba hab
  · exact List.pairwise_ofFn.2 fun i j hij => hf i j hij.le
  · exact List.pairwise_ofFn.2 fun i j hij => hg i j hij.le

theorem ppExact_one_eq_card_partition (k n : ℕ) :
    ppExact 1 k n =
      (Finset.univ.filter fun p : Nat.Partition n => Multiset.card p.parts = k).card := by
  classical
  unfold ppExact
  have hsum : ∀ π : Cell 1 k → Fin (n + 1),
      ∑ c ∈ Finset.univ.filter (fun c : Cell 1 k => (c.1 : ℕ) = 0), (π c : ℕ) =
        ∑ j : Fin k, (π (0, j) : ℕ) := fun π => rowZero_sum (m := 0) fun c => (π c : ℕ)
  refine Finset.card_bij
    (fun π hπ => rowPart π ((hsum π).symm.trans (Finset.mem_filter.1 hπ).2.2.1)
      fun j => (Finset.mem_filter.1 hπ).2.2.2 (0, j) rfl) ?_ ?_ ?_
  · intro π hπ
    simp [rowPart]
  · intro π₁ h₁ π₂ h₂ h
    have hparts := congrArg Nat.Partition.parts h
    have hfg := antitone_eq_of_map_eq
      (fun i j hij => Fin.le_def.1 ((Finset.mem_filter.1 h₁).2.1 (0, i) (0, j) le_rfl hij))
      (fun i j hij => Fin.le_def.1 ((Finset.mem_filter.1 h₂).2.1 (0, i) (0, j) le_rfl hij))
      hparts
    funext c
    obtain ⟨i, j⟩ := c
    obtain rfl : i = 0 := Subsingleton.elim _ _
    exact Fin.ext (congrFun hfg j)
  · intro p hp
    have hk : Multiset.card p.parts = k := (Finset.mem_filter.1 hp).2
    set L : List ℕ := p.parts.sort (fun a b => b ≤ a) with hL
    have hlen : L.length = k := by rw [hL, Multiset.length_sort, hk]
    have hLp : (L : Multiset ℕ) = p.parts := Multiset.sort_eq _ _
    have hsorted : L.Pairwise (fun a b => b ≤ a) := Multiset.pairwise_sort _ _
    clear_value L
    subst hlen
    have hle : ∀ j : Fin L.length, L.get j < n + 1 := by
      intro j
      have hmem : L.get j ∈ p.parts := by
        rw [← hLp]; exact Multiset.mem_coe.2 (List.get_mem _ _)
      have := Multiset.le_sum_of_mem hmem
      rw [p.parts_sum] at this
      omega
    have hof : Multiset.map (fun j : Fin L.length => L.get j) Finset.univ.val = p.parts := by
      rw [Fin.univ_val_map, List.ofFn_get, hLp]
    refine ⟨fun c => ⟨L.get c.2, hle c.2⟩, ?_, ?_⟩
    · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_, ?_⟩
      · intro c d _ hcd
        show (⟨L.get d.2, hle d.2⟩ : Fin (n + 1)) ≤ ⟨L.get c.2, hle c.2⟩
        rcases eq_or_lt_of_le hcd with h | h
        · rw [h]
        · exact Fin.le_def.2 (List.pairwise_iff_get.1 hsorted _ _ h)
      · rw [hsum]
        have := congrArg Multiset.sum hof
        rw [p.parts_sum] at this
        exact this
      · intro c _
        apply p.parts_pos
        rw [← hLp]
        exact Multiset.mem_coe.2 (List.get_mem _ _)
    · apply Nat.Partition.ext
      exact hof

end YoungMultichains
