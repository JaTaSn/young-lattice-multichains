/-
The identity (2) = (3) in Theorem 1 of `../article/further-comments.org`.
Statement fixed 2026-11-26; do not change it.

Proof (2026-11-26, Claude Fable 5.2). A weight-preserving bijection between `SYT (m + 1) k` and
the pairs `(T', s)` with `T' ∈ SYT m k`, `s ∈ Adm T'`, given by explicit counting formulas:

* forward: `fwdT T (r, c)` is the number of cells outside row 0 whose entry is smaller than
  `T (r + 1, c)`, and `fwdS T i` is the number of `j` with `T (0, j) ≤ i + j`;
* backward: `bwd T' s (0, j) = j + #{i | s i ≤ j}` and
  `bwd T' s (r + 1, c) = T' (r, c) + s (T' (r, c))`.
-/
module

public import YoungMultichains.Defs

@[expose] public section

open Finset

namespace YoungMultichains

variable {m k : ℕ}

/-! ### General counting lemmas -/

theorem card_filter_val_lt {n e : ℕ} (h : e ≤ n) :
    (univ.filter fun i : Fin n => (i : ℕ) < e).card = e := by
  have : (univ.filter fun i : Fin n => (i : ℕ) < e).map Fin.valEmbedding = range e := by
    ext x
    simp only [mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply, mem_range]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact hi
    · intro hx; exact ⟨⟨x, by omega⟩, hx, rfl⟩
  rw [← card_map, this, card_range]

/-- For a down-closed predicate on `Fin n`, `j` is below the number of solutions iff `j` is a
solution. -/
theorem lt_card_filter_iff {n : ℕ} (p : Fin n → Prop) [DecidablePred p]
    (hp : ∀ a b : Fin n, a ≤ b → p b → p a) (j : Fin n) :
    (j : ℕ) < (univ.filter p).card ↔ p j := by
  have hjn := j.isLt
  constructor
  · intro h
    by_contra hj
    have hsub : univ.filter p ⊆ univ.filter fun i : Fin n => (i : ℕ) < j := by
      intro i hi
      simp only [mem_filter, mem_univ, true_and] at hi ⊢
      by_contra hij
      exact hj (hp j i (by rw [Fin.le_def]; omega) hi)
    have := card_le_card hsub
    rw [card_filter_val_lt (by omega)] at this
    omega
  · intro hj
    have hsub : (univ.filter fun i : Fin n => (i : ℕ) < j + 1) ⊆ univ.filter p := by
      intro i hi
      simp only [mem_filter, mem_univ, true_and] at hi ⊢
      exact hp i j (by rw [Fin.le_def]; omega) hj
    have := card_le_card hsub
    rw [card_filter_val_lt (by omega)] at this
    omega

/-- A product over the cells splits into row 0 and the other rows. -/
@[to_additive]
theorem prod_cells {M : Type*} [CommMonoid M] (f : Cell (m + 1) k → M) :
    ∏ c, f c = (∏ j, f (0, j)) * ∏ d : Cell m k, f (d.1.succ, d.2) := by
  rw [Fintype.prod_prod_type, Fin.prod_univ_succ, Fintype.prod_prod_type]

theorem card_filter_cells (p : Cell (m + 1) k → Prop) [DecidablePred p] :
    (univ.filter p).card = (univ.filter fun j : Fin k => p (0, j)).card
      + (univ.filter fun d : Cell m k => p (d.1.succ, d.2)).card := by
  simp only [card_filter, sum_cells]

/-! ### The forward map -/

/-- The number of entries of row 0 that are smaller than `e`. -/
def rowBelow (T : Cell (m + 1) k → Fin ((m + 1) * k)) (e : ℕ) : ℕ :=
  (univ.filter fun j : Fin k => (T (0, j) : ℕ) < e).card

/-- The number of entries outside row 0 that are smaller than `e`. -/
def restBelow (T : Cell (m + 1) k → Fin ((m + 1) * k)) (e : ℕ) : ℕ :=
  (univ.filter fun d : Cell m k => (T (d.1.succ, d.2) : ℕ) < e).card

theorem bijective_of_injective {T : Cell (m + 1) k → Fin ((m + 1) * k)}
    (hT : Function.Injective T) : Function.Bijective T := by
  rw [Fintype.bijective_iff_injective_and_card]
  exact ⟨hT, by simp⟩

theorem restBelow_add_rowBelow {T : Cell (m + 1) k → Fin ((m + 1) * k)}
    (hT : Function.Injective T) {e : ℕ} (he : e ≤ (m + 1) * k) :
    restBelow T e + rowBelow T e = e := by
  have h1 : (univ.filter fun c : Cell (m + 1) k => (T c : ℕ) < e).card = e := by
    refine Eq.trans ?_ (card_filter_val_lt he)
    have hbij := bijective_of_injective hT
    refine card_bij (fun c _ => T c) (fun c hc => by simpa using hc) (fun a _ b _ h => hT h)
      (fun x hx => ?_)
    obtain ⟨c, rfl⟩ := hbij.2 x
    exact ⟨c, by simpa using hx, rfl⟩
  rw [card_filter_cells] at h1
  unfold restBelow rowBelow
  omega

theorem restBelow_le (T : Cell (m + 1) k → Fin ((m + 1) * k)) (e : ℕ) :
    restBelow T e ≤ m * k := by
  have := card_le_univ (univ.filter fun d : Cell m k => (T (d.1.succ, d.2) : ℕ) < e)
  simpa [restBelow] using this

theorem restBelow_mono (T : Cell (m + 1) k → Fin ((m + 1) * k)) {e e' : ℕ} (h : e ≤ e') :
    restBelow T e ≤ restBelow T e' :=
  card_le_card fun d hd => by
    simp only [mem_filter, mem_univ, true_and] at hd ⊢; omega

theorem restBelow_lt (T : Cell (m + 1) k → Fin ((m + 1) * k)) (d : Cell m k) {e' : ℕ}
    (h : (T (d.1.succ, d.2) : ℕ) < e') :
    restBelow T (T (d.1.succ, d.2)) < restBelow T e' := by
  apply card_lt_card
  rw [ssubset_iff_of_subset]
  · exact ⟨d, by simpa using h, by simp⟩
  · intro d' hd'
    simp only [mem_filter, mem_univ, true_and] at hd' ⊢; omega

theorem restBelow_lt_card (T : Cell (m + 1) k → Fin ((m + 1) * k)) (d : Cell m k) :
    restBelow T (T (d.1.succ, d.2)) < m * k := by
  have : restBelow T (T (d.1.succ, d.2)) < (univ : Finset (Cell m k)).card := by
    apply card_lt_card
    rw [ssubset_iff_of_subset (filter_subset _ _)]
    exact ⟨d, mem_univ _, by simp⟩
  simpa using this

/-- The tableau on the rows other than row 0, renumbered. -/
def fwdT (T : Cell (m + 1) k → Fin ((m + 1) * k)) : Cell m k → Fin (m * k) :=
  fun d => ⟨restBelow T (T (d.1.succ, d.2)), restBelow_lt_card T d⟩

/-- The sequence `s`. -/
def fwdS (T : Cell (m + 1) k → Fin ((m + 1) * k)) : Fin (m * k) → Fin (k + 1) :=
  fun i => ⟨(univ.filter fun j : Fin k => (T (0, j) : ℕ) ≤ i + j).card,
    Nat.lt_succ_of_le ((card_le_univ _).trans_eq (Fintype.card_fin k))⟩

theorem row0_lt {T : Cell (m + 1) k → Fin ((m + 1) * k)} (hT : IsSYT T) {j j' : Fin k}
    (h : j < j') : (T (0, j) : ℕ) < T (0, j') :=
  Fin.lt_def.mp (hT.2 (0, j) (0, j') le_rfl h.le (by simp [h.ne]))

theorem row0_lt_iff {T : Cell (m + 1) k → Fin ((m + 1) * k)} (hT : IsSYT T) (j j' : Fin k) :
    (T (0, j) : ℕ) < T (0, j') ↔ j < j' := by
  constructor
  · intro h
    by_contra hn
    rcases (not_lt.mp hn).eq_or_lt with h' | h'
    · subst h'; omega
    · have := row0_lt hT h'; omega
  · exact row0_lt hT

theorem rowBelow_row0 {T : Cell (m + 1) k → Fin ((m + 1) * k)} (hT : IsSYT T) (j : Fin k) :
    rowBelow T (T (0, j)) = j := by
  rw [rowBelow, filter_congr (fun j' _ => (row0_lt_iff hT j' j).trans Fin.lt_def),
    card_filter_val_lt j.isLt.le]

theorem restBelow_row0 {T : Cell (m + 1) k → Fin ((m + 1) * k)} (hT : IsSYT T) (j : Fin k) :
    restBelow T (T (0, j)) + j = T (0, j) := by
  have := restBelow_add_rowBelow hT.1 (T (0, j)).isLt.le
  rw [rowBelow_row0 hT] at this
  exact this

theorem row0_le_iff {T : Cell (m + 1) k → Fin ((m + 1) * k)} (hT : IsSYT T) (j : Fin k)
    (d : Cell m k) :
    (T (0, j) : ℕ) ≤ restBelow T (T (d.1.succ, d.2)) + j ↔
      (T (0, j) : ℕ) < T (d.1.succ, d.2) := by
  have h5 := restBelow_row0 hT j
  constructor
  · intro h
    by_contra hn
    have hne : (T (0, j) : ℕ) ≠ T (d.1.succ, d.2) := by
      intro he
      have := hT.1 (Fin.ext he)
      exact Fin.succ_ne_zero _ (congrArg Prod.fst this).symm
    have := restBelow_lt T d (e' := T (0, j)) (by omega)
    omega
  · intro h
    have := restBelow_mono T h.le
    omega

theorem rowBelow_eq_fwdS {T : Cell (m + 1) k → Fin ((m + 1) * k)} (hT : IsSYT T)
    (d : Cell m k) :
    rowBelow T (T (d.1.succ, d.2)) = (fwdS T (fwdT T d) : ℕ) := by
  show _ = (univ.filter fun j : Fin k =>
    (T (0, j) : ℕ) ≤ restBelow T (T (d.1.succ, d.2)) + j).card
  rw [rowBelow, filter_congr (fun j _ => (row0_le_iff hT j d).symm)]

theorem firstRowCount_eq (T : Cell (m + 1) k → Fin ((m + 1) * k)) (t : Fin ((m + 1) * k)) :
    firstRowCount T t = (univ.filter fun j : Fin k => T (0, j) ≤ t).card := by
  unfold firstRowCount
  rw [card_filter_cells]
  simp

theorem firstRowCount_row0 {T : Cell (m + 1) k → Fin ((m + 1) * k)} (hT : IsSYT T)
    (j : Fin k) : firstRowCount T (T (0, j)) = j + 1 := by
  rw [firstRowCount_eq, filter_congr (q := fun j' : Fin k => (j' : ℕ) < j + 1) (fun j' _ => ?_),
    card_filter_val_lt j.isLt]
  have h1 := row0_lt_iff hT j j'
  rw [Fin.lt_def] at h1
  rw [Fin.le_def]
  omega

theorem firstRowCount_rest {T : Cell (m + 1) k → Fin ((m + 1) * k)} (hT : IsSYT T)
    (d : Cell m k) :
    firstRowCount T (T (d.1.succ, d.2)) = rowBelow T (T (d.1.succ, d.2)) := by
  rw [firstRowCount_eq, rowBelow]
  refine congrArg card (filter_congr fun j _ => ?_)
  have hne : (T (0, j) : ℕ) ≠ T (d.1.succ, d.2) := by
    intro he
    have := hT.1 (Fin.ext he)
    exact Fin.succ_ne_zero _ (congrArg Prod.fst this).symm
  rw [Fin.le_def]
  omega

theorem fwdT_isSYT {T : Cell (m + 1) k → Fin ((m + 1) * k)} (hT : IsSYT T) :
    IsSYT (fwdT T) := by
  have key : ∀ d d' : Cell m k, (T (d.1.succ, d.2) : ℕ) < T (d'.1.succ, d'.2) →
      fwdT T d < fwdT T d' := fun d d' h => Fin.lt_def.mpr (restBelow_lt T d h)
  refine ⟨fun d d' h => ?_, fun d d' h1 h2 hne => ?_⟩
  · by_contra hne
    have hne' : (T (d.1.succ, d.2) : ℕ) ≠ T (d'.1.succ, d'.2) := by
      intro he
      have := hT.1 (Fin.ext he)
      simp only [Prod.mk.injEq, Fin.succ_inj] at this
      exact hne (Prod.ext this.1 this.2)
    rcases lt_or_gt_of_ne hne' with h' | h'
    · exact (key d d' h').ne h
    · exact (key d' d h').ne' h
  · apply key
    refine Fin.lt_def.mp (hT.2 (d.1.succ, d.2) (d'.1.succ, d'.2)
      (Fin.succ_le_succ_iff.mpr h1) h2 ?_)
    intro he
    simp only [Prod.mk.injEq, Fin.succ_inj] at he
    exact hne (Prod.ext he.1 he.2)

theorem fwdS_mem {T : Cell (m + 1) k → Fin ((m + 1) * k)} (hT : IsSYT T) :
    fwdS T ∈ Adm (fwdT T) := by
  simp only [Adm, mem_filter, mem_univ, true_and]
  refine ⟨fun i j hij => ?_, fun i => ?_⟩
  · rw [Fin.le_def]
    show (univ.filter fun x : Fin k => (T (0, x) : ℕ) ≤ i + x).card ≤
      (univ.filter fun x : Fin k => (T (0, x) : ℕ) ≤ j + x).card
    apply card_le_card
    intro x hx
    simp only [mem_filter, mem_univ, true_and] at hx ⊢
    have := Fin.le_def.mp hij
    omega
  · unfold firstRowCount
    show _ ≤ (univ.filter fun j : Fin k => (T (0, j) : ℕ) ≤ i + j).card
    apply card_le_card_of_injOn (fun c => c.2)
    · intro c hc
      simp only [mem_coe, mem_filter, mem_univ, true_and] at hc ⊢
      have h1 : (T (0, c.2) : ℕ) < T (c.1.succ, c.2) :=
        Fin.lt_def.mp (hT.2 (0, c.2) (c.1.succ, c.2) (Fin.zero_le _) le_rfl
          (fun he => Fin.succ_ne_zero _ (congrArg Prod.fst he).symm))
      have h2 := (row0_le_iff hT c.2 c).mpr h1
      have h3 : restBelow T (T (c.1.succ, c.2)) ≤ i := Fin.le_def.mp hc.2
      omega
    · intro c hc c' hc' h
      simp only [mem_coe, mem_filter, mem_univ, true_and] at hc hc'
      exact Prod.ext (Fin.ext (by omega)) h

theorem prod_inv_succ (k : ℕ) :
    ∏ j : Fin k, (1 : ℚ) / (((j : ℕ) + 1 : ℕ) : ℚ) = 1 / (k.factorial : ℚ) := by
  rw [Fin.prod_univ_eq_prod_range (fun j => (1 : ℚ) / ((j + 1 : ℕ) : ℚ)) k, prod_div_distrib,
    prod_const_one, ← Nat.cast_prod, prod_range_add_one_eq_factorial]

theorem weight_eq {T : Cell (m + 1) k → Fin ((m + 1) * k)} (hT : IsSYT T) :
    weight T =
      1 / (k.factorial : ℚ) * ∏ i : Fin (m * k), (1 : ℚ) / ((fwdS T i : ℕ) : ℚ) := by
  have hbij := bijective_of_injective hT.1
  have hbij' : Function.Bijective (fwdT T) := by
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨(fwdT_isSYT hT).1, by simp⟩
  have e1 : weight T = ∏ c, (1 : ℚ) / (firstRowCount T (T c) : ℚ) :=
    (hbij.prod_comp fun t => (1 : ℚ) / (firstRowCount T t : ℚ)).symm
  have e2 : ∏ i : Fin (m * k), (1 : ℚ) / ((fwdS T i : ℕ) : ℚ) =
      ∏ d, (1 : ℚ) / ((fwdS T (fwdT T d) : ℕ) : ℚ) :=
    (hbij'.prod_comp fun i => (1 : ℚ) / ((fwdS T i : ℕ) : ℚ)).symm
  rw [e1, e2, prod_cells]
  congr 1
  · simp only [firstRowCount_row0 hT]
    exact prod_inv_succ k
  · refine prod_congr rfl fun d _ => ?_
    rw [firstRowCount_rest hT, rowBelow_eq_fwdS hT]

/-! ### The backward map -/

/-- The number of `i` with `s i ≤ j`. -/
def cnt (s : Fin (m * k) → Fin (k + 1)) (j : ℕ) : ℕ :=
  (univ.filter fun i : Fin (m * k) => (s i : ℕ) ≤ j).card

theorem cnt_le (s : Fin (m * k) → Fin (k + 1)) (j : ℕ) : cnt s j ≤ m * k :=
  (card_le_univ _).trans_eq (Fintype.card_fin _)

/-- The tableau with one more row built from `T'` and `s`. -/
def bwd (T' : Cell m k → Fin (m * k)) (s : Fin (m * k) → Fin (k + 1)) :
    Cell (m + 1) k → Fin ((m + 1) * k) := fun c =>
  Fin.cases (motive := fun _ => Fin ((m + 1) * k))
    ⟨c.2 + cnt s c.2, by
      have := cnt_le s c.2; have := c.2.isLt; have := add_one_mul m k; omega⟩
    (fun r => ⟨T' (r, c.2) + s (T' (r, c.2)), by
      have := (T' (r, c.2)).isLt; have := (s (T' (r, c.2))).isLt
      have := add_one_mul m k; omega⟩) c.1

theorem bwd_zero (T' : Cell m k → Fin (m * k)) (s : Fin (m * k) → Fin (k + 1)) (j : Fin k) :
    (bwd T' s (0, j) : ℕ) = j + cnt s j := rfl

theorem bwd_succ (T' : Cell m k → Fin (m * k)) (s : Fin (m * k) → Fin (k + 1)) (r : Fin m)
    (c : Fin k) : (bwd T' s (r.succ, c) : ℕ) = T' (r, c) + s (T' (r, c)) := by
  simp [bwd]

theorem cnt_le_iff {s : Fin (m * k) → Fin (k + 1)}
    (hmono : ∀ i j : Fin (m * k), i ≤ j → s i ≤ s j) (i : Fin (m * k)) (j : ℕ) :
    cnt s j ≤ i ↔ j < s i := by
  have := lt_card_filter_iff (fun i : Fin (m * k) => (s i : ℕ) ≤ j)
    (fun a b hab hb => le_trans (Fin.le_def.mp (hmono a b hab)) hb) i
  beta_reduce at this
  unfold cnt
  omega

theorem bwd_cross_iff {s : Fin (m * k) → Fin (k + 1)}
    (hmono : ∀ i j : Fin (m * k), i ≤ j → s i ≤ s j) (i : Fin (m * k)) (j : ℕ) :
    j + cnt s j < i + s i ↔ j < s i := by
  have h1 := cnt_le_iff hmono i j
  omega

theorem bwd_cross_ne {s : Fin (m * k) → Fin (k + 1)}
    (hmono : ∀ i j : Fin (m * k), i ≤ j → s i ≤ s j) (i : Fin (m * k)) (j : ℕ) :
    j + cnt s j ≠ i + s i := by
  have h1 := cnt_le_iff hmono i j
  omega

theorem lt_s_of_le {T' : Cell m k → Fin (m * k)} {s : Fin (m * k) → Fin (k + 1)}
    (hT' : IsSYT T') (hfrc : ∀ i, firstRowCount T' i ≤ (s i : ℕ)) (d : Cell m k) (j : Fin k)
    (hj : j ≤ d.2) : (j : ℕ) < s (T' d) := by
  have h0 : 0 < m := d.1.pos
  have : (j : ℕ) + 1 ≤ firstRowCount T' (T' d) := by
    unfold firstRowCount
    rw [← card_filter_val_lt (n := k) (e := j + 1) j.isLt]
    apply card_le_card_of_injOn (fun c => ((⟨0, h0⟩ : Fin m), c))
    · intro c hc
      simp only [mem_coe, mem_filter, mem_univ, true_and] at hc ⊢
      by_cases he : ((⟨0, h0⟩ : Fin m), c) = d
      · rw [he]
      · refine Fin.le_def.mp (hT'.2 _ d (Fin.le_def.mpr (Nat.zero_le _)) (Fin.le_def.mpr ?_) he).le
        have := Fin.le_def.mp hj
        show (c : ℕ) ≤ d.2
        omega
    · intro c _ c' _ h
      exact (Prod.mk.inj h).2
  have := hfrc (T' d)
  omega

theorem bwd_isSYT {T' : Cell m k → Fin (m * k)} {s : Fin (m * k) → Fin (k + 1)}
    (hT' : IsSYT T') (hs : s ∈ Adm T') : IsSYT (bwd T' s) := by
  simp only [Adm, mem_filter, mem_univ, true_and] at hs
  obtain ⟨hmono, hfrc⟩ := hs
  have hcnt : ∀ j j' : ℕ, j ≤ j' → cnt s j ≤ cnt s j' := fun j j' h =>
    card_le_card fun i hi => by
      simp only [mem_filter, mem_univ, true_and] at hi ⊢; omega
  have hrest : ∀ d d' : Cell m k, T' d < T' d' →
      (T' d : ℕ) + s (T' d) < T' d' + s (T' d') := fun d d' h => by
    have := Fin.le_def.mp (hmono _ _ h.le)
    have := Fin.lt_def.mp h
    omega
  constructor
  · rintro ⟨r, c⟩ ⟨r', c'⟩ h
    have h := congrArg Fin.val h
    induction r using Fin.cases with
    | zero =>
      induction r' using Fin.cases with
      | zero =>
        rw [bwd_zero, bwd_zero] at h
        have : (c : ℕ) = c' := by
          rcases lt_trichotomy (c : ℕ) c' with h' | h' | h'
          · have := hcnt c c' h'.le; omega
          · exact h'
          · have := hcnt c' c h'.le; omega
        rw [Fin.ext this]
      | succ r' =>
        rw [bwd_zero, bwd_succ] at h
        exact absurd h (bwd_cross_ne hmono _ _)
    | succ r =>
      induction r' using Fin.cases with
      | zero =>
        rw [bwd_zero, bwd_succ] at h
        exact absurd h.symm (bwd_cross_ne hmono _ _)
      | succ r' =>
        rw [bwd_succ, bwd_succ] at h
        have : T' (r, c) = T' (r', c') := by
          rcases lt_trichotomy (T' (r, c)) (T' (r', c')) with h' | h' | h'
          · have := hrest _ _ h'; omega
          · exact h'
          · have := hrest _ _ h'; omega
        have := hT'.1 this
        simp only [Prod.mk.injEq] at this
        rw [this.1, this.2]
  · rintro ⟨r, c⟩ ⟨r', c'⟩ h1 h2 hne
    rw [Fin.lt_def]
    simp only at h1 h2
    induction r using Fin.cases with
    | zero =>
      induction r' using Fin.cases with
      | zero =>
        rw [bwd_zero, bwd_zero]
        have hc : (c : ℕ) < c' := by
          have := Fin.le_def.mp h2
          have : (c : ℕ) ≠ c' := fun h => hne (by rw [Fin.ext h])
          omega
        have := hcnt c c' hc.le
        omega
      | succ r' =>
        rw [bwd_zero, bwd_succ]
        exact (bwd_cross_iff hmono _ _).mpr (lt_s_of_le hT' hfrc (r', c') c h2)
    | succ r =>
      induction r' using Fin.cases with
      | zero => exact absurd h1 (Fin.succ_pos r).not_ge
      | succ r' =>
        rw [bwd_succ, bwd_succ]
        refine hrest _ _ (hT'.2 (r, c) (r', c') (Fin.succ_le_succ_iff.mp h1) h2 ?_)
        intro he
        simp only [Prod.mk.injEq] at he
        exact hne (by rw [he.1, he.2])

/-! ### The two maps are mutually inverse -/

theorem fwdS_bwd (T' : Cell m k → Fin (m * k)) {s : Fin (m * k) → Fin (k + 1)}
    (hmono : ∀ i j : Fin (m * k), i ≤ j → s i ≤ s j) : fwdS (bwd T' s) = s := by
  funext i
  apply Fin.ext
  show (univ.filter fun j : Fin k => (bwd T' s (0, j) : ℕ) ≤ i + j).card = s i
  rw [filter_congr (q := fun j : Fin k => (j : ℕ) < s i) (fun j _ => by
    rw [bwd_zero]; have := cnt_le_iff hmono i j; omega)]
  exact card_filter_val_lt (Nat.lt_succ_iff.mp (s i).isLt)

theorem fwdT_bwd {T' : Cell m k → Fin (m * k)} {s : Fin (m * k) → Fin (k + 1)}
    (hT' : IsSYT T') (hs : s ∈ Adm T') : fwdT (bwd T' s) = T' := by
  have hsyt := bwd_isSYT hT' hs
  simp only [Adm, mem_filter, mem_univ, true_and] at hs
  obtain ⟨hmono, -⟩ := hs
  funext ⟨r, c⟩
  apply Fin.ext
  show restBelow (bwd T' s) (bwd T' s (r.succ, c)) = T' (r, c)
  have h1 := restBelow_add_rowBelow hsyt.1 (bwd T' s (r.succ, c)).isLt.le
  have h2 : rowBelow (bwd T' s) (bwd T' s (r.succ, c)) = s (T' (r, c)) := by
    unfold rowBelow
    rw [filter_congr (q := fun j : Fin k => (j : ℕ) < s (T' (r, c))) (fun j _ => by
      rw [bwd_zero, bwd_succ]; exact bwd_cross_iff hmono (T' (r, c)) j)]
    exact card_filter_val_lt (Nat.lt_succ_iff.mp (s (T' (r, c))).isLt)
  rw [h2] at h1
  have h3 := bwd_succ T' s r c
  omega

theorem row0_le {T : Cell (m + 1) k → Fin ((m + 1) * k)} (hT : IsSYT T) {j j' : Fin k}
    (h : j ≤ j') : (T (0, j) : ℕ) ≤ T (0, j') := by
  rcases h.eq_or_lt with h' | h'
  · rw [h']
  · exact (row0_lt hT h').le

theorem bwd_fwd {T : Cell (m + 1) k → Fin ((m + 1) * k)} (hT : IsSYT T) :
    bwd (fwdT T) (fwdS T) = T := by
  funext ⟨r, c⟩
  apply Fin.ext
  induction r using Fin.cases with
  | zero =>
    rw [bwd_zero]
    have h5 := restBelow_row0 hT c
    have hcongr : ∀ i : Fin (m * k),
        (fwdS T i : ℕ) ≤ c ↔ (i : ℕ) < restBelow T (T (0, c)) := by
      intro i
      have := lt_card_filter_iff (fun j : Fin k => (T (0, j) : ℕ) ≤ i + j) (fun a b hab hb => by
        have ha := restBelow_row0 hT a
        have hb' := restBelow_row0 hT b
        have := restBelow_mono T (row0_le hT hab)
        omega) c
      beta_reduce at this
      change (c : ℕ) < (fwdS T i : ℕ) ↔ _ at this
      omega
    have : cnt (fwdS T) c = restBelow T (T (0, c)) := by
      unfold cnt
      rw [filter_congr (fun i _ => hcongr i)]
      exact card_filter_val_lt (restBelow_le T _)
    omega
  | succ r =>
    rw [bwd_succ]
    show restBelow T (T (r.succ, c)) + (fwdS T (fwdT T (r, c)) : ℕ) = T (r.succ, c)
    rw [← rowBelow_eq_fwdS hT (r, c)]
    exact restBelow_add_rowBelow hT.1 (Fin.isLt _).le

/-! ### The theorem -/

/-- The two expressions for `B^{(m+1)}_k` agree: the sum over the tableaux of shape `(k^(m+1))`
equals the sum over the tableaux `T'` of shape `(k^m)` and the admissible sequences `s`. -/
theorem Ba_succ_eq_Bb (m k : ℕ) : Ba (m + 1) k = Bb m k := by
  unfold Ba Bb
  rw [sum_sigma', mul_sum]
  refine sum_bij' (fun T _ => ⟨fwdT T, fwdS T⟩) (fun p _ => bwd p.1 p.2) ?_ ?_ ?_ ?_ ?_
  · intro T hT
    have hT : IsSYT T := (mem_filter.mp hT).2
    simp only [mem_sigma, SYT, mem_filter, mem_univ, true_and]
    exact ⟨fwdT_isSYT hT, fwdS_mem hT⟩
  · rintro ⟨T', s⟩ hp
    simp only [mem_sigma, SYT, mem_filter, mem_univ, true_and] at hp ⊢
    exact bwd_isSYT hp.1 hp.2
  · intro T hT
    exact bwd_fwd (mem_filter.mp hT).2
  · rintro ⟨T', s⟩ hp
    simp only [mem_sigma, SYT, mem_filter, mem_univ, true_and] at hp
    have hmono := (mem_filter.mp hp.2).2.1
    show (⟨fwdT (bwd T' s), fwdS (bwd T' s)⟩ :
      (_ : Cell m k → Fin (m * k)) × (Fin (m * k) → Fin (k + 1))) = ⟨T', s⟩
    rw [fwdT_bwd hp.1 hp.2, fwdS_bwd T' hmono]
  · intro T hT
    exact weight_eq (mem_filter.mp hT).2

end YoungMultichains
