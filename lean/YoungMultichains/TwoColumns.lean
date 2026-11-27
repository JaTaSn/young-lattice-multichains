/-
Proposition 2 of `../article/further-comments.org`: the closed form for two columns.
Statement fixed 2026-11-26; do not change it.

Proof (2026-11-26, Claude Fable 5.2). A tableau is encoded by its word `w : Fin (m * 2) → Bool`
(`w t = true` iff the entry `t` lies in column 1); this is a bijection from `SYT m 2` onto the
ballot words with `m` letters `true` (`Ba_two_eq_G`), and the weight of a tableau is a factor 1/2
for every position at or after the first `true`. The total weight `G n q` of the ballot words of
length `n` with `q` letters `true` satisfies a recursion in `n` (`G_succ`, last letter removed),
whose solution is `G n q = (∑ i ∈ Ico q (n + 1 - q), n.choose i) / 2 ^ n` (`G_eq`).
-/
module

public import YoungMultichains.Defs

@[expose] public section

namespace YoungMultichains

namespace TwoCol

open Finset

section Words
variable {n : ℕ}

/-- The number of letters `true` among the first `k` letters of `w`. -/
def cT (w : Fin n → Bool) (k : ℕ) : ℕ :=
  (univ.filter fun t : Fin n => (t : ℕ) < k ∧ w t = true).card

/-- Ballot condition: in every prefix at most half of the letters are `true`. -/
def Bal (w : Fin n → Bool) : Prop := ∀ k ≤ n, 2 * cT w k ≤ k

instance : DecidablePred (Bal (n := n)) := fun w => by unfold Bal; infer_instance

/-- Weight of a word: a factor 1/2 for each position at or after the first `true`. -/
def wt (w : Fin n → Bool) : ℚ := ∏ t : Fin n, if 1 ≤ cT w (t + 1) then (1 / 2 : ℚ) else 1

/-- Total weight of the ballot words of length `n` with `q` letters `true`. -/
def G (n q : ℕ) : ℚ := ∑ w ∈ univ.filter (fun w : Fin n → Bool => Bal w ∧ cT w n = q), wt w

/-- Closed form: `G n q = H n q / 2 ^ n`. -/
def H (n q : ℕ) : ℕ := ∑ i ∈ Ico q (n + 1 - q), n.choose i

lemma cT_snoc_of_le (w : Fin n → Bool) (x : Bool) {k : ℕ} (hk : k ≤ n) :
    cT (Fin.snoc w x : Fin (n + 1) → Bool) k = cT w k := by
  unfold cT
  rw [card_filter, card_filter, Fin.sum_univ_castSucc]
  simp [Nat.not_lt.mpr hk]

lemma cT_snoc_last (w : Fin n → Bool) (x : Bool) :
    cT (Fin.snoc w x : Fin (n + 1) → Bool) (n + 1) = cT w n + if x = true then 1 else 0 := by
  unfold cT
  rw [card_filter, card_filter, Fin.sum_univ_castSucc]
  simp

lemma wt_snoc (w : Fin n → Bool) (x : Bool) :
    wt (Fin.snoc w x : Fin (n + 1) → Bool) =
      wt w * if 1 ≤ cT w n + (if x = true then 1 else 0) then (1 / 2 : ℚ) else 1 := by
  unfold wt
  rw [Fin.prod_univ_castSucc]
  congr 1
  · refine prod_congr rfl fun t _ => ?_
    rw [Fin.val_castSucc, cT_snoc_of_le w x (by omega)]
  · rw [Fin.val_last, cT_snoc_last]

lemma Bal_snoc (w : Fin n → Bool) (x : Bool) :
    Bal (Fin.snoc w x : Fin (n + 1) → Bool) ↔
      Bal w ∧ 2 * (cT w n + if x = true then 1 else 0) ≤ n + 1 := by
  constructor
  · intro h
    refine ⟨fun k hk => ?_, ?_⟩
    · have := h k (by omega)
      rwa [cT_snoc_of_le w x hk] at this
    · have := h (n + 1) le_rfl
      rwa [cT_snoc_last] at this
  · rintro ⟨h1, h2⟩ k hk
    rcases Nat.lt_or_ge n k with h | h
    · obtain rfl : k = n + 1 := by omega
      rwa [cT_snoc_last]
    · rw [cT_snoc_of_le w x h]; exact h1 k h

lemma G_eq_sum (n q : ℕ) :
    G n q = ∑ w : Fin n → Bool, if Bal w ∧ cT w n = q then wt w else 0 := by
  unfold G; rw [sum_filter]

lemma sum_snoc (f : (Fin (n + 1) → Bool) → ℚ) :
    ∑ v, f v = ∑ w : Fin n → Bool, (f (Fin.snoc w false) + f (Fin.snoc w true)) := by
  rw [← (Fin.snocEquiv (fun _ => Bool)).sum_comp, Fintype.sum_prod_type, sum_comm]
  simp only [Fin.snocEquiv, Equiv.coe_fn_mk, Fintype.sum_bool]
  exact sum_congr rfl fun y _ => add_comm _ _

lemma G_zero (q : ℕ) : G 0 q = if q = 0 then 1 else 0 := by
  have h0 : ∀ w : Fin 0 → Bool, cT w 0 = 0 := fun w => by simp [cT]
  have hB : ∀ w : Fin 0 → Bool, Bal w := fun w k hk => by
    obtain rfl : k = 0 := by omega
    simp [h0]
  rw [G_eq_sum]
  simp [h0, hB, wt, eq_comm]

lemma G_succ (n q : ℕ) :
    G (n + 1) q = if 2 * q ≤ n + 1 then
      G n q * (if 1 ≤ q then 1 / 2 else 1) + (if 1 ≤ q then G n (q - 1) * (1 / 2) else 0)
      else 0 := by
  rw [G_eq_sum, sum_snoc]
  simp only [Bal_snoc, cT_snoc_last, wt_snoc, Bool.false_eq_true, ite_false, ite_true, add_zero]
  by_cases h1 : 2 * q ≤ n + 1
  · simp only [h1, ite_true]
    by_cases h2 : 1 ≤ q
    · simp only [h2, ite_true]
      rw [G_eq_sum, G_eq_sum, sum_mul, sum_mul, ← sum_add_distrib]
      refine sum_congr rfl fun w _ => ?_
      generalize cT w n = c
      by_cases hB : Bal w
      · by_cases hc : c = q
        · subst hc
          have hc' : ¬ c + 1 = c := by omega
          have hc'' : ¬ c = c - 1 := by omega
          simp only [hB, h1, h2, hc', hc'', true_and, and_true, and_false, ite_true, ite_false]
          ring
        · by_cases hd : c + 1 = q
          · subst hd
            simp only [hB, h1, h2, hc, Nat.add_sub_cancel, true_and, and_true, and_false, ite_true,
              ite_false]
            ring
          · have hd' : ¬ c = q - 1 := by omega
            simp only [hc, hd, hd', and_false, ite_false]
            ring
      · simp only [hB, false_and, ite_false]
        ring
    · obtain rfl : q = 0 := by omega
      simp only [h2, ite_false]
      rw [G_eq_sum, sum_mul, add_zero]
      refine sum_congr rfl fun w _ => ?_
      generalize cT w n = c
      have h3 : ¬ c + 1 = 0 := by omega
      by_cases hB : Bal w
      · by_cases hc : c = 0
        · subst hc
          simp [hB]
        · simp [hc]
      · simp [hB]
  · simp only [h1, ite_false]
    refine sum_eq_zero fun w _ => ?_
    generalize cT w n = c
    have a1 : ¬ (2 * c ≤ n + 1 ∧ c = q) := by omega
    have a2 : ¬ (2 * (c + 1) ≤ n + 1 ∧ c + 1 = q) := by omega
    simp only [and_assoc, a1, a2, and_false, ite_false, add_zero]

lemma H_zero (q : ℕ) : H 0 q = if q = 0 then 1 else 0 := by
  unfold H
  rcases q with _ | q
  · simp
  · simp

lemma H_succ_zero (n : ℕ) : H (n + 1) 0 = 2 * H n 0 := by
  unfold H
  simp only [Nat.sub_zero, ← range_eq_Ico, Nat.sum_range_choose]
  ring

lemma H_succ_succ (n q : ℕ) (h : 2 * (q + 1) ≤ n + 1) :
    H (n + 1) (q + 1) = H n (q + 1) + H n q := by
  unfold H
  have e1 : n + 1 + 1 - (q + 1) = (n - q) + 1 := by omega
  have e2 : n + 1 - (q + 1) = n - q := by omega
  have e3 : n + 1 - q = (n - q) + 1 := by omega
  rw [e1, e2, e3, ← sum_Ico_add' _ q (n - q) 1]
  simp only [Nat.choose_succ_succ, sum_add_distrib]
  rw [sum_Ico_add' (fun i => n.choose i) q (n - q) 1, sum_eq_sum_Ico_succ_bot (by omega : q < n - q),
    sum_Ico_succ_top (by omega : q + 1 ≤ n - q), sum_eq_sum_Ico_succ_bot (by omega : q < n - q + 1),
    sum_Ico_succ_top (by omega : q + 1 ≤ n - q)]
  ring

lemma H_of_lt (n q : ℕ) (h : ¬ 2 * q ≤ n) : H n q = 0 := by
  unfold H
  rw [Ico_eq_empty (by omega), sum_empty]

theorem G_eq (n q : ℕ) : G n q = (H n q : ℚ) / 2 ^ n := by
  induction n generalizing q with
  | zero => rw [G_zero, H_zero]; split_ifs <;> simp
  | succ n ih =>
    rw [G_succ]
    split_ifs with h1 h2
    · obtain ⟨q, rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
      rw [ih, ih, H_succ_succ n q h1]
      push_cast
      ring
    · obtain rfl : q = 0 := by omega
      rw [ih, H_succ_zero]
      push_cast
      ring
    · rw [H_of_lt _ _ (by omega)]
      simp

theorem G_central (m : ℕ) : G (m * 2) m = (Nat.centralBinom m : ℚ) / 4 ^ m := by
  rw [G_eq]
  have : H (m * 2) m = Nat.centralBinom m := by
    unfold H
    have : m * 2 + 1 - m = m + 1 := by omega
    rw [this, Nat.Ico_succ_singleton, sum_singleton, Nat.centralBinom, mul_comm]
  rw [this, mul_comm, pow_mul]
  norm_num

end Words
section Bridge
variable {m : ℕ}

/-- The word of a two-column tableau: letter `t` is `true` iff the entry `t` is in column 1. -/
def word (T : Cell m 2 → Fin (m * 2)) : Fin (m * 2) → Bool :=
  fun t => decide (∃ i, T (i, 1) = t)

lemma cT_word {T : Cell m 2 → Fin (m * 2)} (hT : Function.Injective T) (k : ℕ) :
    cT (word T) k = (univ.filter fun i : Fin m => (T (i, 1) : ℕ) < k).card := by
  unfold cT word
  have : (univ.filter fun t : Fin (m * 2) => (t : ℕ) < k ∧ decide (∃ i, T (i, 1) = t) = true)
      = (univ.filter fun i : Fin m => (T (i, 1) : ℕ) < k).image (fun i => T (i, 1)) := by
    ext t
    simp only [mem_filter, mem_univ, true_and, decide_eq_true_eq, mem_image]
    constructor
    · rintro ⟨h, i, rfl⟩; exact ⟨i, h, rfl⟩
    · rintro ⟨i, h, rfl⟩; exact ⟨h, i, rfl⟩
  rw [this, card_image_of_injective]
  intro i j h
  simpa using hT h

lemma col_lt {T : Cell m 2 → Fin (m * 2)} (hT : IsSYT T) (i : Fin m) : T (i, 0) < T (i, 1) :=
  hT.2 (i, 0) (i, 1) le_rfl (by simp) (by simp)

lemma Bal_word {T : Cell m 2 → Fin (m * 2)} (hT : IsSYT T) : Bal (word T) := by
  intro k hk
  rw [cT_word hT.1]
  have : ((univ.filter fun i : Fin m => (T (i, 1) : ℕ) < k) ×ˢ (univ : Finset (Fin 2))).card
      ≤ (range k).card := by
    apply card_le_card_of_injOn (fun c => (T c : ℕ))
    · rintro ⟨i, j⟩ hc
      simp only [coe_product, coe_filter, mem_univ, true_and, coe_univ, Set.mem_prod,
        Set.mem_ofPred_eq, Set.mem_univ, and_true] at hc
      simp only [coe_range, Set.mem_Iio]
      fin_cases j
      · exact lt_trans (col_lt hT i) hc
      · exact hc
    · intro c _ d _ h
      exact hT.1 (Fin.ext h)
  simpa [card_product, mul_comm] using this

lemma cT_word_top {T : Cell m 2 → Fin (m * 2)} (hT : Function.Injective T) :
    cT (word T) (m * 2) = m := by
  rw [cT_word hT]; simp

/-- The positions of the letter `x`. -/
def S {n : ℕ} (w : Fin n → Bool) (x : Bool) : Finset (Fin n) := univ.filter fun t => w t = x

lemma card_S_true {n : ℕ} (w : Fin n → Bool) : (S w true).card = cT w n := by
  simp [S, cT]

lemma card_S_false {n : ℕ} (w : Fin n → Bool) : (S w false).card = n - cT w n := by
  have := card_filter_add_card_filter_not (s := (univ : Finset (Fin n)))
    (fun t : Fin n => w t = true)
  simp only [card_univ, Fintype.card_fin, Bool.not_eq_true] at this
  rw [← card_S_true]
  unfold S
  omega

/-- The tableau of a word: column `x` lists the positions of the letter `x` in increasing order. -/
def tab (w : Fin (m * 2) → Bool) (h0 : (S w false).card = m) (h1 : (S w true).card = m) :
    Cell m 2 → Fin (m * 2) :=
  fun c => if c.2 = 0 then (S w false).orderEmbOfFin h0 c.1 else (S w true).orderEmbOfFin h1 c.1

lemma w_emb (w : Fin (m * 2) → Bool) (x : Bool) (h : (S w x).card = m) (i : Fin m) :
    w ((S w x).orderEmbOfFin h i) = x := by
  have := orderEmbOfFin_mem (S w x) h i
  exact (mem_filter.mp this).2

lemma exists_emb (w : Fin (m * 2) → Bool) (x : Bool) (h : (S w x).card = m) (t : Fin (m * 2))
    (ht : w t = x) : ∃ i, (S w x).orderEmbOfFin h i = t := by
  have : t ∈ S w x := by simp [S, ht]
  rw [← image_orderEmbOfFin_univ (S w x) h] at this
  obtain ⟨j, -, rfl⟩ := mem_image.mp this
  exact ⟨j, rfl⟩

lemma key_lt (w : Fin (m * 2) → Bool) (hB : Bal w) (h0 : (S w false).card = m)
    (h1 : (S w true).card = m) (i : Fin m) :
    (S w false).orderEmbOfFin h0 i < (S w true).orderEmbOfFin h1 i := by
  by_contra hlt
  have hne : (S w false).orderEmbOfFin h0 i ≠ (S w true).orderEmbOfFin h1 i := by
    intro h
    have ha := w_emb w false h0 i
    have hb := w_emb w true h1 i
    rw [h, hb] at ha
    exact Bool.noConfusion ha
  have hlt' : (S w true).orderEmbOfFin h1 i < (S w false).orderEmbOfFin h0 i :=
    lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne)
  generalize ha : (S w false).orderEmbOfFin h0 = a at *
  generalize hb : (S w true).orderEmbOfFin h1 = b at *
  have hk := hB ((b i : ℕ) + 1) (by have := (b i).isLt; omega)
  have c1 : (i : ℕ) + 1 ≤ cT w (b i + 1) := by
    unfold cT
    have : ((Iic i).image b).card = i + 1 := by
      rw [card_image_of_injective _ b.injective, Fin.card_Iic]
    rw [← this]
    apply card_le_card
    intro t ht
    obtain ⟨j, hj, rfl⟩ := mem_image.mp ht
    simp only [mem_filter, mem_univ, true_and]
    refine ⟨Nat.lt_succ_of_le (b.monotone (mem_Iic.mp hj)), ?_⟩
    rw [← hb]; exact w_emb w true h1 j
  have c2 : (b i : ℕ) + 1 ≤ cT w (b i + 1) + i := by
    have sub : Iic (b i) ⊆
        (univ.filter fun t : Fin (m * 2) => (t : ℕ) < b i + 1 ∧ w t = true) ∪ (Iio i).image a := by
      intro t ht
      rw [mem_Iic] at ht
      rw [mem_union]
      cases hw : w t
      · right
        obtain ⟨j, rfl⟩ := exists_emb w false h0 t hw
        rw [ha] at ht ⊢
        rw [mem_image]
        refine ⟨j, ?_, rfl⟩
        rw [Finset.mem_Iio]
        have h2 : a j < a i := ht.trans_lt hlt'
        exact (OrderEmbedding.lt_iff_lt a).mp h2
      · left
        simp only [mem_filter, mem_univ, true_and]
        exact ⟨Nat.lt_succ_of_le ht, hw⟩
    have h3 := (card_le_card sub).trans (card_union_le _ _)
    rw [Fin.card_Iic] at h3
    have h4 := (card_image_le (s := Iio i) (f := a)).trans (Fin.card_Iio i).le
    unfold cT
    omega
  omega

lemma tab_isSYT (w : Fin (m * 2) → Bool) (hB : Bal w) (h0 : (S w false).card = m)
    (h1 : (S w true).card = m) : IsSYT (tab w h0 h1) := by
  constructor
  · rintro ⟨i, c⟩ ⟨j, d⟩ h
    fin_cases c <;> fin_cases d <;> simp [tab] at h ⊢
    · exact h
    · have ha := w_emb w false h0 i
      rw [h, w_emb w true h1 j] at ha
      exact Bool.noConfusion ha
    · have ha := w_emb w false h0 j
      rw [← h, w_emb w true h1 i] at ha
      exact Bool.noConfusion ha
    · exact h
  · rintro ⟨i, c⟩ ⟨j, d⟩ hij hcd hne
    fin_cases c <;> fin_cases d <;> simp [tab] at hij hcd hne ⊢
    · exact lt_of_le_of_ne hij hne
    · exact lt_of_lt_of_le (key_lt w hB h0 h1 i) (((S w true).orderEmbOfFin h1).monotone hij)
    · exact lt_of_le_of_ne hij hne

lemma word_tab (w : Fin (m * 2) → Bool) (h0 : (S w false).card = m) (h1 : (S w true).card = m) :
    word (tab w h0 h1) = w := by
  funext t
  unfold word
  cases hw : w t
  · rw [decide_eq_false_iff_not]
    rintro ⟨i, hi⟩
    have := w_emb w true h1 i
    simp only [tab, Fin.isValue, one_ne_zero, ite_false] at hi
    rw [hi, hw] at this
    exact Bool.noConfusion this
  · rw [decide_eq_true_iff]
    obtain ⟨i, hi⟩ := exists_emb w true h1 t hw
    exact ⟨i, by simp [tab, hi]⟩

lemma word_true {T : Cell m 2 → Fin (m * 2)} (i : Fin m) : word T (T (i, 1)) = true := by
  simp [word]

lemma word_false {T : Cell m 2 → Fin (m * 2)} (hT : Function.Injective T) (i : Fin m) :
    word T (T (i, 0)) = false := by
  simp only [word, decide_eq_false_iff_not]
  rintro ⟨j, hj⟩
  simpa using hT hj

lemma tab_word {T : Cell m 2 → Fin (m * 2)} (hT : IsSYT T) (h0 : (S (word T) false).card = m)
    (h1 : (S (word T) true).card = m) : tab (word T) h0 h1 = T := by
  have e0 := orderEmbOfFin_unique h0 (f := fun i => T (i, 0))
    (fun i => by simp [S, word_false hT.1])
    (fun i j hij => hT.2 (i, 0) (j, 0) hij.le le_rfl (by simpa using hij.ne))
  have e1 := orderEmbOfFin_unique h1 (f := fun i => T (i, 1))
    (fun i => by simp [S, word_true])
    (fun i j hij => hT.2 (i, 1) (j, 1) hij.le le_rfl (by simpa using hij.ne))
  funext ⟨i, c⟩
  fin_cases c
  · simpa [tab] using (congrFun e0 i).symm
  · simpa [tab] using (congrFun e1 i).symm

lemma weight_eq {T : Cell m 2 → Fin (m * 2)} (hT : IsSYT T) : weight T = wt (word T) := by
  unfold weight wt
  refine prod_congr rfl fun t _ => ?_
  have hm : 0 < m := by have := t.isLt; omega
  have hbij : Function.Bijective T :=
    (Fintype.bijective_iff_injective_and_card T).2 ⟨hT.1, by simp⟩
  have h00 : T (⟨0, hm⟩, 0) ≤ t := by
    obtain ⟨d, hd⟩ := hbij.2 t
    by_cases h : d = (⟨0, hm⟩, 0)
    · rw [← hd, h]
    · rw [← hd]
      exact (hT.2 (⟨0, hm⟩, 0) d (Nat.zero_le _) (Fin.zero_le _) (Ne.symm h)).le
  have hfr : firstRowCount T t = if T (⟨0, hm⟩, 1) ≤ t then 2 else 1 := by
    unfold firstRowCount
    have : (univ.filter fun c : Cell m 2 => (c.1 : ℕ) = 0 ∧ T c ≤ t) =
        ({(⟨0, hm⟩, 0), (⟨0, hm⟩, 1)} : Finset (Cell m 2)).filter (fun c => T c ≤ t) := by
      ext ⟨i, j⟩
      simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨hi, h⟩
        obtain rfl : i = ⟨0, hm⟩ := Fin.ext hi
        refine ⟨?_, h⟩
        fin_cases j <;> simp
      · rintro ⟨h | h, h'⟩ <;> exact ⟨by rw [h.1], h'⟩
    rw [this, filter_insert, filter_singleton]
    simp only [h00, ite_true]
    split_ifs <;> simp
  have hc : 1 ≤ cT (word T) (t + 1) ↔ T (⟨0, hm⟩, 1) ≤ t := by
    rw [cT_word hT.1, Nat.succ_le_iff, card_pos]
    constructor
    · rintro ⟨i, hi⟩
      simp only [mem_filter, mem_univ, true_and] at hi
      have : T (⟨0, hm⟩, 1) ≤ T (i, 1) := by
        rcases eq_or_ne (⟨0, hm⟩ : Fin m) i with rfl | h
        · exact le_rfl
        · exact (hT.2 (⟨0, hm⟩, 1) (i, 1) (Nat.zero_le _) le_rfl (by simpa using h)).le
      rw [Fin.le_def] at this ⊢
      omega
    · intro h
      refine ⟨⟨0, hm⟩, ?_⟩
      simp only [mem_filter, mem_univ, true_and]
      rw [Fin.le_def] at h
      omega
  rw [hfr]
  by_cases h : T (⟨0, hm⟩, 1) ≤ t
  · simp only [h, hc.2 h, ite_true]
    norm_num
  · have h' : ¬ 1 ≤ cT (word T) (t + 1) := fun h' => h (hc.1 h')
    simp only [h, h', ite_false]
    norm_num

theorem Ba_two_eq_G (m : ℕ) : Ba m 2 = G (m * 2) m := by
  unfold Ba G SYT
  have hc0 : ∀ w : Fin (m * 2) → Bool, cT w (m * 2) = m → (S w false).card = m := fun w h => by
    rw [card_S_false, h]; omega
  have hc1 : ∀ w : Fin (m * 2) → Bool, cT w (m * 2) = m → (S w true).card = m := fun w h => by
    rw [card_S_true, h]
  refine sum_bij' (fun T _ => word T)
    (fun w hw => tab w (hc0 w (mem_filter.mp hw).2.2) (hc1 w (mem_filter.mp hw).2.2)) ?_ ?_ ?_ ?_ ?_
  · intro T hT
    have hT' := (mem_filter.mp hT).2
    exact mem_filter.mpr ⟨mem_univ _, Bal_word hT', cT_word_top hT'.1⟩
  · intro w hw
    exact mem_filter.mpr ⟨mem_univ _, tab_isSYT w (mem_filter.mp hw).2.1 _ _⟩
  · intro T hT
    exact tab_word (mem_filter.mp hT).2 _ _
  · intro w hw
    exact word_tab w _ _
  · intro T hT
    exact weight_eq (mem_filter.mp hT).2

end Bridge

end TwoCol
/-- `B^{(m)}_2 = binom(2m, m) / 4^m`. -/
theorem Ba_two (m : ℕ) : Ba m 2 = (Nat.centralBinom m : ℚ) / 4 ^ m := by
  rw [TwoCol.Ba_two_eq_G, TwoCol.G_central]

end YoungMultichains
