/-
Proposition 5 and the first part of Theorem 1 of `../article/further-comments.org`.
Definitions and statements fixed 2026-11-26 by Claude Fable 5.2 (jts-mex); do not change them.

The number of partitions of `n` with exactly `k` parts is `ppExact 1 k n` (one row, weakly
decreasing, positive entries, sum `n`); `Partitions.lean` identifies it with Mathlib's
`Nat.Partition`. The average of the paper is `ppExact m k n / ppExact 1 k n`.
-/
module

public import YoungMultichains.Exact
public import YoungMultichains.Coeff

@[expose] public section

namespace YoungMultichains

open Asymptotics Filter

/-! ### The first-row counts of a tableau -/

lemma isSYT_bijective {m k : ℕ} {T : Cell m k → Fin (m * k)} (hT : IsSYT T) :
    Function.Bijective T :=
  (Fintype.bijective_iff_injective_and_card T).2 ⟨hT.1, by simp⟩

lemma firstRowCount_pos {m k : ℕ} {T : Cell m k → Fin (m * k)} (hT : IsSYT T)
    (t : Fin (m * k)) : 1 ≤ firstRowCount T t := by
  obtain ⟨c, hc⟩ := (isSYT_bijective hT).2 ⟨0, t.pos⟩
  have h0 := rowZero_mem hT c (by rw [hc])
  rw [Finset.mem_filter] at h0
  apply Finset.card_pos.2
  exact ⟨c, Finset.mem_filter.2 ⟨Finset.mem_univ _, h0.2, by
    rw [hc]; exact Fin.le_def.2 (Nat.zero_le _)⟩⟩

lemma firstRowCount_zero {m k : ℕ} {T : Cell m k → Fin (m * k)} (hT : IsSYT T)
    (t : Fin (m * k)) (ht : (t : ℕ) = 0) : firstRowCount T t = 1 := by
  apply le_antisymm _ (firstRowCount_pos hT t)
  apply Finset.card_le_one.2
  intro a ha b hb
  rw [Finset.mem_filter] at ha hb
  apply hT.1
  apply Fin.ext
  have h1 : (T a : ℕ) ≤ t := Fin.le_def.1 ha.2.2
  have h2 : (T b : ℕ) ≤ t := Fin.le_def.1 hb.2.2
  omega

/-! ### Step 2: the asymptotics of `ppCount` -/

theorem ppCount_asymp (m k : ℕ) :
    (fun n : ℕ => (ppCount (m + 1) (k + 1) n : ℝ) -
        ((Ba (m + 1) (k + 1) : ℚ) : ℝ) * (n : ℝ) ^ ((m + 1) * (k + 1) - 1) /
          ((((m + 1) * (k + 1) - 1).factorial : ℕ) : ℝ))
      =O[atTop] fun n : ℕ => (n : ℝ) ^ ((((m + 1) * (k + 1) : ℕ) : ℤ) - 2) := by
  have key : ∀ n : ℕ,
      (∑ T ∈ SYT (m + 1) (k + 1),
        (((PowerSeries.coeff n
            ((PowerSeries.X : PowerSeries ℚ) ^ eExp T *
              ∏ t : Fin ((m + 1) * (k + 1)),
                (1 - (PowerSeries.X : PowerSeries ℚ) ^ firstRowCount T t)⁻¹) : ℚ) : ℝ) -
          (n : ℝ) ^ ((m + 1) * (k + 1) - 1) /
            ((((m + 1) * (k + 1) - 1).factorial : ℝ) *
              ∏ t : Fin ((m + 1) * (k + 1)), (firstRowCount T t : ℝ)))) =
      (ppCount (m + 1) (k + 1) n : ℝ) -
        ((Ba (m + 1) (k + 1) : ℚ) : ℝ) * (n : ℝ) ^ ((m + 1) * (k + 1) - 1) /
          ((((m + 1) * (k + 1) - 1).factorial : ℕ) : ℝ) := by
    intro n
    have h := congrArg (PowerSeries.coeff n) (ppCount_series (m + 1) (k + 1))
    rw [PowerSeries.coeff_mk, map_sum] at h
    rw [Finset.sum_sub_distrib, ← Rat.cast_sum, ← h, Rat.cast_natCast]
    congr 1
    unfold Ba weight
    rw [Rat.cast_sum, Finset.sum_mul, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro T _
    push_cast
    simp only [one_div, Finset.prod_inv_distrib]
    rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv]
    ring
  have hs := IsBigO.fun_sum (l := atTop) (s := SYT (m + 1) (k + 1))
    (g := fun n : ℕ => (n : ℝ) ^ ((((m + 1) * (k + 1) : ℕ) : ℤ) - 2))
    (fun T hT => coeff_asymp (firstRowCount T)
      (firstRowCount_pos (Finset.mem_filter.1 hT).2)
      ⟨⟨0, Nat.succ_mul_succ m k ▸ Nat.succ_pos _⟩,
        firstRowCount_zero (Finset.mem_filter.1 hT).2 _ rfl⟩ (eExp T))
  exact hs.congr_left key

lemma zpow_isBigO_of_le {a b : ℤ} (h : a ≤ b) :
    (fun n : ℕ => (n : ℝ) ^ a) =O[atTop] fun n : ℕ => (n : ℝ) ^ b := by
  apply IsBigO.of_bound 1
  filter_upwards [eventually_ge_atTop 1] with n hn
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rw [one_mul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  exact zpow_le_zpow_right₀ h1 h

/-! ### Step 3: the subtracted term -/

lemma ppCount_prev (m k : ℕ) :
    (fun n : ℕ => (ppCount (m + 1) k n : ℝ))
      =O[atTop] fun n : ℕ => (n : ℝ) ^ ((((m + 1) * (k + 1) : ℕ) : ℤ) - 2) := by
  cases k with
  | zero =>
    apply IsBigO.of_bound 0
    filter_upwards [eventually_ge_atTop 1] with n hn
    have h0 : ppCount (m + 1) 0 n = 0 := by
      unfold ppCount
      simp
      omega
    simp [h0]
  | succ k =>
    obtain ⟨M, hM⟩ : ∃ M, (m + 1) * (k + 1) = M + 1 := ⟨m * (k + 1) + k, by ring⟩
    have hM' : (m + 1) * (k + 1 + 1) = M + 1 + (m + 1) := by rw [← hM]; ring
    have h := ppCount_asymp m k
    rw [hM] at h
    simp only [Nat.add_sub_cancel] at h
    rw [hM']
    have hmain : (fun n : ℕ => ((Ba (m + 1) (k + 1) : ℚ) : ℝ) * (n : ℝ) ^ M /
        ((M.factorial : ℕ) : ℝ)) =O[atTop] fun n : ℕ => (n : ℝ) ^ (M : ℤ) := by
      have := (isBigO_refl (fun n : ℕ => (n : ℝ) ^ (M : ℤ)) atTop).const_mul_left
        (((Ba (m + 1) (k + 1) : ℚ) : ℝ) / ((M.factorial : ℕ) : ℝ))
      refine this.congr_left ?_
      intro n
      rw [zpow_natCast]
      ring
    have h1 := h.trans (zpow_isBigO_of_le (b := (((M + 1 + (m + 1) : ℕ) : ℤ) - 2))
      (by push_cast; omega))
    have h2 := hmain.trans (zpow_isBigO_of_le (b := (((M + 1 + (m + 1) : ℕ) : ℤ) - 2))
      (by push_cast; omega))
    refine (h1.add h2).congr_left ?_
    intro n
    ring

/-- Proposition 5 of the paper, for `m + 1` rows and `k + 1` columns: with `N = (m+1)(k+1)`,
`C_{k+1,n} = B n^(N-1) / (N-1)! + O(n^(N-2))`. -/
theorem ppExact_asymp (m k : ℕ) :
    (fun n : ℕ => (ppExact (m + 1) (k + 1) n : ℝ) -
        ((Ba (m + 1) (k + 1) : ℚ) : ℝ) * (n : ℝ) ^ ((m + 1) * (k + 1) - 1) /
          ((((m + 1) * (k + 1) - 1).factorial : ℕ) : ℝ))
      =O[atTop] fun n : ℕ => (n : ℝ) ^ ((((m + 1) * (k + 1) : ℕ) : ℤ) - 2) := by
  refine ((ppCount_asymp m k).sub (ppCount_prev m k)).congr_left ?_
  intro n
  have h := ppExact_add_ppCount m k n
  have h' : (ppExact (m + 1) (k + 1) n : ℝ) =
      (ppCount (m + 1) (k + 1) n : ℝ) - (ppCount (m + 1) k n : ℝ) := by
    rw [← h]; push_cast; ring
  rw [h']
  ring

/-! ### One row -/

lemma oneRow_val {n : ℕ} {T : Cell 1 n → Fin (1 * n)} (hT : IsSYT T) (c : Cell 1 n) :
    (T c : ℕ) = c.2 := by
  let f : Fin n → Fin n := fun j => Fin.cast (one_mul n) (T (0, j))
  have hf : StrictMono f := by
    intro i j hij
    have := hT.2 (0, i) (0, j) le_rfl hij.le (by
      intro e; exact hij.ne (congrArg Prod.snd e))
    exact this
  have h1 : c.2 ≤ f c.2 := hf.le_apply
  have h2 : f c.2 ≤ c.2 := hf.dual.le_apply (x := OrderDual.toDual c.2)
  have h3 : f c.2 = c.2 := le_antisymm h2 h1
  have hc : c = (0, c.2) := Prod.ext (Subsingleton.elim _ _) rfl
  have h4 : ((f c.2 : Fin n) : ℕ) = (T c : ℕ) := by rw [hc]; rfl
  rw [← h4, h3]

lemma oneRow_firstRowCount {n : ℕ} {T : Cell 1 n → Fin (1 * n)} (hT : IsSYT T)
    (t : Fin (1 * n)) : firstRowCount T t = (t : ℕ) + 1 := by
  unfold firstRowCount
  have e : (Finset.univ.filter fun c : Cell 1 n => (c.1 : ℕ) = 0 ∧ T c ≤ t).image T =
      Finset.Iic t := by
    ext s
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iic]
    constructor
    · rintro ⟨c, ⟨-, h⟩, rfl⟩
      exact h
    · intro h
      obtain ⟨c, rfl⟩ := (isSYT_bijective hT).2 s
      exact ⟨c, ⟨by simp, h⟩, rfl⟩
  rw [← Finset.card_image_of_injective _ hT.1, e, Fin.card_Iic]

theorem Ba_one_row (n : ℕ) : Ba 1 n = 1 / (n.factorial : ℚ) := by
  let T0 : Cell 1 n → Fin (1 * n) := fun c => Fin.cast (one_mul n).symm c.2
  have hT0 : IsSYT T0 := by
    refine ⟨?_, ?_⟩
    · intro c d h
      refine Prod.ext (Subsingleton.elim _ _) ?_
      exact Fin.cast_injective _ h
    · intro c d _ h2 hne
      have : c.2 ≠ d.2 := fun e => hne (Prod.ext (Subsingleton.elim _ _) e)
      exact Fin.lt_def.2 (lt_of_le_of_ne (Fin.le_def.1 h2) (fun e => this (Fin.ext e)))
  have hS : SYT 1 n = {T0} := by
    rw [Finset.eq_singleton_iff_unique_mem]
    refine ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hT0⟩, ?_⟩
    intro T hT
    funext c
    apply Fin.ext
    rw [oneRow_val (Finset.mem_filter.1 hT).2, oneRow_val hT0]
  unfold Ba weight
  rw [hS, Finset.sum_singleton]
  simp only [oneRow_firstRowCount hT0]
  have := Fin.prod_univ_eq_prod_range (fun i : ℕ => (1 : ℚ) / ((i + 1 : ℕ) : ℚ)) (1 * n)
  rw [this, one_mul]
  simp only [one_div, Finset.prod_inv_distrib]
  rw [← Nat.cast_prod, Finset.prod_range_add_one_eq_factorial]

/-! ### The division -/

lemma div_asymp (u v : ℕ → ℝ) (α β : ℝ) (hβ : 0 < β) (q d : ℕ)
    (hu : (fun n : ℕ => u n - α * (n : ℝ) ^ (q + d)) =O[atTop]
      fun n : ℕ => (n : ℝ) ^ (((q + d : ℕ) : ℤ) - 1))
    (hv : (fun n : ℕ => v n - β * (n : ℝ) ^ q) =O[atTop]
      fun n : ℕ => (n : ℝ) ^ ((q : ℤ) - 1)) :
    (fun n : ℕ => u n / v n - α / β * (n : ℝ) ^ d) =O[atTop]
      fun n : ℕ => (n : ℝ) ^ ((d : ℤ) - 1) := by
  obtain ⟨C, hC⟩ := hv.bound
  have hvlow : ∀ᶠ n : ℕ in atTop, β / 2 * (n : ℝ) ^ q ≤ v n := by
    filter_upwards [hC, eventually_ge_atTop 1, eventually_ge_atTop ⌈2 * C / β⌉₊] with n hn h1 h2
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast h1
    have hn0 : (0 : ℝ) < n := by linarith
    have h3 : 2 * C / β ≤ n := Nat.ceil_le.1 h2
    have h3' : 2 * C ≤ n * β := by rwa [div_le_iff₀ hβ] at h3
    rw [Real.norm_eq_abs, Real.norm_eq_abs, zpow_sub_one₀ hn0.ne', zpow_natCast,
      abs_of_nonneg (show (0 : ℝ) ≤ (n : ℝ) ^ q * (n : ℝ)⁻¹ by positivity)] at hn
    have h4 : C * ((n : ℝ) ^ q * (n : ℝ)⁻¹) ≤ β / 2 * (n : ℝ) ^ q := by
      have hq : 0 ≤ (n : ℝ) ^ q * (n : ℝ)⁻¹ := by positivity
      have h5 : C * ((n : ℝ) ^ q * (n : ℝ)⁻¹) ≤ (n * β / 2) * ((n : ℝ) ^ q * (n : ℝ)⁻¹) :=
        mul_le_mul_of_nonneg_right (by linarith) hq
      have e : (n * β / 2) * ((n : ℝ) ^ q * (n : ℝ)⁻¹) = β / 2 * (n : ℝ) ^ q := by
        field_simp
      linarith
    have := (abs_le.1 (hn.trans h4)).1
    linarith
  have hw : (fun n : ℕ => β * (u n - α * (n : ℝ) ^ (q + d)) -
      (α * (v n - β * (n : ℝ) ^ q)) * (n : ℝ) ^ d) =O[atTop]
      fun n : ℕ => (n : ℝ) ^ (((q + d : ℕ) : ℤ) - 1) := by
    refine (hu.const_mul_left β).sub ?_
    have := (hv.const_mul_left α).mul (isBigO_refl (fun n : ℕ => (n : ℝ) ^ d) atTop)
    refine this.congr' EventuallyEq.rfl ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    rw [← zpow_natCast (n : ℝ) d, ← zpow_add₀ hn0]
    congr 1
    push_cast
    ring
  have hinv : (fun n : ℕ => (v n)⁻¹) =O[atTop] fun n : ℕ => (n : ℝ) ^ (-(q : ℤ)) := by
    apply IsBigO.of_bound (2 / β)
    filter_upwards [hvlow, eventually_ge_atTop 1] with n hn h1
    have hn0 : (0 : ℝ) < n := by exact_mod_cast h1
    have hpos : 0 < β / 2 * (n : ℝ) ^ q := by positivity
    rw [Real.norm_of_nonneg (inv_nonneg.2 (hpos.le.trans hn)),
      Real.norm_of_nonneg (by positivity), zpow_neg, zpow_natCast]
    calc (v n)⁻¹ ≤ (β / 2 * (n : ℝ) ^ q)⁻¹ := inv_anti₀ hpos hn
      _ = 2 / β * ((n : ℝ) ^ q)⁻¹ := by field_simp
  have := (hw.mul hinv).const_mul_left β⁻¹
  refine this.congr' ?_ ?_
  · filter_upwards [hvlow, eventually_ge_atTop 1] with n hn h1
    have hn0 : (0 : ℝ) < n := by exact_mod_cast h1
    have hv0 : v n ≠ 0 := (lt_of_lt_of_le (by positivity) hn).ne'
    rw [pow_add]
    field_simp
    ring
  · filter_upwards [eventually_ge_atTop 1] with n h1
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    rw [← zpow_add₀ hn0]
    congr 1
    push_cast
    ring

/-- The growth constant `G^{(m)}_k = k! (k-1)! / (mk-1)! · B^{(m)}_k` of Theorem 1. -/
def Gconst (m k : ℕ) : ℚ :=
  ((k.factorial : ℚ) * ((k - 1).factorial : ℚ)) / ((m * k - 1).factorial : ℚ) * Ba m k

/-- The first part of Theorem 1, for `m + 1` rows and `k + 1` parts: the average
`C_{k+1,n} / c_{k+1,n}` is `G n^(m(k+1)) (1 + O(1/n))`, stated as
`A - G n^(m(k+1)) = O(n^(m(k+1) - 1))`. -/
theorem average_asymp (m k : ℕ) :
    (fun n : ℕ => (ppExact (m + 1) (k + 1) n : ℝ) / (ppExact 1 (k + 1) n : ℝ) -
        ((Gconst (m + 1) (k + 1) : ℚ) : ℝ) * (n : ℝ) ^ (m * (k + 1)))
      =O[atTop] fun n : ℕ => (n : ℝ) ^ (((m * (k + 1) : ℕ) : ℤ) - 1) := by
  have hN : (m + 1) * (k + 1) = k + m * (k + 1) + 1 := by ring
  have hu := ppExact_asymp m k
  rw [hN] at hu
  simp only [Nat.add_sub_cancel] at hu
  have hv := ppExact_asymp 0 k
  simp only [zero_add, one_mul, Nat.add_sub_cancel, Ba_one_row] at hv
  have hβ : (0 : ℝ) < 1 / (((k + 1).factorial : ℝ) * (k.factorial : ℝ)) := by positivity
  have key := div_asymp (fun n => (ppExact (m + 1) (k + 1) n : ℝ))
    (fun n => (ppExact 1 (k + 1) n : ℝ))
    (((Ba (m + 1) (k + 1) : ℚ) : ℝ) / (((k + m * (k + 1)).factorial : ℕ) : ℝ))
    (1 / (((k + 1).factorial : ℝ) * (k.factorial : ℝ))) hβ k (m * (k + 1))
    (hu.congr (fun n => by ring) (fun n => by congr 1; push_cast; ring))
    (hv.congr (fun n => by push_cast; ring) (fun n => by congr 1; push_cast; ring))
  refine key.congr (fun n => ?_) (fun n => rfl)
  unfold Gconst
  rw [hN]
  simp only [Nat.add_sub_cancel]
  push_cast
  field_simp

end YoungMultichains
