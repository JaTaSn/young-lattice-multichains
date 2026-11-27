/-
Lemma 3 of `../article/further-comments.org`: Stanley's formula for the plane partitions
of the rectangle, as an identity of power series in one variable per cell.
Definitions and statement fixed 2026-11-26 by Claude Fable 5.2 (jts-mex); do not change them.

Conventions as in `Defs.lean` (0-based). An exponent vector `π : Cell m k →₀ ℕ` is read as an
array on the rectangle; it is a plane partition if it weakly decreases from north-west to
south-east.
-/
module

public import YoungMultichains.Defs

@[expose] public section

namespace YoungMultichains

open Finset

/-- `π` is a plane partition on the rectangle: weakly decreasing along rows and down columns. -/
def IsPP {m k : ℕ} (π : Cell m k →₀ ℕ) : Prop :=
  ∀ c d : Cell m k, c.1 ≤ d.1 → c.2 ≤ d.2 → π d ≤ π c

instance {m k : ℕ} : DecidablePred (IsPP (m := m) (k := k)) := fun π => by
  unfold IsPP; infer_instance

/-- The generating function of the plane partitions on the rectangle: the coefficient of `x^π`
is `1` if `π` is a plane partition and `0` otherwise. -/
def ppSeries (m k : ℕ) : MvPowerSeries (Cell m k) ℚ := fun π => if IsPP π then 1 else 0

/-- The set `D(T)` of the paper, 0-based: the entries `t` such that the cell with entry `t + 1`
lies in a row strictly above the row of the cell with entry `t`. -/
def desc {m k : ℕ} (T : Cell m k → Fin (m * k)) : Finset (Fin (m * k)) :=
  univ.filter fun t => ∃ c d : Cell m k, T c = t ∧ (T d : ℕ) = (t : ℕ) + 1 ∧ d.1 < c.1

/-- The monomial `u_t(T)`: the product of the variables of the cells with entry at most `t`. -/
noncomputable def u {m k : ℕ} (T : Cell m k → Fin (m * k)) (t : Fin (m * k)) :
    MvPowerSeries (Cell m k) ℚ :=
  ∏ c ∈ univ.filter (fun c : Cell m k => T c ≤ t), MvPowerSeries.X c

/-!
### The algebraic part, for an arbitrary bijection `T : σ → Fin n` and an arbitrary set `D`

`val T π s` is the value of `π` at the cell with entry `s` (and `0` if `s ≥ n`).
`Cond T D A π` says `val (t+1) + [t ∈ D] ≤ val t` for all `t`, with equality for `t ∈ A`.
`F T D A` is the indicator series of `Cond T D A`. Multiplying by `1 - x^{E t}` moves `t` into `A`.
-/

section General

variable {σ : Type*} [Fintype σ] {n : ℕ}

/-- The value of `π` at the cell with entry `s`, as a sum to avoid choosing an inverse. -/
def val (T : σ → Fin n) (π : σ →₀ ℕ) (s : ℕ) : ℕ :=
  ∑ c ∈ univ.filter (fun c => (T c : ℕ) = s), π c

lemma val_eq {T : σ → Fin n} (hT : Function.Injective T) (π : σ →₀ ℕ) (c : σ) (s : ℕ)
    (h : (T c : ℕ) = s) : val T π s = π c := by
  subst h
  unfold val
  rw [Finset.sum_eq_single c]
  · intro b hb hbc
    exact absurd (hT (Fin.ext (by simpa using hb))) hbc
  · simp

lemma val_ge (T : σ → Fin n) (π : σ →₀ ℕ) {s : ℕ} (h : n ≤ s) : val T π s = 0 := by
  unfold val
  apply Finset.sum_eq_zero
  intro c hc
  have h1 : (T c : ℕ) = s := by simpa using hc
  have := (T c).isLt
  omega

lemma val_sub {T : σ → Fin n} (hT : Function.Bijective T) (π ρ : σ →₀ ℕ) (s : ℕ) :
    val T (π - ρ) s = val T π s - val T ρ s := by
  by_cases h : s < n
  · obtain ⟨c, hc⟩ := hT.2 ⟨s, h⟩
    have hc' : (T c : ℕ) = s := by rw [hc]
    rw [val_eq hT.1 _ c s hc', val_eq hT.1 _ c s hc', val_eq hT.1 _ c s hc', Finsupp.tsub_apply]
  · rw [val_ge _ _ (not_lt.1 h), val_ge _ _ (not_lt.1 h), val_ge _ _ (not_lt.1 h)]

lemma val_sum (T : σ → Fin n) {ι : Type*} (D : Finset ι) (ρ : ι → σ →₀ ℕ) (s : ℕ) :
    val T (∑ t ∈ D, ρ t) s = ∑ t ∈ D, val T (ρ t) s := by
  unfold val
  simp only [Finsupp.coe_finsetSum, Finset.sum_apply]
  exact Finset.sum_comm

/-- The exponent vector of `u_t`: the indicator of the cells with entry at most `t`. -/
noncomputable def E (T : σ → Fin n) (t : Fin n) : σ →₀ ℕ :=
  ∑ c ∈ univ.filter (fun c => T c ≤ t), Finsupp.single c 1

lemma E_apply (T : σ → Fin n) (t : Fin n) (c : σ) : E T t c = if T c ≤ t then 1 else 0 := by
  classical
  simp [E, Finsupp.single_apply]

lemma val_E {T : σ → Fin n} (hT : Function.Bijective T) (t : Fin n) (s : ℕ) :
    val T (E T t) s = if s ≤ (t : ℕ) then 1 else 0 := by
  by_cases h : s < n
  · obtain ⟨c, hc⟩ := hT.2 ⟨s, h⟩
    have hc' : (T c : ℕ) = s := by rw [hc]
    rw [val_eq hT.1 _ c s hc', E_apply]
    simp [Fin.le_def, hc']
  · rw [val_ge _ _ (not_lt.1 h), ite_eq_right]
    have := t.isLt
    omega

lemma E_le_iff {T : σ → Fin n} (hT : Function.Bijective T) (t : Fin n) (π : σ →₀ ℕ) :
    E T t ≤ π ↔ ∀ s : ℕ, s ≤ (t : ℕ) → 1 ≤ val T π s := by
  constructor
  · intro hle s hs
    have h : s < n := lt_of_le_of_lt hs t.isLt
    obtain ⟨c, hc⟩ := hT.2 ⟨s, h⟩
    have hc' : (T c : ℕ) = s := by rw [hc]
    rw [val_eq hT.1 _ c s hc']
    have h2 := hle c
    rw [E_apply, ite_eq_left (by rw [Fin.le_def, hc']; exact hs)] at h2
    exact h2
  · intro h c
    rw [E_apply]
    split_ifs with h1
    · rw [← val_eq hT.1 π c _ rfl]
      exact h _ h1
    · exact Nat.zero_le _

/-- `val (t+1) + [t ∈ D] ≤ val t` for all `t`, with equality for `t ∈ A`. -/
def Cond (T : σ → Fin n) (D A : Finset (Fin n)) (π : σ →₀ ℕ) : Prop :=
  ∀ t : Fin n, val T π (t + 1) + (if t ∈ D then 1 else 0) ≤ val T π t ∧
    (t ∈ A → val T π t = val T π (t + 1) + (if t ∈ D then 1 else 0))

lemma Cond.succ_le {T : σ → Fin n} {D A : Finset (Fin n)} {π : σ →₀ ℕ} (h : Cond T D A π)
    (s : ℕ) : val T π (s + 1) ≤ val T π s := by
  by_cases hs : s < n
  · exact le_trans (Nat.le_add_right _ _) (h ⟨s, hs⟩).1
  · rw [val_ge _ _ (by omega)]
    exact Nat.zero_le _

lemma Cond.antitone {T : σ → Fin n} {D A : Finset (Fin n)} {π : σ →₀ ℕ} (h : Cond T D A π)
    {s t : ℕ} (hst : s ≤ t) : val T π t ≤ val T π s :=
  antitone_nat_of_succ_le h.succ_le hst

lemma val_sub_E {T : σ → Fin n} (hT : Function.Bijective T) (t : Fin n) (π : σ →₀ ℕ) (s : ℕ) :
    val T (π - E T t) s = val T π s - if s ≤ (t : ℕ) then 1 else 0 := by
  rw [val_sub hT, val_E hT]

lemma cond_of_sub {T : σ → Fin n} (hT : Function.Bijective T) {D A : Finset (Fin n)}
    {t : Fin n} (htA : t ∉ A) {π : σ →₀ ℕ} (hle : E T t ≤ π) (hC : Cond T D A (π - E T t)) :
    Cond T D A π := by
  intro t'
  obtain ⟨h1, h2⟩ := hC t'
  rw [val_sub_E hT, val_sub_E hT] at h1 h2
  have p1 := (E_le_iff hT t π).1 hle t'
  have p2 := (E_le_iff hT t π).1 hle (t' + 1)
  have hne : t' ∈ A → (t' : ℕ) ≠ t := fun h e => htA (by rwa [← Fin.ext e])
  generalize (if t' ∈ D then 1 else 0 : ℕ) = χ at *
  refine ⟨?_, fun hA => ?_⟩
  · split_ifs at h1 <;> omega
  · have h2 := h2 hA
    have hne := hne hA
    split_ifs at h2 <;> omega

lemma sub_of_cond {T : σ → Fin n} (hT : Function.Bijective T) {D A : Finset (Fin n)}
    {t : Fin n} {π : σ →₀ ℕ} (hC : Cond T D A π) (hn : ¬ Cond T D (insert t A) π) :
    E T t ≤ π ∧ Cond T D A (π - E T t) := by
  have hgt : val T π (t + 1) + (if t ∈ D then 1 else 0) < val T π t := by
    by_contra hcon
    apply hn
    intro t'
    refine ⟨(hC t').1, fun hA => ?_⟩
    rcases Finset.mem_insert.1 hA with rfl | hA
    · have := (hC t').1
      omega
    · exact (hC t').2 hA
  have hpos : ∀ s : ℕ, s ≤ (t : ℕ) → 1 ≤ val T π s := by
    intro s hs
    have := hC.antitone hs
    omega
  refine ⟨(E_le_iff hT t π).2 hpos, ?_⟩
  intro t'
  obtain ⟨h1, h2⟩ := hC t'
  rw [val_sub_E hT, val_sub_E hT]
  have p1 := hpos t'
  have p2 := hpos (t' + 1)
  rcases lt_trichotomy (t' : ℕ) (t : ℕ) with hlt | heq | hgt'
  · have p1 := p1 (by omega)
    have p2 := p2 (by omega)
    generalize (if t' ∈ D then 1 else 0 : ℕ) = χ at *
    rw [ite_eq_left (by omega), ite_eq_left (by omega)]
    exact ⟨by omega, fun hA => by have := h2 hA; omega⟩
  · have : t' = t := Fin.ext heq
    subst this
    generalize (if t' ∈ D then 1 else 0 : ℕ) = χ at *
    rw [ite_eq_left le_rfl, ite_eq_right (by omega)]
    exact ⟨by omega, fun hA => by have := h2 hA; omega⟩
  · generalize (if t' ∈ D then 1 else 0 : ℕ) = χ at *
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    exact ⟨by omega, fun hA => by have := h2 hA; omega⟩

lemma not_sub_of_cond_insert {T : σ → Fin n} (hT : Function.Bijective T) {D A : Finset (Fin n)}
    {t : Fin n} {π : σ →₀ ℕ} (hC : Cond T D (insert t A) π) :
    Cond T D A π ∧ ¬ (E T t ≤ π ∧ Cond T D A (π - E T t)) := by
  refine ⟨fun t' => ⟨(hC t').1, fun hA => (hC t').2 (Finset.mem_insert_of_mem hA)⟩, ?_⟩
  rintro ⟨hle, hC'⟩
  have h1 := (hC' t).1
  rw [val_sub_E hT, val_sub_E hT] at h1
  have h2 := (hC t).2 (Finset.mem_insert_self _ _)
  have p1 := (E_le_iff hT t π).1 hle t le_rfl
  rw [ite_eq_left le_rfl, ite_eq_right (by omega)] at h1
  omega

open Classical in
/-- The indicator series of `Cond T D A`. -/
noncomputable def F (T : σ → Fin n) (D A : Finset (Fin n)) : MvPowerSeries σ ℚ :=
  fun π => if Cond T D A π then 1 else 0

open Classical in
lemma coeff_F (T : σ → Fin n) (D A : Finset (Fin n)) (π : σ →₀ ℕ) :
    MvPowerSeries.coeff π (F T D A) = if Cond T D A π then 1 else 0 := rfl

lemma F_peel {T : σ → Fin n} (hT : Function.Bijective T) (D : Finset (Fin n))
    {A : Finset (Fin n)} {t : Fin n} (htA : t ∉ A) :
    F T D A * (1 - MvPowerSeries.monomial (E T t) 1) = F T D (insert t A) := by
  classical
  ext π
  rw [mul_sub, mul_one, map_sub, MvPowerSeries.coeff_mul_monomial, coeff_F, coeff_F, coeff_F,
    mul_one]
  by_cases h1 : Cond T D (insert t A) π
  · obtain ⟨h2, h3⟩ := not_sub_of_cond_insert hT h1
    rw [ite_eq_left h1, ite_eq_left h2]
    by_cases h4 : E T t ≤ π
    · rw [ite_eq_left h4, ite_eq_right (fun h => h3 ⟨h4, h⟩), sub_zero]
    · rw [ite_eq_right h4, sub_zero]
  · rw [ite_eq_right h1]
    by_cases h2 : Cond T D A π
    · obtain ⟨h3, h4⟩ := sub_of_cond hT h2 h1
      rw [ite_eq_left h2, ite_eq_left h3, ite_eq_left h4, sub_self]
    · rw [ite_eq_right h2]
      by_cases h4 : E T t ≤ π
      · rw [ite_eq_left h4, ite_eq_right (fun h => h2 (cond_of_sub hT htA h4 h)), sub_zero]
      · rw [ite_eq_right h4, sub_zero]

lemma F_mul_prod {T : σ → Fin n} (hT : Function.Bijective T) (D A : Finset (Fin n)) :
    F T D ∅ * ∏ t ∈ A, (1 - MvPowerSeries.monomial (E T t) 1) = F T D A := by
  induction A using Finset.induction_on with
  | empty => simp
  | insert t A ht ih =>
    rw [Finset.prod_insert ht, mul_comm (1 - _) _, ← mul_assoc, ih]
    exact F_peel hT D ht

omit [Fintype σ] in
lemma prod_monomial {ι : Type*} (s : Finset ι) (f : ι → σ →₀ ℕ) :
    ∏ c ∈ s, MvPowerSeries.monomial (f c) (1 : ℚ) = MvPowerSeries.monomial (∑ c ∈ s, f c) 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [MvPowerSeries.monomial_zero_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, MvPowerSeries.monomial_mul_monomial,
      mul_one]

lemma cond_sum_E {T : σ → Fin n} (hT : Function.Bijective T) (D : Finset (Fin n)) :
    Cond T D univ (∑ t ∈ D, E T t) := by
  have key : ∀ t : Fin n, val T (∑ t ∈ D, E T t) t =
      val T (∑ t ∈ D, E T t) (t + 1) + (if t ∈ D then 1 else 0) := by
    intro s
    rw [val_sum, val_sum]
    simp only [val_E hT]
    have : (if s ∈ D then 1 else 0 : ℕ) = ∑ t ∈ D, if t = s then 1 else 0 := by
      rw [Finset.sum_ite_eq' D s]
    rw [this, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro t _
    split_ifs <;> omega
  intro t
  exact ⟨(key t).ge, fun _ => key t⟩

lemma cond_univ_unique {T : σ → Fin n} (hT : Function.Bijective T) {D : Finset (Fin n)}
    {π ρ : σ →₀ ℕ} (h1 : Cond T D univ π) (h2 : Cond T D univ ρ) : π = ρ := by
  have key : ∀ j s : ℕ, s + j = n → val T π s = val T ρ s := by
    intro j
    induction j with
    | zero =>
      intro s hs
      rw [val_ge _ _ (by omega), val_ge _ _ (by omega)]
    | succ j ih =>
      intro s hs
      have hlt : s < n := by omega
      have a := (h1 ⟨s, hlt⟩).2 (mem_univ _)
      have b := (h2 ⟨s, hlt⟩).2 (mem_univ _)
      have c := ih (s + 1) (by omega)
      simp only at a b
      omega
  ext c
  rw [← val_eq hT.1 π c _ rfl, ← val_eq hT.1 ρ c _ rfl]
  exact key (n - T c) _ (by have := (T c).isLt; omega)

lemma F_univ {T : σ → Fin n} (hT : Function.Bijective T) (D : Finset (Fin n)) :
    F T D univ = MvPowerSeries.monomial (∑ t ∈ D, E T t) 1 := by
  classical
  ext π
  rw [coeff_F, MvPowerSeries.coeff_monomial]
  by_cases h : π = ∑ t ∈ D, E T t
  · rw [ite_eq_left h, ite_eq_left (h ▸ cond_sum_E hT D)]
  · rw [ite_eq_right h, ite_eq_right (fun hC => h (cond_univ_unique hT hC (cond_sum_E hT D)))]

lemma F_eq {T : σ → Fin n} (hT : Function.Bijective T) (D : Finset (Fin n)) :
    F T D ∅ = (∏ t ∈ D, MvPowerSeries.monomial (E T t) 1) *
      ∏ t : Fin n, (1 - MvPowerSeries.monomial (E T t) (1 : ℚ))⁻¹ := by
  classical
  have h1 := F_mul_prod hT D univ
  rw [F_univ hT D, ← prod_monomial] at h1
  have h2 : (∏ t : Fin n, (1 - MvPowerSeries.monomial (E T t) (1 : ℚ))) *
      ∏ t : Fin n, (1 - MvPowerSeries.monomial (E T t) (1 : ℚ))⁻¹ = 1 := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_eq_one
    intro t _
    apply MvPowerSeries.mul_inv_cancel
    have hne : (0 : σ →₀ ℕ) ≠ E T t := by
      intro h0
      obtain ⟨c, hc⟩ := hT.2 t
      have := E_apply T t c
      rw [← h0, ite_eq_left hc.le] at this
      simp at this
    have h0 : MvPowerSeries.constantCoeff (MvPowerSeries.monomial (E T t) (1 : ℚ)) = 0 := by
      rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPowerSeries.coeff_monomial,
        ite_eq_right hne]
    rw [map_sub, map_one, h0]
    simp
  rw [← h1, mul_assoc, h2, mul_one]

end General

/-!
### The combinatorial part: a plane partition is compatible with exactly one tableau
-/

section Rect

variable {m k : ℕ}

lemma IsSYT.bijective {T : Cell m k → Fin (m * k)} (h : IsSYT T) : Function.Bijective T :=
  (Fintype.bijective_iff_injective_and_card T).2 ⟨h.1, by simp⟩

lemma mem_desc_iff {T : Cell m k → Fin (m * k)} (hT : Function.Injective T) {t : Fin (m * k)}
    {c d : Cell m k} (hc : T c = t) (hd : (T d : ℕ) = (t : ℕ) + 1) :
    t ∈ desc T ↔ d.1 < c.1 := by
  simp only [desc, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨c', d', h1, h2, h3⟩
    have e1 : c' = c := hT (h1.trans hc.symm)
    have e2 : d' = d := hT (Fin.ext (h2.trans hd.symm))
    rw [e1, e2] at h3
    exact h3
  · intro h
    exact ⟨c, d, hc, hd, h⟩

lemma u_eq (T : Cell m k → Fin (m * k)) (t : Fin (m * k)) :
    u T t = MvPowerSeries.monomial (E T t) 1 := by
  unfold u E
  rw [← prod_monomial]
  rfl

lemma pp_of_cond {T : Cell m k → Fin (m * k)} (hT : IsSYT T) {π : Cell m k →₀ ℕ}
    (hC : Cond T (desc T) ∅ π) : IsPP π := by
  intro c d h1 h2
  by_cases hcd : c = d
  · rw [hcd]
  · have := hT.2 c d h1 h2 hcd
    rw [← val_eq hT.1 π c _ rfl, ← val_eq hT.1 π d _ rfl]
    exact hC.antitone (Fin.le_def.1 this.le)

/-- The sorting key: decreasing value of `π`, ties broken by row, then column. -/
def ckey (π : Cell m k →₀ ℕ) (c : Cell m k) : ℕᵒᵈ ×ₗ (Fin m ×ₗ Fin k) :=
  toLex (OrderDual.toDual (π c), toLex (c.1, c.2))

lemma ckey_lt_iff (π : Cell m k →₀ ℕ) (c d : Cell m k) :
    ckey π c < ckey π d ↔
      π d < π c ∨ (π c = π d ∧ (c.1 < d.1 ∨ (c.1 = d.1 ∧ c.2 < d.2))) := by
  simp [ckey, Prod.Lex.toLex_lt_toLex]

lemma ckey_injective (π : Cell m k →₀ ℕ) : Function.Injective (ckey π) := by
  intro c d h
  simp only [ckey, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq] at h
  exact Prod.ext h.2.1 h.2.2

lemma row_le {T : Cell m k → Fin (m * k)} (hT : IsSYT T) {π : Cell m k →₀ ℕ}
    (hC : Cond T (desc T) ∅ π) :
    ∀ j : ℕ, ∀ c d : Cell m k, (T c : ℕ) + j = T d → π c = π d → c.1 ≤ d.1 := by
  have hb := hT.bijective
  intro j
  induction j with
  | zero =>
    intro c d h _
    have : c = d := hb.1 (Fin.ext (by simpa using h))
    rw [this]
  | succ j ih =>
    intro c d h hπ
    have hlt : (T c : ℕ) + j < m * k := by have := (T d).isLt; omega
    obtain ⟨d', hd'⟩ := hb.2 ⟨_, hlt⟩
    have hd'' : (T d' : ℕ) = T c + j := by rw [hd']
    have a1 : π d' ≤ π c := by
      rw [← val_eq hb.1 π c _ rfl, ← val_eq hb.1 π d' _ rfl]
      exact hC.antitone (by omega)
    have a2 : π d ≤ π d' := by
      rw [← val_eq hb.1 π d _ rfl, ← val_eq hb.1 π d' _ rfl]
      exact hC.antitone (by omega)
    have e1 : π c = π d' := by omega
    have r1 := ih c d' hd''.symm e1
    have hc := (hC (T d')).1
    rw [val_eq hb.1 π d' _ rfl, val_eq hb.1 π d ((T d' : ℕ) + 1) (by omega)] at hc
    have hnd : T d' ∉ desc T := by
      intro hmem
      rw [ite_eq_left hmem] at hc
      omega
    rw [mem_desc_iff hb.1 (c := d') (d := d) rfl (by omega)] at hnd
    exact r1.trans (not_lt.1 hnd)

lemma lt_of_ckey_lt {T : Cell m k → Fin (m * k)} (hT : IsSYT T) {π : Cell m k →₀ ℕ}
    (hC : Cond T (desc T) ∅ π) {c d : Cell m k} (h : ckey π c < ckey π d) : T c < T d := by
  have hb := hT.bijective
  by_contra hn
  have hle : (T d : ℕ) ≤ T c := Fin.le_def.1 (not_lt.1 hn)
  rw [ckey_lt_iff] at h
  have a : π c ≤ π d := by
    rw [← val_eq hb.1 π c _ rfl, ← val_eq hb.1 π d _ rfl]
    exact hC.antitone hle
  rcases h with h | ⟨h1, h2⟩
  · omega
  · have r := row_le hT hC ((T c : ℕ) - T d) d c (by omega) h1.symm
    rcases h2 with h2 | ⟨h2, h3⟩
    · exact absurd r (not_le.2 h2)
    · exact hn (hT.2 c d h2.le h3.le (by rintro rfl; exact lt_irrefl _ h3))

/-- The rank of a cell in the sorted list. -/
def rk (π : Cell m k →₀ ℕ) (c : Cell m k) : ℕ :=
  (univ.filter (fun c' => ckey π c' < ckey π c)).card

lemma rk_lt (π : Cell m k →₀ ℕ) (c : Cell m k) : rk π c < m * k := by
  have h : c ∉ univ.filter (fun c' => ckey π c' < ckey π c) := by simp
  have := Finset.card_lt_univ_of_notMem h
  unfold rk
  simpa using this

lemma rk_lt_rk {π : Cell m k →₀ ℕ} {c d : Cell m k} (h : ckey π c < ckey π d) :
    rk π c < rk π d := by
  apply Finset.card_lt_card
  refine ⟨fun x hx => ?_, fun hsub => ?_⟩
  · simp only [mem_filter, mem_univ, true_and] at hx ⊢
    exact lt_trans hx h
  · have : c ∈ univ.filter (fun c' => ckey π c' < ckey π c) := hsub (by simpa using h)
    simp at this

/-- The tableau `T(π)` of the paper. -/
def Tπ (π : Cell m k →₀ ℕ) : Cell m k → Fin (m * k) := fun c => ⟨rk π c, rk_lt π c⟩

lemma Tπ_lt_iff (π : Cell m k →₀ ℕ) (c d : Cell m k) :
    Tπ π c < Tπ π d ↔ ckey π c < ckey π d := by
  constructor
  · intro h
    rcases lt_trichotomy (ckey π c) (ckey π d) with e | e | e
    · exact e
    · rw [ckey_injective π e] at h
      exact absurd h (lt_irrefl _)
    · exact absurd (Fin.lt_def.2 (rk_lt_rk e)) (lt_asymm h)
  · intro h
    exact Fin.lt_def.2 (rk_lt_rk h)

lemma Tπ_injective (π : Cell m k →₀ ℕ) : Function.Injective (Tπ π) := by
  intro c d h
  by_contra hne
  rcases lt_or_gt_of_ne ((ckey_injective π).ne hne) with h1 | h1
  · have := (Tπ_lt_iff π c d).2 h1
    rw [h] at this
    exact lt_irrefl _ this
  · have := (Tπ_lt_iff π d c).2 h1
    rw [h] at this
    exact lt_irrefl _ this

lemma Tπ_isSYT {π : Cell m k →₀ ℕ} (hπ : IsPP π) : IsSYT (Tπ π) := by
  refine ⟨Tπ_injective π, ?_⟩
  intro c d h1 h2 hne
  rw [Tπ_lt_iff, ckey_lt_iff]
  rcases (hπ c d h1 h2).lt_or_eq with h | h
  · exact Or.inl h
  · refine Or.inr ⟨h.symm, ?_⟩
    rcases h1.lt_or_eq with a | a
    · exact Or.inl a
    · exact Or.inr ⟨a, lt_of_le_of_ne h2 (fun e => hne (Prod.ext a e))⟩

lemma Tπ_cond {π : Cell m k →₀ ℕ} (hπ : IsPP π) : Cond (Tπ π) (desc (Tπ π)) ∅ π := by
  have hb := (Tπ_isSYT hπ).bijective
  intro t
  refine ⟨?_, by simp⟩
  obtain ⟨c, hc⟩ := hb.2 t
  have hc' : (Tπ π c : ℕ) = t := by rw [hc]
  rw [val_eq hb.1 π c _ hc']
  by_cases h : (t : ℕ) + 1 < m * k
  · obtain ⟨d, hd⟩ := hb.2 ⟨_, h⟩
    have hd' : (Tπ π d : ℕ) = t + 1 := by rw [hd]
    rw [val_eq hb.1 π d _ hd']
    have hlt : ckey π c < ckey π d := (Tπ_lt_iff π c d).1 (Fin.lt_def.2 (by omega))
    rw [ckey_lt_iff] at hlt
    rcases hlt with h1 | ⟨h1, h2⟩
    · split_ifs <;> omega
    · have hnd : t ∉ desc (Tπ π) := by
        rw [mem_desc_iff hb.1 hc hd']
        rcases h2 with h2 | ⟨h2, _⟩
        · exact not_lt.2 h2.le
        · exact not_lt.2 h2.le
      rw [ite_eq_right hnd]
      omega
  · have hnd : t ∉ desc (Tπ π) := by
      simp only [desc, mem_filter, mem_univ, true_and, not_exists, not_and]
      intro _ d _ hd
      have := (Tπ π d).isLt
      omega
    rw [val_ge _ _ (not_lt.1 h), ite_eq_right hnd]
    omega

lemma eq_Tπ {T : Cell m k → Fin (m * k)} (hT : IsSYT T) {π : Cell m k →₀ ℕ}
    (hC : Cond T (desc T) ∅ π) : T = Tπ π := by
  have hb := hT.bijective
  funext c
  apply Fin.ext
  show (T c : ℕ) = rk π c
  have h1 : univ.filter (fun c' => ckey π c' < ckey π c) = univ.filter (fun c' => T c' < T c) := by
    ext c'
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · exact lt_of_ckey_lt hT hC
    · intro h
      rcases lt_trichotomy (ckey π c') (ckey π c) with e | e | e
      · exact e
      · rw [ckey_injective π e] at h
        exact absurd h (lt_irrefl _)
      · exact absurd (lt_of_ckey_lt hT hC e) (lt_asymm h)
  have h2 : (univ.filter (fun c' => T c' < T c)).image T = Iio (T c) := by
    ext x
    simp only [mem_image, mem_filter, mem_univ, true_and, mem_Iio]
    constructor
    · rintro ⟨a, h, rfl⟩
      exact h
    · intro h
      obtain ⟨a, rfl⟩ := hb.2 x
      exact ⟨a, h, rfl⟩
  unfold rk
  rw [h1, ← Finset.card_image_of_injective _ hb.1, h2, Fin.card_Iio]

end Rect

/-- Stanley's formula for the rectangle (Lemma 3 of the paper). -/
theorem stanley_rectangle (m k : ℕ) :
    ppSeries m k =
      ∑ T ∈ SYT m k, (∏ t ∈ desc T, u T t) * ∏ t : Fin (m * k), (1 - u T t)⁻¹ := by
  classical
  have key : ∀ T ∈ SYT m k,
      (∏ t ∈ desc T, u T t) * ∏ t : Fin (m * k), (1 - u T t)⁻¹ = F T (desc T) ∅ := by
    intro T hT
    have hT' : IsSYT T := (mem_filter.1 hT).2
    simp only [u_eq]
    exact (F_eq hT'.bijective _).symm
  rw [Finset.sum_congr rfl key]
  ext π
  rw [map_sum]
  simp only [coeff_F]
  show (if IsPP π then (1 : ℚ) else 0) = _
  by_cases hπ : IsPP π
  · rw [ite_eq_left hπ, Finset.sum_eq_single (Tπ π)]
    · rw [ite_eq_left (Tπ_cond hπ)]
    · intro T hT hne
      rw [ite_eq_right]
      intro hC
      exact hne (eq_Tπ (mem_filter.1 hT).2 hC)
    · intro h
      exact absurd (mem_filter.2 ⟨mem_univ _, Tπ_isSYT hπ⟩) h
  · rw [ite_eq_right hπ]
    symm
    apply Finset.sum_eq_zero
    intro T hT
    rw [ite_eq_right]
    intro hC
    exact hπ (pp_of_cond (mem_filter.1 hT).2 hC)

end YoungMultichains
