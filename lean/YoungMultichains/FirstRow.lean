/-
Formula (5) of `../article/further-comments.org`: the generating function, by the sum of
the first row, of the plane partitions on the rectangle (the specialisation of Lemma 3 used in
the proof of Proposition 5).
Definitions and statement fixed 2026-11-26 by Claude Fable 5.2 (jts-mex); do not change them.
-/
module

public import YoungMultichains.Stanley

@[expose] public section

namespace YoungMultichains

open Finset

/-- The number of plane partitions on the rectangle with `m` rows of length `k` whose first row
has sum `n`; the paper's `C̃^{(m)}_{k,n}`. The entries are taken in `Fin (n + 1)`: no entry of
such a plane partition exceeds `n`. -/
def ppCount (m k n : ℕ) : ℕ :=
  (univ.filter fun π : Cell m k → Fin (n + 1) =>
    (∀ c d : Cell m k, c.1 ≤ d.1 → c.2 ≤ d.2 → π d ≤ π c) ∧
      ∑ c ∈ univ.filter (fun c : Cell m k => (c.1 : ℕ) = 0), (π c : ℕ) = n).card

/-- The exponent `e(T) = ∑_{t ∈ D(T)} a_t(T)` of the paper. -/
def eExp {m k : ℕ} (T : Cell m k → Fin (m * k)) : ℕ := ∑ t ∈ desc T, firstRowCount T t

/-!
### Specialisation to one variable

`spec R f` is the result of setting `x_c = x` for `c ∈ R` and `x_c = 1` otherwise, defined
coefficientwise as a finite sum over the exponent vectors with all entries at most `n`. It is not
multiplicative in general; it is on series supported on the `Good` exponents (those with every
entry bounded by the `R`-weight), which is where finiteness of the paper's substitution lives.
-/

section Spec

variable {σ : Type*}

/-- The `R`-weight of an exponent vector: the sum of its entries on `R`. -/
def wt (R : Finset σ) (π : σ →₀ ℕ) : ℕ := ∑ c ∈ R, π c

lemma wt_add (R : Finset σ) (π ρ : σ →₀ ℕ) : wt R (π + ρ) = wt R π + wt R ρ := by
  simp [wt, Finset.sum_add_distrib]

lemma wt_mono (R : Finset σ) {π ρ : σ →₀ ℕ} (h : ρ ≤ π) : wt R ρ ≤ wt R π :=
  Finset.sum_le_sum fun c _ => h c

lemma wt_sub (R : Finset σ) {π ρ : σ →₀ ℕ} (h : ρ ≤ π) : wt R (π - ρ) = wt R π - wt R ρ := by
  have := wt_add R (π - ρ) ρ
  rw [tsub_add_cancel_of_le h] at this
  omega

lemma wt_sum (R : Finset σ) {ι : Type*} (D : Finset ι) (ρ : ι → σ →₀ ℕ) :
    wt R (∑ t ∈ D, ρ t) = ∑ t ∈ D, wt R (ρ t) := by
  unfold wt
  simp only [Finsupp.coe_finsetSum, Finset.sum_apply]
  exact Finset.sum_comm

variable [Fintype σ]

open Classical in
/-- The exponent vectors with all entries at most `n`. -/
noncomputable def box (n : ℕ) : Finset (σ →₀ ℕ) :=
  Finset.Icc 0 (Finsupp.equivFunOnFinite.symm fun _ => n)

lemma mem_box {n : ℕ} {π : σ →₀ ℕ} : π ∈ box n ↔ ∀ c, π c ≤ n := by
  classical
  simp [box, Finsupp.le_def]

/-- Every entry is bounded by the `R`-weight. -/
def Good (R : Finset σ) (π : σ →₀ ℕ) : Prop := ∀ c, π c ≤ wt R π

/-- The specialisation `x_c ↦ x` for `c ∈ R`, `x_c ↦ 1` otherwise, coefficientwise. -/
noncomputable def spec (R : Finset σ) (f : MvPowerSeries σ ℚ) : PowerSeries ℚ :=
  PowerSeries.mk fun n => ∑ π ∈ (box n).filter (fun π => wt R π = n), MvPowerSeries.coeff π f

lemma coeff_spec (R : Finset σ) (f : MvPowerSeries σ ℚ) (n : ℕ) :
    PowerSeries.coeff n (spec R f) =
      ∑ π ∈ (box n).filter (fun π => wt R π = n), MvPowerSeries.coeff π f := by
  simp [spec]

lemma spec_sub (R : Finset σ) (f g : MvPowerSeries σ ℚ) :
    spec R (f - g) = spec R f - spec R g := by
  ext n
  simp [coeff_spec, Finset.sum_sub_distrib]

lemma spec_sum (R : Finset σ) {ι : Type*} (s : Finset ι) (f : ι → MvPowerSeries σ ℚ) :
    spec R (∑ i ∈ s, f i) = ∑ i ∈ s, spec R (f i) := by
  ext n
  simp only [coeff_spec, map_sum]
  exact Finset.sum_comm

lemma spec_monomial (R : Finset σ) {ρ : σ →₀ ℕ} (hρ : Good R ρ) :
    spec R (MvPowerSeries.monomial ρ 1) = (PowerSeries.X : PowerSeries ℚ) ^ wt R ρ := by
  classical
  ext n
  rw [coeff_spec, PowerSeries.coeff_X_pow]
  simp only [MvPowerSeries.coeff_monomial]
  rw [Finset.sum_ite_eq']
  by_cases h : n = wt R ρ
  · subst h
    rw [ite_eq_left rfl, ite_eq_left]
    exact mem_filter.2 ⟨mem_box.2 hρ, rfl⟩
  · rw [ite_eq_right h, ite_eq_right]
    intro hm
    exact h (mem_filter.1 hm).2.symm

lemma spec_mul_monomial (R : Finset σ) {f : MvPowerSeries σ ℚ}
    (hf : ∀ π, MvPowerSeries.coeff π f ≠ 0 → Good R π) {e : σ →₀ ℕ} (he : Good R e) :
    spec R (f * MvPowerSeries.monomial e 1) = spec R f * PowerSeries.X ^ wt R e := by
  classical
  ext n
  rw [PowerSeries.coeff_mul_X_pow', coeff_spec]
  simp only [MvPowerSeries.coeff_mul_monomial, mul_one]
  split_ifs with hn
  · rw [coeff_spec]
    refine Finset.sum_bij_ne_zero (fun π _ _ => π - e) ?_ ?_ ?_ ?_
    · intro π h1 h2
      have hle : e ≤ π := by
        by_contra h
        exact h2 (ite_eq_right h)
      rw [ite_eq_left hle] at h2
      have hw : wt R (π - e) = n - wt R e := by
        rw [wt_sub R hle, (mem_filter.1 h1).2]
      refine mem_filter.2 ⟨mem_box.2 fun c => ?_, hw⟩
      rw [← hw]
      exact hf _ h2 c
    · intro π₁ h11 h12 π₂ h21 h22 heq
      have hle1 : e ≤ π₁ := by
        by_contra h
        exact h12 (ite_eq_right h)
      have hle2 : e ≤ π₂ := by
        by_contra h
        exact h22 (ite_eq_right h)
      have heq' : π₁ - e = π₂ - e := heq
      rw [← tsub_add_cancel_of_le hle1, ← tsub_add_cancel_of_le hle2, heq']
    · intro ρ hρ hne
      have hb := mem_box.1 (mem_filter.1 hρ).1
      have hw := (mem_filter.1 hρ).2
      refine ⟨ρ + e, ?_, ?_, ?_⟩
      · refine mem_filter.2 ⟨mem_box.2 fun c => ?_, ?_⟩
        · have h1 := hb c
          have h2 := he c
          rw [Finsupp.add_apply]
          omega
        · rw [wt_add, hw]
          omega
      · rw [ite_eq_left le_add_self, add_tsub_cancel_right]
        exact hne
      · exact add_tsub_cancel_right ρ e
    · intro π h1 h2
      have hle : e ≤ π := by
        by_contra h
        exact h2 (ite_eq_right h)
      rw [ite_eq_left hle]
  · apply Finset.sum_eq_zero
    intro π hπ
    rw [ite_eq_right]
    intro hle
    have := wt_mono R hle
    rw [(mem_filter.1 hπ).2] at this
    exact hn this

variable {n : ℕ}

lemma cond_good {T : σ → Fin n} (hT : Function.Bijective T) {R : Finset σ}
    (hR : ∀ c, (T c : ℕ) = 0 → c ∈ R) {D A : Finset (Fin n)} {π : σ →₀ ℕ}
    (h : Cond T D A π) : Good R π := by
  intro c
  have hpos : 0 < n := lt_of_le_of_lt (Nat.zero_le _) (T c).isLt
  obtain ⟨c0, hc0⟩ := hT.2 ⟨0, hpos⟩
  have hc0' : (T c0 : ℕ) = 0 := by rw [hc0]
  have h1 : π c ≤ π c0 := by
    rw [← val_eq hT.1 π c _ rfl, ← val_eq hT.1 π c0 _ hc0']
    exact h.antitone (Nat.zero_le _)
  have h2 : π c0 ≤ wt R π :=
    Finset.single_le_sum (f := fun c => π c) (fun _ _ => Nat.zero_le _) (hR c0 hc0')
  exact h1.trans h2

lemma E_good {T : σ → Fin n} (hT : Function.Bijective T) {R : Finset σ}
    (hR : ∀ c, (T c : ℕ) = 0 → c ∈ R) (t : Fin n) : Good R (E T t) ∧ wt R (E T t) ≠ 0 := by
  obtain ⟨c0, hc0⟩ := hT.2 ⟨0, lt_of_le_of_lt (Nat.zero_le _) t.isLt⟩
  have hc0' : (T c0 : ℕ) = 0 := by rw [hc0]
  have h1 : E T t c0 = 1 := by
    rw [E_apply, ite_eq_left]
    rw [Fin.le_def, hc0']
    exact Nat.zero_le _
  have h2 : E T t c0 ≤ wt R (E T t) :=
    Finset.single_le_sum (f := fun c => E T t c) (fun _ _ => Nat.zero_le _) (hR c0 hc0')
  refine ⟨fun c => ?_, by omega⟩
  have : E T t c ≤ 1 := by
    rw [E_apply]
    split_ifs <;> omega
  omega

lemma spec_F {T : σ → Fin n} (hT : Function.Bijective T) {R : Finset σ}
    (hR : ∀ c, (T c : ℕ) = 0 → c ∈ R) (D A : Finset (Fin n)) :
    spec R (F T D A) =
      spec R (F T D ∅) * ∏ t ∈ A, (1 - (PowerSeries.X : PowerSeries ℚ) ^ wt R (E T t)) := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | insert t A ht ih =>
    rw [← F_peel hT D ht, mul_sub, mul_one, spec_sub, spec_mul_monomial R _ (E_good hT hR t).1, ih,
      Finset.prod_insert ht]
    · ring
    · intro π hπ
      rw [coeff_F] at hπ
      have hC : Cond T D A π := by
        by_contra h
        exact hπ (ite_eq_right h)
      exact cond_good hT hR hC

lemma spec_F_empty {T : σ → Fin n} (hT : Function.Bijective T) {R : Finset σ}
    (hR : ∀ c, (T c : ℕ) = 0 → c ∈ R) (D : Finset (Fin n)) :
    spec R (F T D ∅) =
      (PowerSeries.X : PowerSeries ℚ) ^ (∑ t ∈ D, wt R (E T t)) *
        ∏ t : Fin n, (1 - (PowerSeries.X : PowerSeries ℚ) ^ wt R (E T t))⁻¹ := by
  classical
  have h1 := spec_F hT hR D univ
  rw [F_univ hT D, spec_monomial R (cond_good hT hR (cond_sum_E hT D)), wt_sum] at h1
  have h2 : (∏ t : Fin n, (1 - (PowerSeries.X : PowerSeries ℚ) ^ wt R (E T t))) *
      ∏ t : Fin n, (1 - (PowerSeries.X : PowerSeries ℚ) ^ wt R (E T t))⁻¹ = 1 := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_eq_one
    intro t _
    apply PowerSeries.mul_inv_cancel
    simp [(E_good hT hR t).2]
  rw [h1, mul_assoc, h2, mul_one]

end Spec

section RectSpec

variable {m k : ℕ}

lemma rowZero_mem {T : Cell m k → Fin (m * k)} (hT : IsSYT T) (c : Cell m k)
    (hc : (T c : ℕ) = 0) : c ∈ univ.filter (fun c : Cell m k => (c.1 : ℕ) = 0) := by
  simp only [mem_filter, mem_univ, true_and]
  by_contra h
  have hpos : 0 < m := lt_of_le_of_lt (Nat.zero_le _) c.1.isLt
  have hlt := hT.2 (⟨0, hpos⟩, c.2) c (Fin.le_def.2 (Nat.zero_le _)) le_rfl
    (fun e => h (by rw [← e]))
  rw [Fin.lt_def, hc] at hlt
  exact Nat.not_lt_zero _ hlt

lemma wt_E_eq_firstRowCount (T : Cell m k → Fin (m * k)) (t : Fin (m * k)) :
    wt (univ.filter (fun c : Cell m k => (c.1 : ℕ) = 0)) (E T t) = firstRowCount T t := by
  unfold wt firstRowCount
  simp only [E_apply]
  rw [Finset.sum_boole, Finset.filter_filter]
  simp

lemma ppCount_eq_spec (m k : ℕ) :
    PowerSeries.mk (fun n => (ppCount m k n : ℚ)) =
      spec (univ.filter (fun c : Cell m k => (c.1 : ℕ) = 0)) (ppSeries m k) := by
  classical
  ext n
  rw [coeff_spec, PowerSeries.coeff_mk]
  have h0 : ∀ π : Cell m k →₀ ℕ,
      MvPowerSeries.coeff π (ppSeries m k) = if IsPP π then 1 else 0 := fun π => rfl
  simp only [h0]
  rw [Finset.sum_boole, Finset.filter_filter]
  congr 1
  unfold ppCount
  refine Finset.card_bij
    (fun π _ => Finsupp.equivFunOnFinite.symm fun c => (π c : ℕ)) ?_ ?_ ?_
  · intro π hπ
    obtain ⟨h1, h2⟩ := (mem_filter.1 hπ).2
    refine mem_filter.2 ⟨mem_box.2 fun c => ?_, ?_, ?_⟩
    · have := (π c).isLt
      simp only [Finsupp.equivFunOnFinite_symm_apply_apply]
      omega
    · simpa [wt] using h2
    · intro c d hc hd
      simpa using Fin.le_def.1 (h1 c d hc hd)
  · intro π₁ _ π₂ _ h
    funext c
    have := DFunLike.congr_fun h c
    exact Fin.ext (by simpa using this)
  · intro ρ hρ
    obtain ⟨hb, hw, hpp⟩ := mem_filter.1 hρ
    have hb := mem_box.1 hb
    refine ⟨fun c => ⟨ρ c, Nat.lt_succ_of_le (hb c)⟩, ?_, ?_⟩
    · refine mem_filter.2 ⟨mem_univ _, ?_, ?_⟩
      · intro c d hc hd
        exact Fin.le_def.2 (hpp c d hc hd)
      · simpa [wt] using hw
    · ext c
      simp

end RectSpec

/-- Formula (5) of the paper. -/
theorem ppCount_series (m k : ℕ) :
    PowerSeries.mk (fun n => (ppCount m k n : ℚ)) =
      ∑ T ∈ SYT m k,
        (PowerSeries.X : PowerSeries ℚ) ^ eExp T *
          ∏ t : Fin (m * k), (1 - (PowerSeries.X : PowerSeries ℚ) ^ firstRowCount T t)⁻¹ := by
  classical
  rw [ppCount_eq_spec, stanley_rectangle, spec_sum]
  apply Finset.sum_congr rfl
  intro T hT
  have hT' : IsSYT T := (mem_filter.1 hT).2
  have key : (∏ t ∈ desc T, u T t) * ∏ t : Fin (m * k), (1 - u T t)⁻¹ = F T (desc T) ∅ := by
    simp only [u_eq]
    exact (F_eq hT'.bijective _).symm
  rw [key, spec_F_empty hT'.bijective (rowZero_mem hT'), eExp]
  simp only [wt_E_eq_firstRowCount]

end YoungMultichains
