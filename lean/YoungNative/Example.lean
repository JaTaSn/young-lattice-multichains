/-
The enumerations of the worked example (Section "An example: triples, k = 2") of
`../article/further-comments.org`: three rows, two columns.

Definitions and statements fixed 2026-11-27 by Claude Fable 5.2 (jts-mex); do not change them.
Jan decided that day that the finite facts are to be proved by `native_decide`, in this separate
library. Every theorem here that enumerates therefore trusts the Lean compiler in addition to
the kernel. The two generating functions are deduced from the general formula (5)
(`ppCount_series`), with the enumeration of the tableaux as the only compiled input.

Entries are written 1-based, as in the paper; the main library is 0-based.
-/
module

public import YoungMultichains
public meta import YoungMultichains

@[expose] public section

namespace YoungNative

open YoungMultichains Finset

/-- The tableau with three rows of length two whose entries, read row by row and 1-based as in
the paper, are the list `l`. -/
def tab3 (l : List ℕ) : Cell 3 2 → Fin (3 * 2) :=
  fun c => ⟨(l.getD (2 * (c.1 : ℕ) + (c.2 : ℕ)) 1 - 1) % 6, Nat.mod_lt _ (by decide)⟩

/-- The same for two rows of length two. -/
def tab2 (l : List ℕ) : Cell 2 2 → Fin (2 * 2) :=
  fun c => ⟨(l.getD (2 * (c.1 : ℕ) + (c.2 : ℕ)) 1 - 1) % 4, Nat.mod_lt _ (by decide)⟩

/-- The five tableaux of Table 2, in the order of the table. -/
def T₁ := tab3 [1, 4, 2, 5, 3, 6]
def T₂ := tab3 [1, 3, 2, 5, 4, 6]
def T₃ := tab3 [1, 2, 3, 5, 4, 6]
def T₄ := tab3 [1, 3, 2, 4, 5, 6]
def T₅ := tab3 [1, 2, 3, 4, 5, 6]

/-- The two tableaux of shape (2²). -/
def U₁ := tab2 [1, 3, 2, 4]
def U₂ := tab2 [1, 2, 3, 4]

/-- The column `a₁ … a₆` of Table 2. -/
def aSeq (T : Cell 3 2 → Fin (3 * 2)) : List ℕ := List.ofFn (firstRowCount T)

/-- The column `D(T)` of Table 2, 1-based. -/
def descSet (T : Cell 3 2 → Fin (3 * 2)) : Finset ℕ := (desc T).image fun t : Fin (3 * 2) => (t : ℕ) + 1

/-- The column `s` of Table 2. -/
def sSeq (T : Cell 3 2 → Fin (3 * 2)) : List ℕ :=
  List.ofFn fun i => ((fwdS (m := 2) (k := 2) T i : Fin 3) : ℕ)

/-- A sequence `s`, as a function, from the list of its values. -/
def seq (l : List ℕ) : Fin (2 * 2) → Fin (2 + 1) :=
  fun i => ⟨l.getD (i : ℕ) 0 % 3, Nat.mod_lt _ (by decide)⟩

/-- The contribution of `T'` to formula (3), before the factor `1/k!`. -/
def contrib (T' : Cell 2 2 → Fin (2 * 2)) : ℚ :=
  ∑ s ∈ Adm T', ∏ i : Fin (2 * 2), (1 : ℚ) / ((s i : ℕ) : ℚ)

/-! ### The counts for `n = 4` -/

/-- `C^{(3)}_{2,4} = 45`. -/
theorem count_four : ppExact 3 2 4 = 45 := by native_decide

/-- The number of plane partitions with three rows of length two, entries at most 4, and first
row `(a, b)`: the triples `ν ⊆ μ ⊆ λ` with `λ = (a, b)`. -/
def triples (a b : Fin 5) : ℕ :=
  (univ.filter fun π : Cell 3 2 → Fin 5 =>
    (∀ c d : Cell 3 2, c.1 ≤ d.1 → c.2 ≤ d.2 → π d ≤ π c) ∧ π (0, 0) = a ∧ π (0, 1) = b).card

/-- 25 triples with `λ = (3, 1)`. -/
theorem triples_31 : triples 3 1 = 25 := by native_decide

/-- 20 triples with `λ = (2, 2)`. -/
theorem triples_22 : triples 2 2 = 20 := by native_decide

/-- The count 45 is the sum over the two partitions of 4 with two parts. -/
theorem count_four_split : ppExact 3 2 4 = triples 3 1 + triples 2 2 := by native_decide

/-! ### Table 2 -/

/-- The tableaux of shape (2³) are the five of Table 2. -/
theorem syt_three_two : SYT 3 2 = {T₁, T₂, T₃, T₄, T₅} := by native_decide

/-- The five are distinct. -/
theorem table_nodup : [T₁, T₂, T₃, T₄, T₅].Nodup := by native_decide

theorem row₁ : aSeq T₁ = [1, 1, 1, 2, 2, 2] ∧ descSet T₁ = {3} ∧ weight T₁ = 1 / 8 ∧
    fwdT (m := 2) (k := 2) T₁ = U₁ ∧ sSeq T₁ = [1, 1, 2, 2] := by native_decide

theorem row₂ : aSeq T₂ = [1, 1, 2, 2, 2, 2] ∧ descSet T₂ = {2, 4} ∧ weight T₂ = 1 / 16 ∧
    fwdT (m := 2) (k := 2) T₂ = U₁ ∧ sSeq T₂ = [1, 2, 2, 2] := by native_decide

theorem row₃ : aSeq T₃ = [1, 2, 2, 2, 2, 2] ∧ descSet T₃ = {4} ∧ weight T₃ = 1 / 32 ∧
    fwdT (m := 2) (k := 2) T₃ = U₁ ∧ sSeq T₃ = [2, 2, 2, 2] := by native_decide

theorem row₄ : aSeq T₄ = [1, 1, 2, 2, 2, 2] ∧ descSet T₄ = {2} ∧ weight T₄ = 1 / 16 ∧
    fwdT (m := 2) (k := 2) T₄ = U₂ ∧ sSeq T₄ = [1, 2, 2, 2] := by native_decide

theorem row₅ : aSeq T₅ = [1, 2, 2, 2, 2, 2] ∧ descSet T₅ = ∅ ∧ weight T₅ = 1 / 32 ∧
    fwdT (m := 2) (k := 2) T₅ = U₂ ∧ sSeq T₅ = [2, 2, 2, 2] := by native_decide

/-! ### Formula (3) for the example -/

/-- The tableaux of shape (2²). -/
theorem syt_two_two : SYT 2 2 = {U₁, U₂} := by native_decide

/-- `a₁ … a₄` of `T'`, `S(T')` and the contribution of `T' = 13 | 24`. -/
theorem adm₁ : List.ofFn (firstRowCount U₁) = [1, 1, 2, 2] ∧
    Adm U₁ = {seq [1, 1, 2, 2], seq [1, 2, 2, 2], seq [2, 2, 2, 2]} ∧ contrib U₁ = 7 / 16 := by
  native_decide

/-- `a₁ … a₄` of `T'`, `S(T')` and the contribution of `T' = 12 | 34`. -/
theorem adm₂ : List.ofFn (firstRowCount U₂) = [1, 2, 2, 2] ∧
    Adm U₂ = {seq [1, 2, 2, 2], seq [2, 2, 2, 2]} ∧ contrib U₂ = 3 / 16 := by
  native_decide

/-! ### The two generating functions -/

/-! Auxiliary facts: the data of formula (5) for the shapes (2³) and (1³). -/

/-- The exponents `e(T)` of the five tableaux of Table 2. -/
theorem table_eExp : eExp T₁ = 1 ∧ eExp T₂ = 3 ∧ eExp T₃ = 2 ∧ eExp T₄ = 1 ∧ eExp T₅ = 0 := by
  native_decide

/-- The sequences `a₁ … a₆` of Table 2, as functions. -/
theorem table_firstRowCount :
    firstRowCount T₁ = ![1, 1, 1, 2, 2, 2] ∧ firstRowCount T₂ = ![1, 1, 2, 2, 2, 2] ∧
    firstRowCount T₃ = ![1, 2, 2, 2, 2, 2] ∧ firstRowCount T₄ = ![1, 1, 2, 2, 2, 2] ∧
    firstRowCount T₅ = ![1, 2, 2, 2, 2, 2] := by
  native_decide

/-- There is one tableau of shape (1³). -/
theorem syt_three_one_card : (SYT 3 1).card = 1 := by native_decide

/-- For the tableau of shape (1³): `e(T) = 0` and `a = 1, 1, 1`. -/
theorem syt_three_one_data :
    ∀ T ∈ SYT 3 1, eExp T = 0 ∧ firstRowCount T = ![1, 1, 1] := by native_decide

open PowerSeries in
/-- `(1 - x)⁻¹ (1 - x) = 1`. -/
theorem inv_one_sub_X_mul : ((1 - X : PowerSeries ℚ))⁻¹ * (1 - X) = 1 := by
  apply PowerSeries.inv_mul_cancel
  simp

open PowerSeries in
/-- `(1 - x²)⁻¹ (1 - x²) = 1`. -/
theorem inv_one_sub_X_sq_mul : ((1 - X ^ 2 : PowerSeries ℚ))⁻¹ * (1 - X ^ 2) = 1 := by
  apply PowerSeries.inv_mul_cancel
  simp

open PowerSeries in
/-- Clearing the denominator `(1 - x)^i (1 - x²)^j`. -/
theorem inv_pow_mul (i j : ℕ) :
    ((1 - X : PowerSeries ℚ))⁻¹ ^ i * ((1 - X ^ 2 : PowerSeries ℚ))⁻¹ ^ j *
      ((1 - X) ^ i * (1 - X ^ 2) ^ j) = 1 := by
  have h : ((1 - X : PowerSeries ℚ))⁻¹ ^ i * ((1 - X ^ 2 : PowerSeries ℚ))⁻¹ ^ j *
      ((1 - X) ^ i * (1 - X ^ 2) ^ j) =
      ((1 - X : PowerSeries ℚ)⁻¹ * (1 - X)) ^ i * ((1 - X ^ 2 : PowerSeries ℚ)⁻¹ * (1 - X ^ 2)) ^ j := by
    rw [mul_pow, mul_pow]; ring
  rw [h, inv_one_sub_X_mul, inv_one_sub_X_sq_mul]; simp

open PowerSeries in
/-- Formula (5) for three rows and two columns, the sum over Table 2 written out. -/
theorem ppCount_three_two_series :
    PowerSeries.mk (fun n => (ppCount 3 2 n : ℚ)) =
      X * (1 - X)⁻¹ ^ 3 * (1 - X ^ 2)⁻¹ ^ 3 + X ^ 3 * (1 - X)⁻¹ ^ 2 * (1 - X ^ 2)⁻¹ ^ 4 +
      X ^ 2 * (1 - X)⁻¹ ^ 1 * (1 - X ^ 2)⁻¹ ^ 5 + X * (1 - X)⁻¹ ^ 2 * (1 - X ^ 2)⁻¹ ^ 4 +
      (1 - X)⁻¹ ^ 1 * (1 - X ^ 2)⁻¹ ^ 5 := by
  obtain ⟨e₁, e₂, e₃, e₄, e₅⟩ := table_eExp
  obtain ⟨f₁, f₂, f₃, f₄, f₅⟩ := table_firstRowCount
  have hS : SYT 3 2 = [T₁, T₂, T₃, T₄, T₅].toFinset := by
    rw [syt_three_two]; simp
  have hP : ∀ g : Fin (3 * 2) → PowerSeries ℚ,
      ∏ t : Fin (3 * 2), g t = g 0 * g 1 * g 2 * g 3 * g 4 * g 5 := fun g => Fin.prod_univ_six g
  rw [ppCount_series 3 2, hS, List.sum_toFinset _ table_nodup]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hP,
    e₁, e₂, e₃, e₄, e₅, f₁, f₂, f₃, f₄, f₅]
  simp
  simp only [← PowerSeries.inv_pow]
  ring

open PowerSeries in
/-- Formula (5) for three rows and one column: `∑ C̃_{1,n} xⁿ = (1 - x)⁻³`. -/
theorem ppCount_three_one_series :
    PowerSeries.mk (fun n => (ppCount 3 1 n : ℚ)) = (1 - X)⁻¹ ^ 3 := by
  have hP : ∀ g : Fin (3 * 1) → PowerSeries ℚ,
      ∏ t : Fin (3 * 1), g t = g 0 * g 1 * g 2 := fun g => Fin.prod_univ_three g
  rw [ppCount_series 3 1]
  rw [Finset.sum_congr rfl (g := fun _ => ((1 - X : PowerSeries ℚ))⁻¹ ^ 3)]
  · simp [syt_three_one_card]
  · intro T hT
    obtain ⟨e, f⟩ := syt_three_one_data T hT
    rw [e, hP, f]
    simp
    simp only [← PowerSeries.inv_pow]
    ring

open PowerSeries in
/-- The first displayed series of the example: `∑ C̃_{2,n} xⁿ`. -/
theorem series_tilde :
    PowerSeries.mk (fun n => (ppCount 3 2 n : ℚ)) * ((1 - X) ^ 6 * (1 + X) ^ 5) =
      1 + 2 * X + 4 * X ^ 2 + 2 * X ^ 3 + X ^ 4 := by
  rw [ppCount_three_two_series]
  linear_combination (X * (1 + X) ^ 2) * inv_pow_mul 3 3 + (X ^ 3 * (1 + X)) * inv_pow_mul 2 4 +
    X ^ 2 * inv_pow_mul 1 5 + (X * (1 + X)) * inv_pow_mul 2 4 + inv_pow_mul 1 5

open PowerSeries in
/-- The second displayed series of the example: `∑ C_{2,n} xⁿ`. -/
theorem series_exact :
    PowerSeries.mk (fun n => (ppExact 3 2 n : ℚ)) * ((1 - X) ^ 6 * (1 + X) ^ 5) =
      X ^ 2 * (6 + 8 * X + X ^ 2 - 6 * X ^ 3 - 2 * X ^ 4 + 2 * X ^ 5 + X ^ 6) := by
  have h : PowerSeries.mk (fun n => (ppExact 3 2 n : ℚ)) =
      PowerSeries.mk (fun n => (ppCount 3 2 n : ℚ)) - PowerSeries.mk (fun n => (ppCount 3 1 n : ℚ)) := by
    ext n
    have := ppExact_add_ppCount 2 1 n
    simp only [PowerSeries.coeff_mk, map_sub]
    rw [← this]; push_cast; ring
  rw [h, sub_mul, series_tilde, ppCount_three_one_series]
  linear_combination (-(1 - X) ^ 3 * (1 + X) ^ 5) * inv_pow_mul 3 0

end YoungNative
