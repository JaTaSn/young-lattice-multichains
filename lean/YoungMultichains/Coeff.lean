/-
Lemma 4 of `../article/further-comments.org`: the coefficients of
`x^e / ∏ (1 - x^(a_t))` when some `a_t` is 1.
Statement fixed 2026-11-26 by Claude Fable 5.2 (jts-mex); do not change it.
-/
module

public import Mathlib

@[expose] public section

namespace YoungMultichains

open Asymptotics Filter

namespace CoeffAux

open PowerSeries

/-- Bernoulli-type lower bound: `y^(r+1) + (r+1) a y^r ≤ (y+a)^(r+1)`. -/
theorem pow_lower (y a : ℝ) (hy : 0 ≤ y) (ha : 0 ≤ a) (r : ℕ) :
    y ^ (r + 1) + ((r : ℝ) + 1) * a * y ^ r ≤ (y + a) ^ (r + 1) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have h1 : (y + a) * (y ^ (r + 1) + ((r : ℝ) + 1) * a * y ^ r) ≤ (y + a) * (y + a) ^ (r + 1) :=
      mul_le_mul_of_nonneg_left ih (by positivity)
    have h2 : 0 ≤ a * a * y ^ r * ((r : ℝ) + 1) := by positivity
    have h3 : (y + a) * (y ^ (r + 1) + ((r : ℝ) + 1) * a * y ^ r) =
        y ^ (r + 1 + 1) + (((r : ℝ) + 1) + 1) * a * y ^ (r + 1) + a * a * y ^ r * ((r : ℝ) + 1) := by
      ring
    have h4 : (y + a) ^ (r + 1 + 1) = (y + a) * (y + a) ^ (r + 1) := by ring
    push_cast
    linarith

/-- Mean-value upper bound: `(y+a)^(r+1) ≤ y^(r+1) + (r+1) a (y+a)^r`. -/
theorem pow_upper (y a : ℝ) (hy : 0 ≤ y) (ha : 0 ≤ a) (r : ℕ) :
    (y + a) ^ (r + 1) ≤ y ^ (r + 1) + ((r : ℝ) + 1) * a * (y + a) ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    have h1 : y * (y + a) ^ (r + 1) ≤ y * (y ^ (r + 1) + ((r : ℝ) + 1) * a * (y + a) ^ r) :=
      mul_le_mul_of_nonneg_left ih hy
    have h2 : y * (y + a) ^ r ≤ (y + a) ^ (r + 1) := by
      have : 0 ≤ a * (y + a) ^ r := by positivity
      have e : (y + a) ^ (r + 1) = y * (y + a) ^ r + a * (y + a) ^ r := by ring
      linarith
    have h3 : ((r : ℝ) + 1) * a * (y * (y + a) ^ r) ≤ ((r : ℝ) + 1) * a * (y + a) ^ (r + 1) :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    have h4 : (y + a) ^ (r + 1 + 1) = y * (y + a) ^ (r + 1) + a * (y + a) ^ (r + 1) := by ring
    have h5 : y * (y ^ (r + 1) + ((r : ℝ) + 1) * a * (y + a) ^ r) =
        y ^ (r + 1 + 1) + ((r : ℝ) + 1) * a * (y * (y + a) ^ r) := by ring
    push_cast
    linarith

/-- The analytic induction step, for plain sequences: if `c' n = c n + c' (n - a)` (the second
term absent when `n < a`) and `c` satisfies the two-sided bound with parameters `(r, P, S)`,
then `c'` satisfies it with `(r + 1, P * a, S + a)`. -/
theorem step (c c' : ℕ → ℝ) (a : ℕ) (ha : 1 ≤ a)
    (hrec : ∀ n, c' n = c n + if a ≤ n then c' (n - a) else 0)
    (r : ℕ) (P S : ℝ) (hP : 0 < P) (hS : 0 ≤ S)
    (hc : ∀ n : ℕ, (n : ℝ) ^ r / (r.factorial * P) ≤ c n ∧
      c n ≤ ((n : ℝ) + S) ^ r / (r.factorial * P)) :
    ∀ n : ℕ, (n : ℝ) ^ (r + 1) / ((r + 1).factorial * (P * a)) ≤ c' n ∧
      c' n ≤ ((n : ℝ) + (S + a)) ^ (r + 1) / ((r + 1).factorial * (P * a)) := by
  have hD : (0 : ℝ) < r.factorial * P := by positivity
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hD' : (0 : ℝ) < (r + 1).factorial * (P * a) := by positivity
  have hfac : ((r + 1).factorial : ℝ) * (P * a) = ((r : ℝ) + 1) * a * (r.factorial * P) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hra : (0 : ℝ) ≤ ((r : ℝ) + 1) * a := by positivity
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    obtain ⟨hl, hu⟩ := hc n
    rw [div_le_iff₀ hD] at hl
    rw [le_div_iff₀ hD] at hu
    have hl' := mul_le_mul_of_nonneg_left hl hra
    have hu' := mul_le_mul_of_nonneg_left hu hra
    rw [div_le_iff₀ hD', le_div_iff₀ hD', hfac, hrec n]
    by_cases h : a ≤ n
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h
      obtain ⟨il, iu⟩ := ih m (by omega)
      rw [div_le_iff₀ hD', hfac] at il
      rw [le_div_iff₀ hD', hfac] at iu
      simp only [h, ite_true, Nat.add_sub_cancel]
      push_cast at *
      have e1 := pow_upper (m : ℝ) a (by positivity) (by positivity) r
      have e2 := pow_lower ((m : ℝ) + a + S) a (by positivity) (by positivity) r
      have e4 : ((m : ℝ) + a + (S + a)) = m + a + S + a := by ring
      have e5 : ((m : ℝ) + (S + a)) = m + a + S := by ring
      rw [e4]
      rw [e5] at iu
      constructor <;> nlinarith
    · simp only [h, ite_false, add_zero]
      have hn : (n : ℝ) ≤ a := by exact_mod_cast (by omega : n ≤ a)
      have e2 := pow_lower ((n : ℝ) + S) a (by positivity) (by positivity) r
      have e3 : (n : ℝ) + (S + a) = n + S + a := by ring
      rw [e3]
      constructor
      · have h1 : (n : ℝ) ≤ ((r : ℝ) + 1) * a := by nlinarith
        have h2 : (n : ℝ) * (n : ℝ) ^ r ≤ ((r : ℝ) + 1) * a * (n : ℝ) ^ r :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
        have h3 : (n : ℝ) ^ (r + 1) = n * (n : ℝ) ^ r := by ring
        nlinarith
      · have h0 : (0 : ℝ) ≤ ((n : ℝ) + S) ^ (r + 1) := by positivity
        nlinarith

/-- Coefficient recursion for multiplication by `(1 - X^a)⁻¹`. -/
theorem coeff_mul_inv (f : PowerSeries ℚ) (a : ℕ) (ha : 1 ≤ a) (n : ℕ) :
    coeff n (f * (1 - (X : PowerSeries ℚ) ^ a)⁻¹) =
      coeff n f + if a ≤ n then coeff (n - a) (f * (1 - (X : PowerSeries ℚ) ^ a)⁻¹) else 0 := by
  have hc : constantCoeff (1 - (X : PowerSeries ℚ) ^ a) ≠ 0 := by
    simp [show a ≠ 0 by omega]
  have h : f * (1 - (X : PowerSeries ℚ) ^ a)⁻¹ * (1 - (X : PowerSeries ℚ) ^ a) = f := by
    rw [mul_assoc, PowerSeries.inv_mul_cancel _ hc, mul_one]
  have h' := congrArg (coeff n) h
  rw [mul_sub, mul_one, map_sub, coeff_mul_X_pow'] at h'
  linarith

theorem coeff_inv_one_sub_X (n : ℕ) : coeff n ((1 - (X : PowerSeries ℚ))⁻¹) = 1 := by
  have key := coeff_mul_inv 1 1 le_rfl
  simp only [pow_one, one_mul] at key
  induction n with
  | zero => rw [key]; simp
  | succ n ih => rw [key]; simp [ih]

/-- Two-sided bounds for the coefficients of `(1 - X)⁻¹ * ∏_{t ∈ s} (1 - X^(a t))⁻¹`. -/
theorem bounds {ι : Type*} (a : ι → ℕ) (ha : ∀ t, 1 ≤ a t) (s : Finset ι) :
    ∀ n : ℕ,
      (n : ℝ) ^ s.card / (s.card.factorial * ∏ t ∈ s, (a t : ℝ)) ≤
        ((coeff n ((1 - (X : PowerSeries ℚ))⁻¹ *
          ∏ t ∈ s, (1 - (X : PowerSeries ℚ) ^ a t)⁻¹) : ℚ) : ℝ) ∧
      ((coeff n ((1 - (X : PowerSeries ℚ))⁻¹ *
          ∏ t ∈ s, (1 - (X : PowerSeries ℚ) ^ a t)⁻¹) : ℚ) : ℝ) ≤
        ((n : ℝ) + ∑ t ∈ s, (a t : ℝ)) ^ s.card / (s.card.factorial * ∏ t ∈ s, (a t : ℝ)) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro n; simp [coeff_inv_one_sub_X]
  | insert t s hts ih =>
    have hP : (0 : ℝ) < ∏ t ∈ s, (a t : ℝ) :=
      Finset.prod_pos fun t _ => by exact_mod_cast ha t
    have hS : (0 : ℝ) ≤ ∑ t ∈ s, (a t : ℝ) := Finset.sum_nonneg fun t _ => by positivity
    have hrw : (1 - (X : PowerSeries ℚ))⁻¹ * ∏ u ∈ insert t s, (1 - (X : PowerSeries ℚ) ^ a u)⁻¹ =
        ((1 - (X : PowerSeries ℚ))⁻¹ * ∏ u ∈ s, (1 - (X : PowerSeries ℚ) ^ a u)⁻¹) *
          (1 - (X : PowerSeries ℚ) ^ a t)⁻¹ := by
      rw [Finset.prod_insert hts]; ring
    have := step
      (fun n => ((coeff n ((1 - (X : PowerSeries ℚ))⁻¹ *
          ∏ u ∈ s, (1 - (X : PowerSeries ℚ) ^ a u)⁻¹) : ℚ) : ℝ))
      (fun n => ((coeff n (((1 - (X : PowerSeries ℚ))⁻¹ *
          ∏ u ∈ s, (1 - (X : PowerSeries ℚ) ^ a u)⁻¹) * (1 - (X : PowerSeries ℚ) ^ a t)⁻¹) : ℚ) : ℝ))
      (a t) (ha t)
      (fun n => by
        have := coeff_mul_inv ((1 - (X : PowerSeries ℚ))⁻¹ *
          ∏ u ∈ s, (1 - (X : PowerSeries ℚ) ^ a u)⁻¹) (a t) (ha t) n
        rw [this]
        split_ifs <;> simp)
      s.card _ _ hP hS ih
    intro n
    rw [hrw, Finset.card_insert_of_notMem hts, Finset.prod_insert hts, Finset.sum_insert hts,
      mul_comm ((a t : ℝ)) (∏ t ∈ s, (a t : ℝ)), add_comm ((a t : ℝ)) (∑ t ∈ s, (a t : ℝ))]
    exact this n

/-- From the two-sided bounds to an explicit error estimate. -/
theorem final_bound (c D S : ℝ) (hD : 0 < D) (hS : 0 ≤ S) (k e m : ℕ)
    (h1 : (m : ℝ) ^ (k + 1) / D ≤ c) (h2 : c ≤ ((m : ℝ) + S) ^ (k + 1) / D)
    (hm : 1 ≤ e + m) :
    |c - ((e : ℝ) + m) ^ (k + 1) / D| ≤
      (((k : ℝ) + 1) * S * (1 + S) ^ k + ((k : ℝ) + 1) * e) / D * ((e : ℝ) + m) ^ k := by
  rw [div_le_iff₀ hD] at h1
  rw [le_div_iff₀ hD] at h2
  have hn : (1 : ℝ) ≤ (e : ℝ) + m := by exact_mod_cast hm
  have hl := pow_upper (m : ℝ) e (by positivity) (by positivity) k
  have hu := pow_upper ((m : ℝ) + e) S (by positivity) hS k
  have hmono : ((m : ℝ) + S) ^ (k + 1) ≤ ((m : ℝ) + e + S) ^ (k + 1) :=
    pow_le_pow_left₀ (by positivity) (by linarith [(Nat.cast_nonneg e : (0 : ℝ) ≤ e)]) _
  have hpow : ((m : ℝ) + e + S) ^ k ≤ (((m : ℝ) + e) * (1 + S)) ^ k :=
    pow_le_pow_left₀ (by positivity) (by nlinarith) _
  rw [mul_pow] at hpow
  have hpow' := mul_le_mul_of_nonneg_left hpow (by positivity : (0 : ℝ) ≤ ((k : ℝ) + 1) * S)
  have ecomm : (e : ℝ) + m = m + e := add_comm _ _
  rw [ecomm]
  have key : |c * D - ((m : ℝ) + e) ^ (k + 1)| ≤
      (((k : ℝ) + 1) * S * (1 + S) ^ k + ((k : ℝ) + 1) * e) * ((m : ℝ) + e) ^ k := by
    have p1 : (0 : ℝ) ≤ ((k : ℝ) + 1) * S * (1 + S) ^ k * ((m : ℝ) + e) ^ k := by positivity
    have p2 : (0 : ℝ) ≤ ((k : ℝ) + 1) * e * ((m : ℝ) + e) ^ k := by positivity
    rw [abs_le]
    constructor <;> nlinarith
  have e1 : c - ((m : ℝ) + e) ^ (k + 1) / D = (c * D - ((m : ℝ) + e) ^ (k + 1)) / D := by
    field_simp
  rw [e1, abs_div, abs_of_pos hD, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right key hD.le

end CoeffAux

/-- Lemma 4 of the paper. Let `a_1, …, a_N` be positive integers, at least one of them equal
to 1, and `e ≥ 0`. Then the coefficient of `x^n` in `x^e / ∏ (1 - x^(a_t))` is
`n^(N-1) / ((N-1)! a_1 ⋯ a_N) + O(n^(N-2))` as `n → ∞`. -/
theorem coeff_asymp {N : ℕ} (a : Fin N → ℕ) (ha : ∀ t, 1 ≤ a t) (h1 : ∃ t, a t = 1) (e : ℕ) :
    (fun n : ℕ =>
        ((PowerSeries.coeff n
            ((PowerSeries.X : PowerSeries ℚ) ^ e *
              ∏ t : Fin N, (1 - (PowerSeries.X : PowerSeries ℚ) ^ a t)⁻¹) : ℚ) : ℝ) -
          (n : ℝ) ^ (N - 1) / (((N - 1).factorial : ℝ) * ∏ t : Fin N, (a t : ℝ)))
      =O[atTop] fun n : ℕ => (n : ℝ) ^ ((N : ℤ) - 2) := by
  classical
  obtain ⟨t₀, ht₀⟩ := h1
  have hprod : ∏ t : Fin N, (1 - (PowerSeries.X : PowerSeries ℚ) ^ a t)⁻¹ =
      (1 - (PowerSeries.X : PowerSeries ℚ))⁻¹ *
        ∏ t ∈ Finset.univ.erase t₀, (1 - (PowerSeries.X : PowerSeries ℚ) ^ a t)⁻¹ := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ t₀), ht₀, pow_one]
  have hP : ∏ t : Fin N, (a t : ℝ) = ∏ t ∈ Finset.univ.erase t₀, (a t : ℝ) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ t₀), ht₀, Nat.cast_one, one_mul]
  have hcard : (Finset.univ.erase t₀).card = N - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ t₀), Finset.card_univ, Fintype.card_fin]
  have hb := CoeffAux.bounds a ha (Finset.univ.erase t₀)
  rw [← hprod, ← hP, hcard] at hb
  have hPpos : (0 : ℝ) < ∏ t : Fin N, (a t : ℝ) :=
    Finset.prod_pos fun t _ => by exact_mod_cast ha t
  have hS : (0 : ℝ) ≤ ∑ t ∈ Finset.univ.erase t₀, (a t : ℝ) :=
    Finset.sum_nonneg fun t _ => by positivity
  set S : ℝ := ∑ t ∈ Finset.univ.erase t₀, (a t : ℝ) with hSdef
  set G : PowerSeries ℚ := ∏ t : Fin N, (1 - (PowerSeries.X : PowerSeries ℚ) ^ a t)⁻¹ with hG
  rcases N with _ | _ | k
  · exact t₀.elim0
  · -- `N = 1`: the difference vanishes for `n ≥ e`
    refine IsBigO.of_bound 0 ?_
    filter_upwards [eventually_ge_atTop e] with n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    obtain ⟨l, u⟩ := hb m
    simp only [PowerSeries.coeff_X_pow_mul', Nat.le_add_right, ite_true, Nat.add_sub_cancel_left]
    simp only [Nat.reduceAdd, Nat.sub_self, pow_zero] at l u ⊢
    have : ((PowerSeries.coeff m G : ℚ) : ℝ) = 1 / ((Nat.factorial 0 : ℝ) * ∏ t, (a t : ℝ)) :=
      le_antisymm u l
    rw [this]
    simp
  · refine IsBigO.of_bound ((((k : ℝ) + 1) * S * (1 + S) ^ k + ((k : ℝ) + 1) * e) /
      (((k + 1).factorial : ℝ) * ∏ t, (a t : ℝ))) ?_
    filter_upwards [eventually_ge_atTop (e + 1)] with n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (show e ≤ n by omega)
    obtain ⟨l, u⟩ := hb m
    simp only [PowerSeries.coeff_X_pow_mul', Nat.le_add_right, ite_true, Nat.add_sub_cancel_left]
    have hexp : ((k + 1 + 1 : ℕ) : ℤ) - 2 = (k : ℤ) := by push_cast; ring
    rw [hexp, zpow_natCast]
    have hD : (0 : ℝ) < ((k + 1).factorial : ℝ) * ∏ t, (a t : ℝ) := by positivity
    have := CoeffAux.final_bound ((PowerSeries.coeff m G : ℚ) : ℝ)
      (((k + 1).factorial : ℝ) * ∏ t, (a t : ℝ)) S hD hS k e m l u (by omega)
    simp only [Nat.add_sub_cancel]
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    push_cast
    rw [abs_of_nonneg (show (0 : ℝ) ≤ ((e : ℝ) + m) ^ k by positivity)]
    exact this

end YoungMultichains
