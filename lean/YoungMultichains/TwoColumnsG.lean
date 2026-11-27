/-
The second formula of Proposition 2 of `../article/further-comments.org`: the growth
constant for two columns. 2026-11-27, Claude Fable 5.2 (jts-mex), at Jan's request, so that the
mark on Proposition 2 covers the whole statement.
-/
module

public import YoungMultichains.TwoColumns
public import YoungMultichains.Asymptotics

@[expose] public section

namespace YoungMultichains

/-- `G^{(m)}_2 = 2 · C(2m, m) / (4^m (2m-1)!)`. (True also for `m = 0` with truncated
subtraction, so there is no side condition.) -/
theorem Gconst_two_columns (m : ℕ) :
    Gconst m 2 = 2 * (Nat.centralBinom m : ℚ) / (4 ^ m * ((2 * m - 1).factorial : ℚ)) := by
  unfold Gconst
  rw [Ba_two, mul_comm m 2]
  have h : ((2 * m - 1).factorial : ℚ) ≠ 0 := by positivity
  field_simp
  simp [Nat.factorial, mul_comm]

end YoungMultichains
