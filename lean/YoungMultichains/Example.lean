/-
The constants of the worked example (Section "An example: triples, k = 2") of
`../article/further-comments.org`, three rows and two columns.
2026-11-26, Claude Fable 5.2 (jts-mex). These three follow from the general theorems by
arithmetic; nothing is enumerated. The enumerations of the example (the 45 triples, the five
tableaux and their weights, the generating functions) are not here: see README.md.
-/
module

public import YoungMultichains.TwoColumns
public import YoungMultichains.Bijection
public import YoungMultichains.Asymptotics

@[expose] public section

namespace YoungMultichains

/-- `B^{(3)}_2 = 5/16`, by formula (2). -/
theorem example_Ba : Ba 3 2 = 5 / 16 := by
  rw [Ba_two]; norm_num [Nat.centralBinom, Nat.choose]

/-- The same value from formula (3). -/
theorem example_Bb : Bb 2 2 = 5 / 16 := by
  rw [← Ba_succ_eq_Bb, example_Ba]

/-- `G^{(3)}_2 = 1/192`. -/
theorem example_G : Gconst 3 2 = 1 / 192 := by
  unfold Gconst; rw [example_Ba]; norm_num [Nat.factorial]

end YoungMultichains
