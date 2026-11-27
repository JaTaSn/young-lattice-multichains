/-
Changelog:
2026-11-27 - Claude Fable 5.2 (jts-mex): module system; also checks `Solution.lean`.
2026-11-26 - Claude Fable 5.2 (jts-mex): created.
  Not part of the library. Run with `~/.elan/bin/lake env lean CheckAxioms.lean` after `lake build`.
-/
module

import YoungMultichains
import Solution
open Lean Elab Command

/-!
2026-11-27, port to the module system. A module that imports another one sees the statement of
each imported theorem but not its proof, and the environment lists such a theorem as an
`axiomInfo`. `Lean.collectAxioms` still answers correctly, from the axiom lists that Lean records
in each `.olean`; a genuine axiom is recognised because it occurs in its own list. So the loop
below checks every constant of the library and of `Solution.lean` (namespace
`FurtherComments`), definitions included, and counts as a theorem
whatever is a `thmInfo`, or an `axiomInfo` that is not its own axiom.
-/

#eval show CommandElabM Unit from do
  let env ← getEnv
  let ok : List Name := [`propext, `Classical.choice, `Quot.sound]
  let mut count : Nat := 0
  let mut thms : Nat := 0
  let mut bad : Array (Name × Array Name) := #[]
  for (n, ci) in env.constants.toList do
    if ((`YoungMultichains).isPrefixOf n || (`FurtherComments).isPrefixOf n) && !n.isInternal then
      count := count + 1
      let axs ← Lean.collectAxioms n
      let isThm := match ci with
        | .thmInfo _ => true
        | .axiomInfo _ => !axs.contains n
        | _ => false
      if isThm then thms := thms + 1
      let extra := axs.filter (fun a => !ok.contains a)
      if !extra.isEmpty then bad := bad.push (n, extra)
  logInfo m!"constants checked: {count}, of which theorems: {thms}; with non-standard axioms: {bad.size} {bad.toList}"

#print axioms YoungMultichains.Ba_succ_eq_Bb
#print axioms YoungMultichains.Ba_two
#print axioms YoungMultichains.stanley_rectangle
#print axioms YoungMultichains.ppCount_series
#print axioms YoungMultichains.ppExact_add_ppCount
#print axioms YoungMultichains.coeff_asymp
#print axioms YoungMultichains.ppExact_asymp
#print axioms YoungMultichains.average_asymp
#print axioms YoungMultichains.ppExact_one_eq_card_partition
#print axioms YoungMultichains.Ba_two_rows
#print axioms YoungMultichains.azam_richmond
#print axioms YoungMultichains.Gconst_two_columns

-- The seven statements of `Challenge.lean`, as proved in `Solution.lean`.
#print axioms FurtherComments.theorem_one
#print axioms FurtherComments.formula_two_eq_three
#print axioms FurtherComments.proposition_two
#print axioms FurtherComments.proposition_two_growth
#print axioms FurtherComments.proposition_five
#print axioms FurtherComments.corollary_six
#print axioms FurtherComments.count_one_row
