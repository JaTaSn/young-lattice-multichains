/-
Changelog:
2026-11-27 - Claude Fable 5.2 (jts-mex): created. Not part of any library. Run with
  `~/.elan/bin/lake env lean CheckStatements.lean` after `~/.elan/bin/lake build`.

Checks that the statements and definitions of `Solution.lean` (namespace `FurtherComments`) are
those of the library (namespace `YoungMultichains`) with only the namespace changed: the type of
each theorem, and the type and value of each definition, are compared as kernel terms after
renaming the constants. That `Challenge.lean` and `Solution.lean` agree is Comparator's check
(`lake comparator`); the two files declare the same names and cannot be imported together.
-/
module

import Solution
open Lean Elab Command

#eval show CommandElabM Unit from do
  let env ← getEnv
  let ren (e : Expr) : Expr := e.replace fun x => match x with
    | .const n ls =>
      if (`YoungMultichains).isPrefixOf n then
        some (.const (n.replacePrefix `YoungMultichains `FurtherComments) ls)
      else none
    | _ => none
  let mut bad : Nat := 0
  for (a, b) in [(`theorem_one, `average_asymp), (`formula_two_eq_three, `Ba_succ_eq_Bb),
      (`proposition_two, `Ba_two), (`proposition_two_growth, `Gconst_two_columns),
      (`proposition_five, `ppExact_asymp), (`corollary_six, `azam_richmond),
      (`count_one_row, `ppExact_one_eq_card_partition)] do
    let some c := env.find? (`FurtherComments ++ a) | throwError "missing {a}"
    let some l := env.find? (`YoungMultichains ++ b) | throwError "missing {b}"
    let ok := ren l.type == c.type
    if !ok then bad := bad + 1
    IO.println s!"theorem {a} = {b}: {if ok then "same statement" else "DIFFERENT"}"
  for d in [`Cell, `IsSYT, `instDecidablePredForallCellFinHMulNatIsSYT, `SYT, `firstRowCount,
      `weight, `Ba, `Adm, `Bb, `ppExact, `Gconst, `ARsum] do
    let some (.defnInfo c) := env.find? (`FurtherComments ++ d) | throwError "missing {d}"
    let some (.defnInfo l) := env.find? (`YoungMultichains ++ d) | throwError "missing {d}"
    let ok := ren l.type == c.type && ren l.value == c.value
    if !ok then bad := bad + 1
    IO.println s!"definition {d}: {if ok then "same type and value" else "DIFFERENT"}"
  if bad != 0 then throwError "{bad} declaration(s) differ from the library"
