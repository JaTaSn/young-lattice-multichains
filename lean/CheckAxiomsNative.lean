/-
Changelog:
2026-11-27 - Claude Fable 5.2 (jts-mex): created, after
  the checker of an earlier project. Not part of either library. Run with
  `~/.elan/bin/lake env lean CheckAxiomsNative.lean` after `~/.elan/bin/lake build YoungNative`.
-/
module

import YoungNative
open Lean Elab Command

/-!
The status of every theorem of both libraries, as the discs of the manuscript record it.

* standard: the axioms `propext`, `Classical.choice`, `Quot.sound` and nothing else;
* compiled: the axioms include a run of compiled code. On Lean v4.34.0-rc2 and v4.35.0-rc2 each `native_decide`
  appears as its own auxiliary axiom `<decl>._native.native_decide.ax_N_M`; older versions list
  `Lean.ofReduceBool` instead, and both are recognised;
* anything else (`sorryAx`, a stray axiom) is reported as BAD.

The check also confirms the separation: no theorem of `YoungMultichains` may be compiled.
-/

#eval show CommandElabM Unit from do
  let env ← getEnv
  let ok : List Name := [`propext, `Classical.choice, `Quot.sound]
  let isNative (a : Name) : Bool :=
    a == `Lean.ofReduceBool || a == `Lean.trustCompiler ||
      (a.toString.splitOn "native_decide").length > 1
  let mut lines : Array String := #[]
  let mut bad : Array String := #[]
  let mut nMain : Nat := 0
  let mut nNative : Nat := 0
  for (n, ci) in env.constants.toList do
    let inMain := (`YoungMultichains).isPrefixOf n
    let inNative := (`YoungNative).isPrefixOf n
    if (inMain || inNative) && !n.isInternal then
      let axs ← Lean.collectAxioms n
      -- 2026-11-27, module system: an imported theorem is listed as an `axiomInfo`; a genuine
      -- axiom occurs in its own axiom list (see `CheckAxioms.lean`).
      let isThm := match ci with
        | .thmInfo _ => true
        | .axiomInfo _ => !axs.contains n
        | _ => false
      let extra := axs.filter (fun a => !ok.contains a)
      let native := extra.filter isNative
      let other := extra.filter (fun a => !isNative a)
      -- Checked for every constant, definitions included.
      if !other.isEmpty then bad := bad.push s!"BAD {n}: {other.toList}"
      if inMain && !native.isEmpty then bad := bad.push s!"BAD (compiled, in main) {n}"
      if isThm then
        if inMain then nMain := nMain + 1 else nNative := nNative + 1
        if inNative then
          let tag := if native.isEmpty then "standard" else s!"compiled ({native.size} native run(s))"
          lines := lines.push s!"{n}: {tag}"
  IO.println s!"theorems checked: main {nMain}, native {nNative}; BAD: {bad.size}"
  for b in bad do IO.println b
  for l in lines.qsort (· < ·) do IO.println l
