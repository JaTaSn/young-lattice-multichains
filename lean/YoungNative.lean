-- The library of proofs that run a finite computation as compiled code (`native_decide`), and so
-- also trust the Lean compiler. It imports the main library `YoungMultichains`, which never
-- imports it. Not a default target: `~/.elan/bin/lake build YoungNative`.
-- 2026-11-27, Claude Fable 5.2 (jts-mex), on Jan's decision of that day.
module

public import YoungNative.Example
