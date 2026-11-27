# The Growth Constant for Multichains in Young's Lattice: Further Comments on a Paper by Azam and Richmond

Manuscript, Lean 4 formalisation and programs for the note

> Jan Snellman, *The Growth Constant for Multichains in Young's Lattice: Further Comments on a Paper by Azam and Richmond*, 2026. Submitted to arXiv on 27 November 2026.

Azam and Richmond showed that, over the partitions λ of n with exactly k parts, the average size
of the interval [∅, λ] in Young's lattice grows like G_k·n^k. The note replaces intervals by
multichains λ ⊇ μ¹ ⊇ ⋯ ⊇ μ^(m−1) and shows that the average number of them grows like
G·n^((m−1)k), with a relative error O(1/n) and with

    G = k!·(k−1)!/(mk−1)! · B,    B = Σ_T Π_t 1/a_t(T),

the sum over the standard Young tableaux T of the rectangle with m rows of length k, where
a_t(T) is the number of entries of the first row of T that are at most t. For k = 2 the sum is
B = C(2m, m)/4^m. The case m = 2 is Azam and Richmond's theorem, with an error term.

## Contents

| Directory | What it holds |
|---|---|
| `article/` | The manuscript: Org source (`further-comments.org`), the exported LaTeX, the bibliography and the PDF |
| `lean/` | The Lean 4 / Mathlib formalisation. `lean/README.md` pairs each formal statement with the result it formalises. `Challenge.lean` states the main results without their proofs |
| `code/` | The SageMath programs behind Table 1 and the example, and `independent-check/`, programs written separately to recompute them |
| `runs/` | The output of every program in `code/` |
| `references/` | `CERTIFICATE.md`: each cited statement, quoted from its source |
| `arxiv/` | The script that assembles and test-compiles the arXiv source package |

## What is machine-checked

Every numbered result of the note is proved in `lean/`, with no axioms beyond the three standard
ones (`propext`, `Classical.choice`, `Quot.sound`): Theorem 1 (both parts), Proposition 2,
Lemmas 3 and 4, Proposition 5, Corollary 6, and formulas (4) and (5).

Three things are not covered, and the manuscript marks them:

- In the formalisation a multichain is, by definition, a plane partition on the rectangle (its
  rows are the partitions of the multichain). That such arrays correspond to multichains in
  Young's lattice is not formalised. The one-row count is proved equal to Mathlib's number of
  partitions of n with k parts.
- The enumerations of the worked example are proved by compiled evaluation (`native_decide`),
  which trusts the Lean compiler as well as the kernel. They are in a separate library,
  `YoungNative`, that the main library never imports.
- Table 1 (apart from its row k = 2) and Remark 7 are not formalised. Table 1 is computed by
  the programs in `code/`.

## Building

- **Lean:** see `lean/README.md`. In short, `cd lean && lake exe cache get && lake build`.
- **Manuscript:** `code/build_article.sh` (Emacs with Org, XeLaTeX, biber).
- **arXiv package:** `arxiv/make-arxiv.sh`, after building the manuscript.
- **Programs:** `cd code && sage check_growth_constant.sage` and
  `sage example_growth_constant.sage` (SageMath 10.10). The programs in
  `code/independent-check/` are run as `python3 ref1.py`, `python3 ref2.py`,
  `sage ref3.sage .` and `sage ref4.sage .` from that directory.

## Use of a language model

The note was produced with substantial assistance from a large language model, Claude
(Anthropic). The manuscript has a section, "Disclosure of AI assistance", that says what the
model did and what the author did. The Lean proofs were written by the model and are checked by
Lean; `references/CERTIFICATE.md` exists because the references were located with the model's
help.

## Licence

The code (Lean, SageMath, Python, scripts) is under the MIT licence, see `LICENSE`. The text of
the manuscript is © Jan Snellman, licensed CC BY 4.0.

## Contact

Jan Snellman, Department of Mathematics, Linköping University.
ORCID [0009-0002-6676-5068](https://orcid.org/0009-0002-6676-5068).
