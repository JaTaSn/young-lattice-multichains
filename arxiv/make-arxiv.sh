#!/usr/bin/env bash
# make-arxiv.sh -- assemble and test the arXiv source package from article/.
#
# Run code/build_article.sh first. This script copies the exported .tex and the .bbl written by
# biber into arxiv/package/, checks them, compiles them in a clean directory with XeLaTeX and
# with pdfLaTeX (no biber: arXiv uses the .bbl), and writes arxiv/further-comments-arxiv.tar.gz.
# It stops if a guard fails. arxiv/package/ and the tarball are build products (git-ignored).
#
# On arXiv: choose the TeX engine XeLaTeX or pdfLaTeX; both are tested here. The .bbl must match
# arXiv's biblatex; the versions used are printed at the end.
set -euo pipefail
cd "$(dirname "$0")/.."
F=further-comments
PKG=arxiv/package
rm -rf "$PKG"; mkdir -p "$PKG/anc"
cp article/$F.tex article/$F.bbl "$PKG/"
cp arxiv/anc-README.md "$PKG/anc/README.md"
cp lean/Challenge.lean lean/comparator.json "$PKG/anc/" 2>/dev/null || echo "make-arxiv: lean/Challenge.lean not found, not added to anc/" >&2
cp code/*.sage code/independent-check/*.py code/independent-check/*.sage runs/*.txt "$PKG/anc/"

fail() { echo "make-arxiv: GUARD FAILED: $*" >&2; exit 1; }
grep -q 'usepackage\(\[[^]]*\]\)\?{showkeys}' "$PKG/$F.tex" && fail "showkeys is still on"
grep -n -i 'ai-workspace\|20-projects\|working-notes\|jts-\|\[Draft\|TODO\|FIXME' "$PKG/$F.tex" && fail "internal matter in the .tex"
grep -q '^%' "$PKG/$F.tex" && grep -n '^%' "$PKG/$F.tex" | head -5 >&2 && echo "make-arxiv: note, comment lines in the .tex (arXiv source is public)" >&2
grep -q '\\cite{\|\\autocite{' "$PKG/$F.tex" || fail "no citations found"

for engine in xelatex pdflatex; do
  T=$(mktemp -d)
  cp "$PKG/$F.tex" "$PKG/$F.bbl" "$T/"
  ( cd "$T"
    for i in 1 2 3; do timeout 120 $engine -interaction=nonstopmode $F.tex >/dev/null 2>&1 || true; done
    [ -s $F.pdf ] || { echo "make-arxiv: $engine produced no PDF" >&2; grep -m5 -A3 '^!' $F.log >&2 || true; exit 1; }
    printf '%-9s pages=%s errors=%s undefined=%s overfull=%s missing-chars=%s\n' "$engine" \
      "$(pdfinfo $F.pdf | awk '/^Pages/{print $2}')" "$(grep -c '^!' $F.log || true)" \
      "$(grep -c -i 'undefined' $F.log || true)" "$(grep -c '^Overfull' $F.log || true)" \
      "$(grep -c 'Missing character' $F.log || true)"
    if grep -q '^!' $F.log || grep -q -i 'undefined' $F.log; then grep -m5 -A2 '^!\|undefined' $F.log >&2; exit 1; fi
  ) || fail "$engine test compile"
  rm -rf "$T"
done

tar -czf arxiv/$F-arxiv.tar.gz -C "$PKG" .
echo "wrote arxiv/$F-arxiv.tar.gz:"; tar -tzf arxiv/$F-arxiv.tar.gz | sed 's/^/  /'
grep -m1 'biblatex bbl format' "$PKG/$F.bbl" || true
grep -m1 -o 'Package: biblatex [^ ]* [^ ]*' article/$F.log || true
