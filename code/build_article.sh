#!/usr/bin/env bash
# build_article.sh -- export the manuscript in article/ from Org and build the PDF.
#
# Needs Emacs with Org 9.6 or later, XeLaTeX, biber and pdfinfo.
#
# Usage, from anywhere:  code/build_article.sh
set -euo pipefail
cd "$(dirname "$0")/../article"
F="${1:-further-comments}"

emacs --batch -Q --eval "(progn
  (require 'ox-latex) (require 'oc-biblatex)
  (setq org-cite-biblatex-options \"doi=false,url=false,isbn=false\")
  (setq org-latex-compiler \"xelatex\")
  (setq org-latex-prefer-user-labels t)
  (setq org-export-with-smart-quotes t)
  (setq org-latex-default-packages-alist
        '((\"AUTO\" \"inputenc\" t (\"pdflatex\" \"lualatex\"))
          (\"T1\" \"fontenc\" t (\"pdflatex\"))
          (\"\" \"hyperref\" nil nil)))
  (add-to-list 'org-latex-classes
    '(\"koma-article\" \"\\\\documentclass{scrartcl}\"
      (\"\\\\section{%s}\" . \"\\\\section*{%s}\")
      (\"\\\\subsection{%s}\" . \"\\\\subsection*{%s}\")
      (\"\\\\subsubsection{%s}\" . \"\\\\subsubsection*{%s}\")
      (\"\\\\paragraph{%s}\" . \"\\\\paragraph*{%s}\")
      (\"\\\\subparagraph{%s}\" . \"\\\\subparagraph*{%s}\")))
  (find-file \"$F.org\") (org-latex-export-to-latex))"

sed -i '/\\usepackage{capt-of}/d' "$F.tex"      # KOMA supplies its own

JOB="$F.inprogress"
run_tex() { xelatex -interaction=nonstopmode -jobname="$JOB" "$F.tex" >/dev/null 2>&1 || true; }
run_tex
biber "$JOB" >/dev/null 2>&1 || echo "build_article: biber FAILED -- bibliography will be empty" >&2
run_tex
run_tex

if [ ! -s "$JOB.pdf" ] || ! pdfinfo "$JOB.pdf" >/dev/null 2>&1; then
  echo "build_article: no usable PDF produced -- $F.pdf left untouched" >&2
  [ -f "$JOB.log" ] && grep -m 5 -A 3 '^!' "$JOB.log" >&2
  exit 1
fi
for ext in pdf log aux bcf bbl blg out run.xml; do
  [ -e "$JOB.$ext" ] && mv -f "$JOB.$ext" "$F.$ext" || true
done

if grep -q '^!' "$F.log"; then
  echo "build_article: LaTeX reported errors:" >&2
  grep -m 8 -A 3 '^!' "$F.log" >&2
fi
if grep -q '\$\\backslash\$' "$F.tex"; then
  echo "build_article: math spilled into text:" >&2
  grep -n -m 5 '\$\\backslash\$' "$F.tex" >&2
fi
if grep -q 'usepackage\(\[[^]]*\]\)\?{showkeys}' "$F.tex"; then SK=on; else SK=off; fi
printf 'pages=%s errors=%s undefined=%s overfull=%s missing-chars=%s spilled-math=%s showkeys=%s\n' \
  "$(pdfinfo "$F.pdf" | awk '/^Pages/{print $2}')" \
  "$(grep -c '^!' "$F.log" || true)" \
  "$(grep -c 'undefined' "$F.log" || true)" \
  "$(grep -c '^Overfull' "$F.log" || true)" \
  "$(grep -c 'Missing character' "$F.log" || true)" \
  "$(grep -c '\$\\backslash\$' "$F.tex" || true)" \
  "$SK"
