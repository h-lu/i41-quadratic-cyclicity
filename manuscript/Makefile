# Reproducible metadata. The TeX sources and the figure data are self-contained.
export TZ := UTC
export SOURCE_DATE_EPOCH := 1797033600
export FORCE_SOURCE_DATE := 1
OUT := build
DOCUMENTS := main.tex four-cycles.tex
TEXFLAGS := -no-shell-escape -interaction=nonstopmode -halt-on-error -file-line-error

.PHONY: all pdf parts check verify figures clean
all: check

parts:
	latexmk -norc -pdf -pdflatex="pdflatex $(TEXFLAGS) %O %S" -outdir=$(OUT) $(DOCUMENTS)

pdf: parts
	python3 -B checks/assemble.py

check: pdf
	test -s $(OUT)/I41-complete.pdf
	test -s $(OUT)/main.pdf && test -s $(OUT)/main.bbl
	test -s $(OUT)/four-cycles.pdf && test -s $(OUT)/four-cycles.log
	! grep -En '(^!|Warning:|Overfull|Underfull|Missing character|undefined references|multiply defined)' $(OUT)/main.log $(OUT)/four-cycles.log
	! grep -En '(Warning--|error message|I couldn.t open)' $(OUT)/main.blg

verify: check
	python3 -B checks/identities.py
	python3 -B checks/four_cycles.py
	python3 -B figures/profile.py --check

figures:
	python3 -B figures/profile.py

clean:
	latexmk -norc -C -outdir=$(OUT) $(DOCUMENTS)
	$(RM) $(OUT)/I41-complete.pdf $(OUT)/main.bbl
