# Reproducible metadata. One TeX document includes all three appendices.
export TZ := UTC
export SOURCE_DATE_EPOCH := 1797638400
export FORCE_SOURCE_DATE := 1
OUT := build
TEXFLAGS := -no-shell-escape -interaction=nonstopmode -halt-on-error -file-line-error

.PHONY: all pdf check verify figures clean
all: check

pdf:
	latexmk -norc -pdf -pdflatex="pdflatex $(TEXFLAGS) %O %S" -outdir=$(OUT) main.tex

check: pdf
	test -s $(OUT)/main.pdf && test -s $(OUT)/main.bbl
	test -s $(OUT)/main.log && test -s $(OUT)/main.blg
	! grep -En '(^!|Warning:|Overfull|Underfull|Missing character|undefined references|multiply defined)' $(OUT)/main.log
	! grep -En '(Warning--|error message|I couldn.t open)' $(OUT)/main.blg
	python3 -B checks/document.py

verify: check
	python3 -B checks/identities.py > $(OUT)/check-output.txt
	python3 -B checks/four_cycles.py >> $(OUT)/check-output.txt
	python3 -B checks/comparison.py >> $(OUT)/check-output.txt
	python3 -B figures/profile.py --check >> $(OUT)/check-output.txt
	python3 -B checks/drawings.py >> $(OUT)/check-output.txt
	python3 -B checks/test_drawings.py >> $(OUT)/check-output.txt
	cat $(OUT)/check-output.txt
	diff -u expected-check-output.txt $(OUT)/check-output.txt

figures:
	python3 -B figures/profile.py

clean:
	latexmk -norc -C -outdir=$(OUT) main.tex
	$(RM) $(OUT)/main.bbl $(OUT)/check-output.txt
