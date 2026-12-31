export SOURCE_DATE_EPOCH = 1767225600
export FORCE_SOURCE_DATE = 1

# toolchain/ holds only the flake files, so Nix does not copy the paper into its store.
TEXSHELL ?= nix develop 'path:../../toolchain\#manuscript' --command
LATEXMK ?= $(TEXSHELL) latexmk
LATEXMK_FLAGS ?= -xelatex -interaction=nonstopmode -halt-on-error
PYTHON ?= nix shell nixpkgs\#python3 -c python3
SOURCE := six_axis_cubic_pencil.tex
JOBNAME := six_axis_cubic_pencil

.PHONY: all check lint formal-static formal-audit manuscript warnings clean distclean

all: lint manuscript

check: lint manuscript warnings

lint:
	$(PYTHON) ../../verification/lint_tex_spacing.py $(SOURCE) sections/*.tex

manuscript: $(SOURCE) sections/*.tex
	$(PYTHON) ../../verification/lint_tex_spacing.py $(SOURCE) sections/*.tex
	$(LATEXMK) $(LATEXMK_FLAGS) -jobname=$(JOBNAME) $(SOURCE)

warnings: manuscript
	@if grep -En 'Overfull|Underfull|LaTeX Warning|Package .* Warning|undefined references|Citation .* undefined' $(JOBNAME).log; then \
		exit 1; \
	fi

clean:
	$(LATEXMK) -c -jobname=$(JOBNAME) $(SOURCE)

distclean:
	$(LATEXMK) -C -jobname=$(JOBNAME) $(SOURCE)
