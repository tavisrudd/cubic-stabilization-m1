export SOURCE_DATE_EPOCH = 1767225600
export FORCE_SOURCE_DATE = 1

# toolchain/ holds only the flake files, so Nix does not copy the paper into its store.
TEXSHELL ?= nix develop 'path:./toolchain\#manuscript' --command
LATEXMK ?= $(TEXSHELL) latexmk
LATEXMK_FLAGS ?= -xelatex -interaction=nonstopmode -halt-on-error
PYTHON ?= nix shell nixpkgs\#python3 -c python3
SOURCE := cubic_stabilization_m1.tex
JOBNAME := irrationality_after_one_stabilization

.PHONY: all check formal-static formal-audit manuscript warnings clean distclean

all: manuscript

check: formal-static residue-check fano-check manuscript warnings

formal-static:
	$(PYTHON) lean/verification/check_formal_artifact.py --source-only

formal-audit:
	@test -n "$(AXIOM_LOG)" || { echo "AXIOM_LOG must name captured AxiomAudit stdout" >&2; exit 2; }
	$(PYTHON) lean/verification/check_formal_artifact.py --axiom-log "$(AXIOM_LOG)"

manuscript: $(SOURCE) sections/*.tex
	$(LATEXMK) $(LATEXMK_FLAGS) -jobname=$(JOBNAME) $(SOURCE)

warnings: manuscript
	@if grep -En 'Overfull|Underfull|LaTeX Warning|Package .* Warning|undefined references|Citation .* undefined' $(JOBNAME).log; then \
		exit 1; \
	fi

clean:
	$(LATEXMK) -c -jobname=$(JOBNAME) $(SOURCE)

distclean:
	$(LATEXMK) -C -jobname=$(JOBNAME) $(SOURCE)

.PHONY: residue-check
residue-check:
	uv run --with sympy==1.14.0 python verification/check_universal_residue.py

.PHONY: fano-check
fano-check:
	uv run --with sympy==1.14.0 python verification/fano-matrices/finite_checks.py --check
	$(PYTHON) verification/fano-matrices/independent_checks.py --check
	$(PYTHON) verification/fano-matrices/reconstruction_check.py --check
	sha256sum --quiet -c verification/fano-matrices/SHA256SUMS
	grep -qF "$$(sha256sum verification/fano-matrices/SHA256SUMS | cut -d' ' -f1)" sections/10-fano-data.tex
