SHELL := /bin/bash
.SHELLFLAGS := -eo pipefail -c

PYTHON ?= python3
LAKE ?= $(shell command -v lake 2>/dev/null || echo $$HOME/.elan/bin/lake)

# Where 'make clay' puts compiled files, relative to lean/.
CLAY_OUT ?= .lake/build/lib/lean

# Compiled first, in this order, because other files import them.
CLAY_FIRST := ClayMillenniumTarget ClayMillenniumTargetHardened \
	SubGoal1FaithfulSUNAndLiteralDobrushin SubGoal2LiteralHaarOSRP \
	SubGoal2LiteralBalabanMasterReduction
CLAY_REST := $(filter-out $(CLAY_FIRST),$(patsubst clay_goal/%.lean,%,$(sort $(wildcard clay_goal/*.lean))))
CLAY_DEFECTS := known_defects/V2TargetTrivial known_defects/V2TargetTrivialSUN

.PHONY: help hygiene python json lean clay verify clean

help:
	@echo "Available targets:"
	@echo "  make verify  - run hygiene, python, json and lean"
	@echo "  make hygiene - look for hard-coded home directories"
	@echo "  make python  - parse every script in numerics/ (does not run them)"
	@echo "  make json    - parse every file in results/ as strict JSON"
	@echo "  make lean    - build lean/ and check which axioms its theorems use"
	@echo "  make clay    - compile clay_goal/ in dependency order (run 'make lean' first)"
	@echo "  make clean   - remove Python caches"
	@echo "A passing check means that files parse and proofs compile."
	@echo "It says nothing about whether the numerical results are right."

hygiene:
	@if grep -rn --exclude-dir=.lake --exclude-dir=.git --exclude-dir=__pycache__ "[/]home/" .; then \
		echo "Found hard-coded home directories."; exit 1; \
	fi
	@echo "No hard-coded home directories."

python:
	@$(PYTHON) -c "import ast, pathlib; files = sorted(pathlib.Path('numerics').glob('*.py')); assert files, 'no scripts found'; [ast.parse(p.read_text(encoding='utf-8'), str(p)) for p in files]; print(f'{len(files)} Python scripts parse. They were not run.')"

json:
	@$(PYTHON) -c "import json, pathlib; bad = lambda c: (_ for _ in ()).throw(ValueError('non-standard constant ' + c)); files = sorted(pathlib.Path('results').glob('*.json')); assert files, 'no result files found'; [json.loads(p.read_text(encoding='utf-8'), parse_constant=bad) for p in files]; print(f'{len(files)} result files are strict JSON.')"

lean:
	@if grep -rnw "sorry" --include="*.lean" --exclude-dir=.lake lean/; then \
		echo "lean/ must not contain sorry."; exit 1; \
	fi
	cd lean && $(LAKE) build
	@mkdir -p lean/.lake
	cd lean && $(LAKE) env lean -DwarningAsError=true Audit.lean | tee .lake/audit.log
	@$(PYTHON) -c "import pathlib, re; src = pathlib.Path('lean/YangMills/YMMassGapClosures.lean').read_text(encoding='utf-8'); log = pathlib.Path('lean/.lake/audit.log').read_text(encoding='utf-8'); names = re.findall(r'^theorem (\S+)', src, re.M); ax = {n.split('.')[-1]: set(re.split(r'[,\s]+', a.strip())) for n, a in re.findall(r'(\S+). depends on axioms: \[([^\]]*)\]', log)}; missing = [n for n in names if n not in ax]; extra = {n: a for n, a in ax.items() if a - {'propext', 'Classical.choice', 'Quot.sound'}}; assert names and not missing, f'not audited: {missing}'; assert not extra, f'non-standard axioms: {extra}'; print(f'{len(names)} theorems compile and use only the standard axioms.')"

clay:
	@mkdir -p lean/$(CLAY_OUT)
	@cd lean && for f in $(CLAY_FIRST) $(CLAY_REST) $(CLAY_DEFECTS); do \
		warn=true; \
		case $$f in ClayMillenniumTarget|ClayMillenniumTargetHardened) warn=false;; esac; \
		echo "==> $$f"; \
		$(LAKE) env lean -DautoImplicit=false -DwarningAsError=$$warn \
			-R ../clay_goal/$$(dirname $$f) -o $(CLAY_OUT)/$$(basename $$f).olean \
			../clay_goal/$$f.lean; \
	done
	@echo "clay_goal/ compiles. Only the two target files may use sorry."

verify: hygiene python json lean
	@echo "All checks passed."

clean:
	rm -rf numerics/__pycache__ __pycache__
