PYTHON ?= python3
LAKE ?= $(shell command -v lake 2>/dev/null || echo $$HOME/.elan/bin/lake)

.PHONY: help lean verify clean

help:
	@echo "Available targets:"
	@echo "  make lean    - Build and axiom-audit all 30 Lean 4 theorems (0 sorry)"
	@echo "  make verify  - Run path hygiene, Python syntax checks, strict JSON checks, and Lean 30/30 audit"
	@echo "  make clean   - Remove Python caches"

lean:
	@if [ ! -d lean ]; then \
		echo "Error: lean/ directory not found."; exit 1; \
	fi
	cd lean && $(LAKE) build && $(LAKE) env lean -DwarningAsError=true Audit.lean

verify:
	@echo "==> Checking for hardcoded machine paths..."
	@! grep -rn --exclude-dir=.lake --exclude-dir=.git --exclude-dir=__pycache__ "[/]home/" .
	@echo "Path hygiene passed (0 hardcoded home paths)."
	@echo "==> Checking Python syntax across numerics/ (47/47)..."
	@$(PYTHON) -c "import pathlib, py_compile; files = sorted(pathlib.Path('numerics').glob('*.py')); assert len(files) == 47, f'Expected 47 scripts, found {len(files)}'; [py_compile.compile(str(p), doraise=True) for p in files]; print(f'py_compile passed for {len(files)}/47 Python scripts.')"
	@echo "==> Checking strict JSON validity across results/ (47/47)..."
	@$(PYTHON) -c "import json, pathlib; files = sorted(pathlib.Path('results').glob('*.json')); assert len(files) == 47, f'Expected 47 JSONs, found {len(files)}'; [json.loads(p.read_text(encoding='utf-8'), parse_constant=lambda x: (_ for _ in ()).throw(ValueError(f'Non-strict JSON constant {x} in {p}'))) for p in files]; print(f'Strict JSON check passed for {len(files)}/47 result files.')"
	@echo "==> Checking Lean 4 proofs and axiom audit (30/30)..."
	@! grep -rn "\bsorry\b" --include="*.lean" --exclude-dir=.lake lean/
	@cd lean && $(LAKE) build && $(LAKE) env lean -DwarningAsError=true Audit.lean | tee /tmp/ym_audit.log && ! grep -q "sorryAx" /tmp/ym_audit.log && rm -f /tmp/ym_audit.log
	@echo "All verification gates passed."

clean:
	rm -rf numerics/__pycache__ __pycache__
