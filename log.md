# Local verification — 2026-12-14

- Lean 4.35.0. Inputs: the provided challenge, definitions, existing Lean proofs and local Mathlib. No external solution or published run used.
- `submission/Solution.lean`: 68,745 bytes, SHA-256 `e47819d7ffe7c0f6812a40abd0fe90235262d35a3ff3e988168ba972dd63b83b`. Byte-identical to the local build input and `Solution_75.lean` backup.
- `lake build Solution`: exit 0, `Build completed successfully (3758 jobs).` Module-system import warnings only.
- `lake env lean Verify.lean`: exit 0; exact type examples and axiom checks. All printed roots depend only on `propext`, `Classical.choice`, `Quot.sound`.
- `lake env leanchecker --verbose Solution`: exit 0, output `replaying Solution`.
- Read-only `tests/check.py` source and manifest checks via `read_submission`, `mask_comments_strings`, `FORBIDDEN`, `unique_object`, and `THEOREMS`: passed. Independently compared each declaration through `:=` against `Challenge.lean`: all five match. Frozen definition and challenge SHA-256 hashes match the checker.
- Weight 75 (L3). No official comparator or remote judge run; the local machine does not provide `rsi-submit`. R6 is not selected.
- Extra module `R6Progress.lean`: compilation and `lake env leanchecker --verbose R6Progress` both exited 0, output `replaying R6Progress`. All five printed declarations report the same three permitted axioms. This module is not a submission dependency.
