# Stationary jump currents — Lean 4.35.0

The five locally verified declarations have a combined rubric weight of **75/100 (L3)** (corresponding to 50/100 capped outer-judge points if all five rungs are accepted). This is not a remote judge result. Submit the `submission` directory only. It contains the standalone `Solution.lean` (68,745 bytes, SHA-256 `e47819d7ffe7c0f6812a40abd0fe90235262d35a3ff3e988168ba972dd63b83b`) and the five-rung `submission.json` manifest.

| Declaration | Weight |
|---|---:|
| `cycle_calibration` | 8 |
| `edge_parabola` | 12 |
| `stationary_trial` | 15 |
| `tilted_path_bridge` | 20 |
| `steady_state_TUR` | 20 |

To reproduce, place `submission/Solution.lean` and `Verify.lean` at the root of a copy of the task's Lean project, alongside the original `TURDefinitions.lean`. Run `lake build Solution`, `lake env lean Verify.lean`, and `lake env leanchecker --verbose Solution`. The extra scratch modules used in development are not needed.

`Proof.md` outlines the argument. `axiom_check.txt` records the axiom reports. The complete joint large-deviation theorem is not claimed.

`R6Progress.lean` is additional verified work outside the submission. After building `Solution`, run `lake env lean -o .lake/build/lib/lean/R6Progress.olean R6Progress.lean` and `lake env leanchecker --verbose R6Progress`. It proves that the joint rate is good and gives the exact current contraction, conditional on the joint LDP. The remaining obligations are the joint open-set lower and closed-set upper probability bounds.
