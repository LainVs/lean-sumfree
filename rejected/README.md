# Rejected attempts - preserved, not hidden

These Lean files did **not** survive verification. They are kept so that the claim
"SumFreeCore ships only kernel-accepted code" is auditable, and so the failure modes
are reusable knowledge.

| file | why rejected |
|---|---|
| v7-rejected-whole-file-rewrite.lean | whole-file rewrite regressed 5 -> 12 errors, damaging `countBelow_mono` / `countBelow_le_self` which were previously verified |
| v8-rejected-undefined-ite-step.lean | referenced `countBelow_ite_step`, which was never defined (3 sites) |
| v9-rejected-13-errors.lean | fixed the missing lemma but rewrote the main body into 13 errors |
| hybrid-rejected-my-own-misassembly.lean | **my** (verifier's) failed attempt to recombine v8+v9; omitted a helper and cut the block badly. Recorded because I initially mis-measured it as a 5 -> 2 improvement |
| COLLISION-EVIDENCE.md | mathlib4 / formal-conjectures search results that forced the rename to `BoundedSumFree` |

Consequence: `sumFree_count_le_half_ceil` (maximality of `ceil(n/2)`) is **not** part of the
shipped artifact and must not be cited as verified.
