# SumFreeCore

Pure-kernel Lean 4 formalization of **bounded sum-free sets** on the interval `[1, n]`.

* **Zero Mathlib**, zero custom axioms, zero `sorry`, zero `native_decide`.
* Toolchain `leanprover/lean4:v4.36.0`. No `require` lines; `lake build` → **4 jobs, exit 0**.
* Sister artifact to [`../qup_pkg`](../qup_pkg) (QuantumUPB); the two are independent.

## Build and audit

```
cd lean_project/sumfree_pkg
lake build          # -> Build completed successfully (4 jobs)
```

All 11 theorems re-elaborated through the live kernel (`lake env lean`, not the build cache):

| theorem | axioms |
|---|---|
| `sumFree_sum_not_holds` | **[] — none at all** |
| `boundedSumFree_anti` | `[propext, Quot.sound]` |
| `sumFree_doubling_conflict` | `[propext, Quot.sound]` |
| `sumFree_odd_witness_valid` | `[propext, Quot.sound]` |
| `propToBool_true_iff` / `_false_iff` | `[propext, Classical.choice, Quot.sound]` |
| `countBelow_mono` / `_le_self` / `_congr` | `[propext, Classical.choice, Quot.sound]` |
| `countBelow_odd_eq` | `[propext, Classical.choice, Quot.sound]` |
| `countBelow_succ_le` | `[propext, Classical.choice, Quot.sound]` |

`Classical.choice` appears only because `propToBool` routes an arbitrary `Prop` through
`Classical.propDecidable`; the sum-free structural results themselves avoid it.

## What is formalized

1. **A `Decidable`-free finite counting engine.** `countBelow (P : Nat → Prop) : Nat → Nat`
   counts `k < n` satisfying an abstract predicate, via `propToBool` + `Classical.propDecidable`,
   with monotonicity, the `≤ n` bound, congruence under pointwise equivalence, and the exact
   successor-step lemma.
2. **`BoundedSumFree P n`** — `∀ a b, 1 ≤ a → 1 ≤ b → a + b ≤ n → P a → P b → ¬ P (a+b)`,
   the interval-bounded form, plus anti-monotonicity in the bound.
3. **Doubling exclusion** (`sumFree_doubling_conflict`): for `1 ≤ x` with `2x ≤ n`, `¬(P x ∧ P (2x))`.
4. **Explicit sum exclusion** (`sumFree_sum_not_holds`): the general in-interval rule, proved with
   **no axioms whatsoever**.
5. **Odd witness** (`sumFree_odd_witness_valid` + `countBelow_odd_eq`): the odd predicate is
   `BoundedSumFree`, and it attains exactly `(n + 1) / 2` elements in `1..n` — i.e. `⌈n/2⌉`.

## What is deliberately NOT claimed

* **Maximality of `⌈n/2⌉` is NOT formalized.** The converse direction — that *no*
  `BoundedSumFree` predicate on `[1, n]` exceeds `(n + 1) / 2` — did not close. Five blind patch
  rounds produced error counts 5 / 5 / 12 / 5 / 13 with no converging trend, so the author elected
  to stop rather than ship unverified code. The attempts are preserved in `docs/rejected-*.lean`.
  **Do not cite this artifact as proving that `⌈n/2⌉` is the maximum.**
* **No new mathematics is claimed.** "The largest sum-free subset of `[1, n]` has size `⌈n/2⌉`" is
  a classical elementary fact. The contribution here is a zero-Mathlib machine verification of the
  counting engine, the doubling/sum exclusion structure, and the odd-witness attainment.

## Collision status (checked 2026-12-08)

* mathlib4 has a large `Combinatorics/Additive` theory (18 modules) but **does not define
  `IsSumFree`**.
* `IsSumFree` exists in `google-deepmind/formal-conjectures`
  (`FormalConjecturesForMathlib/Combinatorics/Basic.lean`), which also states
  Erdős #748 (counting sum-free subsets) and #877 (counting *maximal* ones) and
  Greens Open Problem 1 (`n/3 + Ω(n)`) as open `sorry` conjectures.
* Hence the name `BoundedSumFree`, and hence "stating an open problem" is not offered as a
  contribution here. Full evidence: `../../docs/sumfree-collision-check.md`.

## Authorship

Formalization authored by **Gemini**; compiled, axiom-audited, literature-checked and packaged by
a human operator using Lean 4.36.0 core only. See `BUILD_LOG.txt`.

## License

Apache-2.0.
