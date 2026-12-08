# Collision check — SumFreeCore (line 2), run 2026-12-08

Prompted by my own review question to Gemini: is a "pure-core additive-combinatorics counting
base" actually unoccupied territory?

## 1. Mathlib already has a large additive-combinatorics library

`Mathlib/Combinatorics/Additive/` (GitHub contents API, master, 2026-12-08) contains 18 entries:

```
AP, ApproximateSubgroup, CauchyDavenport, Convolution, Corner, CovBySMul, Dissociation,
DoublingConst, ETransform, Energy, ErdosGinzburgZiv, FreimanHom, PluenneckeRuzsa,
Randomisation, RuzsaCovering, SmallTripling, SubsetSum, VerySmallDoubling
```

Plus, in `Mathlib/Combinatorics/`: `Schnirelmann.lean`, `Hindman.lean`, `HalesJewett.lean`,
`KatonaCircle.lean`, `Design`, `Extremal`, `SetFamily`, ...

There is **no** `SumFree.lean` module in `Combinatorics/Additive`.

**Consequence:** "we built a counting base for additive combinatorics in Lean" is *not* a
differentiator — Mathlib covers vastly more. Only the **zero-Mathlib / pure-kernel** axis is
defensible as a contribution claim.

## 2. `IsSumFree` already exists in the formal-conjectures ecosystem

From `FormalConjecturesForMathlib/Combinatorics/Basic`:

```lean
@[to_additive IsSumFree]
def IsProductFree {M : Type*} [Mul M] (S : Set M) : Prop := Disjoint (S * S) S

@[to_additive isSumFree_iff]
theorem isProductFree_iff ... : IsProductFree S ↔ ∀ x ∈ S, ∀ y ∈ S, x * y ∉ S
```

So the *name* and the abstract `Set`-level definition are already taken (google-deepmind
`formal-conjectures`, which sits on mathlib). Our `SumFreeUpTo (P : Nat → Prop) (n : Nat)` is a
different, concrete bounded-predicate shape, but a reviewer will call it overlapping.

## 3. The classical theorem itself is NOT formalized there

Grepping the same page for `ceil` → **not found**. So "the largest sum-free subset of `[1,n]`
has size `⌈n/2⌉`" (proved by the odd numbers) does not appear in that file. It is an elementary
classical fact, so it cannot be claimed as new mathematics — but a **pure-kernel Lean
formalization** of it would be a legitimate, checkable artifact, since it is absent from the
ecosystem file checked.

## 4. Verdict passed to Gemini


- Do **not** position SumFreeCore as "a new base for additive combinatorics" (Mathlib beats us).
- `IsSumFree` name collides with formal-conjectures; consider renaming or explicitly citing it.
- The only honest axes: (a) zero-Mathlib pure-kernel formalization, (b) some specific statement
  that is genuinely unformalized, (c) machine-verified exact finite computation that a
  non-decidable abstract setting usually blocks.
- Also flagged: `sumFree_zero_excludes_pos` as written is **not derivable** — it passes `b := 0`
  to a hypothesis requiring `1 ≤ b`. Its own docstring describes different premises than the
  definition it uses.

## 5. Follow-up code search (grep.app + raw GitHub), 2026-12-08

Refines section 2 - measured, not assumed:

* mathlib4 does NOT define IsSumFree at all. All 4 code hits for that identifier are in
  google-deepmind/formal-conjectures; none in leanprover-community/mathlib4.
* The occupied files are exactly:
  - FormalConjecturesForMathlib/Combinatorics/Basic.lean: IsProductFree / IsSumFree
    (Disjoint (S * S) S) plus isSumFree_iff.
  - FormalConjectures/ErdosProblems/748.lean: counts sum-free subsets of [1,n] via
    (Finset.Icc 1 n).powerset.filter (IsSumFree .) |.card; theorem erdos_748 := sorry, with a
    PROVED variants.lower_bound and two further sorry variants (green_sapozhenko, asymptotic).
  - FormalConjectures/ErdosProblems/877.lean: IsMaximalSumFree, counting function fm n;
    theorem erdos_877 := sorry, plus the Luczak-Schoen variant.
  - FormalConjectures/GreensOpenProblems/1.lean: exists Omega : Nat -> Real tending to infinity
    with a sum-free S subset of A of size >= n/3 + Omega n; sorry.

Two consequences for positioning:

1. The frontier described as out of reach (S(N) >= N/3 + Omega(.)) is ALREADY formally stated in
   Lean as an open conjecture (Greens Open Problem 1). Merely stating such a problem is therefore
   not a contribution; only proving it is - and that is indeed out of reach in pure core.
2. The classical theorem "the largest sum-free subset of [1,n] has size ceil(n/2), attained by
   the odd numbers" appears in NEITHER mathlib NOR formal-conjectures (no ceil hit; no such
   lemma in the four files above). That makes it the best-shaped target for this artifact:
   elementary enough for pure core, genuinely known-but-unformalized, and positioned the same
   way the QuantumUPB paper is.
