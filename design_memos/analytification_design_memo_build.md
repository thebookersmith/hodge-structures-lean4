# Build memo — Stage 1 analytification (`HodgePilot/Analytic.lean`)

*2026-07-08. Stage-1 builder, companion to `analytification_design_memo.md` (§6 brief).
Repo untouched except the ONE new file `HodgePilot/Analytic.lean` (git `??`; the other
two `??` are sibling agents' files). NOT integrated: main session adds the import to
`HodgePilot.lean`/`Tier4.lean` and commits. Build: `lake build HodgePilot.Analytic`
green, full-log grep 0 errors 0 warnings. Audit: all 29 public declarations
kernel-verified on exactly `[propext, Classical.choice, Quot.sound]`
(scratch `an_audit.lean` / `an_audit_out.txt`). Zero sorries, zero cuts.*

## Outcome vs brief

All deliverables 1–10 landed, including both stretches (9: finite-type ⇒ closed
embedding into ℂⁿ + `LocallyCompactSpace` + `SecondCountableTopology` instances;
10: shipped as the trivial `isOpen_setOf_ne_zero`, the Stage-3 seed). Deliverable 7's
*optional* `bridgeHomeomorph` topology transport deliberately NOT shipped, per the
brief's own advice (leave the transported topology to Stage 3; avoids a second
orphan-instance registration on a subtype of scheme homs). 29 declarations
(memo estimated 25–35). ONE compile iteration was needed after the first build
(single unknown-constant error, below); memo's "85% paste-ready" was accurate —
probes A and B went in verbatim modulo namespace/binders.

## Deviations discovered while building

1. **`ContinuousMap.algebraMap_apply` does not exist** (memo §6 deliverable 8 cited
   it). The lemma `algebraMap_apply` at `Topology/ContinuousMap/Algebra.lean:731` is a
   ROOT-level name: it sits inside `section ContinuousMap` (a *section*, not a
   namespace) — grep for the enclosing `namespace`, not the line, when citing names
   from files that alternate `section`/`namespace` blocks. Not needed anyway:
   **`evAlgHom.commutes'` closes by raw `φ.commutes c`** — `ContinuousMap.algebra`'s
   `algebraMap` is definitionally evaluation-of-constant and `algebraMap ℂ ℂ` is
   definitionally `RingHom.id`, so the whole field is a defeq cast of `AlgHom.commutes`.
2. **Universe polish succeeded everywhere, no friction** (memo §6 adaptation 3 feared
   otherwise): `isInducing_evalGen`/`isEmbedding_evalGen` at `{ι : Type v}` independent
   of `A : Type u` (the `MvPolynomial ι ℂ` detour elaborates fine at mixed universes);
   `mvPolynomialEquiv`/`mvPolynomialHomeomorph` at `σ : Type v` (probe had `Type 0`);
   `isClosedEmbedding_comap` generalized from probe's `{B : Type u}` to `{B : Type v}` —
   this generalization is REQUIRED by stretch 9, which instantiates it at
   `MvPolynomial (Fin n) ℂ : Type 0` against `A : Type u`. Bridge section stays at
   `Type 0` (Scheme homs need source and target in one universe), as probed.
3. **`comap_id` and `comap_comp` are literal `rfl`** as the memo hoped (structure eta
   swallows the `AlgHom.comp`/`RingHom.comp` nesting).
4. **Targeted imports worked first try** (no `import Mathlib` iteration needed):
   `Topology.Algebra.MvPolynomial`, `RingTheory.Ideal.Quotient.Operations`,
   `RingTheory.FiniteType`, `RingTheory.Spectrum.Prime.Topology`,
   `AlgebraicGeometry.GammaSpecAdjunction`, `Topology.ContinuousMap.Algebra`,
   `Analysis.Complex.Basic`. The last one carries ℂ's `NormedField`, `ProperSpace`
   (⇒ `LocallyCompactSpace`), and enough for `SecondCountableTopology ℂ` to
   synthesize — no extra analysis import required for stretch 9.
5. Cosmetic: `bridge` is stated with `CPoints A` (defeq to probe B's raw
   `A →ₐ[ℂ] ℂ`); `evAlgHom` got a `@[simp]` applications lemma `evAlgHom_apply`
   (counted in the 29); the two probe linter warnings vanished with `_` binders in
   `mvPolynomialEquiv` exactly as the memo prescribed.

## New gotcha for the ledger

- Unused-simp-args is now a WARNING-level linter in the pin (`linter.unusedSimpArgs`):
  a simp argument that ends up unused (here `φ.commutes c` next to a dead constant
  citation) is flagged; keep simp lists minimal or the no-warnings discipline breaks.

## Stage-2/3 handoff notes

- `import HodgePilot.Analytic`; everything lives in `namespace HodgePilot.Analytic`.
- Stage 3's first lemma seed shipped: `isOpen_setOf_ne_zero (a : A)`.
- R1 (orphan global `TopologicalSpace (A →ₐ[ℂ] ℂ)` instance, `instTopCPoints`)
  registered at exactly one point, as designed — keep on the bump-test grep list.
- R3 unchanged: first downstream `rw`-chain USE of `bridge` at `Spec`-typed goals
  should be elaboration-probed (this file only defines it; kernel was quiet).
