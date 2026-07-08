# Build memo: `HodgePilot/Cycle.lean` — Stage 1 of the Chow campaign (SHIPPED)

Produced 2026-07-07 (~21:50–23:00) by the Stage-1 builder agent, per
`chow_design_memo.md` §9. Records decisions and divergences discovered while
building. Companion to that memo; read it first for the design rationale.

## Outcome

**ALL deliverables 1–10 landed, ZERO cuts, ZERO sorries.** The cut order
never fired: the geometric degree (item 9), the stretch height lemma and its
graded corollary (item 8-stretch), `map_add` (item 7), and the full
free-abelian-group equivalence chain 5a→5b→5c all shipped. 39 public
declarations (+ 4 private helpers), every one kernel-audited to exactly
`[propext, Classical.choice, Quot.sound]`. Green under both
`lake env lean HodgePilot/Cycle.lean` and `lake build HodgePilot.Cycle`
(2617 jobs) from the repo root; full logs grepped, no errors/warnings.

Entitled public claim (memo §11, FULL version — items 1–9 all landed):

> "We define the group Z^p(X) of codimension-p algebraic cycles on an
> arbitrary scheme in Lean 4 — with locally-finite supports, following the
> carrier design Mathlib itself adopted for ungraded cycles — and prove that
> on a Noetherian scheme it is the free abelian group on the codimension-p
> points (equivalently, integral closed subschemes), with pushforward along
> closed immersions and a degree homomorphism on zero-cycles over a field."

(Note: the finiteness/free-abelian layer is stated for `[CompactSpace X]`,
strictly more general than Noetherian; `IsNoetherian X` versions follow by
instance inheritance, e.g. `finite_support_of_isNoetherian`.)

## Naming (drift from memo §9 sketch names)

Everything lives under `HodgePilot.Scheme.*` (never
`AlgebraicGeometry.AlgebraicCycle`, per gotcha G7):

| memo sketch | shipped name |
|---|---|
| `Cycle` / `codimSubgroup` | `HodgePilot.Scheme.Cycle`, `HodgePilot.Scheme.cyclesOfCodim` (+ `cyclesOfDim`) |
| `residueDegree` | `HodgePilot.Scheme.Hom.residueDegree` (vendored) |
| `mapCycle` | `HodgePilot.Scheme.Cycle.map` |
| item-8 stretch `Order.height_eq_of_isClosedImmersion` | `HodgePilot.Scheme.dimClosure_map` |
| item-9 geometric weight | split out as `HodgePilot.Scheme.residueFieldDegreeOver` |

Dot notation does NOT resolve into `HodgePilot.Scheme.*` for terms whose
types live in `AlgebraicGeometry` — downstream files must call these
qualified (or `open HodgePilot.Scheme`).

## Decisions taken while building

1. **`DecidableEq` (G9) resolved by a file-local instance**:
   `attribute [local instance] Classical.decEq` at the top of the file. No
   public signature carries `[DecidableEq X]`; statements mentioning `single`
   or `if y = x` elaborate against `Classical.decEq X`. Downstream files that
   state NEW lemmas about `single` should adopt the same local attribute (or
   `classical`) so instances match syntactically.
2. **`single` is our own `abbrev`** (`Scheme.Cycle.single x r`) wrapping
   `Function.locallyFinsuppWithin.single`, with restated `single_apply` and
   `support_single_subset`. Being reducible, the upstream simp pack still
   fires through it; being ours, the public API has no `DecidableEq`.
3. **`toFinsupp` (5a) built exactly per memo plan**: `Finsupp.onFinset` one
   way, direct `locallyFinsuppWithin` constructor the other
   (`supportLocallyFiniteWithinDomain'` discharged with
   `⟨Set.univ, Filter.univ_mem, (F.fun_support_eq.symm ▸
   F.support.finite_toSet).inter_of_right _⟩`). All four structure proofs are
   `ext + simp` one-liners.
4. **5b built directly, not by conjugation**: private `extendSubtype`
   (dite-extension of a subtype Finsupp) + `extendSubtype_mem` +
   `finite_support_subtype` (preimage finiteness under `Subtype.val`), then
   the equiv assembles in ~25 lines. No `Finsupp.subtypeDomain` friction.
5. **Coefficient generality**: carrier, `single`, `finite_support` at
   `[Zero R]`; everything group-theoretic at `ℤ`, per memo D4.
6. **Geometric degree over `k`**: the memo's composite
   `(ΓSpecIso (.of k)).inv ≫ (X ↘ Spec (.of k)).appTop ≫ X.Γevaluation x`
   compiles on the pin as-is. The one wrinkle: `Module k κ(x)` instance
   search does not see through `↑(CommRingCat.of k)`; fixed by a
   **type-ascribed** `letI : Algebra k (X.residueField x) := (...).hom.toAlgebra`
   (the ascription forces the defeq at elaboration, keying the instance at
   `k`). No extra import needed beyond `Mathlib.AlgebraicGeometry.Over`
   (added to the memo's list — `Scheme.Over`/`X ↘ S` is not in the closure of
   the other eight imports).
7. **`map_add` cost collapsed**: the memo priced the finsum bookkeeping at
   ~40 lines / cuttable. The right tool is `finsum_mem_add_distrib'`
   (to_additive of `finprod_mem_mul_distrib'`), which only needs
   `(fiber ∩ support (c·w)).Finite` — supplied by the upstream compact-open
   basis trick (`PrespectralSpace.isTopologicalBasis` +
   `f.isSpectralMap.2` + `finite_inter_support_of_isCompact`). ~25 lines
   total, landed.
8. **Stretch height lemma**: `Order.height_eq_of_strictMono` works, with
   `StrictMono ⇑f` proved by hand from
   `isClosedEmbedding.toIsEmbedding.toIsInducing.specializes_iff`
   (see gotcha N2 below) and the surjectivity-below hypothesis from
   `specializes_iff_mem_closure` + `IsClosedEmbedding.closure_image_eq` +
   `Set.image_singleton` — exactly the memo's plan. Graded corollary
   `map_mem_cyclesOfDim` shipped with NO extra hypothesis (the memo's
   fallback hypothesis-carrying form was unnecessary).

## New gotchas for the ledger

- **N1 (namespace shadowing)**: inside `namespace HodgePilot.Scheme.Cycle`, a
  local `map_add` lemma shadows `_root_.map_add`; write `_root_.map_add` when
  rewriting with the generic hom lemma. Same class of trap as any
  Mathlib-parallel name in a nested namespace.
- **N2 (Preorder-only points)**: scheme points carry only a `Preorder`
  (specialization); `lt_of_le_of_ne` and `OrderEmbedding.ofMapLEIff` require
  `PartialOrder` and DO NOT apply. Preorder-safe idiom: `lt_iff_le_not_ge`
  and hand-rolled `StrictMono`. (T0-ness would give antisymmetry, but the
  `PartialOrder` instance is not global — don't fight it.)
- **N3 (name)**: `Scheme.le_iff_specializes` is
  `AlgebraicGeometry.Scheme.le_iff_specializes`; from inside a foreign
  `Scheme.*` namespace it must be written fully qualified.
- **N4 (Finsupp support finiteness)**: `Finsupp.finite_support` is
  deprecated (2026-03-03) → `Finsupp.hasFiniteSupport`, which returns the
  `HasFiniteSupport` def, NOT `Set.Finite`. For a `Set.Finite` term use
  `F.fun_support_eq.symm ▸ F.support.finite_toSet`.
- **N5 (map_id unification)**: `apply Function.locallyFinsupp.map_id` DOES
  unify `⇑(𝟙 X)` with `id` on the pin (Prop-structure proof irrelevance +
  eta); no manual fiber argument needed. Same for `IsSpectralMap` proofs.
- **N6 (instance chains)**: `IsClosedImmersion f → IsAffineHom f (prio low) →
  QuasiCompact f (prio 900)` both exist in the pin, so closed-immersion
  statements about `Cycle.map` need no explicit `[QuasiCompact f]`. Accessor
  is `f.isClosedEmbedding` (alias `Scheme.Hom.isClosedEmbedding`;
  `IsClosedImmersion.base_closed` is deprecated 2026-01-20).
- **N7 (CommRingCat instance keys)**: instances stated at
  `↑(CommRingCat.of k)` are not found when searching at `k` (`of` is not
  reducible enough for TC search); type-ascribed `letI` is the fix (see
  decision 6).
- **N8 (upstream text works on the pin)**: the ≥4.32 `residueDegree` +
  `residueDegree_id` (with `CommSemiring.finrank_self`) compile verbatim
  against v4.31.0 — the vendored block is byte-compatible, so the
  delete-at-bump is a pure deletion.

## Divergences from the design memo

- **None of substance.** All fidelity notes F1–F7 of `chow_design_memo.md` §7
  stand as written. Two additions, both strictly upside:
  - the finiteness/equivalence layer is stated at `[CompactSpace X]` rather
    than `[IsNoetherian X]` (memo item 4's own suggestion, applied throughout
    item 5 and 9);
  - `map_mem_cyclesOfDim` (graded pushforward along closed immersions,
    dimension grading) landed unconditionally, not in fallback form.
- The audit `example`s of memo item 10 were replaced by an out-of-tree
  scratch audit file (session scratchpad, `cycle_audit.lean`) so the shipped
  module contains no `#print` noise; the audit output is reproduced in the
  agent's final report.

## Interface Stage 2 will consume

`Scheme.Cycle`, `Scheme.Cycle.single` (+ `single_apply`), `Scheme.codim`,
`Scheme.dimClosure`, `cyclesOfCodim`/`cyclesOfDim` (+ `mem_*_iff`,
`single_mem_*`), `Cycle.finite_support`, `Cycle.toFinsupp` (+ `_apply`,
`_symm_apply`, `_single`), `cyclesOfCodimEquiv(FreeAbelian)`,
`Scheme.Hom.residueDegree` (VENDORED — delete at bump),
`Cycle.map` (+ `map_apply`, `map_id`, `map_add`, `map_single`,
`map_mem_cyclesOfDim`), `Scheme.Hom.residueFieldMap_surjective/_bijective`,
`Scheme.Hom.residueDegree_eq_one_of_isClosedImmersion`,
`Scheme.dimClosure_map`, `Scheme.residueFieldDegreeOver`,
`Cycle.weightedDegree`/`Cycle.degree` (+ `_single`).

Stage 2 (div, rational equivalence) starts from `Ring.ordFrac` on
stalk-quotients per `chow_design_memo.md` §5; nothing in this file
constrains that design. Watch mathlib4 PRs #38472/#38953 before launching it
(risk R3 diff ritual).
