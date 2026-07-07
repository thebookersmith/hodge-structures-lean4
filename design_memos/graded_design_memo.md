# Design memo: `HodgePilot/Graded.lean` — the total category of pure Hodge structures (design A), with rigidity

Targets (task brief, priority order): (1) the bundled total category with
weight as a **data field** + the automatic-vanishing lemma, (2) a cast-free
`MonoidalCategory` instance, (3) `BraidedCategory` + `SymmetricCategory`,
(4) the weight-`n` inclusion functors and the fiber functor, (5, stretch) a
bundled rigidity instance. **All five shipped green, zero scope reduction**
(`lake build HodgePilot.Graded`, 8578 jobs, no warnings). All **56 new
declarations** kernel-audit to exactly `[propext, Classical.choice,
Quot.sound]`. Every Mathlib name grep-verified (name AND namespace) against
the pinned checkout. Only `HodgePilot/Graded.lean` and this memo were
written; no existing file touched, nothing committed.

## 0. What shipped, at a glance

`HodgePilot/Graded.lean` (718 lines; imports `HodgePilot.Coherence` +
`HodgePilot.Symmetric` + `Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric`
+ `Mathlib.CategoryTheory.Monoidal.Rigid.Braided`):

1. `HodgeStruct` — `weight : ℤ` (data field), `carrier : Type u`, instance
   fields, `str : QHodgeStructure weight carrier`; `HodgeStruct.Hom` — the
   `maps_pieces` condition of `Morphisms.lean` **verbatim**, now meaningful
   across weights; `HodgeStruct.category : Category (HodgeStruct.{u})` at
   every universe. **`eq_zero_of_weight_ne`**: between objects of different
   weights every morphism is zero — each nonzero source piece sits over the
   source weight, its target piece is `⊥` by the support condition,
   internality kills the complexified map (`range = map ⊤ = map (⨆ H pq) ≤ ⊥`),
   and a new flatness lemma `oneTmul_injective` (`w ↦ 1 ⊗ₜ w` is injective,
   via `Module.Flat.rTensor_preserves_injective_linearMap` on
   `Algebra.linearMap ℚ ℂ`) descends `f_ℂ = 0` to `f = 0`.
2. **`monoidalCategory : MonoidalCategory (HodgeStruct.{0})` with no
   `weightCast` anywhere**: `X ⊗ Y := ⟨X.weight + Y.weight, X.carrier ⊗ Y.carrier,
   X.str.tensor Y.str⟩`, unit `⟨0, ℚ, hodgeUnit⟩`, associator/unitors as
   ordinary morphisms (the Hom type no longer demands equal weights). Every
   coherence field is the same two-liner as in `Coherence.lean`'s weight-0
   instance (`hom_ext` + `TensorProduct.ext…`-rfl; triangle =
   `unitor_triangle_linear`, which was already weight-generic). The entire
   `weightCast`/`castWeight` layer of the fixed-weight development is absent
   from this file.
3. `braidedCategory` + `symmetricCategory` (hexagons: `ext_threefold`(`'`)
   + rfl; symmetry: involutivity, `ext'`-rfl).
4. `incl n : HodgeStructCat.{u} n ⥤ HodgeStruct.{u}` (faithful, every
   weight/universe; **monoidal AND braided at weight 0** via
   `Functor.CoreMonoidal` with `εIso = μIso = Iso.refl` — the collapsing
   `weightCast (zero_add 0)` of the fixed-weight instance is definitionally
   invisible, and `(0:ℤ)+0` reduces to `0`); `toModuleCat : HodgeStruct.{u}
   ⥤ ModuleCat.{u} ℚ` (faithful every universe; monoidal + braided at
   universe 0, identity `ε`/`μ` as predicted); and
   `incl_comp_toModuleCat : incl n ⋙ toModuleCat = HodgeStructCat.toModuleCat
   := rfl` — the triangle of functors commutes **on the nose**.
5. **STRETCH LANDED — bundled rigidity.** `dualObj X := ⟨-X.weight, X.carrierᵛ,
   X.str.dual⟩`; `exactPairing : ExactPairing X (dualObj X)` with
   `coevaluation' = coevalHom`, `evaluation' = evalHom` (Rigidity.lean's
   morphisms, now cast-free) and both triangle laws being **exactly**
   Mathlib's `contractLeft_assoc_coevaluation`(`'`) — the pin's
   `ExactPairing` fields orient identically to our zigzags, no derivation
   needed. Then `hasRightDual`, `rightRigidCategory`, and
   **`rigidCategory : RigidCategory (HodgeStruct.{0})`** via
   `BraidedCategory.rigidCategoryOfRightRigidCategory`
   (`Mathlib.CategoryTheory.Monoidal.Rigid.Braided` — left duals come from
   right duals through the braiding; grep-verified, it is a def, not an
   instance, so we register it ourselves).

## 1. The universe situation, precisely

* `HodgeStruct.{u}`, its `Category` instance, the zero morphisms, the
  automatic-vanishing theorem, `tensorObj`/`Hom.tensor`/`assocIso`/`braidHom`/
  `dualObj`, both functors and both faithfulness instances are
  **universe-polymorphic**.
* `MonoidalCategory`, `BraidedCategory`, `SymmetricCategory`,
  `ExactPairing`/`HasRightDual`/`RightRigidCategory`/`RigidCategory`, and the
  monoidal/braided functor structures are on **`HodgeStruct.{0}` only**,
  because the unit's carrier is `ℚ : Type 0` (same constraint, same reason,
  as `HodgeStructCat.monoidalCategory` at weight 0).
* ULift route (not attempted — not cheap): a universe-polymorphic unit
  `⟨0, ULift.{u} ℚ, ?⟩` needs a `QHodgeStructure 0 (ULift ℚ)`, i.e. a
  transport of `hodgeUnit` along `ULift.moduleEquiv`. No transport-along-
  linear-equiv operation exists for `QHodgeStructure` (it would need
  `DirectSum.IsInternal.mapEquiv` on the base-changed equivalence plus
  conj_symm transport — a small standalone module, `twist`-sized). If ever
  built, every `.{0}` above should become `.{u}` with no other change,
  since nothing else in the file mentions `ℚ` as a carrier.

## 2. Entitled public claim (calibrated)

> **The category of pure rational Hodge structures of all weights is a
> single symmetric monoidal category in which every object is
> rigid/dualizable (a bundled Mathlib `RigidCategory` instance), with a
> faithful fiber functor to ℚ-vector spaces — and with no weight or cast
> constraints on the monoidal structure: morphisms, tensor products,
> associators, unitors, braidings, evaluations and coevaluations relate
> objects of arbitrary weights directly.**

Universe fine print for any public statement: the category and the fiber
functor exist at every universe level; the monoidal/braided/symmetric/rigid
instances are at universe 0 (unit carrier `ℚ : Type 0`), exactly as for the
fixed-weight weight-0 instance. **Not abelian, and say so**: the total
category has zero morphisms and weight-wise Hom-groups, but no cross-weight
biproducts (`X ⊕ Y` of different weights is not pure of any weight), so it
is not additive and not abelian — kernels/cokernels/abelianness remain
per-weight statements (`AbelianInstance.lean`). NEVER "Tannakian" — at most
"ingredients of", and the abelian ingredient lives in the fixed-weight
categories, not in this total category. Design B below is the category that
has all ingredients at once.

## 3. What made it cheap: proof transport, not re-proof

`weightCast` never touches the piece family `H`, so the `maps_pieces`
fields of the fixed-weight `assocHom`/`assocInv`/`leftUnitorHom`/…/`braidHom`/
`evalHom`/`coevalHom` are *definitionally* the stripe conditions the total
category needs: every coherence morphism here is
`{ toLinearMap := (the old morphism's map), maps_pieces := (the old
morphism's proof) }`. The single re-proved lemma is `tensorPiece_map_le`
(the `maps_pieces` body of `HodgeHom.tensorHom` restated for four arbitrary
weights — the original proof never used the weights). Net: the hardest-won
machinery of four modules (the cast layer) evaporates, at the cost of one
30-line copied proof and one new 15-line flatness lemma.

## 4. Compile-time incidents (two, both instructive)

1. **G-NEW (the one real fight): re-elaborated coercions poison `isDefEq`.**
   First draft stated the inverse data afresh:
   `toLinearMap := ((TensorProduct.assoc …).symm : _ →ₗ[ℚ] _)` next to
   `maps_pieces := (X.str.assocInv …).maps_pieces`. Checking the transported
   proof against that fresh coercion term made the unifier grind through
   `Submodule.map`'s FunLike coercions until a **deterministic
   `isDefEq`/`whnf` heartbeat timeout** (200000). Fix: state the data as the
   existing morphism's own field — `toLinearMap := (X.str.assocInv …).toLinearMap`
   — which is *syntactically* what the transported proof mentions; the
   remaining defeq (structure-eta through `of`/`tensorObj`, `weightCast.H`)
   is cheap. Forward maps (`(lid …).toLinearMap`, plain projections of
   equivs) never hit this. Ledger form: **when transporting a proof field,
   transport its companion data field verbatim too; never re-elaborate a
   coercion the proof's type already contains.**
2. **Diagnosis hazard: `lake build … | tail` hides the real errors.** Lean's
   error recovery adds failed `def`s to the environment (sorry-valued), so
   *downstream* declarations — including the final `#check` lines — succeed
   and print. The first build looked like "only the two ExactPairing laws
   failed" when in fact three earlier `*Inv` definitions had timed out and
   everything after them (reverse hexagon, `inclBraided`, both ExactPairing
   laws) was **cascade**. Once the three inverses were fixed, the original
   rigidity proofs compiled unchanged. Ledger form: **grep the full build
   log for `error`; never diagnose from the tail, and treat "type mismatch
   where both sides look defeq" as a possible sorry-cascade from an earlier
   silent failure.**

Non-incidents worth recording: (i) `Iso.refl _` elaborates across the
`(0+0 : ℤ)`-vs-`0` weight boundary AND the `weightCast (zero_add 0)`
boundary (Int-literal reduction + structure eta + proof irrelevance) — used
for all four `ε`/`μ` of `inclCoreMonoidal`/`toModuleCatCoreMonoidal`;
(ii) the pin's `ExactPairing` triangle fields orient **exactly** as
`contractLeft_assoc_coevaluation`(`'`) with `X := V`, `Y := Vᵛ` — no
re-derivation; (iii) `RightRigidCategory (…) where` with an empty body
auto-synthesizes its instance-implicit field from the registered
per-object `HasRightDual` instances; (iv) `incl n ⋙ toModuleCat =
HodgeStructCat.toModuleCat` is a definitional `rfl` (function-eta +
structure-eta on functors).

## 5. Verification status

* `lake build HodgePilot.Graded` green (8578 jobs), zero warnings, zero
  sorries; repo tree otherwise untouched at `919c760` (`git status`: only
  `?? HodgePilot/Graded.lean`).
* Axiom audit (scratch file outside the repo via `lake env lean`): all 56
  declarations exactly `[propext, Classical.choice, Quot.sound]`.
* NOT done here (per contract): no edits to `HodgePilot.lean`/`Tier4.lean`,
  no commit, no push. Integration needs: `import HodgePilot.Graded` in
  `HodgePilot.lean`, the 56 audit lines into `Tier4.lean` (list in the
  session report), full `lake build`.

## 6. Design B (graded/finitely-supported total category) — implementation sketch, refined

The Tannakian-shaped target: abelian + rigid symmetric monoidal + fiber
functor in ONE category. Refinements learned from building (A):

1. **Objects**: `V : ∀ n : ℤ, HodgeStructCat.{u} n` with
   `Set.Finite {n | ¬ Subsingleton (V n).carrier}` (zero object elsewhere —
   `Additive.lean`'s `zeroObj`/`Module.Finite ℚ PUnit` already exist).
   Morphisms: componentwise `∀ n, (V n ⟶ W n)` — weight-diagonal *by
   definition*, so (A)'s vanishing lemma becomes the definition and no cast
   layer can reappear.
2. **Abelian**: everything componentwise from `Additive.lean` +
   `AbelianInstance.lean`; biproducts need `isInternal_prod` generalized
   from binary to finite products (the one genuinely new lattice lemma
   family: `isInternal_pi` over a `Finset`, in the spirit of
   `iSupIndep_prod`).
3. **Convolution tensor**: `(V ⊗ W) n` carried by `⨁_{i} (V i ⊗ W (n−i))`
   (finite by support). The bigraded internality is `Tensor.lean`'s
   fiber/regroup lemmas (`iSupIndep_biSup_fiber`, `IsInternal.regroup`)
   applied once more, one level up (weight direction) — the hard 30%.
4. **Expect real associators**: unlike (A), reassociating `⨁`-carriers is a
   genuine `DirectSum` equiv, not `rfl` on generators — pentagon/triangle
   will need `DFinsupp.ext`-style generator lemmas, not `ext'`-rfl; budget
   accordingly (Tensor.lean-scale, not Graded.lean-scale).
5. **Fiber functor**: `ε`/`μ` will be honest isos (`⨁` intervenes), not
   `Iso.refl` — the (A)-pattern `CoreMonoidal` still applies, with
   `DirectSum`-collapse equivs as `μIso`.
6. **Rigidity**: dual = componentwise dual with support reflected through
   `n ↦ −n`; ev/coev = sums of the componentwise ones — (A)'s `exactPairing`
   is the template, with `Finset.sum` bookkeeping on top.
7. **Embedding**: (A) ↪ (B) as "concentrated in one weight"; the weight-`n`
   summand functors (B) → `HodgeStructCat n` split the inclusions, giving
   the semisimple weight decomposition — good headline lemmas.
8. **Transport discipline** (incident G-NEW): every componentwise datum in
   (B) must be stated as the fixed-weight development's own fields, never
   re-elaborated coercions.

## 7. Notes for the next session

* Public-claim upgrade available after integration: the §2 sentence.
* Cheap follow-ups on (A): `Preadditive (HodgeStruct)` (Hom-groups exist —
  `Additive.lean` patterns port verbatim); the weight-decomposition lemma
  for Hom between arbitrary objects; `Functor.Braided`/`Monoidal` for
  `incl 0 ⋙ toModuleCat` compatibility squares; ULift-polymorphic unit
  (§1); full-subcategory statement `(incl n).FullyFaithful` (fullness is
  easy: a total-category morphism between weight-`n` objects *is* a
  fixed-weight morphism).
* New ledger entries: §4 items 1 and 2 (coercion re-elaboration poisons
  `isDefEq`; grep the whole build log, tail lies under error recovery).
