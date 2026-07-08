# Design memo — `Tannakian.lean`: a NeutralTannakianCategory class (upstream proposal) + the weight-0 instance

Date: 2026-07-07 (night sortie). Module: `hodge_pilot/HodgePilot/Tannakian.lean`
(465 lines, green, zero warnings, zero sorries, all 24 public declarations
kernel-audited on exactly `[propext, Classical.choice, Quot.sound]`).
Status of the pin: Lean v4.31.0, Mathlib manifest fabf563a, repo HEAD ac2e816.

## §0. Entitled claim (verbatim, calibrated)

> "We propose a Mathlib-house-style class packaging the ingredients of a
> neutral Tannakian category — abelian, `k`-linear, rigid symmetric monoidal
> with `k`-bilinear tensor product, `End(𝟙) = k`, and a faithful exact
> `k`-linear braided monoidal fiber functor to `k`-modules — and the category
> of pure rational Hodge structures of weight `0` is a fully verified,
> sorry-free instance of that class over `ℚ`; for the all-weights family
> category the `ℚ`-linear layer is also instantiated, with the remaining
> ingredients scoped in §6."

Calibration notes: (i) the *class* is a proposal, not Mathlib-accepted; the
instance is unconditionally compiled and kernel-audited. (ii) "Neutral
Tannakian category" is Deligne–Milne Def. 2.19; our class packages exactly
that definition (see §3.6 for the one divergence: `ModuleCat k` vs. finite-
dimensional spaces, which is no weakening on a rigid source). (iii) Nothing
about Tannaka *duality* (reconstruction of an affine group scheme) is claimed
anywhere — the class states the definition, not the theorem.

## §1. Survey: what the pinned Mathlib has (all grep-verified tonight)

**Linear structure.**
- `CategoryTheory.Linear (R) (C) [Semiring R] [Category C] [Preadditive C]`
  (`Mathlib/CategoryTheory/Linear/Basic.lean`): fields `homModule : ∀ X Y,
  Module R (X ⟶ Y)` (instance field, `instance_reducible`), `smul_comp`,
  `comp_smul`. Provides `Algebra R (End X)` for `[CommSemiring R]` via
  `Algebra.ofModule`, and `Semiring/Ring (End X)` come from
  `Mathlib/CategoryTheory/Preadditive/Basic.lean` (lines 206–215).
- `CategoryTheory.Functor.Linear (R) (F)` (`Linear/LinearFunctor.lean`):
  `Prop`-class, single field `map_smul`; requires `[Preadditive]` + `[Linear R]`
  on both ends (no `F.Additive` parameter).

**Monoidal compatibility.**
- `MonoidalPreadditive C : Prop` (`Monoidal/Preadditive.lean`): whiskering is
  additive in each variable. Doc comment explicitly explains why it does NOT
  extend `Preadditive` ("`Abelian C` already extends it") — the precedent for
  taking shared structure as *parameters*.
- `MonoidalLinear R C : Prop` (`Monoidal/Linear.lean`): whiskering is
  `R`-linear; parameterized over `[MonoidalPreadditive C]`. Includes
  `MonoidalLinear.ofFaithful` (transfer along a faithful linear monoidal
  functor) — we did not need it (direct proofs are two 3-line fields).

**Rigidity** (`Monoidal/Rigid/Basic.lean`):
- `ExactPairing (X Y : C)` (data: `coevaluation'`, `evaluation'` + two
  triangle Props), `HasRightDual`/`HasLeftDual` (data), `RightRigidCategory`/
  `LeftRigidCategory` (instance field `∀ X, HasRightDual X`),
  `RigidCategory extends RightRigidCategory, LeftRigidCategory`.
- `Monoidal/Rigid/Braided.lean`:
  `BraidedCategory.rigidCategoryOfRightRigidCategory` upgrades right-rigid to
  rigid through the braiding (used by `Graded.lean` and by us).

**Symmetric/braided functors** (`Monoidal/Braided/Basic.lean`):
- `Functor.LaxBraided extends F.LaxMonoidal`; `Functor.Braided extends
  F.Monoidal, F.LaxBraided` (line 525). So one `F.Braided` field subsumes
  monoidality — our `FiberFunctor` exploits this.

**Simple/semisimple vocabulary.**
- `CategoryTheory.Simple (X) : Prop` (`CategoryTheory/Simple.lean`) exists;
  Schur (`Preadditive/Schur.lean`) gives `DivisionRing (End X)` for simple
  `X`. There is **no semisimple-category API anywhere in
  `Mathlib/CategoryTheory/`** (grep `Semisimple` over the tree: zero hits) —
  consistent with the Semisimplicity memo §7. Consequence: the class cannot
  and should not mention semisimplicity; in the Tannakian formalism it is a
  *theorem* (over char 0, via polarizations for us), not part of the
  definition.

**Tannaka material.**
- `Mathlib/RepresentationTheory/Tannaka.lean`: Tannaka duality for *finite
  groups* only (`G ≃* Aut (forget k G)` for `FDRep k G`); defines no general
  class. House-style datapoints: uses `LaxMonoidalFunctor.of`, works over
  `CommRing`/integral domain, `@[simps]` on component definitions.
- `Mathlib/Algebra/Category/ModuleCat/Tannaka.lean`: Tannaka reconstruction
  for modules. No class either.
- **Conclusion: Mathlib has no Tannakian-category class; this file is the
  first draft of one.**

**The house-style template: Galois categories**
(`Mathlib/CategoryTheory/Galois/Basic.lean`, the closest structural
precedent — "category + axioms + fiber functor to a concrete category"):
- `PreGaloisCategory (C) : Prop` — axioms not involving the fiber functor,
  fields with `:= by infer_instance` defaults, `attribute [instance]`
  afterwards.
- `FiberFunctor (F : C ⥤ FintypeCat)` — a class ON THE FUNCTOR, fields =
  preservation properties, all with `infer_instance` defaults.
- `GaloisCategory (C) : Prop` — extends the axioms with
  `∃ F, Nonempty (FiberFunctor F)`; theorems then work with a *chosen*
  `[FiberFunctor F]`. The file's doc comment states this split explicitly.

**ModuleCat target facts.** `MonoidalCategory (ModuleCat.{u} R)` requires the
module universe to equal the ring universe (`ModuleCat/Monoidal/Basic.lean`);
`MonoidalPreadditive` (line 449) and `MonoidalLinear R` (line 469) instances
exist there; `Linear S (ModuleCat.{v} S)` in `ModuleCat/Basic.lean` (line
467); `ModuleCat.hom_smul` is `rfl`.

## §2. The proposed classes (as shipped)

```lean
class FiberFunctor {k : Type w} [Field k] {C : Type u} [Category.{v} C]
    [Preadditive C] [CategoryTheory.Linear k C] [MonoidalCategory C]
    [BraidedCategory C] (F : C ⥤ ModuleCat.{w} k) where
  braided : F.Braided := by infer_instance
  faithful : F.Faithful := by infer_instance
  additive : F.Additive := by infer_instance
  linear : F.Linear k := by infer_instance
  preservesFiniteLimits : PreservesFiniteLimits F := by infer_instance
  preservesFiniteColimits : PreservesFiniteColimits F := by infer_instance

class NeutralTannakianCategory (k : Type w) [Field k] (C : Type u)
    [Category.{v} C] [Abelian C] [CategoryTheory.Linear k C]
    [MonoidalCategory C] [SymmetricCategory C] [MonoidalPreadditive C]
    [MonoidalLinear k C] [RigidCategory C] : Prop where
  bijective_algebraMap_end_unit :
    Function.Bijective (algebraMap k (End (𝟙_ C)))
  hasFiberFunctor : ∃ F : C ⥤ ModuleCat.{w} k, Nonempty (FiberFunctor F)
```

(Shipped in the `HodgePilot` namespace to avoid squatting on upstream names
in a public pinned repo; the intended final home is `CategoryTheory`.)

## §3. Design decisions and their justifications

**3.1 Class, not structure, not fully-bundled.** Deligne–Milne's definition
is a *property-with-a-witness* of an already-structured category. Mathlib
expresses every layer of that structure as a typeclass on `C`
(`Abelian`, `Linear k`, `MonoidalCategory`, `SymmetricCategory`,
`MonoidalPreadditive`, `MonoidalLinear k`, `RigidCategory`), so the Tannakian
notion must be a typeclass too — a bundled structure ("a category together
with all of the above") would be unusable against the existing instance
ecosystem and against our own bundled instances.

**3.2 Parameters, not fields, for everything that already exists.** The
`MonoidalPreadditive` doc comment is the explicit precedent: shared structure
is taken as parameters so that diamonds never arise (if our class *extended*
`Abelian` and `MonoidalCategory`, an instance on `HodgeStructCat 0` would
duplicate the existing instances and every `≫`/`⊗` would have two unifiable-
but-not-syntactically-equal instance paths — precisely the bundled-instance
poison documented in the capstone memo). The cost — a long parameter list —
is the standard Mathlib cost (compare `MonoidalLinear`'s own signature).

**3.3 The two genuinely new fields.**
- `End(𝟙) = k` has no Mathlib vocabulary. We state it as
  `Function.Bijective (algebraMap k (End (𝟙_ C)))`: the algebra map exists
  canonically (`Linear k C` ⟹ `Algebra k (End X)`, Linear/Basic.lean line
  86), bijectivity is a `Prop` (keeping the class a `Prop`), and the working
  form `k ≃ₐ[k] End (𝟙_ C)` is recovered by `AlgEquiv.ofBijective
  (Algebra.ofId k _)` — shipped as `endUnitAlgEquiv` for the instance.
  Alternative rejected: a field `equiv : k ≃ₐ[k] End (𝟙_ C)` — data-valued,
  non-canonical as a field (any scalar automorphism would do), and would
  break `Prop`-ness.
- Fiber functor existence as `∃ F, Nonempty (FiberFunctor F)` — verbatim the
  `GaloisCategory` pattern. Working with a chosen functor is
  `[NeutralTannakianCategory k C] (F : C ⥤ ModuleCat k) [FiberFunctor F]`,
  again verbatim the Galois workflow. Alternative rejected: bundling a
  distinguished `fiberFunctor` field (a "neutralized" category) — makes the
  class data, makes instances non-canonical, and diverges from the only
  in-tree precedent.

**3.4 `FiberFunctor` as a class on the functor** — Galois precedent, field-
for-field: each condition is an existing Mathlib class on `F`, with
`infer_instance` defaults so that a fully-instanced functor satisfies the
class by `where` and nothing else (our weight-0 instance is literally
`instance : FiberFunctor fiberFunctor where`).
- `braided : F.Braided` subsumes `F.Monoidal` (Braided extends Monoidal in
  this pin), and is the right condition: Deligne–Milne tensor functors are
  symmetric monoidal, and `SymmetricCategory` has no separate functor class —
  a braided functor between symmetric categories *is* the symmetric functor.
- Exactness is stated as `PreservesFiniteLimits` + `PreservesFiniteColimits`
  (the forms our `Symmetric.lean` already provides via
  `preservesFiniteLimits_of_preservesKernels`); between abelian categories
  this is equivalent to kernel/cokernel preservation. We deliberately do NOT
  require `[Abelian C]` in `FiberFunctor`'s signature — the fields make sense
  in the weaker context, and the narrower signature keeps the class usable
  for partially-instanced categories (e.g. `HodgeFamily` today).
- `additive` is retained even though exact+preadditive implies it — it is a
  one-field convenience that every use site needs, and dropping it would
  force every consumer through a derivation. (Same redundancy trade-off
  Mathlib makes in e.g. `Functor.Linear` requiring nothing of `F.Additive`.)

**3.5 Attributes.** `attribute [instance_reducible, instance]` on the data
field (`braided`), plain `attribute [instance]` on the `Prop` fields — this
pin's linter *requires* the split (`instance_reducible` fails on non-
definitions; unmarked data projections used as instances trip the
`must be marked @[reducible]` warning). Galois's plain `attribute [instance]`
predates the linter.

**3.6 Target `ModuleCat.{w} k`, at the universe of `k`.** Two forced choices:
(i) Mathlib's monoidal structure on `ModuleCat` only exists at the ring's own
universe (§1), so the target universe is `w`, not the source's hom-universe
`v` — our first compile error was exactly this. (ii) `ModuleCat k` vs.
`FGModuleCat k` (Deligne–Milne literally say finite-dimensional spaces):
on a *rigid* source, a monoidal functor sends every object to a dualizable
object of `ModuleCat k`, i.e. a finite-dimensional space, so the
`FGModuleCat` variant carries the same information while costing every
instantiation an extra factorization; `FDRep`/Tannaka work in
`FGModuleCat` but the general-purpose monoidal/linear/limits instances are
richer on `ModuleCat`. Upstream review may prefer `FGModuleCat`; the change
is local to the target and the memo records it as the one open bikeshed.

**3.7 What the class deliberately omits.** (a) Semisimplicity — a theorem,
and no Mathlib vocabulary exists (§1). (b) `Simple (𝟙_ C)`-style variants of
the End condition — `End(𝟙)=k` is the textbook axiom and directly usable.
(c) Any duality/reconstruction statement — that is the *theorem* of Tannaka
duality, a separate (large) project. (d) Finite-dimensionality of hom-spaces
— follows from the fiber functor's faithfulness + finite-dimensional images;
not an axiom in Deligne–Milne either.

## §4. The weight-0 instantiation: what was built (all in `Tannakian.lean`)

Everything below is a bundled instance/theorem, compiled and kernel-audited;
prerequisites from earlier modules: `abelian` (AbelianInstance),
`monoidalCategory` (Coherence), `braidedCategory`/`symmetricCategory`/
`fiberFunctor`+monoidal/braided/faithful/exact (Symmetric).

1. **`ℚ`-linearity, every weight and universe.** `HodgeHom.instSMul` (the
   `maps_pieces` of `c • f` via `LinearMap.baseChange_smul` +
   `Submodule.smul_of_tower_mem`), `HodgeHom.instModule` (transport along the
   injective `toLinearMap` `AddMonoidHom` via `Function.Injective.module` —
   zero new axioms to check), `HodgeStructCat.linear` (`smul_comp` from
   `map_smul` of the underlying maps, `comp_smul` pointwise `rfl`),
   `toModuleCat_linear` (`ModuleCat.hom_ext rfl` — the smul is `rfl`-aligned
   on both sides).
2. **Monoidal bilinearity at weight 0.** `monoidalPreadditive` /
   `monoidalLinear`: each field is `hodgeHom_ext` + `TensorProduct.ext'` +
   the corresponding `⊗ₜ` bilinearity lemma (`tmul_zero`/`zero_tmul`/
   `tmul_add`/`add_tmul`/`tmul_smul`/`smul_tmul'.symm`) — the whiskerings are
   `TensorProduct.map` with an identity leg, definitional on generators.
3. **`End(𝟙) = ℚ`.** `endUnitScalar` (evaluation at `1 : ℚ`, crossing the
   carrier boundary ONCE in an exactly-typed def with `(hV := hodgeUnit)`
   pinned — see gotcha G1), `endUnitScalar_algebraMap`,
   `bijective_algebraMap_end_unit` (injectivity by the scalar retraction;
   surjectivity by `LinearMap.ext_ring` after `Algebra.algebraMap_eq_smul_one`),
   `endUnitAlgEquiv : ℚ ≃ₐ[ℚ] End (𝟙_ (HodgeStructCat.{0} 0))`.
4. **Rigidity at weight 0** — beyond the brief (the task listed it as a
   permanent gap; it fell to the Graded.lean recipe in one try). `dualObj`
   (`X.str.dual.weightCast neg_zero` — `-0 = 0`), `dualEval`/`dualCoeval`
   (structure literals; `maps_pieces := X.str.evalHom.maps_pieces` transfers
   VERBATIM because `weightCast` leaves `H` untouched and `tensorPiece` only
   projects `H`), `exactPairing` (triangles = Mathlib's
   `contractLeft_assoc_coevaluation`(`'`) after `hodgeHom_ext`, exactly as in
   `Graded.lean`), `hasRightDual`, `rightRigidCategory`, and
   **`rigidCategory : RigidCategory (HodgeStructCat.{0} 0)`** via
   `BraidedCategory.rigidCategoryOfRightRigidCategory`.
5. **The instances of the proposed classes.**
   `instFiberFunctor : FiberFunctor fiberFunctor` — every field found by
   `infer_instance` (the class defaults carry the whole proof), and
   **`neutralTannakian : NeutralTannakianCategory ℚ (HodgeStructCat.{0} 0)`**
   with `⟨fiberFunctor, ⟨inferInstance⟩⟩` as the existential witness.

## §5. New gotchas (for the ledger)

- **G1 — dot-access on `End`-typed terms poisons instance search.** Writing
  `(algebraMap ℚ (End (𝟙_ C)) c).toLinearMap` makes the elaborator resolve
  `.toLinearMap` by unfolding `End`/`Hom` to `HodgeHom ?hV ?hW` with
  *unassigned metavariables*, and the `Semiring (End …)` instance search then
  runs against `Semiring (HodgeHom ?m ?m)` and dies. Fix: never dot-access
  a categorical `End`; route through an exactly-typed def
  (`endUnitScalar (f : End (𝟙_ …)) : ℚ := HodgeHom.toLinearMap
  (hV := hodgeUnit) (hW := hodgeUnit) f 1`) that pins the implicits by
  ascription, then reason downstream in plain linear algebra. (Same family
  as the known `.carrier` numeral gotcha: `OfNat (𝟙_ C).carrier 1` is
  unsynthesizable in tactic goals — cross the boundary once, in a def.)
- **G2 — `instance_reducible` splits by field kind.** On a class with mixed
  data/Prop instance-fields, `attribute [instance_reducible, instance]` must
  cover exactly the data fields (it hard-errors "not a definition" on Prop
  fields), while data projections used as plain `[instance]` trip a linter
  warning. Split into two attribute commands.
- **G3 — `MonoidalCategory (ModuleCat.{v} k)` needs `v = universe of k`.**
  A Tannakian-style class whose target is `ModuleCat` must therefore pin the
  target universe to the field's (`ModuleCat.{w} k`, `k : Type w`), NOT to
  the source category's hom-universe.
- **G4 — `Linear.smul_comp` is NOT `rfl`, `comp_smul` IS.** `(c • f) ≫ g`
  needs `g`'s linearity (`map_smul` pointwise); `f ≫ (c • g)` is pointwise
  definitional. Write the first as `hodgeHom_ext (LinearMap.ext fun v =>
  g.toLinearMap.map_smul c (f.toLinearMap v))`, the second as
  `hodgeHom_ext (LinearMap.ext fun _ => rfl)` — no Mathlib lemma-name risk.
- **G5 — confirmations.** The Graded.lean rigidity recipe transfers to the
  *fixed-weight* category unchanged: `weightCast` stacks collapse under
  projection, so `maps_pieces` proofs and the two `contractLeft_assoc_…`
  triangle identities are reused verbatim (`exact` after
  `apply hodgeHom_ext`; defeq crosses `lTensor/rTensor = TensorProduct.map`
  and unitor/associator underlying maps without help).
  `Function.Injective.module` + the `toLinearMap` `AddMonoidHom` (both `rfl`
  fields) is the cheapest route to `Module ℚ (HodgeHom hV hW)` — zero module
  axioms proved by hand.

## §6. `HodgeFamily`: instantiated layer + PRECISE gap list

`GradedFin.lean` (abelian, on disk, verified) + `GradedFinTensor.lean`
(monoidal/braided/symmetric, on disk, verified) make `HodgeFamily` the first
simultaneously-abelian-and-monoidal category in the development — the true
all-weights Tannakian shape. Status against the class parameters:

| Requirement | Status tonight |
|---|---|
| `Abelian` | DONE (`HodgeFamily.abelian`, GradedFin) |
| `MonoidalCategory` | DONE (`HodgeFamily.monoidalCategory`, GradedFinTensor, universe 0) |
| `SymmetricCategory` | DONE (`HodgeFamily.symmetricCategory`, GradedFinTensor) |
| `Linear ℚ` | **DONE TONIGHT** (`HodgeFamily.linear` + `eval_linear`, this module: hom-sets are `Pi`-modules over the new componentwise `HodgeHom.instModule`) |
| `MonoidalPreadditive` / `MonoidalLinear ℚ` | OPEN, small-moderate: whiskers are `tensorHom`-with-id; additivity/linearity of the convolution `tensorHom` in each argument should reduce through `GradedFinTensor.tensorHom_apply_toLinearMap` componentwise; est. one focused session |
| `End(𝟙) = ℚ` | OPEN, small: unit is `ℚ(0)` concentrated at weight 0; at `n ≠ 0` the unit components have subsingleton carriers so hom-components are subsingletons, at `n = 0` reuse the weight-0 `endUnitScalar` argument; needs `GradedFinTensor`'s `unitObj`/`unit_component_subsingleton`; est. half session |
| `RigidCategory` | OPEN, Tensor-scale: duals of families = componentwise duals with the index reflection `n ↦ -n` (finite support is preserved); evaluation/coevaluation must be assembled through the convolution tensor (pieces indexed by `ConvIndex 0` pairs `(n, -n)`), and the triangle identities will need the `ConvIndex` cast toolkit. This is the genuine next milestone |
| `FiberFunctor` (total-space functor `X ↦ ⨁ₙ Xₙ`) | OPEN, Tensor-scale: faithfulness/exactness componentwise are routine, but the MONOIDAL structure `μ : (⨁ Xₙ) ⊗ (⨁ Yₘ) ≅ ⨁ (X ⊗ Y)ₖ` is the genuine distributivity comparison (GradedFinTensor's `directSumBaseChange`/`assocRegroup` machinery is the intended toolkit) — a real non-identity `μ`, unlike every fiber functor so far |

Sequencing recommendation: MonoidalLinear + End-unit first (cheap, closes the
"linear-algebraic" parameters), then the fiber functor, then rigidity;
alternatively rigidity via a `dualObj`-reflection module reusing
`InternalPi`. Either way `HodgeFamily : NeutralTannakianCategory ℚ` is
approximately two Tensor-scale sessions away, and the class shipped tonight
is already its exact target.

## §7. Upstream-proposal notes

- PR shape: `Mathlib/CategoryTheory/Monoidal/Tannakian/Basic.lean` (or
  `RepresentationTheory/Tannakian.lean`), classes renamed into the
  `CategoryTheory` namespace unchanged; the only in-tree instance candidates
  today are `FGModuleCat k` / `FDRep k G` (both plausibly instance-complete
  already — worth checking before proposing) — a Hodge-structures instance
  obviously stays downstream.
- Open bikesheds for reviewers: `ModuleCat` vs `FGModuleCat` target (§3.6);
  whether to also provide the `Field k`-relaxation to `CommRing` for the
  fiber-functor class alone (Tannaka.lean works over integral domains);
  whether `additive` should be derived rather than a field (§3.4).
- Per AI policy: this would need the `LLM-generated` label and Booker able to
  defend every line; the class is 30 lines of definitions with textbook
  provenance (Deligne–Milne Def. 2.19 + the Galois-category template), which
  is exactly the defensible size.

## §8. File inventory

- `hodge_pilot/HodgePilot/Tannakian.lean` — the module (ONLY repo file
  touched; imports `HodgePilot.Symmetric`, `HodgePilot.GradedFin`, plus
  `Mathlib.CategoryTheory.Linear.LinearFunctor`,
  `Mathlib.CategoryTheory.Monoidal.Linear`,
  `Mathlib.CategoryTheory.Monoidal.Rigid.Braided`).
  NOTE: because of the `GradedFin` import, integrate together with (or
  after) the GradedFin sibling's file.
- Audit scratch: `scratchpad/tannakian_audit.lean` (session scratchpad),
  `lake env lean` exit 0, all 24 lines exactly the standard three axioms.
- This memo: `Desktop/hodge/tannakian_class_design_memo.md`.
