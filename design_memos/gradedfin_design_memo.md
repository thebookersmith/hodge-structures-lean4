# Design memo: `HodgePilot/GradedFin.lean` — finitely-supported weight families (design B CORE)

Task (graded memo §6, design B core): the category of finitely-supported
weight families of pure Hodge structures — the shape that is simultaneously
abelian and monoidal. Deliverables, in priority order: (1) bundled object
type + category instance, (2) additive layer (Hom groups, zero object,
biproducts), (3) bundled ABELIAN instance, (4) embedding functors from
`HodgeStructCat n` and the relation to `HodgeStruct` (design A), (5,
stretch) faithful fiber functor to `ModuleCat ℚ`. **All five shipped green,
zero scope reduction, including the full functor-level identification of
the two embeddings** (`lake build HodgePilot.GradedFin`, 8579 jobs, zero
errors, zero warnings). All **87 declarations** kernel-audit to exactly
`[propext, Classical.choice, Quot.sound]` (scratch audit outside the repo
via `lake env lean`). Only `HodgePilot/GradedFin.lean` and this memo were
written; no existing file touched, nothing committed. HEAD still `ac2e816`.

## 0. What shipped, at a glance

`HodgePilot/GradedFin.lean` (~880 lines; imports `HodgePilot.AbelianInstance`
+ `HodgePilot.Graded`):

1. **`HodgeFamily`** — `component : ∀ n : ℤ, HodgeStructCat.{u} n` with
   `finite_support : {n | ¬ Subsingleton (component n).carrier}.Finite`;
   `of`, `of_component`, `ext_component` (object extensionality — the
   support bound is a Prop). **`category`**: `Hom X Y := ∀ n, (X.component
   n ⟶ Y.component n)` — a plain Pi type of fixed-weight `HodgeHom`s,
   weight-diagonal **by definition**; no cast layer can reappear. `hom_ext`
   (= funext), rfl-lemmas `id_apply`/`comp_apply`, evaluation functors
   `eval n : HodgeFamily ⥤ HodgeStructCat n`. Every universe.
2. **Additive layer**: `preadditive` (hom-groups are `Pi.addCommGroup`
   over the componentwise `Preadditive.homGroup`s, via `inferInstanceAs`;
   `add_apply`/`zero_apply`/`neg_apply` all rfl); `zeroObj` (the zero
   Hodge structure in every weight, empty support), `isZero_zeroObj`,
   `hasZeroObject`; `biprodObj`/`binaryBicone`/`hasBinaryBiproducts` —
   `QHodgeStructure.prod` of `Additive.lean` weight by weight, support
   bounded by the union of supports.
3. **`abelian : CategoryTheory.Abelian (HodgeFamily.{u})`** — every
   universe. Kernels/cokernels are `AbelianInstance.lean`'s concrete
   objects weight by weight (`kernelObj`/`cokernelObj` with support
   bounded by source/target support; forks/coforks limiting via
   componentwise `kernelLift`/`cokernelDesc`); `isoOfBijective` (a
   morphism with all components bijective is an iso — strictness
   componentwise); the chosen `kernel.ι`/`cokernel.π` pinned down
   componentwise (`range_kernel_ι_component`, `ker_cokernel_π_component`);
   `coimageImageComparison_component_bijective` by
   `bijective_of_factorization` in each weight; instance via
   `Abelian.ofCoimageImageComparisonIsIso`. `HasFiniteLimits`/`Colimits`
   witnessed by `example`s (compile-time checks, not audited declarations).
4. **Embeddings**: `HodgeHom.weightCastHom` (transport of a fixed-weight
   morphism along a weight equality — both fields unchanged, no `Eq.rec`);
   `single n : HodgeStructCat n ⥤ HodgeFamily` (concentrated in weight
   `n`), **faithful**, split by `eval n` on objects (`eval_obj_single`,
   and `singleObj_component_self : (singleObj n X).component n = X` — the
   `weightCast rfl` collapses by structure eta); `HodgeStruct.Hom.toFixed`
   (recast a design-A morphism at a common weight) and
   `ofTotal : HodgeStruct ⥤ HodgeFamily` (each object concentrated in its
   own weight), **faithful** — off-weight vanishing of design A becomes
   literal zero components; **`single_eq_incl_comp_ofTotal : single n =
   HodgeStruct.incl n ⋙ ofTotal`** — full functor-level equality (plus the
   object- and map-level forms separately).
5. **STRETCH LANDED — fiber functor**: `toModuleCat : HodgeFamily.{u} ⥤
   ModuleCat.{u} ℚ`, `X ↦ ⨁ n : ℤ, (X.component n).carrier` on objects and
   `DirectSum.lmap` on morphisms (functor laws are `lmap_id`/`lmap_comp` +
   `ModuleCat.ofHom_id/_comp`); **faithful** — recover each component on
   the canonical inclusions via `lmap_lof` + `lof_apply`. Every universe
   (`⨁` over `ℤ : Type 0` keeps `Type u`).

## 1. Carrier decision — matched with the InternalPi sibling

`internalpi_design_memo.md` §0 (marked FINAL) fixes the design-B tensor
carrier as **`DirectSum` over the full index type, finiteness recovered
through cofinitely-subsingleton hypotheses, never a support `Finset` in
the type**. This file conforms on all three contact surfaces:

* objects store the support bound as the **Prop**
  `{n | ¬ Subsingleton (component n).carrier}.Finite` — no support data,
  so functorial constructions never need support-transport isos, and
  `ext_component` gives object equality from component equality alone;
* every construction here (biproduct, kernel, cokernel, concentrated
  family) proves its support bound by `Subsingleton` propagation
  (product / submodule-subtype / quotient-surjection / `PUnit`), the same
  discipline the sibling's `moduleFinite_directSum` route expects;
* the fiber functor is already on the `DirectSum` side of the fence
  (`lmap`/`lof` API), matching the sibling's distributor
  `TensorProduct.directSumRight`.

## 2. Why the abelian layer was cheap: transport by `congrFun`

The entire `AbelianInstance.lean` proof structure ports componentwise
under two wrappers: `congrFun h n` turns an equation of family morphisms
into its weight-`n` component, and `congrArg HodgeHom.toLinearMap` lowers
that to linear maps — after which the fixed-weight lemmas apply verbatim
(composition, identity, and zero of the Pi category are all rfl
componentwise). The one non-porting step: `range_kernel_ι_component`
had to be restated as a `calc` with term-mode steps because `rw
[LinearMap.range_comp_of_range_eq_top]` dies at the bundled-instance
boundary when the composite mixes `.component`-typed and
`HodgeStructCat.kernelObj`-typed maps (ledger gotcha, again) — keeping
every term `.component`-typed and using
`congrArg (fun t => LinearMap.range t)` instead of `rw` fixes it.

## 3. The concentrated-family pattern (no `Eq.rec`, no HEq)

`singleObj n X` has component `if h : m = n then HodgeStructCat.of
X.carrier (X.str.weightCast h.symm) else zeroObj m`; `singleMap f` has
component `eqToHom (dif_pos h) ≫ weightCastHom h.symm f ≫ eqToHom
(dif_pos h).symm` in the positive branch and `0` otherwise. Three devices
make this tractable:

1. **`weightCast` eta-collapse**: `X.str.weightCast rfl ≡ X.str` and
   `weightCastHom rfl.symm f ≡ f` *definitionally* (structure eta + proof
   irrelevance — `weightCast` rebuilds the structure with the same `H`),
   so `singleObj_component_self : (singleObj n X).component n = X` and
   `singleMap_apply_self : singleMap f n = eqToHom … ≫ f ≫ eqToHom …`
   are both literally `dif_pos rfl`.
2. **The `subst` trick**: functor laws case on `h : m = n`; since `m` is a
   free variable, `subst h` moves the goal to weight `n` where the
   `apply_self` lemmas expose the bare `f` — pentagon-style eqToHom
   algebra then closes by plain `simp` (`eqToHom_trans`, `eqToHom_refl`).
   For `ofTotal` the condition is `m = X.weight` (projection, not a
   variable, still substitutable for `m`) and general-position lemmas
   `ofTotalMap_apply_pos`/`…_of_ne_left`/`…_of_ne_right` play the same
   role without subst.
3. **Faithfulness by iso cancellation**: conjugate the weight-`n`
   component equation by the `eqToHom`s and cancel with
   `cancel_epi`/`cancel_mono` (eqToHom is an iso instance) — no simp
   normal-form fights.

`ofTotal`'s `map_comp` is the one real case bash (weights of X, Y, Z vs
`m`, 5 cases): the all-positive case is `toFixed_comp` (see §4 gotcha 2)
plus eqToHom collapse; every mixed case is zero because the composite
factors through a wrong-weight object — `toFixed_comp_eq_zero` derives
this from design A's automatic vanishing
(`toLinearMap_eq_zero_of_weight_ne`), which is exactly the sense in which
the two designs agree about cross-weight morphisms.

## 4. Compile-time incidents → new ledger gotchas

1. **`by_contra` on a `¬P` goal is `intro`**: it introduces `hs : P`
   directly, so a following `rw [not_not] at hs` FAILS (nothing to
   rewrite). Just use `intro hs` when the goal is already a negation.
2. **Type ascriptions do not survive into unification.** Stating
   `(toFixed f hx hy : A ⟶ B) ≫ toFixed g hy hz` still fails with
   "expected `?m ⟶ C`": the elaborator re-infers the factor's structural
   type (`HodgeHom …`) and cannot invert `?Y.str ≟ …` to find the middle
   OBJECT. When stating category-level equations about structure-typed
   morphisms, pin all three objects explicitly:
   `@CategoryStruct.comp (HodgeStructCat.{u} m) _ A B C f g` (used in
   `toFixed_comp`). `@Eq (A ⟶ C) …` alone is NOT enough.
3. **simp/rw finish at reducible transparency — expect surviving
   defeq-true goals.** Three instances here: `0 = 0` with zeros reached
   through different instance paths (`HodgeHom.instZero` vs the
   `Preadditive`→`HasZeroMorphisms` zero) — close with `HodgeHom.ext rfl`
   or ascribe the lemma's `0` at the hom-type where `zero_comp`/`comp_zero`
   will operate; `of X.carrier … = of ((incl n).obj X).carrier …`
   (iota-reducible) — append an explicit `rfl` after `rw`; and goals shown
   as `(single n).map f` don't match `singleMap`-headed rewrite lemmas
   (kabstract keys on the head symbol) — `show singleMap f = …` first.
4. **`lake` at this pin has no jobs flag** (`-j`, `--jobs` both rejected);
   cap parallelism with `LEAN_NUM_THREADS=4` instead.

Non-incidents worth recording: the Pi-category pattern
(`Mathlib.CategoryTheory.Pi.Basic`) works verbatim for a bundled structure
with a Prop field; `Preadditive` via `inferInstanceAs (AddCommGroup (∀ n,
…))` resolves through `Pi.addCommGroup` + `Preadditive.homGroup` with no
diamond; `Abelian.ofCoimageImageComparisonIsIso` needed nothing beyond the
AbelianInstance recipe; `DirectSum.lmap`/`lmap_id`/`lmap_comp`/`lmap_lof`/
`lof_apply` make the fiber functor + faithfulness ~50 lines total.

## 5. Tensor hooks for the phase-2 sibling (convolution tensor)

The tensor module should build ON TOP of this file; intended shape,
aligned with `internalpi_design_memo.md` §0:

* **Object**: `(X ⊗ Y).component n := HodgeStructCat.of
  (⨁ i : ℤ, (X.component i).carrier ⊗[ℚ] (Y.component (n - i)).carrier)
  (…)`, the Hodge structure via InternalPi's `directSumPiece` /
  `isInternal_directSumPiece` + `TensorProduct.directSumRight`, following
  `Additive.lean`'s `QHodgeStructure.prod` template (that is: piece :=
  (directSumPiece of transported tensorPieces).map distributor.symm;
  `Module.Finite` from InternalPi's `moduleFinite_directSum`).
  Assemble the family with `HodgeFamily.of`; prove `finite_support` by
  Subsingleton propagation (`DirectSum` of subsingletons is subsingleton;
  `TensorProduct` with a subsingleton factor is subsingleton), bounding
  the support inside the Minkowski sum of the two supports
  (`Set.Finite.add` exists in Mathlib for `s + t`).
* **Morphisms**: componentwise; `(f ⊗ g).component n` is
  `DirectSum.lmap (fun i => TensorProduct.map (f i).toLinearMap
  (g (n-i)).toLinearMap)` conjugated by nothing — the carrier is already
  the direct sum, no eqToHom needed at fixed `n`. Morphism equality is
  `hom_ext`/funext + `HodgeHom.ext`; `(f ≫ g) n = f n ≫ g n`,
  `(f + g) n = f n + g n`, `(0 : X ⟶ Y) n = 0` are all rfl/simp here.
* **Unit**: `singleObj 0 (HodgeStructCat.of ℚ hodgeUnit)` — universe 0
  (same `ℚ : Type 0` pin as every monoidal instance in this development);
  the `single`-API (`singleObj_component_pos/of_ne`, `isZero_…`) gives the
  unitor component analysis: off `n`, tensoring with a zero component.
* **Associators/unitors**: genuine `DirectSum` reindex/collapse
  equivalences (graded memo §6 item 4) — expect `DFinsupp.ext`-style
  generator proofs, not `ext'`-rfl. Budget accordingly.
* **Transport discipline**: state every componentwise datum as this
  file's/the fixed-weight development's own fields (ledger: re-elaborated
  coercions poison isDefEq), and remember §4 item 2 when stating
  cross-component composition lemmas.
* Available support machinery: `abelian` (for exactness/distributivity
  statements), `isoOfBijective` (build isos from componentwise
  bijections), `eval n`/`single n`/`ofTotal` (test the tensor against
  `Tensor.lean` on concentrated families: `single n X ⊗ single m Y`
  should be `single (n+m)`-related via `ofTotal` — a good sanity
  lemma), `toModuleCat` (the monoidal structure of the fiber functor will
  have a genuine `⨁`-distributor as `μIso`, not `Iso.refl` — graded memo
  §6 item 5).

## 6. Entitled public claim (calibrated)

> **The category of finitely-supported weight families of pure rational
> Hodge structures is abelian — as a bundled Mathlib instance, at every
> universe — with faithful embeddings of every fixed-weight category and
> of the all-weights total category, and a faithful fiber functor to
> ℚ-vector spaces. This is the abelian half of the ingredients of a
> neutral Tannakian category, realized in the one shape that can also
> carry the convolution tensor product (phase 2).**

NEVER a bare "Tannakian": the monoidal half (convolution tensor, rigidity,
monoidal fiber functor) is the phase-2 module. No universe caveat for
anything in THIS file (the `ℚ : Type 0` pin only enters with the unit
object, i.e. in phase 2).

## 7. Verification status

* `lake build HodgePilot.GradedFin` green (8579 jobs), zero errors, zero
  warnings, zero sorries; full log grepped for `error` (ledger: the tail
  lies), clean.
* Axiom audit: scratch file outside the repo via `lake env lean`; all 87
  declarations exactly `[propext, Classical.choice, Quot.sound]`
  (86 one-liners + 1 line-wrapped, expected-vs-printed set compared, no
  diff). The `HodgeFamily` structure itself is not audited, matching the
  Tier4 convention for `HodgeStruct`/`HodgeHom`.
* Repo tree otherwise untouched at `ac2e816` (`git status`: only
  `?? HodgePilot/GradedFin.lean` from this agent; `InternalPi.lean` is the
  sibling's).
* NOT done here (per contract): no edits to `HodgePilot.lean`/`Tier4.lean`,
  no commit, no push. Integration: add `import HodgePilot.GradedFin` to
  `HodgePilot.lean`, append the 87 audit lines to `Tier4.lean`, full
  `lake build`.
