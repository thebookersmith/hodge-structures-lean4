# Design memo: `HodgePilot/GradedFinTensor.lean` — the convolution tensor product on `HodgeFamily` (design B, phase 2)

**STATUS: LANDED, FULL SCOPE INCLUDING THE STRETCH.** `lake build
HodgePilot.GradedFinTensor` green (8581 jobs, zero errors, zero warnings,
zero sorries; full log grepped, not tail-trusted). **108 declarations**,
every one kernel-audited (scratch `#print axioms` outside the repo via
`lake env lean`): 100 exactly `[propext, Classical.choice, Quot.sound]`,
8 on strictly fewer (`ConvIndex` axiom-free; the index abbrevs
propext / propext+Quot.sound). Only `HodgePilot/GradedFinTensor.lean`
(1607 lines) and this memo were written; nothing committed; tree otherwise
untouched (`git status`: only the four sibling `??` files). Imports:
`HodgePilot.GradedFin` + `HodgePilot.InternalPi` (both siblings' files,
directly — neither is in Tier4 yet).

Deliverables (brief, priority order) — **all six landed, zero cut**:

1. convolution tensor object `HodgeFamily.tensorObj`;
2. `tensorHom` + bifunctoriality (`tensor_id`, `tensor_comp`);
3. unit `unitObj` = `ℚ(0)` concentrated in weight 0 (`singleObj 0`);
4. unitors and associator as **genuine isos** (direct-sum collapse /
   reassociation), naturality, **pentagon and triangle**;
5. **`HodgeFamily.monoidalCategory : MonoidalCategory (HodgeFamily.{0})`**
   (with `monoidalCategoryStruct`), via `MonoidalCategory.ofTensorHom` —
   together with `HodgeFamily.abelian` (GradedFin), `HodgeFamily.{0}` is
   **simultaneously abelian and monoidal**, witnessed by two compile-time
   `example : ... := inferInstance` checks;
6. STRETCH: `braiding` (explicitly involutive), naturality, both hexagons,
   **`braidedCategory` + `symmetricCategory` instances**.

## 0. THE INDEX DECISION (the file's one big idea)

The weight-`n` carrier is

```
(X ⊗ Y)_n := ⨁ p : ConvIndex n, X_{p.1} ⊗[ℚ] Y_{p.2},
ConvIndex n := {p : ℤ × ℤ // p.1 + p.2 = n}   (an abbrev)
```

— **the splitting is data in the index; the weight equation is a Prop.**
This deviates from the ℤ-parametrized fiber `⨁ i, X_i ⊗ Y_{n-i}` of the
InternalPi memo §2 recipe, and it is the reason the associator (and every
coherence proof) is cast-free: with the parametrized fiber, reassociation
hits carriers `Z_{n-j}` vs `Z_{(n-i)-(j-i)}` — propositionally equal types,
i.e. `Eq.rec` on data. With splitting-as-data, every carrier only mentions
**val-projections of the index**, which reduce definitionally; all
arithmetic (`a+b=u`, `u+c=n` ⟹ `a+(b+c)=n`) lives in the subtype Props and
is discharged by `omega`. It is the weight-as-data trick of `Graded.lean`,
one level down. It still conforms to the InternalPi §0 carrier decision in
the sense that matters: full-index `DirectSum`, no support data in the
type, finiteness recovered from cofinitely-subsingleton hypotheses — and
the entire InternalPi machinery (`directSumPiece`,
`isInternal_directSumPiece`, `map_sigma_directSumPiece`,
`moduleFinite_directSum_of_finite`, `finite_conv_support`) is
index-type-agnostic, so it consumed `ConvIndex n` without change.

## 1. What shipped, by layer

* **Cast toolkit** (`lof_cast_eq`, `heq_tmul_right/left`, `heq_lof_conv`,
  `heq_lof_conv₂`, `heq_lof_conv₂'`): `subst`-based HEq-congruence helpers
  over **ℤ-parametrized families** (see §3). Plus
  `lof_bijective_of_subsingleton` (unitor collapse device),
  `lequivOfComponents` (+`_lof`) — the `DirectSum`-native `mapRange`
  (see gotcha §4.1) — `baseChange_lof_eq`, and the naturality
  `directSumBaseChange_baseChange_lmap`.
* **Object**: componentwise structures `convStr` := fixed-weight
  `QHodgeStructure.tensor` at each splitting (weight `p.1+p.2`, equal to
  `n` only propositionally — consumed exclusively inside `supported`);
  total structure `convStrTotal` by the InternalPi recipe verbatim
  (`H pq := (directSumPiece …).map (directSumBaseChange …).symm`;
  internality via `isInternal_directSumPiece` + `mapEquiv`; `conj_symm`
  via `map_sigma_directSumPiece` + `directSumPiece_congr`); support inside
  the Minkowski sum via `finite_conv_support`; `Module.Finite` instance
  via `moduleFinite_directSum_of_finite`. **`tensorObj` is a
  `@[reducible]` def with structure literals in both layers** — load-bearing,
  see §4.2.
* **Morphisms**: `tensorHom f g := fun n => lmap (fun p =>
  (HodgeHom.tensorHom (f p.1) (g p.2)).toLinearMap)`; its `maps_pieces` is
  `mem_directSumPiece_iff` + the componentwise fixed-weight
  `tensorHom.maps_pieces` + the `lmap` base-change naturality.
  Bifunctoriality = `lmap_id/lmap_comp` + `TensorProduct.map_id/map_comp`.
* **Unit**: `unitObj := singleObj 0 (of ℚ hodgeUnit)`; exactly-typed
  generators `unitOne : (of ℚ hodgeUnit).carrier` and
  `unitGen := unitη unitOne` where `unitη := eqToHom
  (singleObj_component_self _).symm` — the eqToHom-as-linear-map device
  that keeps the ℚ-vs-carrier boundary out of every tactic goal.
* **Unitors**: off the collapse point `⟨(0,n)⟩` (resp. `⟨(n,0)⟩`) all
  summands are subsingletons, so `lof` at the collapse point is bijective;
  the **inverse** unitor is explicit (`v ↦ lof ⟨(0,n)⟩ (unitGen ⊗ₜ v)`,
  via `TensorProduct.mk`, so `_apply` is `rfl`); one-directional
  `maps_pieces` (witness summand `((0,0), pq)` with `one_tmul_unitGen_mem`),
  then `HodgeFamily.isoOfBijective` + `.symm` — strictness supplies the
  hom direction's piece condition for free.
* **Associator**: `assocCarrierEquiv` = distribute
  (`TensorProduct.directSumLeft`) ∘ componentwise `TensorProduct.assoc`
  (both inside `lequivOfComponents`) ∘ **two-level index regroup**
  (`assocRegroupHom/Inv` — nested `DirectSum.toModule` of `lof ∘ₗ lof` at
  definitionally matching carriers; inverse laws by `linearMap_ext` + the
  cast toolkit) ∘ factor back (`TensorProduct.directSumRight.symm`).
  Generator lemma `assocCarrierEquiv_lof` is a 10-rewrite chain.
  `maps_pieces` (forward only, ~170 lines): unfold `H` to the nested sups,
  three `map_le_iff_le_comap` transpositions, one `TensorProduct.induction`
  at each of the two `mapIncl` layers, the pointwise ℂ-identity
  `assoc_baseChange_generator` (triple induction; needs
  `set_option maxHeartbeats 1600000`), and the two-level witness
  membership (splitting `(x'.1, x'.2 + x.2)`). Iso by `isoOfBijective`.
* **Coherence**: extensionality helpers `tensor_ext`, `tensor_left_ext`,
  `tensor_left_left_ext` (nested `DirectSum.linearMap_ext` +
  `TensorProduct.ext`(`'`) + `LinearMap.ext`) reduce every coherence law
  to a **single generator computation with no inductions** — associator
  naturality closes by pure rewriting (indices agree syntactically);
  pentagon is 8 rewrites + one `lof_cast_eq`/`heq` chain
  (`(b+c)+d` vs `b+(c+d)`); triangle proved in inverse form
  (`(ρ⁻¹ ▷ Y) ≫ α = X ◁ λ⁻¹` — **no case split on the unit's dite**,
  because the generator forms only mention index-val projections), then
  converted to hom form by iso algebra. Instance via
  `MonoidalCategory.ofTensorHom` on a `MonoidalCategoryStruct` whose
  whiskers are `tensorHom` with identities (so `id_tensorHom`/`tensorHom_id`
  are `rfl`).
* **Braiding**: `braidLin` = `toModule` of `lof (swapIdx p) ∘ₗ comm`;
  `swapIdx` is involutive **definitionally** (Prod/Subtype eta), so
  `braid_braid` closes by `rfl` after two generator rewrites and the
  braiding iso carries **both directions as data** (no strictness needed);
  `maps_pieces` via one transposition + Braiding.lean's piece equality
  `map_baseChange_comm_tensorPiece`; naturality both sides (rfl-closing
  generator chases); forward hexagon like the pentagon; **reverse hexagon
  = `Iso.symm` of the forward hexagon for the reflected triple** — valid
  because the braiding is explicitly involutive, so no `α.inv` is ever
  evaluated. `BraidedCategory` + `SymmetricCategory` instances.

Universes: everything except the unit-dependent layer is universe
polymorphic; unitors, triangle and all bundled instances are on
`HodgeFamily.{0}` (unit carrier `ℚ : Type 0`), matching every previous
monoidal instance in the development.

## 2. Why the coherence layer was cheap (the two devices to reuse)

1. **Ext-to-generators, not induction.** Two maps out of a convolution
   carrier are equal iff they agree on `lof p (x ⊗ₜ y)` (and nested
   variants) — chaining `DirectSum.linearMap_ext`, `TensorProduct.ext`
   (the `compr₂`/`mk` form; it composes through further `⨁`-layers because
   the target may be a linear-map type), and a final `LinearMap.ext`. All
   `map_add`/`map_zero` bookkeeping vanishes into the packaged linearity.
   The pentagon on four factors is shorter than any single Tensor.lean
   proof. (Contrast: the one proof written *before* these helpers —
   `assoc_baseChange_generator` — needed a heartbeat bump for its
   `simp [map_add]` add-cases on convolution-sized terms.)
2. **The subst-based cast toolkit.** Every coherence law ends comparing
   `lof i x` with `lof j y` where `i.val ≡ j.val` definitionally
   (projection reduction) and only the ℤ-weights differ propositionally
   (`0+n` vs `n`, `(b+c)+d` vs `b+(c+d)`). The helpers quantify over
   ℤ-parametrized carrier FAMILIES (`C : ℤ → Type`,
   `N : ∀ m, ConvIndex m → Type`, ternary `D`) so that `subst` closes them
   internally; at use sites the val-equalities are `rfl` and the weight
   equalities are `omega`. `HEq.rfl` absorbs all residual
   identity-morphism noise (`(𝟙 Y) m` applications) by defeq.

## 3. Verification status

* `lake build HodgePilot.GradedFinTensor`: "Build completed successfully
  (8581 jobs)", zero errors/warnings (full-log grep), zero `sorry`
  matches in the file.
* Axiom audit: 108/108 within `[propext, Classical.choice, Quot.sound]`
  (8 strictly fewer). Scratch audit file outside the repo.
* `git status --porcelain`: only `?? HodgePilot/GradedFinTensor.lean` from
  this agent (plus the siblings' `GradedFin.lean`, `InternalPi.lean`,
  `Semisimple.lean`). No existing file touched, nothing committed.
* Integration (main session): `import HodgePilot.GradedFinTensor` into
  `HodgePilot.lean` and `Tier4.lean`, append the 108 audit lines
  (list in the session report), full `lake build`. NOTE: this module
  imports `GradedFin` and `InternalPi`, so it must be integrated together
  with (or after) those two.

## 4. Compile-time incidents → new ledger gotchas

1. **The DirectSum/DFinsupp instance diamond blocks rewriting.**
   `DFinsupp.mapRange.linearEquiv` elaborates its coercions at `Π₀` with
   `DFinsupp.addCommMonoid`; goals live at `⨁` with
   `instAddCommMonoidDirectSum`. Defeq at default, NOT at instances
   transparency → every `rw`/`simp` against it fails ("target not
   type-correct under instances transparency"). Fix: a `DirectSum`-native
   componentwise equiv built from `DirectSum.lmap`
   (`lequivOfComponents := LinearEquiv.ofLinear (lmap φ) (lmap φ.symm) …`)
   whose generator lemma is `DirectSum.lmap_lof`. General rule: **on `⨁`,
   use only `DirectSum.`-namespace operations in data.**
2. **Semireducible defs poison instance-transparency matching one level
   above G-NEW**: not just re-elaborated coercions — any def whose
   *projections* occur inside types that a rewrite must match (collapse
   indices, `of`-bundled objects, the tensor object itself). Fixes used:
   collapse indices and index maps are `abbrev`s (projections of literal
   anonymous constructors reduce at reducible transparency); **`tensorObj`
   is `@[reducible]` with structure literals in both layers** (never
   `HodgeFamily.of`/`HodgeStructCat.of`, whose projections need
   semireducible delta); the ℚ-vs-`(of ℚ hodgeUnit).carrier` boundary is
   crossed once, in the exactly-typed `unitOne`/`unitGen` definitions,
   and never re-crossed in a tactic goal.
3. **`set_option maxHeartbeats … in` goes BEFORE the docstring** (known
   ledger entry for `omit`/`set_option`; re-confirmed — after the
   docstring it is a parse error).
4. **Instance-field binders bind implicits positionally.** In a `where`
   field or `ofTensorHom` named argument, `braiding_naturality_right X f`
   binds `f` to the *implicit* `Y` (implicit-lambda feature). Write
   `:= fun X {Y Z} f => …`.
5. **Reverse coherence laws from forward ones by `Iso.ext` +
   `congrArg Iso.symm`** — works whenever the braiding iso carries both
   directions as explicit data (build braiding isos as
   `⟨braidHom X Y, braidHom Y X, involution, involution⟩`, never via
   strictness). The opaque strictness-inverse of the associator is then
   never evaluated: it only ever appears as `.inv` on both sides.
6. Positive finds: `MonoidalCategory.ofTensorHom` exists in the pin
   (build `MonoidalCategoryStruct` with whiskers := tensorHom-with-id so
   the two whisker fields are `rfl`); Braiding.lean's
   `map_baseChange_comm_tensorPiece` is an *equality*, so the braiding's
   `maps_pieces` needs no summand analysis; `swapIdx` is definitionally
   involutive (Prod + Subtype eta), and `Prod.mk.eta` keeps all
   `(p.val.1, p.val.2)`-style index vals `rfl`-equal to `p.val`.

## 5. Follow-ups (not attempted, cleanly scoped)

* **Monoidal fiber functor**: `GradedFin.toModuleCat` with `μIso` a
  genuine `⨁`-distributor (`TensorProduct.directSum` + regroup) — the
  last Tannakian ingredient on this category besides rigidity.
* **Rigidity on families**: componentwise duals with support reflected
  through `n ↦ -n` (`ConvIndex` handles the pairing indices the same way).
* Sanity/embedding lemmas: `single n X ⊗ single m Y ≅ single (n+m) (X ⊗ Y)`
  (concentrated families vs `Tensor.lean`), monoidality of
  `ofTotal : HodgeStruct ⥤ HodgeFamily`.
* Upstream candidates: `lequivOfComponents` (+`_lof`),
  `lof_bijective_of_subsingleton`, the `heq_lof`/`lof_cast_eq` toolkit
  shape (as a general device for subtype-indexed graded constructions).
