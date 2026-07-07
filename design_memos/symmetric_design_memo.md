# Design memo: `HodgePilot/Symmetric.lean` — braided + symmetric instances, the monoidal fiber functor, and exactness

Targets (task brief, priority order): (1) `BraidedCategory (HodgeStructCat.{0} 0)`,
(2) `SymmetricCategory (HodgeStructCat.{0} 0)`, (3) the forgetful functor at
weight 0 upgraded to a monoidal functor to `ModuleCat ℚ` + faithfulness,
(4, stretch) exactness. **All four shipped green**
(`lake build HodgePilot.Symmetric`, 8577 jobs); the whole file compiled on the
**second** build attempt — the single fix was one `rw` → term-mode `exact`
swap (gotcha G1 below, a revalidation of the capstone's "bundled-instance
boundary poisons rw" ledger entry). All **18 new declarations** kernel-audit
to exactly `[propext, Classical.choice, Quot.sound]`. Every Mathlib name was
grep-verified (name AND namespace) against the pinned checkout. Only
`HodgePilot/Symmetric.lean` and this memo were written; no existing file
touched, nothing committed.

## 0. What shipped, at a glance

`HodgePilot/Symmetric.lean` (imports `HodgePilot.Coherence` +
`HodgePilot.Forget` + `HodgePilot.AbelianInstance` +
`Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric` +
`Mathlib.CategoryTheory.Preadditive.LeftExact`), four sections:

1. `braidingIso (X Y : HodgeStructCat.{0} 0) : X ⊗ Y ≅ Y ⊗ X` — the braiding
   of `Braiding.lean` with ONE collapsing `castWeight (zero_add 0)` on each
   leg (coherence-memo recipe, held with zero exceptions), and
   **`braidedCategory : BraidedCategory (HodgeStructCat.{0} 0)`** — both
   naturality squares and BOTH hexagons are `hodgeHom_ext` +
   `TensorProduct.ext…, fun _ … => rfl` two-liners.
2. **`symmetricCategory : SymmetricCategory (HodgeStructCat.{0} 0)`** — the
   symmetry axiom (`β ≫ β = 𝟙`) is involutivity, again `ext'`-rfl.
3. `fiberFunctor : HodgeStructCat.{0} 0 ⥤ ModuleCat.{0} ℚ` (abbrev of
   `toModuleCat`), `fiberFunctorCoreMonoidal` / **`fiberFunctorMonoidal :
   fiberFunctor.Monoidal`** (ε and μ are **identity isomorphisms**),
   **`fiberFunctorBraided : fiberFunctor.Braided`** (symmetric-monoidal
   compatibility, since both categories are symmetric), and
   `fiberFunctor_faithful` (restating Forget.lean's instance).
4. Exactness at **every weight and universe** (no weight-0 constraint —
   matches the abelian instance's generality): `toModuleCat_additive`,
   kernel/cokernel preservation
   (`toModuleCat_preservesKernels`/`…Cokernels` via `mapKernelForkIsLimit` /
   `mapCokernelCoforkIsColimit`), then
   **`toModuleCat_preservesFiniteLimits` + `…FiniteColimits`** via
   `Functor.preservesFiniteLimits_of_preservesKernels` and its dual
   (`Mathlib.CategoryTheory.Preadditive.LeftExact`).

## 1. What Mathlib's `BraidedCategory` actually requires (checked BEFORE proving)

`CategoryTheory.Monoidal.Braided.Basic`: fields are `braiding`,
`braiding_naturality_right/left`, `hexagon_forward` (`α ≫ β ≫ α = β▷ ≫ α ≫ ◁β`
from `(X ⊗ Y) ⊗ Z`) and `hexagon_reverse` (`α⁻¹ ≫ β ≫ α⁻¹ = ◁β ≫ α⁻¹ ≫ β▷`
from `X ⊗ (Y ⊗ Z)`). The prediction that the reverse hexagon would be "the
same ext_threefold-rfl pattern" was exactly right, with one refinement: the
reverse hexagon's SOURCE is right-associated, so it needs
**`TensorProduct.ext_threefold'`** (maps out of `M ⊗ (N ⊗ P)`;
`Basic.lean:232`) — new to the codebase — and the associator INVERSE reduces
on generators because `assoc_symm_tmul` is `rfl` in this pin
(`TensorProduct.assoc` is `LinearEquiv.ofLinear` of two lift-composites,
`Associator.lean:136`). Neither `braidHom_hexagon` (linear) nor
`braidHom_braidHom` was needed as a lemma: inside the bundled instance the
whiskered composites are all definitionally `map`/`comm`/`assoc` composites,
so direct `fun _ _ _ => rfl` is the uniform proof. `SymmetricCategory` adds
only `symmetry`.

Instance-syntax note: `SymmetricCategory … where symmetry := …` and
`Functor.Braided … where braided := …` **auto-synthesize the parent-class
fields** (`toBraidedCategory`, `toMonoidal`) from registered instances in
this pin — no explicit parent field needed (Mathlib precedent:
`instance : equivalenceSemimoduleCat.functor.Braided where` in
`ModuleCat/Monoidal/Symmetric.lean:117`).

## 2. The monoidal-functor API in this pin (grep-verified)

The current design is the **class-based** one: `Functor.LaxMonoidal` (ε, μ +
five laws), `Functor.OplaxMonoidal` (η, δ), `Functor.Monoidal extends both`
(inverse conditions), all in `CategoryTheory/Monoidal/Functor.lean`. The
bundled `MonoidalFunctor` structure is NOT the primary API any more (only
`LaxMonoidalFunctor`/`LaxBraidedFunctor` bundles survive, for functor
categories). The construction route is **`Functor.CoreMonoidal`** (εIso, μIso
isomorphisms + five lax laws) then `.toMonoidal`.

The brief suggested ε/μ "from the base-change equivalences (tensorEquiv)" —
**not needed**: `tensorEquiv` lives at the complexification; the fiber
functor acts on rational carriers, where `F.obj X ⊗ F.obj Y` and
`F.obj (X ⊗ Y)` are both *literally* `ModuleCat.of ℚ (X.carrier ⊗[ℚ]
Y.carrier)` (our `tensorObj` stores the carrier tensor product directly, and
the `weightCast` never touches carriers), and `𝟙_ (ModuleCat ℚ) =
ModuleCat.of ℚ ℚ = F.obj (𝟙_ _)` since `hodgeUnit`'s carrier is `ℚ`. So
`εIso := Iso.refl _`, `μIso X Y := Iso.refl _` — both unify by projection
reduction + structure eta (`(of V h).carrier ≡ V`, and the TC instances on
both sides reduce to the same canonical `TensorProduct` instances). All five
CoreMonoidal laws are then `ModuleCat.hom_ext` + `TensorProduct.ext…`-rfl
(ModuleCat's `(f ⊗ₘ g).hom`, `(α_ …).hom.hom`, `(β_ …).hom` are all `rfl`
lemmas in the pin — the induced-from-`SemimoduleCat` `MonoidalCategory`
instance keeps the `MonoidalCategoryStruct` data concrete). `Braided` costs
one more `ext'`-rfl field.

## 3. Exactness: the cheapest honest formulation

Chosen formulation: `Limits.PreservesFiniteLimits` +
`Limits.PreservesFiniteColimits` (there is no separate `Functor.Exact` class
to instantiate in this pin; for abelian categories, preserving finite
(co)limits IS exactness, and these are the instances downstream Mathlib
lemmas key on). Route, fully mechanical because `AbelianInstance.lean`
realizes kernels ON kernel structures:

* `toModuleCat` is `Functor.Additive` — `map_add := ModuleCat.hom_ext rfl`
  (addition of `HodgeHom`s is literally addition of underlying maps); this
  yields `PreservesZeroMorphisms` (priority-100 instance).
* The image of the concrete kernel fork (`kernelObj f` carrier =
  `↥(ker f_ℚ)`, ι = subtype inclusion) is a limit kernel fork in
  `ModuleCat ℚ`: `KernelFork.IsLimit.ofι` with lift `codRestrict`, fac
  `subtype_comp_codRestrict`, uniq elementwise — a verbatim ModuleCat replay
  of `HodgeHom.kernelLift`'s universal property. Dually with
  `liftQ`/`linearMap_qext` for cokernels.
* `PreservesLimit (parallelPair f 0)` by
  `preservesLimit_of_preserves_limit_cone (kernelForkIsLimit f)` transported
  through **`isLimitMapConeForkEquiv'`**
  (`Limits/Preserves/Shapes/Kernels.lean:82` — the KernelFork-specific
  equiv; the generic fork version fails because `G.map 0 = 0` is not
  definitional). Proof-irrelevance makes the `w`-proof mismatch between my
  `KernelFork.ofι` and the equiv's invisible.
* `Functor.preservesFiniteLimits_of_preservesKernels` +
  `…FiniteColimits_of_preservesCokernels` (`Preadditive/LeftExact.lean:117/202`).
  ALL side conditions (`HasFiniteProducts`, `HasEqualizers`,
  `HasZeroObject`, `HasBinaryBiproducts`, coproduct duals) were inferred
  automatically from the existing `abelian`/`preadditive`/biproduct
  instances — zero manual `haveI`.

## 4. Compile-time incidents (ONE; everything else first-try)

1. **G1 (revalidation of the capstone gotcha, new location).** In the
   cokernel-uniqueness proof, after `Submodule.linearMap_qext`, `rw [h1]`
   failed with "target not type-correct under `instances` transparency":
   the goal mixes `↑(toModuleCat.obj (cokernelObj f))` with
   `Y.carrier ⧸ range f_ℚ` — same type, different instance paths across the
   bundled boundary, and `rw`'s keyed matching cannot see through it. Fix:
   term-mode defeq — `exact h1.trans (Submodule.liftQ_mkQ _ _ _).symm`.
   **The ledger rule generalizes: even in goals that live entirely in
   `ModuleCat`, if the objects came through `F.obj` of a bundled functor,
   state concrete facts as term-mode `exact`s, never `rw`.** (The kernel-side
   twin avoided this from the start by `exact LinearMap.congr_fun h1 p`.)
2. Non-incident worth recording: type-ascribed `congrArg` as a defeq
   extractor — `(congrArg ModuleCat.Hom.hom hg' : f.toLinearMap.comp g'.hom
   = 0)` — cleanly crosses the `ofHom`/`≫` boundary in term mode; used for
   all four universal-property side conditions.

## 5. Verification status

* `lake build HodgePilot.Symmetric` green (8577 jobs, file itself 9.7 s).
* Axiom audit (scratch file via `lake env lean`, outside the repo): all 18
  declarations exactly `[propext, Classical.choice, Quot.sound]`.
* NOT done here (per contract): no edits to `Tier4.lean`/`HodgePilot.lean`,
  no commit, no push. Integration needs: `import HodgePilot.Symmetric` in
  `HodgePilot.lean`, audit lines into `Tier4.lean` (18 names in the session
  report), full `lake build`.

## 6. Claim calibration (grep-verified)

Mathlib (this pin) has **no Tannakian-category class**: `grep -r Tannakian`
over `Mathlib/` returns nothing; the only Tannaka material is Tannaka duality
for *finite groups* (`Mathlib.RepresentationTheory.Tannaka`, an `≃*` between
`G` and `Aut (forget …)`) and Tannaka reconstruction for modules
(`Mathlib.Algebra.Category.ModuleCat.Tannaka`). There is therefore nothing to
instantiate, and the entitled sentence is exactly:

> **At weight 0, the category of pure rational Hodge structures is an
> abelian, rigid, symmetric monoidal category equipped with a faithful and
> exact monoidal functor to ℚ-vector spaces — the ingredients of a neutral
> Tannakian category.**

("Rigid" refers to the dual objects + evaluation/coevaluation + zigzag
identities of `Dual.lean`/`Rigidity.lean`/`Monoidal.lean` — bundling a
Mathlib `RigidCategory` instance at weight 0 remains a scoped follow-up, and
the sentence should be softened to "…with duals, evaluation/coevaluation and
the triangle identities as morphisms of Hodge structures…" wherever "rigid
as a bundled instance" could be read.) NEVER claim "is a (neutral) Tannakian
category" — "ingredients of" is the ceiling.

## 7. DESIGN: the graded total category (all weights together) — memo only

**Objects.** Two candidate designs, in increasing strength:

* **(A) Pure total category.** `structure HodgeStruct where (weight : ℤ)
  (carrier : Type u) […instances…] (str : QHodgeStructure weight carrier)`.
  The decisive move: **weight becomes a data FIELD, not a type index.**
  Morphisms `Hom X Y := {f : X.carrier →ₗ[ℚ] Y.carrier // ∀ pq,
  (X.str.H pq).map (f.baseChange ℂ) ≤ Y.str.H pq}` — the existing
  `maps_pieces` condition verbatim, now meaningful across weights, and it
  forces `f = 0` when `X.weight ≠ Y.weight` (every source piece must land in
  a `⊥` piece; internality then kills `f`).
* **(B) Graded (semisimplified-by-weight) category.** Objects = finitely
  supported families `(Vₙ, hₙ)ₙ∈ℤ` of pure structures ("graded Hodge
  structures"); morphisms = families of weight-wise `HodgeHom`s.

**What slots in for (A) — almost everything, and the casts DIE.**
`tensor`/`dual`/`hom`/`twist` and all coherence morphisms are already
weight-generic; `X ⊗ Y := ⟨X.weight + Y.weight, _, X.str.tensor Y.str⟩`
needs **no `weightCast`**, because `(n+m)+p` vs `n+(m+p)` is now a
disagreement between *field values of isomorphic objects*, not between
types: `α, λ, ρ, β` are ordinary morphisms (the Hom type no longer demands
equal weights), so the ENTIRE `weightCast`/`castWeight` bookkeeping layer —
the hardest-won machinery of the last four modules — evaporates. Pentagon/
triangle/hexagon are restatements of `Coherence.lean`'s generic-weight
theorems; a `MonoidalCategory`, `BraidedCategory`, `SymmetricCategory`
tower at EVERY universe (unit `⟨0, ULift ℚ?, …⟩` — or universe 0 as now)
plus duals for every object (weight `−n`) should be mechanical. The fiber
functor extends verbatim.

**What breaks in (A).** Additivity across weights: `X ⊕ Y` for
`X.weight ≠ Y.weight` is not pure of any weight — (A) is symmetric rigid
monoidal with zero morphisms and Hom-groups, but **not additive, hence not
abelian**; kernels exist only weight-wise. (A) is the cheap, honest "one
category containing every `HodgeStructCat n` as the full subcategory of
weight-n objects" (the embeddings and the weight decomposition of Hom are
easy lemmas).

**What (B) buys and costs.** (B) is abelian (biproducts componentwise —
`Additive.lean`'s `prod` machinery reused per weight) AND monoidal with the
convolution tensor `(V ⊗ W)ₙ = ⊕_{i+j=n} Vᵢ ⊗ Wⱼ` — this is the genuinely
new machinery: finite-support bookkeeping and distributing the bigraded
internality over the weight direct sum (the `iSupIndep`
fiber/regroup lemmas of `Tensor.lean` are exactly the right tools, applied
once more one level up). (B) is the Tannakian-shaped target: abelian + rigid
symmetric monoidal + fiber functor in ONE category. Recommended order: ship
(A) first (fast, kills the cast layer, headline "the total category of pure
Hodge structures is symmetric rigid monoidal"), then (B) as a Tensor.lean-
scale module.

## 8. Notes for the next session

* Public-claim upgrade available NOW (after integration): the §6 sentence.
* Natural follow-ups: bundled `RigidCategory`/`ExactPairing` instances at
  weight 0 (evaluation/coevaluation are on the shelf in `Rigidity.lean`);
  `Functor.ReflectsExactSequences`-style strengthenings; graded total
  category route (§7, design (A) first).
* New gotchas for the §8 ledger: (i) `rw` poisoning extends to pure-ModuleCat
  goals whose objects passed through a bundled functor — term-mode `exact`
  with `.trans`; (ii) `TensorProduct.ext_threefold'` for maps out of
  `M ⊗ (N ⊗ P)` (reverse hexagon); (iii) parent-class fields of instances
  auto-synthesize in this pin (`where symmetry := …` suffices);
  (iv) `Functor.CoreMonoidal` + `Iso.refl` is the canonical route for
  forgetful-functor monoidality when the tensor data matches on the nose;
  (v) `isLimitMapConeForkEquiv'` (NOT the generic fork equiv) for
  transporting kernel-fork limits through a functor.
