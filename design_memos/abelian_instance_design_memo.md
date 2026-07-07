# Design memo — `HodgePilot/AbelianInstance.lean`: the bundled abelian instance

**Date:** 2026-07-07 (capstone session, after the three-module night sortie).
**Status:** green (`lake build HodgePilot.AbelianInstance`, 8572 jobs), zero
sorries, zero warnings, **43 public declarations**, all kernel-audited to
exactly `[propext, Classical.choice, Quot.sound]`.
**File:** `HodgePilot/AbelianInstance.lean` (466 lines).
**Imports:** `HodgePilot.Abelian` + `HodgePilot.Additive`.
**Scope delivered:** all four priority items — (1) kernel universal property
→ `Limits.HasKernels`, (2) cokernel universal property →
`Limits.HasCokernels`, (3) bijective ⇒ iso (`isoOfBijective`,
`isIso_iff_bijective`), (4) **`CategoryTheory.Abelian (HodgeStructCat.{u} n)`
at every universe `u` and every weight `n`** — plus the stretch observation
that `HasFiniteLimits`/`HasFiniteColimits` now come for free (verified by
`example … := inferInstance` in the file).

---

## 1. What this module is

The capstone of the abelian layer. `Abelian.lean` proved the mathematics
(strictness, kernel/cokernel/image/coimage Hodge structures, bijectivity of
the concrete coimage→image comparison); `Additive.lean` made
`HodgeStructCat n` an additive category. This file does the remaining
categorical bookkeeping and produces the bundled Mathlib instance

```
instance HodgeStructCat.abelian : CategoryTheory.Abelian (HodgeStructCat.{u} n)
```

via `CategoryTheory.Abelian.ofCoimageImageComparisonIsIso`, whose
hypotheses in the pinned Mathlib are exactly `Preadditive` (have it),
`Limits.HasKernels` + `Limits.HasCokernels` (built here),
`Limits.HasFiniteProducts` (glued here from biproducts + zero object), and
`∀ {X Y} (f : X ⟶ Y), IsIso (Abelian.coimageImageComparison f)` (proved
here from bijectivity).

## 2. Universe calibration — NO constraint

Unlike the monoidal instance (Coherence.lean, pinned to
`HodgeStructCat.{0} 0` because the unit's carrier is `ℚ : Type 0`), the
abelian instance is **fully universe- and weight-polymorphic**. Reason: every
object the instance has to manufacture stays inside `Type u` — kernel
carriers are submodule coercions `↥(ker f_ℚ) : Type u`, cokernel carriers
are quotients `W ⧸ range f_ℚ : Type u`, the zero object is `PUnit : Type u`,
and binary biproducts are products `V × W : Type u`. No preferred carrier
ever appears. The needed `Module.Finite ℚ` instances on `↥(ker f)` and
`W ⧸ range f` are found by TC (`FiniteDimensional.finiteDimensional_submodule`
/ `finiteDimensional_quotient`; `FiniteDimensional` is notation for
`Module.Finite` over a field).

## 3. Architecture: two layers

### 3a. Universal properties at the raw `HodgeHom` level (`Type*` carriers)

* `HodgeHom.kernelLift f g hg : HodgeHom hP f.kernel` for
  `hg : f.toLinearMap ∘ₗ g.toLinearMap = 0` — the `LinearMap.codRestrict` of
  `g` to `ker f_ℚ`. `maps_pieces` is one move: state the base change of
  `subtype ∘ codRestrict = g` (`LinearMap.subtype_comp_codRestrict`), push it
  through `LinearMap.baseChange_comp` + `comp_apply`, and finish with
  `g.maps_pieces`. Factorization `kernelIncl_comp_kernelLift` and uniqueness
  `kernelLift_unique` (via `Subtype.ext` + `codRestrict_apply`).
* `HodgeHom.cokernelDesc f g hg : HodgeHom f.cokernel hP` for
  `hg : g.toLinearMap ∘ₗ f.toLinearMap = 0` — `Submodule.liftQ` along
  `LinearMap.range_le_ker_iff.mpr hg`; the exact mirror proofs
  (`Submodule.liftQ_mkQ` for `maps_pieces` and factorization,
  `Submodule.linearMap_qext` for uniqueness).

Keeping these at `Type*` (with the unconstrained `HodgeHom.ext`) preserves
maximal generality and keeps the category layer thin.

### 3b. Category packaging

`kernelObj/kernelι/kernelFork/kernelForkIsLimit` →
`instance hasKernels : Limits.HasKernels (HodgeStructCat.{u} n)` via
`Limits.KernelFork.IsLimit.ofι` + `HasLimit.mk`; dually with
`CokernelCofork.IsColimit.ofπ` + `HasColimit.mk` for `hasCokernels`. The
three ofι/ofπ callbacks are the 3a lemmas verbatim (defeq through `≫`).
`hasFiniteProducts` is `CategoryTheory.hasFiniteProducts_of_has_binary_and_terminal`
(the `HasTerminal` and `HasBinaryProducts` inputs are automatic instances
from `hasZeroObject` and `hasBinaryBiproducts`).

## 4. The comparison-is-iso route (the design decision that mattered)

Mathlib's `kernel f` is `limit (parallelPair f 0)`, extracted by
`Classical.choice` from the `HasLimit` instance — it is **not**
definitionally our `kernelObj f`, even though we supplied the limit cone. So
"identify `Abelian.coimageImageComparison f` with our
`HodgeHom.coimageToImage`" is not a defeq statement, and chasing it
term-by-term would mean fighting choice. The route that survived contact:

1. **Cone-point transport.** `kernelIso f : kernel f ≅ kernelObj f`
   (`limit.isoLimitCone`) satisfies
   `(kernelIso f).hom ≫ kernelι f = kernel.ι f`
   (`limit.isoLimitCone_hom_π … WalkingParallelPair.zero`, accepted by
   `exact`-defeq — `Fork.ofι`'s `π.app zero` reduces to the ι). Dually
   `cokernelπ f ≫ (cokernelIso f).inv = cokernel.π f`
   (`colimit.isoColimitCocone_ι_inv … .one`).
2. **Concrete facts, defeq-stated.** `range (kernelι f).toLinearMap = ker f_ℚ`
   is literally `Submodule.range_subtype _` (accepted at declaration time —
   see gotcha G1), similarly injectivity, `ker (cokernelπ f).toLinearMap =
   range f_ℚ`, surjectivity.
3. **Transport along the isos.** An iso of `HodgeStructCat n` has bijective
   underlying maps (`iso_hom_toLinearMap_bijective`, from
   `congrArg HodgeHom.toLinearMap` of `hom_inv_id`/`inv_hom_id`). Hence
   Mathlib's chosen `kernel.ι f` is injective with range `ker f_ℚ`, and
   `cokernel.π f` is surjective with kernel `range f_ℚ`.
4. **The four-object factorization lemma** (`bijective_of_factorization`,
   general `Ring R`, upstream candidate): if `g = ι ∘ φ ∘ π` with `π`
   surjective, `ι` injective, `ker π = ker g`, `range ι = range g`, then `φ`
   is bijective. Applied to `Abelian.coimage_image_factorisation f`
   (`coimage.π f ≫ comparison ≫ image.ι f = f`), instantiating `π` at
   `cokernel.π (kernel.ι f)` and `ι` at `kernel.ι (cokernel.π f)` using the
   step-3 facts twice each. All implicit arguments are passed **explicitly
   named** (`(π := …) (φ := …) (ι := …) (g := …)`) so the defeq checks run
   with zero metavariables.
5. `isIso_of_bijective` (item 3) upgrades bijectivity to
   `IsIso (Abelian.coimageImageComparison f)`, declared as an instance; the
   pi-shaped hypothesis `[∀ {X Y} (f), IsIso …]` of
   `ofCoimageImageComparisonIsIso` is synthesized from it automatically (TC
   handles pi-goals; no manual eta needed).

Honest note: `HodgeHom.coimageToImage_bijective` from `Abelian.lean` is not
*consumed* by this file — the abstract bijectivity is re-derived from the
same two underlying facts (range of the kernel inclusion, kernel of the
cokernel projection) through the universal-property scaffolding. Both are
witnesses of the same axiom; the concrete one remains the citable
mathematical statement, the abstract one is what Mathlib's constructor
needs. No lemma of `Abelian.lean` was duplicated.

## 5. Bijective ⇒ iso (item 3)

Neither `Monoidal.lean` nor `CategoryInstance.lean` had a general isIso
lemma (`doubleDualIso` in Rigidity built its inverse ad hoc). Now:

* `isoOfBijective f hf : X ≅ Y` — inverse is Rigidity's `HodgeHom.inverse`
  applied to `LinearEquiv.ofBijective f.toLinearMap hf`; the coherence
  equation `(e : V →ₗ[ℚ] W) = f.toLinearMap` is `LinearMap.ext fun _ => rfl`
  (`ofBijective_apply` is rfl in this pin even though `ofBijective` is not
  a structure-update definition). Triangle identities are
  `symm_apply_apply`/`apply_symm_apply` after `hodgeHom_ext`.
* `isIso_of_bijective` = `(isoOfBijective f hf).isIso_hom`;
  `isIso_iff_bijective` with the converse via `asIso` +
  `iso_hom_toLinearMap_bijective`.

## 6. New gotchas (ledger candidates)

1. **G1 — the bundled-instance boundary poisons `rw`.** `(kernelObj f).carrier`
   is defeq to `↥(ker f_ℚ)` but carries the *bundled* instances
   (`(kernelObj f).isAddCommGroup` …) rather than the submodule instances.
   Stating a `LinearMap` equality that composes across this boundary (e.g.
   `(kernel.ι f).toLinearMap = (ker f_ℚ).subtype ∘ₗ (kernelIso f).hom.toLinearMap`)
   *typechecks* (defeq), but rewriting with it produces goals that are
   "not type-correct under the `instances` transparency level" and every
   subsequent `rw` (`Submodule.ker_mkQ`, `range_comp_of_range_eq_top`, …)
   fails to match. **Recipe:** (a) state the concrete facts about the
   bundled morphisms as term-mode defeq proofs —
   `range (kernelι f).toLinearMap = ker f_ℚ := Submodule.range_subtype _`
   is accepted at declaration time because Prop-defeq is checked once, with
   no rewriting; (b) keep all `rw` chains inside compositions of
   bundled-typed maps: `rw [← h]` where
   `h : A.toLinearMap ∘ₗ B.toLinearMap = C.toLinearMap` is the `congrArg` of
   a *categorical* equation (instances automatically consistent), then
   rewrite with instance-agnostic lemmas (`ker_comp`, `comap_bot`,
   `coe_comp`), and finish with `exact <defeq-stated concrete fact>`.
2. **`LinearMap.subtype_comp_codRestrict` has THREE explicit arguments**
   (`f p h` — the map `f` is an *explicit section variable* in
   `Submodule/LinearMap.lean`); `_ _` under-applies with the same
   "has type ∀ (h : …)" error as the `liftQ_mkQ` arity gotcha. Use `_ _ _`.
3. **`KernelFork.IsLimit.ofι` / `CokernelCofork.IsColimit.ofπ` have `f`
   implicit** (`variable {f}` mid-file in `Limits/Shapes/Kernels.lean`):
   five explicit args each (ι/π, condition, lift/desc, fac, uniq).
4. **Cone-point transport is pure `exact`:**
   `limit.isoLimitCone_hom_π ⟨fork, isLim⟩ WalkingParallelPair.zero` proves
   `(iso).hom ≫ ourι = kernel.ι f` directly — `Fork.ofι`'s `π.app zero`
   iota-reduces to the ι, and `kernel.ι` is an abbrev chain down to
   `limit.π`. Dual: `colimit.isoColimitCocone_ι_inv … WalkingParallelPair.one`
   for `ourπ ≫ (iso).inv = cokernel.π f` (use the `_ι_inv` form to keep the
   concrete map on the *left*; the `_ι_hom` form gives the inverse
   composition).
5. **`congrArg HodgeHom.toLinearMap h` on categorical equations** elaborates
   fine in term position (concrete objects). For the fork callbacks (object
   metavariables in scope) the wrapper
   `toLinearMap_congr : f = g → f.toLinearMap = g.toLinearMap` avoids any
   elaboration-order risk — same family as the `hodgeHom_ext` vs `hom_ext`
   reflex.
6. **Unused-variable linter fires on named implicit lambda binders** in the
   ofι/ofπ callbacks (`fun {P} g hg => …` where only the *types* mention
   `P`, or where the proof `hg` is re-derived by unification): write
   `fun {_} g _ => …`.
7. **Pi-shaped instance hypotheses are synthesized from parametric
   instances**: declaring `instance (f : X ⟶ Y) : IsIso (comparison f)` is
   enough for TC to discharge `[∀ {X Y} (f : X ⟶ Y), IsIso (comparison f)]`
   in `ofCoimageImageComparisonIsIso`.

## 7. Names grep-verified in the pinned Mathlib

`CategoryTheory.Abelian.ofCoimageImageComparisonIsIso` (Abelian/Basic.lean:260;
hypotheses Preadditive + HasKernels + HasCokernels + HasFiniteProducts +
the IsIso family), `Abelian.coimageImageComparison` / `Abelian.coimage.π` /
`Abelian.image.ι` / `Abelian.coimage_image_factorisation` (Abelian/Images.lean),
`Limits.KernelFork.IsLimit.ofι` / `CokernelCofork.IsColimit.ofπ` /
`HasKernels` / `HasCokernels` (Limits/Shapes/Kernels.lean),
`Limits.HasLimit.mk` / `limit.isoLimitCone` / `limit.isoLimitCone_hom_π` /
`colimit.isoColimitCocone` / `colimit.isoColimitCocone_ι_inv`
(Limits/HasLimits.lean), `hasFiniteProducts_of_has_binary_and_terminal`
(Limits/Constructions/FiniteProductsOfBinaryProducts.lean; the
`HasZeroObject.hasTerminal` and `hasBinaryProducts_of_hasBinaryBiproducts`
inputs are instances), `LinearMap.codRestrict` / `codRestrict_apply` /
`subtype_comp_codRestrict` (Algebra/Module/Submodule/LinearMap.lean),
`Submodule.liftQ_mkQ` / `Submodule.linearMap_qext` (LinearAlgebra/Quotient),
`LinearMap.range_le_ker_iff` / `range_comp_of_range_eq_top` /
`range_eq_top` / `ker_comp` / `ker_eq_bot` (Algebra/Module/Submodule),
`Submodule.range_subtype` / `ker_mkQ` / `comap_bot` / `injective_subtype` /
`mkQ_surjective`, `LinearEquiv.ofBijective` (+ `_apply` rfl),
`Function.bijective_iff_has_inverse`, `Iso.isIso_hom`, `asIso`,
`FiniteDimensional.finiteDimensional_submodule` / `finiteDimensional_quotient`,
`Abelian.hasFiniteLimits` / `hasFiniteColimits` (priority-100 instances on
any abelian category — hence the free stretch corollary).

## 8. Upstream candidates from this module

* `bijective_of_factorization` — four-object linear factorization lemma
  (arbitrary `Ring R`); tiny, self-contained, human-defensible, and it is
  the exact algebraic content of "coimage–image comparison is an iso" for
  any concrete abelian category of modules-with-structure. Mathlib appears
  to have no direct analogue at the `LinearMap` level.

## 9. Public claim calibration

Entitled sentence: **"The category of pure rational Hodge structures of a
fixed weight is abelian, as a bundled Mathlib instance
(`CategoryTheory.Abelian (HodgeStructCat n)`), for every weight `n` and at
every universe level; kernels and cokernels are realized on the kernel and
cokernel Hodge structures, and a morphism is an isomorphism iff its
underlying linear map is bijective."** Together with the earlier modules the
honest summary phrase is "abelian + symmetric rigid tensor coherence data,
with a bundled monoidal instance at weight 0" — still do **not** say
"Tannakian" (the braided/symmetric bundled instance at weight 0, the fiber
functor's monoidality/exactness, and their interplay remain unformalized).

## 10. Natural next steps

* `Mono f ↔ Function.Injective f.toLinearMap` and
  `Epi f ↔ Function.Surjective f.toLinearMap` (both now cheap: mono ⇒ the
  kernel lift of `kernelι` forces `ker f_ℚ = ⊥` via `kernelι_comp`;
  converses from faithfulness) — these make the exactness API usable.
* Identify `kernelIso`/`cokernelIso` with Mathlib's `kernel.map` API and
  state `kernel f ≅ of ↥(ker f_ℚ) f.kernel` as the user-facing computation
  rule (it is `kernelIso f`, already here).
* `SymmetricCategory (HodgeStructCat 0)` (braiding on the shelf) and then
  the exact ℚ-linear fiber functor — the remaining Tannakian ingredients.
