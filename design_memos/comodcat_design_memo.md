# Design memo — `HodgePilot/ComodCat.lean` (Stage 2 of the reconstruction campaign)

Date: 2026-07-08 (builder session; brief = `reconstruction_design_memo.md` §6 Stage 2,
raw material = `HodgePilot/Comodule.lean` per `comodule_design_memo.md` §5 handoff).
Status: **SHIPPED, full scope including the Preadditive+biproducts stretch** — 973
lines, **106 kernel-audited public declarations** (+4 private helpers, +1 `example`
compile-witness), zero sorries, zero warnings; `lake build HodgePilot.ComodCat`
green. Axiom profile: 74 declarations on `[propext, Quot.sound]` only, 32 on the
standard three `[propext, Classical.choice, Quot.sound]`, nothing else. House style:
`Mathlib.Algebra.Category.CoalgCat.Basic` (bundled objects) + `FGModuleCat`
(ObjectProperty full subcategory) + `ModuleCat` (hom-group transfer) +
`HodgePilot/Additive.lean` (bicone playbook).

Import line for integration: `import HodgePilot.ComodCat` (the file itself imports
`HodgePilot.Comodule` plus `ModuleCat.Basic`, `Preadditive.Biproducts`,
`ObjectProperty.FullSubcategory`, `Linear.Basic`, `Linear.LinearFunctor`,
`RingTheory.Finiteness.Defs`).

## 1. What exists (layer inventory)

* **Core category.** `ComodCat R A` (`R` CommRing, `A` an `R`-coalgebra with
  AddCommGroup carrier; carrier universe `v`, `R : Type u`, `A : Type w` all
  independent) `extends ModuleCat.{v} R` with an `instComodule : Comodule R A
  carrier` field; `CoeSort`, `of`/`ofHom`, `Hom` type-alias wrapping `ComodHom`
  (field `toComodHom'`), `category` (axioms from `ComodHom.id_comp/comp_id/
  comp_assoc` — no aesop), `concreteCategory : ConcreteCategory _ (fun M N =>
  ComodHom R A M N)`, `Hom.toComodHom`, `hom_ext` (`@[ext]`),
  `toComodHom_id/comp`, `of_coaction`.
* **Forgetful functor.** `hasForgetToModule : HasForget₂ (ComodCat R A)
  (ModuleCat R)`; faithfulness is automatic (kernel-audited witness
  `forget₂_faithful`), `forget₂_obj/map` simp lemmas, and
  `forget₂ReflectsIsomorphisms` — isomorphisms of comodules are detected on
  underlying modules, via `ComodHom.inverse` (the linear two-sided inverse of a
  comodule map is a comodule map) and `isIso_of_bijective`.
* **Distinguished objects.** `regular : ComodCat.{w} R A` (the coalgebra over
  itself, coaction `comul`); `base : ComodCat.{u} R A` for `A` a bialgebra
  (`R` with `r ↦ r ⊗ 1`, in its own section bound `[Ring A] [Bialgebra R A]`
  ONLY — see gotcha ledger).
* **Corestriction.** `ComodCat.corestrict (f : A →ₗc[R] B) : ComodCat R A ⥤
  ComodCat R B` (objects share the `toModuleCat` field VERBATIM with the source —
  coercion-hygiene by construction), with `corestrict_comp_forget₂ : corestrict f ⋙
  forget₂ … = forget₂ …` **by `rfl`**; `FComodCat.corestrict` restricts it to the
  finite subcategories via `ObjectProperty.lift` (property transported by defeq —
  the carrier is unchanged).
* **Finite subcategory.** `ComodCat.isFinite : ObjectProperty (ComodCat R A)`,
  `FComodCat R A := (isFinite R A).FullSubcategory` mirroring `FGModuleCat`:
  `carrier`/CoeSort, `of`, `Module.Finite` instance, `hom_ext`, `forget₂
  (FComodCat R A) (ComodCat R A)` free (general `ObjectProperty.FullSubcategory.
  hasForget₂` instance) + `forget₂Full`; `Preadditive (FComodCat R A)` free
  (`Preadditive.fullSubcategory`, `example`-witnessed).
* **Additive/linear structure (the scoped stretch, fully landed).**
  Unbundled: `ComodHom` gets `Zero/Add/Neg/Sub/SMul R` instances (each
  coaction-square inherited via `rTensor_zero/add/neg/sub/smul` +
  `zero_comp/…/comp_smul`), `addCommGroup` (direct instance, `nsmul := nsmulRec`,
  `zsmul := zsmulRec`, ops wired to the four op-instances), `module : Module R`.
  Bundled: hom-group/hom-module transferred along `Hom.toComodHom`
  (ModuleCat pattern: op instances + `Function.Injective.addCommGroup/module`),
  `preadditive`, `linear : CategoryTheory.Linear R`, `forget₂Additive`,
  `forget₂Linear`. Zero morphisms come free from `Preadditive`.
* **Biproducts and zero object.** `ComoduleStruct.prod`/`Comodule.prod` on
  `M × N` (coaction = `rTensor inl ∘ ρ_M ∘ fst + rTensor inr ∘ ρ_N ∘ snd`),
  structural morphisms `ComodHom.inl/inr/fst/snd` (+ apply/toLinearMap simp
  suites), `binaryBicone`, `binaryBicone_total`, `hasBinaryBiproducts`
  (via `Limits.hasBinaryBiproduct_of_total` — the Additive.lean playbook);
  `Comodule.instPUnit` (zero coaction), `isZero_of_subsingleton`,
  `hasZeroObject`. So `ComodCat R A` is an additive `R`-linear category.
* **Generality:** everything unbundled (prod, PUnit, `ComodHom.inverse`,
  Zero/Add over monoid targets — Neg/Sub need only the TARGET to be a group)
  stays `CommSemiring`-general; the bundled category is `CommRing` (ModuleCat
  carrier constraint). Stage 3+ uses `R = ℚ` where all of it applies.

## 2. Deviations from the §6 Stage-2 brief (all additive, flag at integration)

* `CategoryTheory.Linear R` + hom `Module R` + `forget₂Linear` were added beyond
  the literal "Preadditive + biproducts" stretch wording: Stage 5's
  Schur/isotypic matching needs ℚ-linear hom-modules, and the marginal cost was
  ~40 lines. Drop `linear`/`homModule`/`forget₂Linear`/`ComodHom.module`/
  `ComodHom.instSMul` at integration if scope discipline demands — nothing else
  depends on them.
* Zero object + `isZero_of_subsingleton` (the Additive.lean playbook includes
  them; "additive category" claim needs them).
* `ComodHom.inverse` + `isIso_of_bijective` + `forget₂ReflectsIsomorphisms`
  (CoalgCat has the analogous `forget_reflects_isos`; Stages 5–6 need iso
  detection on underlying maps constantly).
* NOT included, deliberately: any abelian structure (kernels/cokernels/limits —
  later stage per the campaign memo); monoidal structure on `ComodCat R A` for
  `A` a bialgebra (cotensor/tensor of comodules — see §4); `FComodCat` closure
  under biproducts (one-liner with `Module.Finite` prod instances when needed).

## 3. New gotchas for the ledger

1. **`ComodHom`'s ascription-coercion `(f : M →ₗ[R] N)` is NOT the projection
   `f.toLinearMap`** for `rw` purposes: lemmas stated with the coercion (e.g.
   Stage 1's `coaction_comm_apply`) have pattern `↑?f` and refuse to match goals
   carrying `φ.toLinearMap`. (The LinearEquiv note in `comodule_design_memo.md`
   §2.2 — "↑e and e.toLinearMap elaborate to the same term" — does NOT transfer
   to ComodHom.) Workaround: use the composition-form field `φ.coaction_comm`
   + `LinearMap.congr_fun` + `simp only [LinearMap.comp_apply]`, and coerce
   pointwise facts between the two spellings with `show … from` (they are defeq).
2. **`ext` on a linear-map equality out of `M × N` splits into inl/inr cases**
   (two goals); a tactic sequenced after `ext` only touches the first — use
   `ext p <;> simp […]`.
3. **Term-mode defeq beats simp at ConcreteCategory boundaries** (corollary of
   the standing bundled-instance gotcha): `binaryBicone_total`'s two sides
   reduce definitionally through `ConcreteCategory.hom`, `Category.comp`, the
   wrapper-`Add` instance and the Prod `Add` instance all the way to
   `x.1 + 0 = x.1`; `simp [binaryBicone]` stalls on the wrapped structure
   literals, while `Prod.ext (add_zero _) (zero_add _)` just works.
4. **`Function.Injective.addCommGroup` demands `SMul ℕ` and `SMul ℤ` on the
   source.** For a hom-wrapper type, define all six op instances first
   (ModuleCat house pattern — the ℕ/ℤ smuls exist on the unbundled side once it
   has any `AddCommGroup`); for the base type (`ComodHom`), a direct
   `AddCommGroup` instance with `nsmul := nsmulRec`, `zsmul := zsmulRec` and
   `add/zero/neg/sub` wired to the pre-declared op instances avoids both the
   smul-lemma hunt and the `SubNegMonoid` default-`sub` diamond.
5. **The prod-comodule instance pair must share the struct instance
   syntactically**: `Comodule.prod` sets `toComoduleStruct := ComoduleStruct.prod`
   (the instance CONSTANT), so the two TC paths to `ComoduleStruct R A (M × N)`
   agree definitionally — same discipline as the MonoidalCategory data-field
   rule in the coherence ledger.
6. **Law proofs vs hom proofs on products**: the four structural morphisms'
   coaction squares fall to elementwise `ext p <;> simp [prod_coaction,
   ← LinearMap.rTensor_comp_apply, LinearMap.rTensor_zero]`; the comodule LAWS
   (counit/coassoc) need the composition-form recipe (comp_assoc with explicit
   arguments, mixed-tensor fusions, and Stage 1's `hnat2` associator-naturality
   pattern generalized to any `j : M →ₗ[R] P` — private `coassoc_component`).
   Cross terms die by `rTensor (snd ∘ₗ inl) = rTensor 0 = 0`.
7. **PowerShell 5.1 kills `lake build … 2>&1 | Out-File`** (NativeCommandError
   even on success). Run builds through bash.
8. `omit [Coalgebra R A] in` (before the docstring, standing rule) is needed for
   private helpers in a `[Coalgebra R A]`-bound section that never mention the
   coalgebra — the unusedSectionVars linter flags them otherwise.

## 4. Stage-3 handoff (the word diagram and the coefficient coalgebra)

What Stage 3 (and 5–6) consume from this file:

* **Tautological comodules → objects**: given the coefficient coalgebra
  `C := coeffCoalgebra F` (a plain type with `Coalgebra ℚ C` instance), each
  `F X` with its tautological `Comodule ℚ C (F X)` instance becomes an object
  via `ComodCat.of ℚ C (F X)`, and finite-dimensionality puts it in
  `FComodCat.of ℚ C (F X)`. The comparison functor `toComod` of Stage 5 lands
  in `FComodCat ℚ (mtCoalgebra V)` — the type now exists.
* **Generator computations**: the ext chain is `FComodCat.hom_ext` /
  `ComodCat.hom_ext` → `ComodHom.ext` → elementwise; `coend.hom_ext` on the
  coalgebra side then meets `ComodHom.ext` on the comodule side.
* **`ComodCat.regular`** is the Stage-6 anchor ("regular decomposes into
  tautologicals"); over a Hopf algebra the `base` object is the unit of the
  eventual tensor structure and the image of the Hodge unit under `toComod`.
* **`corestrict`** transports comodules along the Hopf/coalgebra maps of
  Stage 4 (e.g. the surjection from the word-(1,0) coefficient algebra
  witnessing "MT ⊆ GL(V)", memo §7(iii)) and gives MT-functoriality statements;
  `corestrict_comp_forget₂ = rfl` keeps fiber-functor triangles definitional.
* **Iso detection**: `isIso_of_bijective` + `forget₂ReflectsIsomorphisms` are
  the workhorses for fullness/essential-surjectivity arguments — build the
  linear iso, get the comodule iso.
* **Additive/linear structure**: `Preadditive` + `Linear ℚ` + biproducts +
  zero object make `ComodCat ℚ C` an additive ℚ-linear category; Schur-type
  matching (Stage 5) uses `homModule`. `FComodCat` inherits `Preadditive`
  automatically; if Stage 5 wants biproducts INSIDE `FComodCat`, add the
  `Module.Finite` closure property (one small lemma, `isFinite`-monoidality
  style).
* **Toward abelian (later stage, first bricks in hand)**: kernels = Stage 1's
  `ComodHom.isCoactionInvariant_ker` + `IsCoactionInvariant.comodule`
  (flatness is free over ℚ) bundled through `ComodCat.of`; cokernels need a
  quotient-comodule construction (right-exactness of `⊗`; over a field the
  splitting theorem shortcut applies); then wire into the Limits API by the
  `Abelian.lean`/capstone playbook (explicit forks; avoid Mathlib's
  Classical.choice-extracted kernel objects — see capstone memo §6).
* **Not yet built, known future need**: the monoidal structure on
  `ComodCat R A` for `A` a bialgebra (tensor of comodules over the base, unit
  = `base`). Stage 6's equivalence is stated as an equivalence of categories
  (semisimple shortcut); if the tensor-compatibility of `toComod` is promoted
  to a stated theorem, this becomes a Stage-5.5 module. The unbundled
  ingredient (tensor of comodules with coaction through `A ⊗ A → A`) needs
  `Bialgebra` and follows the prod-comodule proof shape.

## 5. Universe map (for Stage-3 instantiation)

`ComodCat.{v} R A` with `R : Type u`, `A : Type w`, carriers `Type v` — all
independent. `regular : ComodCat.{w} R A`, `base : ComodCat.{u} R A`. Stage 3
works at `u = v = w = 0` over `ℚ`, where every object/instance in this file
specializes without lift/shift.
