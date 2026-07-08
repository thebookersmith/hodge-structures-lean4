# Design memo — `HodgePilot/CoeffCoalgebra.lean` (Stage 3 of the reconstruction campaign)

Date: 2026-07-08 (builder session; brief = `reconstruction_design_memo.md` §6 Stage 3
(3a generic + 3b Hodge), substrate = `HodgePilot/Comodule.lean` + `HodgePilot/ComodCat.lean`
per the `comodcat_design_memo.md` §4 handoff).
Status: **SHIPPED, full Stage-3 scope (3a AND 3b) plus scoped extras** — 678 lines,
**54 kernel-audited public declarations** (+6 private helpers, +2 `example`
compile-witnesses), zero sorries, zero warnings; `lake build HodgePilot.CoeffCoalgebra`
green. Axiom profile: all 54 on exactly `[propext, Classical.choice, Quot.sound]`
(Classical.choice is unavoidable: coends are colimit-extracted, `Basis.ofVectorSpace`
is choice-built). Witness log: scratchpad `cc_audit_final.log`; paste-ready lines in
the builder's final report.

Import line for integration: `import HodgePilot.CoeffCoalgebra` (the file imports
`HodgePilot.ComodCat`, `HodgePilot.Tannakian`, plus Mathlib
`CategoryTheory.Limits.Shapes.End`, `Algebra.Category.ModuleCat.Colimits`,
`Algebra.Category.CoalgCat.Basic`, `LinearAlgebra.Contraction`,
`LinearAlgebra.FiniteDimensional.Defs`).

## 1. What exists (layer inventory)

* **Basis helpers.** `sum_basis_tmul_dualMap` — the "middle identity"
  `∑ᵢ u(bVᵢ) ⊗ bVⁱ = ∑ⱼ bWⱼ ⊗ (bWʲ ∘ u)` in `W ⊗ V^∨` (coevaluation naturality,
  basis form; CommRing-general). EVERY dinaturality proof in the file factors
  through it via a single `congrArg (TensorProduct.map φ ψ)`. Four private
  resummation lemmas (`sum_dual_apply_smul_apply`, `sum_coord_apply_smul_apply`,
  `sum_tmul_left_scalar`, `sum_tmul_right_scalar`) carry the counit laws.
* **The diagram (3a).** `coeffDiagram F : Jᵒᵖ ⥤ J ⥤ ModuleCat k`,
  `(X, Y) ↦ Dual k (F X) ⊗[k] F Y` (`@[simps]`; generated lemmas
  `coeffDiagram_obj_obj_carrier` / `_obj_map` / `_map_app`). No finiteness needed.
* **The coend.** `coeffSpace F : ModuleCat k := coend (coeffDiagram F)`;
  `CoeffCoalgebra F : Type v` = its carrier (a `def`, with named instances
  `CoeffCoalgebra.instAddCommGroup`/`instModule`); `matrixCoeff F X :
  Dual k (F X) ⊗[k] F X →ₗ[k] CoeffCoalgebra F` = `(coend.ι _ X).hom`.
  `HasCoend` resolves **by instance search** in the single-universe setup —
  no hypothesis, no new instance.
* **Dinaturality.** `matrixCoeff_comp` (composition form, from
  `coend.condition`) and `matrixCoeff_naturality` (`@[simp]`, elementwise:
  `ι_X((Fu)^∨f ⊗ v) = ι_Y(f ⊗ (Fu)v)`).
* **Extensionality.** `CoeffCoalgebra.lhom_ext` — linear maps out of the
  coalgebra agree iff they agree on all matrix coefficients (linear form of
  `coend.hom_ext`); `CoeffCoalgebra.lhom_ext₂` — the TWO-SIDED version for maps
  out of `A ⊗ A` (via `TensorProduct.curry_injective` + `lhom_ext` twice).
  lhom_ext₂ is the substitute for the pin's missing coend Fubini and the
  intended entry point for every Stage-4 bialgebra square (risk R2 of the
  campaign memo, materially de-risked).
* **Counit** (needs NO finiteness): `coeffCounit F` = evaluation
  (`contractLeft`) descended by `coend.desc`; `coeffCounit_comp_matrixCoeff`,
  `coeffCounit_matrixCoeff` (`@[simp]`, `ε(ι(f ⊗ v)) = f v`).
* **Comultiplication** (finite section, hypothesis
  `[∀ X : J, Module.Finite k (F.obj X)]`): `coeffBasis F X` (the
  `Basis.ofVectorSpace` basis of `F X`), `comulComponent F X`
  (`f ⊗ v ↦ ∑ᵢ ι(f ⊗ eᵢ) ⊗ ι(eⁱ ⊗ v)`, defined as a finite sum of
  `TensorProduct.map`-composites — zero linearity obligations),
  `comulComponent_tmul` (`@[simp]`), `comulComponent_dinatural` (the R2-shaped
  proof: middle identity + `matrixCoeff_naturality` at both ends, six lines),
  `coeffComul` (descended), `coeffComul_comp_matrixCoeff`,
  `coeffComul_matrixCoeff` (`@[simp]`).
* **The coalgebra**: `CoeffCoalgebra.instCoalgebra : Coalgebra k
  (CoeffCoalgebra F)`. Coassociativity = generator computation +
  `Finset.sum_comm` (no basis identities at all!); the two counit laws =
  scalar collection + the two dual-basis expansions. Bridge simp lemmas
  `CoeffCoalgebra.comul_def`/`counit_def` (both `rfl`) key
  `Coalgebra.comul`/`counit` to `coeffComul`/`coeffCounit`.
  `coeffCoalgObj F : CoalgCat k` wraps it in the bundled category.
* **Tautological comodules**: `coeffCoaction F X`
  (`v ↦ ∑ᵢ eᵢ ⊗ ι(eⁱ ⊗ v)`), **instance** `coeffComodule (X : J) :
  Comodule k (CoeffCoalgebra F) (F.obj X)` (Stage-1 class; counit law =
  `Basis.sum_repr`, coassoc = `sum_comm` again), `coeffComodule_coaction`
  (`rfl` bridge). `comodHomOfMap (u : X ⟶ Y)` — every `F.map u` is a comodule
  morphism (dinaturality = the coend relations; the same middle-identity
  pattern). **`toComodCat F : J ⥤ ComodCat k (CoeffCoalgebra F)`** with
  `toComodCat_comp_forget₂ : toComodCat F ⋙ forget₂ … = F` **by `rfl`**, and
  `toFComodCat F : J ⥤ FComodCat k (CoeffCoalgebra F)` (values are
  finite-dimensional by hypothesis) — the germ of the Stage-5 comparison
  functor, with the fiber-functor triangle definitional.
* **The word diagram (3b).** `tensorPow V n` (left-associated, association
  fixed in data per the coherence ledger), `word V (a, b) = V^{⊗a} ⊗ (V^∨)^{⊗b}`
  (dual = `HodgeStructCat.dualObj` from `Tannakian.lean`),
  `WordCat V := InducedCategory (HodgeStructCat.{0} 0) (word V)` (a
  `SmallCategory`: objects `ℕ × ℕ`, homs in `Type 0` — smallness for free,
  exactly as the campaign memo §3.3 chose), `wordFiber V = inducedFunctor ⋙
  fiberFunctor`, `wordFiber_finite` (the ∀-shaped instance the generic layer
  demands), **`mtCoalgebra V : Type := CoeffCoalgebra (wordFiber V)`**
  (an `abbrev`, so every generic instance flows: `Coalgebra ℚ (mtCoalgebra V)`
  and the word-fiber comodules are `example`-witnessed), `mtCoalgebraObj V :
  CoalgCat ℚ` (the memo's "genuine `CoalgCat ℚ` object"), `wordToFComod V :
  WordCat V ⥤ FComodCat ℚ (mtCoalgebra V)`.
* **Stage-4 hooks (explicit).** `mtUnit V : mtCoalgebra V` — the matrix
  coefficient of the identity of the empty word (the future bialgebra unit),
  with `coeffCounit_mtUnit : ε(mtUnit V) = 1` (`@[simp]`) — the counit–unit
  compatibility already checkable at the coalgebra stage. Plus `lhom_ext₂`
  and the two-sided generator lemmas (see §4).

## 2. Decisions taken where the campaign memo left choices open

1. **Single universe.** Generic sections bind `k J : Type v`, `F : J ⥤
   ModuleCat.{v} k`. Reason: `Module.Dual k V` for `k : Type u`, `V : Type v`
   lives in `Type (max u v)`, so a two-universe design pushes the diagram out
   of `ModuleCat.{v} k`. One universe keeps everything inside and instantiates
   at `v = 0`, `k = ℚ` — the only case the campaign needs. (If a genuinely
   two-universe version is ever wanted, redo the sections over
   `ModuleCat.{max u v} k`.)
2. **Fixed basis, no independence lemma.** `comulComponent`/`coeffCoaction`
   are defined through `Basis.ofVectorSpace` (`coeffBasis`). Basis-independence
   of the descended maps is true (any two choices differ by something the coend
   relations absorb) but is NOT stated — nothing in Stages 4–6 needs it, since
   all downstream proofs run on the generator lemmas, which fix the same basis.
3. **Sums of composites, not `mk₂`.** Every constructed map is a finite sum of
   composites of `TensorProduct.map`, `TensorProduct.mk` (and `.flip`) with
   `matrixCoeff` — so there are no bilinearity side conditions anywhere, and
   every apply-lemma is `simp [def]`.
4. **`CoeffCoalgebra` is a `def`** (clean instance head, named instances);
   **`mtCoalgebra` is an `abbrev`** (instances must flow through to Stage 4's
   `Bialgebra`/`CommHopfAlgCat.of` without re-derivation).
5. **The tautological comodule is a registered instance** (head
   `Comodule k (CoeffCoalgebra F) ↥(F.obj X)` — fires only on syntactic
   `F.obj` applications, so no instance pollution), which makes
   `ComodCat.of`/`FComodCat.of` work with no `letI` at use sites.
6. **Beyond-brief additions** (all small, all consumed by Stages 4–5):
   `lhom_ext₂`; `coeffCoalgObj`/`mtCoalgebraObj`; `toComodCat`/`toFComodCat`
   + the `rfl` forget₂ triangle; `comodHomOfMap`; `mtUnit` +
   `coeffCounit_mtUnit`. Nothing else was added; in particular NO bialgebra
   fields, NO multiplication, NO claim about `⟨V⟩` (words only — the
   summand-closure is Stage 5 per the semisimple shortcut).
7. **`word V (0,0) = 𝟙_ ⊗ 𝟙_`** (carrier `ℚ ⊗[ℚ] ℚ`), keeping the memo's
   literal `V^{⊗a} ⊗ (V^∨)^{⊗b}` shape rather than special-casing the empty
   word to `𝟙_`. `mtUnit` handles the `ℚ ⊗ ℚ` carrier through the `lid`
   functional; Stage 4's unit law will do the same.

## 3. Proof-pattern notes (why everything stayed short)

* One identity to rule the dinaturalities: `comulComponent_dinatural` and
  `comodHomOfMap.coaction_comm` are both
  `congrArg (TensorProduct.map φ ψ) (sum_basis_tmul_dualMap …)` followed by
  `simp only [matrixCoeff_naturality] at key ⊢; exact key` — the simp
  direction works both ways at once because the L2R rewrite normalizes the
  goal's LHS and key's RHS to the same mixed form.
* Coassociativity (coalgebra AND comodule side) is literally
  `simp only [generator lemmas, sum/tensor pushing]` + `Finset.sum_comm` —
  no basis identity is used.
* The counit laws use exactly two library facts:
  `Basis.sum_dual_apply_smul_coord` and `Basis.sum_repr`.

## 4. Stage-4 handoff (bialgebra → Hopf → group scheme)

What Stage 4 consumes from this file:

* **Two-sided descent**: multiplication `μ : A ⊗ A → A` should be built per
  `(X, Y)`-component (`dualDistrib` + monoidality of `F` + `matrixCoeff` at
  the concatenated word) and equations proved with
  **`CoeffCoalgebra.lhom_ext₂`** + `coeffComul_matrixCoeff`/
  `coeffCounit_matrixCoeff` on pure tensors. The Hodge fiber functor's ε/μ
  are literal identities (`Symmetric.lean`), so the `F(X) ⊗ F(Y) = F(X ⊗ Y)`
  legs need no coercion.
* **Word concatenation** `(a,b) ⊗ (c,d) ↝ (a+c, b+d)`: the braiding/associator
  isos live in `HodgeStructCat 0`; their images under `wordFiber` are honest
  `WordCat`-morphisms ONLY between word objects — build the concatenation
  comparison as a morphism `word V (a,b) ⊗ word V (c,d) ≅ word V (a+c, b+d)`
  in `HodgeStructCat 0` and pull matrix coefficients through
  `matrixCoeff_naturality`. The coend relations absorb the braiding (campaign
  memo risk R3); `lhom_ext₂` is the tool.
* **Unit**: `mtUnit` with `coeffCounit_mtUnit` already gives the
  counit⁻unit law; the `Δ(1) = 1 ⊗ 1` law is a one-generator computation via
  `coeffComul_matrixCoeff` at `(0,0)` (the dual basis of `ℚ ⊗ ℚ` has one
  element; expect the `have`-with-explicit-type pattern of
  `coeffCounit_mtUnit` — see gotcha 3).
* **Comodule transport**: the corestriction functors of `ComodCat.lean` move
  the tautological comodules along the Stage-4 coalgebra maps.
* **Stage 5**: `wordToFComod` is the word-level comparison functor;
  extension to `⟨V⟩` (summands of biproducts of words) rides on
  `Semisimple.lean`'s splitting + `FComodCat`'s biproducts; the `rfl`
  triangle `toComodCat_comp_forget₂` keeps every fiber-functor square
  definitional.

## 5. New gotchas for the ledger

1. **The `hom_ofHom`/simp failure mode extends to the coend API**: in goals
   whose `ModuleCat.ofHom`s were elaborated at coend-diagram-shaped types
   (`((coeffDiagram F).obj (op X)).obj X`), `simp`/`simpa` with
   `ModuleCat.hom_comp` + the default set will NOT reduce
   `Hom.hom (ofHom f)` (instance-defeq check at reducible transparency fails
   through the unreduced carrier). AND `coend.ι_desc` is `@[simp]`, so
   `simpa using (congrArg Hom.hom (coend.ι_desc …))` rewrites the hypothesis
   to `True` first. The working pattern for ALL desc/condition plumbing:
   `have h := congrArg ModuleCat.Hom.hom (...); rw [ModuleCat.hom_comp] at h;
   exact h` — term-mode defeq closes what simp cannot (extends ComodCat
   gotcha 3 to coends).
2. **`Basis` is `Module.Basis` in this pin** (known ledger item, bites here
   too): `open Module` at file top or nothing basis-flavored elaborates.
3. **Equation-compiler defs on `ℕ` block simp at concrete instances**:
   `tensorPow V 0` does not reduce at reducible transparency, so `@[simp]`
   generator lemmas will not fire on goals about concrete words (their
   instance arguments do not match up to reducible defeq). Apply the
   generator lemma through an explicitly-typed `have h : <goal-shaped
   statement> := lemma _ _ _` (defeq checked at default transparency), then
   `rw [h]` — see `coeffCounit_mtUnit`.
4. **`@[simps]` on a `ModuleCat`-valued bifunctor** generates
   `…_obj_obj_carrier` (it projects into the bundled carrier), not
   `…_obj_obj`; and `#print prefix Foo.bar` does NOT list the
   underscore-named simps lemmas (they are not in the `Foo.bar` namespace) —
   probe with `#check` instead.
5. **`noncomputable example`** is required for instance-search witnesses that
   mention noncomputable defs (`example : SmallCategory (WordCat V) :=
   inferInstance` fails compilation otherwise — the compiler, not the
   elaborator, rejects it).
6. **Functor `map_comp` for dual-functor slots** needs
   `← LinearMap.dualMap_comp_dualMap` (dualMap is contravariant; the simp
   normal form is the composite of dualMaps, not the dualMap of composites).
7. `HasCoend` resolves by instance search for `J : Type v` small and
   `ModuleCat.{v} k`, `k : Type v` (needs `Mathlib.Algebra.Category.ModuleCat.
   Colimits` imported) — verified both generically and at the word-diagram
   instantiation; no explicit instance needed anywhere.

## 6. Universe map

Generic sections: `k : Type v`, `J : Type v` (`SmallCategory`),
`F : J ⥤ ModuleCat.{v} k`, `CoeffCoalgebra F : Type v`,
`coeffCoalgObj F : CoalgCat.{v} k`, `toComodCat F : J ⥤ ComodCat.{v} k
(CoeffCoalgebra F)`. Hodge instantiation is everything at `v = 0` over `ℚ`.
The finiteness hypothesis `[∀ X : J, Module.Finite k (F.obj X)]` scopes the
comultiplication section onward; the diagram, coend, matrix coefficients,
counit and both ext lemmas are finiteness-free.

## 7. Entitled claim (calibrated)

"The coefficient coalgebra of a fiber functor on a small diagram of
finite-dimensional vector spaces is constructed as a coend, with its
comultiplication, counit and coalgebra laws kernel-verified, and every value
of the functor is a comodule over it, functorially — instantiated on the
tensor-word diagram of a single weight-0 rational Hodge structure, giving
the coefficient coalgebra `mtCoalgebra V` of the Tannakian subcategory
generated by `V` — one of the ingredients of a neutral Tannakian category's
reconstruction data." NEVER claim: a bialgebra/Hopf structure, the
Mumford–Tate group, any reconstruction/equivalence statement, Fulton 1.4,
or category-level semisimplicity.
