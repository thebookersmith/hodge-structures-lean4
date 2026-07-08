# Design memo — `HodgePilot/Comodule.lean` (Stage 1 of the reconstruction campaign)

Date: 2026-07-07 ~21:30 (builder session; brief = `reconstruction_design_memo.md` §10).
Status: **SHIPPED, all six layers including the L6 stretch** — 756 lines, 56 public
declarations, zero sorries, zero warnings; `lake build HodgePilot.Comodule` green;
kernel audit (`#print axioms` on every public declaration) shows nothing beyond the
standard three axioms (`propext, Classical.choice, Quot.sound`; the ComodHom layer and
most of L1–L5 need only `propext, Quot.sound`). Pure-Mathlib content, no HodgePilot
imports, namespace `HodgePilot`.

## 1. What exists (layer inventory)

* **L1** `ComoduleStruct R A M` (data: `coaction : M →ₗ[R] M ⊗[R] A`) and
  `Comodule R A M` (laws: `coaction_counit`, `coaction_coassoc`), mirroring the
  `CoalgebraStruct`/`Coalgebra` two-layer pattern verbatim. Plus `ComoduleStruct.ext`,
  `Comodule.ext` (structure-equality from coaction-equality — needed for the
  corestriction functoriality lemmas), the apply-level law suite
  (`coaction_counit_apply`, `lTensor_counit_coaction`, `coaction_coassoc_apply`,
  `assoc_rTensor_coaction`, `coaction_coassoc'`), and the **Repr idiom**:
  `Comodule.Repr R A m ι` + `.arbitrary` mirroring `Coalgebra.Repr`/`ℛ`, with the laws
  in Sweedler-summation form (`sum_counit_smul`, `sum_tmul_counit_eq`,
  `sum_tmul_tmul_eq` — the last mixes a `Comodule.Repr` on the left legs with a
  `Coalgebra.Repr` on the right legs, exactly the pin's `Coalgebra.sum_tmul_tmul_eq`
  shape) and `Repr.induced` (push a representation forward along a `ComodHom`).
* **L2** `Comodule.regular : Comodule R A A` — global instance, `coaction := comul`;
  `coaction_eq_comul` simp lemma.
* **L3** `ComodHom R A M N` extending `M →ₗ[R] N` with
  `coaction_comm : rTensor A f ∘ₗ ρ_M = ρ_N ∘ₗ f`; `FunLike` + `LinearMapClass`
  instances, coe lemmas, `ext`, `congr_fun`, `toLinearMap_injective`,
  `coaction_comm_apply`, `id`, `comp`, and the raw category axioms
  (`id_comp`, `comp_id`, `comp_assoc`) — everything Stage 2's bundled category needs.
* **L4** `Comodule.base R A : Comodule R A R` — `r ↦ r ⊗ₜ 1` over a bialgebra
  (`counit_one`/`comul_one` discharge the laws by `ext; simp`). **Non-instance** (see §2.4).
* **L5** Corestriction along `f : A →ₗc[R] B`: `ComoduleStruct.corestrict` /
  `Comodule.corestrict` (coaction `lTensor M f ∘ₗ ρ`), rfl-projection simp lemmas,
  functoriality (`corestrict_id`, `corestrict_comp` at struct level; `corestrict_id`
  at law level), and `ComodHom.corestrict` (morphisms stay morphisms).
* **L6 (stretch — landed in full)** `IsCoactionInvariant A p` for `p : Submodule R M`
  (`ρ(p) ⊆ im(p ⊗ A → M ⊗ A)`); under `[Module.Flat R A]` the factored coaction
  `hp.coactionRestrict : p →ₗ[R] p ⊗[R] A` with its defining square
  (`rTensor_subtype_comp_coactionRestrict` — "the inclusion is a comodule map"),
  `hp.comoduleStruct` and `hp.comodule : Comodule R A ↥p` (both laws proved by
  composing with the injective `ι ⊗ 1` maps and reusing the laws of `M`); and
  `ComodHom.isCoactionInvariant_ker` — kernels of comodule morphisms are invariant
  (over a `CommRing`, via `rTensor_mkQ` right-exactness + flatness for the injectivity
  of `(M ⧸ ker φ) ⊗ A → N ⊗ A`).

## 2. Design decisions (and why)

1. **Right comodules, Waterhouse/Milne convention** — fixed by the campaign memo,
   not relitigated: `coaction : M →ₗ[R] M ⊗[R] A`, coalgebra in the right factor
   (where the Tannakian matrix coefficients live).
2. **Law shapes (risk R1 — probe PASSED cleanly).** Counit law
   `(rid R M) ∘ₗ lTensor M ε ∘ₗ ρ = id`; coassociativity
   `rTensor A ρ ∘ₗ ρ = (assoc R M A A).symm ∘ₗ lTensor M Δ ∘ₗ ρ` — i.e. the
   **inverse associator on the comultiplication side**. With exactly this orientation
   the regular comodule's coassociativity is *literally* `Coalgebra.coassoc_symm.symm`
   (term-mode, no re-bracketing), and the counit law is `by ext a; simp`. The memo's
   pass/fail criterion ("at most an associator-direction flip") was met on the first
   compile of the probe scratch (`comodule_scratch.lean` in the session scratchpad).
   Note `↑e` and `e.toLinearMap` elaborate to the same term (the `Coe` instance is
   literally `⟨toLinearMap⟩`), so stating laws with `.toLinearMap` still `rw`-matches
   pin lemmas written with the bare coercion.
3. **`Coalgebra.counit`/`comul` references inside the class need `(R := R) (A := A)`
   annotations** in the field types (they are not fields of *our* class, unlike in
   `Coalgebra` itself); with the annotations elaboration is unproblematic.
4. **The base comodule is deliberately NOT an instance.** At `A = R` (and
   `Bialgebra R R` *is* an instance, `CommSemiring.toBialgebra`) it would overlap
   with the regular instance `Comodule R R R` with coaction `r ↦ r ⊗ₜ 1` vs
   `r ↦ 1 ⊗ₜ r` — propositionally equal, definitionally distinct: a genuine
   non-defeq instance diamond. It is an `abbrev` (`letI := Comodule.base R A`);
   same policy for `corestrict` and `IsCoactionInvariant.comodule` (which depend on
   a morphism/proof anyway). The `abbrev` spelling also silences this pin's
   "definition of class type must be `@[reducible]`" warning.
5. **Struct-level vs law-level hypotheses are kept separate throughout** (mirroring
   the pin's `section coalgebraStruct` discipline): `ComodHom`, corestriction of
   structures/morphisms, `Repr`, and `IsCoactionInvariant` all live at
   `CoalgebraStruct`/`ComoduleStruct` level; only the law transports demand
   `Coalgebra`/`Comodule`. The memo's second R1 probe (corestriction typechecks
   without `Coalgebra B`-vs-`CoalgebraStruct B` friction) passed.
6. **L6 needs flatness, stated honestly.** Factoring `ρ` through `p ⊗ A ⊆ M ⊗ A`
   requires `p ⊗ A → M ⊗ A` injective; `[Module.Flat R A]` supplies it
   (`Module.Flat.rTensor_preserves_injective_linearMap`) and is *automatic over the
   Tannakian base field* — Stage 2+ instantiates `R = ℚ`. The factored map is built
   as `(LinearEquiv.ofInjective g hg).symm ∘ₗ codRestrict …`; its whole API surface
   is the single square `(ι ⊗ 1) ∘ ρ_p = ρ_M ∘ ι`, from which both comodule laws on
   `p` follow by composition with injective maps. The kernel lemma additionally uses
   right-exactness (`rTensor_mkQ`, root namespace!) and hence `CommRing`/`AddCommGroup`
   hypotheses — quarantined in its own section.

## 3. Deviations from the §10 brief (all additive)

* **Two extra imports** for L6 only: `Mathlib.RingTheory.Flat.Basic` and
  `Mathlib.LinearAlgebra.TensorProduct.RightExactness` (the brief's three-import list
  covered L1–L5; the stretch cannot be stated without these). No HodgePilot imports.
* Everything in the brief landed; **nothing cut**, including the "if cheap" Repr
  layer (it was cheap: the pin's `simpa`-against-the-law proof pattern transplants
  verbatim) and all of L6.
* Extra API beyond the brief: `Comodule.ext`/`ComoduleStruct.ext`,
  `Repr.induced`, `coaction_coassoc'`, `LinearMapClass` instance, rfl-projection
  simp lemmas for every non-instance structure (`*_coaction` — see gotcha 3).

## 4. New gotchas for the ledger

1. **`Bialgebra R A` carries the `Algebra R A` structure in this pin**
   (`class Bialgebra (R A) [CommSemiring R] [Semiring A] extends Algebra R A, Coalgebra R A`).
   Binding `[Algebra R A] [Bialgebra R A]` together is an instance-diamond (`SMul R A`
   two ways) — the new `overlappingInstances` linter flags it and `Coalgebra R A`
   synthesis FAILS. Bind only `[Semiring A] [Bialgebra R A]`.
2. **`FunLike`'s field is `coe_injective` in this pin**, not `coe_injective'`
   (memory of older Mathlib betrays you here).
3. **Non-instance class-valued `abbrev`s hide their fields from `rw`/`simp`:**
   a goal shows `ComoduleStruct.coaction` with `self := corestrict M f` and keyed
   matching will not see the composition inside. Ship an rfl-projection simp lemma
   (`(corestrict M f).coaction = lTensor M f ∘ₗ coaction`) alongside EVERY such
   abbrev and open law proofs with it. For `letI`-bound instances in `def` bodies the
   projection lemma does not even match (the `self` is a local fvar) — use `show`
   with the unfolded statement instead (defeq sees through `letI`).
4. **`rTensor_mkQ`, `rTensor_exact`, `lTensor_exact` are ROOT-namespace** in
   `Mathlib.LinearAlgebra.TensorProduct.RightExactness` (the file has no `namespace`
   line; its own docstring claiming `TensorProduct.rTensor_exact` is stale).
5. **`Submodule.ker_liftQ_eq_bot` takes FOUR explicit args** `(p) (f) (h) (h')` —
   the liftQ-side `h` AND the `ker f ≤ p` proof `h'`.
6. **`TensorProduct.map_map_comp_assoc_symm_eq f g h`** is the associator-naturality
   workhorse (`map (map f g) h ∘ₗ assoc.symm = assoc.symm ∘ₗ map f (map g h)`); to
   land it in `lTensor`/`rTensor` form, `simpa only [← LinearMap.lTensor_def]` (resp.
   `← rTensor_def`) — and when a `map id id` appears, add `LinearMap.rTensor_id` to
   the simp set because `← rTensor_def` can grab `map id id` (as `map f id` with
   `f := id`) before `TensorProduct.map_id` fires.
7. **Composition-chain proofs**: the `(h ∘ₗ g) ∘ₗ f = h ∘ₗ (g ∘ₗ f)` shuffles are
   deterministic if you give `LinearMap.comp_assoc` its three explicit arguments at
   every `←` use and leave forward uses bare (first-match is then the intended one).
   The mixed-tensor fusions `rTensor_comp_lTensor`/`lTensor_comp_rTensor` (both
   directions) plus the comodule/coalgebra laws are the only other moves needed —
   both corestriction coassociativity and the submodule laws fell to this recipe on
   the first or second compile.

## 5. Stage-2 handoff notes

* The bundled category should wrap `ComodHom` exactly as `CoalgCat` wraps `CoalgHom`
  (`Hom` type-alias structure + `ConcreteCategory` + `HasForget₂ … (ModuleCat R)`);
  `id`/`comp`/`comp_assoc` and `toLinearMap_injective` (faithfulness) are ready.
* The corestriction functor `ComodCat R A ⥤ ComodCat R B` is `Comodule.corestrict` +
  `ComodHom.corestrict`; its functor laws are `corestrict_id`/`corestrict_comp`
  (struct level; lift with `Comodule.ext` as needed — law-level `corestrict_id` done).
* The monoidal unit of `ComodCat R A` (A a bialgebra) is `Comodule.base R A`.
* Kernels: `ComodHom.isCoactionInvariant_ker` + `IsCoactionInvariant.comodule` give
  the kernel object over a field (flatness free) — the first brick of "ComodCat is
  abelian" (Stage 2 stretch / Stage 6).
* Everything is `CommSemiring`-general except the kernel lemma (`CommRing`); over
  `ℚ` all flatness hypotheses are automatic.
