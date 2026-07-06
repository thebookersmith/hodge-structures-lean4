# Design memo: `HodgePilot/Rigidity.lean` — Tate twists, evaluation, coevaluation, double dual

Targets (task brief, priority order): (1) Tate twist, (2) evaluation as a
`HodgeHom`, (3) double dual as a Hodge isomorphism, (4) coevaluation as a
`HodgeHom`, (5, stretch) zigzag identities. **All of 1–4 shipped green; 5
shipped at the linear level** (see §7 for the precise scope decision).
This memo records the design **as actually shipped and compiled** (full
`lake build` green, 8583 jobs; every new declaration on exactly
`[propext, Classical.choice, Quot.sound]`). Every Mathlib name was
grep-verified against the pinned checkout at `hodge_pilot\.lake\packages\mathlib`.

## 0. What shipped, at a glance

`HodgePilot/Rigidity.lean` (imports `HodgePilot.Dual`, `HodgePilot.Tier7`,
`HodgePilot.CategoryInstance`), eight sections:

1. `InternalProj` (generic, upstream candidate): `DirectSum.IsInternal.proj`
   (projection of an internal direct sum onto a component, via
   `(LinearEquiv.ofBijective (coeLinearMap A) hA).symm` composed with
   `DirectSum.component`), `proj_of_mem`, `proj_of_mem_ne`, `sum_coe_proj`
   (summing projections over any Finset containing the support is the
   identity).
2. `ModularTop` (generic, upstream candidate):
   `iSupIndep.eq_of_le_of_iSup_eq_top` — if an independent family `B`
   dominates `C` and `⨆ C = ⊤`, then `C = B`. Pure modular-lattice sandwich
   (`sup_inf_assoc_of_le`, `Order/ModularLattice.lean:164`; Submodule
   instance at `LinearAlgebra/Span/Basic.lean:520`).
3. `Twist`: `@[simp]` rfl-lemmas `weightCast_H`/`tensor_H`/`dual_H`;
   `QHodgeStructure.twist (h) (m) : QHodgeStructure (n - 2*m) (V ⊗[ℚ] ℚ) :=
   (h.tensor (tate m)).weightCast (by ring)`; `twist_H` (rfl); `hodgeUnit :
   QHodgeStructure 0 ℚ := (tate 0).weightCast (by norm_num)`; `hodgeUnit_H`.
4. `Pointwise`: `baseChange_contractLeft_tensorEquiv`,
   `dualEquiv_baseChange_eval`, `endoOfTensor` (+ `_tmul`, `_injective`),
   `ratCast_smul_one_tmul`, `tensorEquiv_symm_one_coev`,
   `endoOfTensor_coev_eq_id`.
5. `Eval`: `map_baseChange_contractLeft_summand`,
   `QHodgeStructure.evalHom : HodgeHom ((h.dual.tensor h).weightCast
   (neg_add_cancel n)) hodgeUnit` with `toLinearMap := contractLeft ℚ V`.
6. `DoubleDual`: `HodgeHom.map_H_eq` (strictness), `HodgeHom.inverse`,
   `QHodgeStructure.doubleDualHom : HodgeHom h ((h.dual.dual).weightCast
   (neg_neg n))` (`toLinearMap := Module.Dual.eval ℚ V`),
   `doubleDualHom_bijective`, and (universe-`u` section)
   `QHodgeStructure.doubleDualIso : HodgeStructCat.of V h ≅ HodgeStructCat.of _ _`.
7. `Coeval`: `exists_endoOfTensor_eq_proj`, `coev_one_mem`,
   `QHodgeStructure.coevalHom : HodgeHom hodgeUnit ((h.tensor h.dual).weightCast
   (add_neg_cancel n))` with `toLinearMap := coevaluation ℚ V`.
8. `Zigzag`: `evalHom_assoc_coevalHom`(`'`) — the triangle identities for the
   underlying linear maps, both `:= contractLeft_assoc_coevaluation`(`'`) `ℚ V`
   (defeq via the rfl `toLinearMap` lemmas).

## 1. Weight bookkeeping: `hodgeUnit` instead of raw `tate 0`

`HodgeHom` requires both objects at the *same literal weight index*, and
`tate 0 : QHodgeStructure (-(2*0)) ℚ`. Deviation from the brief's phrasing
("to `tate 0`"): we introduce `hodgeUnit := (tate 0).weightCast (by norm_num) :
QHodgeStructure 0 ℚ` and state evaluation/coevaluation at literal weight `0`,
casting the tensor side with `neg_add_cancel n : -n + n = 0` resp.
`add_neg_cancel n : n + -n = 0` (both exist at these exact names, to_additive
of `inv_mul_cancel`/`mul_inv_cancel`). `weightCast` leaves `H` untouched, so
every `maps_pieces` goal opens with a defeq `show` to `tensorPiece …`
(`weightCast_H`/`tensor_H`/`dual_H` rfl-simp-lemmas provided). `hodgeUnit_H`
is proved by `show (if pq = (-0, -0) …)` + `simp only [neg_zero]` — do NOT
try to `rw` inside `tate`'s if-condition.

## 2. Evaluation (`evalHom`): the annihilator design pays off

The `maps_pieces` goal splits on `pq = (0,0)` (target piece `⊤`, `le_top`).
Off `(0,0)`: `tensorPiece_def` + `simp_rw [Submodule.map_iSup]` (both iSup
layers, Tensor.lean precedent), then per summand
`map_baseChange_contractLeft_summand`: for `x₂ ≠ (-x₁.1, -x₁.2)` the whole
summand dies. Its proof is a span chase exactly like Tensor.lean's
`map_sigma_summand` (`range_mapIncl` → `map₂_eq_span_image2` → two
`Submodule.map_span` → `span_eq_bot` → `Set.image_image2`/`mem_image2`), whose
leaf is the pointwise lemma

```
baseChange_contractLeft_tensorEquiv :
  (contractLeft ℚ V).baseChange ℂ (tensorEquiv (Dual ℚ V) V (y ⊗ₜ[ℂ] z))
    = dualEquiv V y z ⊗ₜ[ℚ] (1 : ℚ)
```

(double `TensorProduct.induction_on`; the tmul core lands as
`(d*c) ⊗ₜ (f v) = (d*c*↑(f v)) ⊗ₜ 1`, discharged by writing
`f v = f v • 1`, `(TensorProduct.smul_tmul _ _ _).symm`, then `Rat.smul_def`
(`Algebra/Field/Defs.lean:209`) + `ring`). Vanishing is then literally
`hψ v' (H_le_otherPieces h hne hv')`: a functional in `dualPieceAux h x₁`
annihilates `H^{x₂}` whenever `x₂ ≠ -x₁` — nearly definitional, as designed
in Dual.lean.

## 3. Double dual: sandwich strictness + reversed pairing

* Pointwise: `dualEquiv_baseChange_eval : dualEquiv (Dual ℚ V)
  ((Dual.eval ℚ V).baseChange ℂ v') y = dualEquiv V y v'` (double induction;
  core is `Module.Dual.eval_apply` + `ring`).
* `maps_pieces`: membership of `dualEquiv (…) ∈ ann (otherPieces h.dual (-pq))`
  is proved by bounding `otherPieces ≤ ker Φ` via `iSup₂_le` (you cannot
  destructure membership in a sup elementwise — go through `LinearMap.ker`).
  Bidegree transport uses the **`congrArg Prod.fst` + type-ascription trick**:
  `have h1 : pq.1 = -ab.1 := congrArg Prod.fst heq` type-checks by iota even
  though the unascribed type has the unreduced literal-pair projection; then
  `Prod.ext (show _ by omega) (show _ by omega)`.
* Strictness: `HodgeHom.map_H_eq` — a `HodgeHom` with surjective base change
  maps pieces **onto** pieces, via `iSupIndep.eq_of_le_of_iSup_eq_top` applied
  to `C := (H pq).map F ≤ B := H' pq` and `⨆ C = map F ⊤ = ⊤`. Surjectivity of
  the base change is obtained WITHOUT `LinearEquiv.baseChange` coercion
  gymnastics: `rw [LinearMap.baseChange_eq_ltensor]; exact
  LinearMap.lTensor_surjective ℂ h1` (`RightExactness.lean:117`).
* `HodgeHom.inverse (f) (e : V ≃ₗ[ℚ] W) (he : ↑e = f.toLinearMap)` transports
  pieces back through `map_H_eq` + `baseChange_comp` + `baseChange_id`.
* `doubleDualIso` lives in a universe-explicit section (`V : Type u`);
  `Module.evalEquiv ℚ V` + `Module.evalEquiv_toLinearMap` (rfl) feed
  `inverse`; the triangle laws are `HodgeStructCat.hom_ext` + `show` +
  `symm_apply_apply`/`apply_symm_apply`. Remember the category's diagrammatic
  order: `f ≫ g = HodgeHom.comp g f`. Bijectivity is
  `Module.bijective_dual_eval ℚ V` (`IsReflexive` instance
  `of_finite_of_free` fires automatically).

## 4. Coevaluation: the one genuinely new argument

Goal: `(1:ℂ) ⊗ₜ coevaluation ℚ V 1 ∈ tensorPiece h h.dual (0,0)`
(`coev_one_mem`); everything else about `coevalHom` is bookkeeping (every
`u : ℂ ⊗[ℚ] ℚ` is `rid u ⊗ₜ 1`, and `c ⊗ₜ x = c • (1 ⊗ₜ x)`).

Architecture (basis only per-piece, never a global sigma-indexed basis —
avoids the `Fintype (Σ …)` instance swamp):

1. **Comparison map** `endoOfTensor : (ℂ⊗V) ⊗[ℂ] (ℂ⊗V^*) →ₗ End(ℂ⊗V)`
   `:= dualTensorHom ℂ _ _ ∘ₗ comm ∘ₗ congr (refl) (dualEquiv V)`;
   injective because `dualTensorHomEquivOfBasis (Basis.ofVectorSpace ℂ (ℂ⊗V))`
   provides a left inverse (`…_symm_cancel_left`), composed with two
   equivalence injectivities.
2. **Coev side**: `tensorEquiv_symm_one_coev` rewrites the transported element
   as `∑ᵢ (1 ⊗ₜ bᵢ) ⊗ₜ[ℂ] (1 ⊗ₜ bᵢ*)` over `Basis.ofVectorSpace ℚ V`
   (`coevaluation_apply_one` has a `let` in its RHS — `dsimp only` zeta-reduces
   after `rw`). `endoOfTensor_coev_eq_id` then computes the image to
   `LinearMap.id` by induction; the scalar migration `↑q • (1 ⊗ₜ w) = 1 ⊗ₜ (q • w)`
   is the helper `ratCast_smul_one_tmul`; finish with `Basis.coord_apply` +
   `Basis.sum_repr`.
3. **Projection side**: `DirectSum.IsInternal.proj` gives the Hodge
   projections. `exists_endoOfTensor_eq_proj`: for each `pq`, the element
   `∑ᵢ (eᵢ : ℂ⊗V) ⊗ₜ (dualEquiv V).symm φᵢ` — with `e := Basis.ofVectorSpace ℂ
   (h.H pq)` and `φᵢ := e.coord i ∘ₗ proj pq` — lies in
   `range (mapIncl (h.H pq) (dualPiece h (-pq)))` and maps to
   `subtype ∘ₗ proj pq` under `endoOfTensor`. Key membership:
   `φᵢ ∈ dualPieceAux h (-pq.1, -pq.2) = ann (otherPieces h pq)`
   (`dualPieceAux_pair` + `neg_neg, neg_neg`, final Prod-eta by rfl) because
   `proj pq` kills every other piece (`proj_of_mem_ne`).
4. **Glue** (`coev_one_mem`): `choose` the summand representatives; the sum
   over `hfin.toFinset` (support via `WellFoundedGT.finite_ne_bot_of_iSupIndep`,
   Dual.lean precedent) lies in the ungrouped sup `S` (witness
   `(pq, (-pq.1, -pq.2))`, condition by `Prod.ext (add_neg_cancel _) _`) and
   maps to `id` by `sum_coe_proj`. Injectivity of `endoOfTensor` identifies it
   with the coevaluation element; `tensorPiece (0,0) = S.map tensorEquiv`
   (`simp_rw [Submodule.map_iSup]` + terminal `rfl` across the
   `dualPiece`-vs-`(h.dual).H` defeq).

## 5. Compile-time fixes (the only three errors; everything else first-try)

1. **`Basis` is now `Module.Basis`** in this Mathlib. Fixed with a file-level
   `open Module` (matching `Coevaluation.lean`'s own style). Grep would not
   have caught this from the memo names alone — check namespaces, not just
   existence.
2. **Motive failure rewriting `A i = ⊥`** under a dependent coercion
   (`↑(x i) ∈ A i` with `x i : ↥(A i)`): never `rw` the submodule; use
   `(Submodule.eq_bot_iff _).mp hbot _ (x i).2` + `Subtype.ext`.
3. **Calc-vs-≤ mismatch**: a pure-`Eq` calc against a `≤`-goal (after
   `le_antisymm … ?_`) leaves a junk `C i ≤ C i` goal. Restructured to prove
   the equality and `Eq.symm` it. Also: a `set`-bound function (`φ`) is opaque
   to `simp` — add its defining equation (`hφ`) to the `simp only` list; and
   `LinearEquiv.apply_symm_apply` will not fire through the `↑(e.symm) x`
   LinearMap-coercion form produced by `Submodule.mem_map` — normalize with
   `LinearEquiv.coe_coe` first.

## 6. Deviations from the brief

* Evaluation/coevaluation stated against `hodgeUnit` (weight literal `0`)
  rather than raw `tate 0` (§1). Same content; strictly better ergonomics.
* `doubleDualIso` given in `HodgeStructCat` (brief's "if clean" option), plus
  the unbundled `doubleDualHom` + `doubleDualHom_bijective` as requested.
* Target 5 shipped at the **linear level only**: `evalHom_assoc_coevalHom`(`'`)
  restate Mathlib's `contractLeft_assoc_coevaluation`(`'`) for the underlying
  maps of our homs (proof terms are the Mathlib lemmas, by defeq). A
  categorical zigzag would need associator/unitor Hodge morphisms for
  `QHodgeStructure.tensor`, which do not exist yet — that is the natural next
  module (monoidal structure on `HodgeStructCat`), not a gap in these proofs.
* Nothing else descoped.

## 7. Verification status

* Full `lake build` green (8583 jobs); only pre-existing intentional `sorry`s
  in `Challenge.lean`.
* 21 new `#print axioms` lines appended to `Tier4.lean`
  (`DirectSum.IsInternal.proj` … `evalHom_assoc_coevalHom'`): all exactly
  `[propext, Classical.choice, Quot.sound]`.
* `HodgePilot.lean` imports `HodgePilot.Rigidity`.

## 8. Notes for the next session

* **`Basis` = `Module.Basis` now.** Any file using bases needs `open Module`
  (or fully qualified names). This is the successor to the "names drift" rule:
  grep for the *namespace*, not only the identifier.
* `DirectSum.IsInternal.proj`/`sum_coe_proj` +
  `iSupIndep.eq_of_le_of_iSup_eq_top` are reusable infrastructure: strictness
  of morphisms (`HodgeHom.map_H_eq`) means the category is automatically
  "strict" — kernels/cokernels/abelianness (the next big milestone) should
  lean on exactly these.
* `endoOfTensor` is THE device for statements about distinguished elements of
  `V ⊗ V^*` (e.g. traces, Casimir-type elements, internal-End gradings): push
  to `End(ℂ⊗V)` with it, compute there, pull back by injectivity.
* Monoidal coherence (associators/unitors as `HodgeHom`s, then
  `MonoidalCategory (HodgeStructCat n)`-style bundling across weights) is the
  remaining step to a fully categorical rigid structure; the zigzags are
  already available at the linear level to discharge the triangle axioms.
