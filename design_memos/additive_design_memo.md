# Design memo — Additive.lean (the additive half of the abelian layer)

Date: 2026-07-07 (night shift, seventh module agent). Status: **SHIPPED GREEN,
zero scope reduction — all five priority items landed, including both stretch
goals** (zero object AND bundled `HasBinaryBiproducts`). 52 new declarations,
all kernel-audited clean (propext / Classical.choice / Quot.sound only).

File: `hodge_pilot/HodgePilot/Additive.lean` (~520 lines).
Imports: `HodgePilot.Tensor` (for `DirectSum.IsInternal.mapEquiv`) +
`HodgePilot.CategoryInstance` (for `HodgeStructCat`). Full Mathlib arrives
transitively through `Internal.lean`.

## 1. What the module provides

1. **`AddCommGroup (HodgeHom hV hW)`** — zero, pointwise addition, negation of
   Hodge morphisms; composition additive in each argument
   (`HodgeHom.comp_add` / `add_comp` / `comp_zero` / `zero_comp`).
2. **`Preadditive (HodgeStructCat n)`** (`HodgeStructCat.preadditive`).
3. **Binary direct sum** `QHodgeStructure.prod : QHodgeStructure n V →
   QHodgeStructure n W → QHodgeStructure n (V × W)` — pieces are
   `(M.H pq).prod (K.H pq)` pulled back along the base-change equivalence.
4. **`inlHom` / `inrHom` / `fstHom` / `sndHom`** as `HodgeHom`s, with all four
   composition identities plus the totality identity
   `inl∘fst + inr∘snd = id`.
5. **Zero object** (`QHodgeStructure.zero n` on `PUnit`; `HodgeStructCat.zeroObj`,
   `isZero_zeroObj`, `hasZeroObject`) and **`Limits.HasBinaryBiproducts
   (HodgeStructCat n)`** via `Limits.hasBinaryBiproduct_of_total` on an explicit
   `BinaryBicone`.

With Rigidity + Monoidal + Braiding, the category now has: symmetric rigid
tensor coherence data AND (preadditive + zero object + binary biproducts) —
i.e. `HodgeStructCat n` is an **additive category** in the Mathlib sense
(`CategoryTheory.Preadditive` + `HasZeroObject` + `HasBinaryBiproducts`).
Remaining for abelian: kernels/cokernels + (co)image condition (the sibling
Abelian.lean work).

## 2. Key design decisions

### 2a. Additive structure: direct `where`-instance, not `Function.Injective` transfer
`AddCommGroup (HodgeHom hV hW)` is built with explicit `Zero`/`Add`/`Neg`
instances (each carrying its `maps_pieces` proof) and `nsmul := nsmulRec`,
`zsmul := zsmulRec`; the group laws are one-liners through a fresh
universe-unconstrained ext lemma `HodgeHom.ext`. **Why not
`HodgeStructCat.hodgeHom_ext`:** that lemma forces both carriers into the SAME
`Type u`; the `HodgeHom` variables in `Morphisms.lean` are `Type*` (distinct
universes), so it does not apply. A three-line `cases; cases; cases h; rfl`
ext lemma at full generality unblocked everything.

### 2b. `maps_pieces` for `0 / + / -` — three different one-liners
- zero: `LinearMap.baseChange_zero` + `Submodule.map_zero` (map along the zero
  map is `⊥`) + `bot_le`.
- add: `LinearMap.baseChange_add`, then an element chase
  (`rintro - ⟨x, hx, rfl⟩`) into `Submodule.add_mem` — Mathlib's
  `Submodule.map_add_le` would also work but the element route avoids
  argument-order gambling.
- neg: `LinearMap.baseChange_neg` + `Submodule.map_neg` (`map (-f) p = map f p`)
  — the piece condition for `-f` is literally the one for `f`.

### 2c. Preadditive instance: `inferInstanceAs` for homGroup
`homGroup P Q := inferInstanceAs (AddCommGroup (HodgeHom P.str Q.str))` —
typeclass resolution will NOT see through `P ⟶ Q` to `HodgeHom P.str Q.str`
on its own. `add_comp`/`comp_add` are the `HodgeHom` lemmas verbatim (the
diagrammatic flip: categorical `add_comp` = `HodgeHom.comp_add` and vice
versa, same pattern as the Category instance).

### 2d. Direct sum: `map` along `symm`, not `comap`
Base-change equiv is Mathlib's `TensorProduct.prodRight ℚ ℂ ℂ V W :
ℂ ⊗[ℚ] (V × W) ≃ₗ[ℂ] (ℂ ⊗[ℚ] V) × (ℂ ⊗[ℚ] W)` (verified name and argument
order R S M₁ M₂ M₃; wrapped as `prodBaseChange` with a `_pair` tmul lemma).
Pieces are defined as `((M.H pq).prod (K.H pq)).map
(prodBaseChange V W).symm.toLinearMap` — **image under symm rather than comap**
— so that internality is exactly `DirectSum.IsInternal.mapEquiv` (Tensor.lean's
L4) applied to the product-family internality. No new transport machinery.

### 2e. The new general lemmas (upstream candidates)
Mathlib has `Submodule.prod_inf_prod`, `prod_sup_prod`, `prod_mono`,
`prod_bot/top`, `LinearMap.prod_eq_sup_map`, `Submodule.map_inl/inr` — but
**no interaction of `Submodule.prod` with `iSupIndep`/`iSup`/`IsInternal`**.
Proved here, over arbitrary `Ring R` and index type:
- `iSupIndep_prod` : independence of `fun i => (A i).prod (B i)` from
  independence of each factor. Proof: bound the complement-sup by the prod of
  complement-sups (`prod_mono` + `le_iSup₂`), then `prod_inf_prod` collapses
  the intersection to `prod ⊥ ⊥ = ⊥`. Purely lattice-theoretic, three steps.
- `iSup_prod_eq_top` : spanning. Proof: `prod (⨆A) (⨆B)` decomposes by
  `LinearMap.prod_eq_sup_map` into `map inl (⨆A) ⊔ map inr (⨆B)`;
  `Submodule.map_iSup` pushes the sups inside; `map_inl : map inl p = prod p ⊥
  ≤ prod p (B i)` lands each summand under the target sup.
- `isInternal_prod` : glue via
  `DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top`.

### 2f. Conjugation naturality — the σ-pattern, third instantiation
`prodBaseChange_sigmaQR : e (σ x) = (σ ×ₗ σ) (e x)` by single
`TensorProduct.induction_on` (σ is ℚ-linear at bottom — same insight as
`sigmaQR_tensorEquiv`; stating the RHS through `LinearMap.prodMap` keeps all
three maps additive so the `add` case is pure `map_add` rewriting). The symm
form follows by `e.injective`. The piece-level transport
`map_sigma_prodPiece` is a two-directional element chase under
`Submodule.mem_map`/`mem_prod`, giving `conj_symm` of the direct sum as
`rw [map_sigma_prodPiece, M.conj_symm, K.conj_symm]`.

### 2g. Structural maps: pointwise base-change lemmas first
`e (inl.baseChange x) = (x, 0)`, `fst.baseChange z = (e z).1` (and mirrors) by
induction; then each `maps_pieces` is a two-line witness/projection argument.
The four composition identities are **`HodgeHom.ext rfl`** — definitional at
the linear level (`LinearMap.fst_comp_inl = id` etc. are `rfl` in Mathlib).
The totality identity needs actual content only componentwise:
`Prod.ext (by simp) (by simp)`.

### 2h. Zero object and biproducts
`QHodgeStructure.zero n` on `PUnit`: all pieces `⊥`; internality via
Internal.lean's `isInternal_of_eq_bot` with `⊥ = ⊤` from `Subsingleton
(ℂ ⊗[ℚ] PUnit)` (Mathlib instance `TensorProduct.uniqueRight`). Needed a new
`Module.Finite ℚ PUnit` instance (none in Mathlib!) — one line via
`Module.Finite.of_surjective (0 : ℚ →ₗ[ℚ] PUnit)`.
`HasBinaryBiproducts` via an explicit `Limits.BinaryBicone` whose fields are
the four Hodge morphisms — every bicone identity is a `HodgeHom` lemma applied
verbatim (all defeq-compatible with `≫`/`𝟙`/`0` of the category), and
`Limits.hasBinaryBiproduct_of_total` consumes the totality identity directly.

## 3. New gotchas (for the ledger)

1. **`(0 : M × N)` and simp**: `simp` does NOT close `0 = (0, 0)` or
   `0 = (0 : M × N).1` (no `Prod.mk_zero_zero`-style simp lemma fires in this
   pin), but both are `rfl` (the `Prod` zero/add instances are componentwise
   definitionally). Pattern: `simp only [map_zero]; rfl`, and prove pair
   equalities by `Prod.ext` with componentwise `rfl`/`add_zero` — never expect
   simp to normalize literal-pair arithmetic.
2. **Typeclass search does not unfold bundled-object defs**: `Subsingleton
   (zeroObj n).carrier` is NOT found even though `(zeroObj n).carrier` is
   defeq `PUnit` — TC resolution won't unfold plain defs (`zeroObj`, `of`).
   Fix: `haveI : Subsingleton (zeroObj n).carrier := inferInstanceAs
   (Subsingleton PUnit)` (the ascription check is full defeq, so it works).
   Same trick applies to any instance needed on `X.carrier` of a constructed
   object.
3. **`LinearEquiv.apply_symm_apply` under `.toLinearMap` coercion**: `rw`
   fails when the inner application is `⇑(e.symm.toLinearMap) s` (piece
   definitions use `.toLinearMap`). Extension of the known coe_coe gotcha —
   do the rewrite in a `have` stated with the pure equiv coercion, then
   `exact`/`rw` transports across the coercion by defeq (term-mode `congrArg
   Prod.fst (e.apply_symm_apply s)` also lands directly).
4. **Namespace surprise**: `prod_eq_sup_map` lives in `LinearMap`
   (`LinearMap.prod_eq_sup_map`), not `Submodule`, despite being a statement
   about `Submodule.prod` — it sits in a `namespace LinearMap ... open
   Submodule` block of `Mathlib/LinearAlgebra/Prod.lean`. Meanwhile
   `Submodule.prod` itself and `prod_inf_prod`/`prod_bot`/`prod_top`/
   `prod_mono`/`mem_prod` are in `Mathlib/LinearAlgebra/Span/Basic.lean`.
   Grep BOTH files when hunting product-submodule lemmas.
5. **No `Module.Finite ℚ PUnit` in Mathlib** — supply it before building any
   bundled object on `PUnit` (one-liner via `of_surjective` of the zero map).
6. **`Preadditive.homGroup` needs `inferInstanceAs`** (TC can't see through
   `P ⟶ Q`); the flip `categorical add_comp = HodgeHom.comp_add` mirrors the
   Category-instance flip and both directions are pure defeq `exact`s.

## 4. Audit

All 52 public declarations verified `propext, Classical.choice, Quot.sound`
only (ran `#print axioms` on every declaration through `lake env lean`;
output clean, 2026-07-07 ~03:1x). Lines ready for Tier4.lean are in the
final report / can be regenerated from the declaration list in §5.

## 5. Declaration inventory (52)

HodgeHom: ext, instZero, zero_toLinearMap, instAdd, add_toLinearMap, instNeg,
neg_toLinearMap, instAddCommGroup, comp_add, add_comp, comp_zero, zero_comp.
HodgeStructCat: preadditive, add_toLinearMap, zero_toLinearMap',
neg_toLinearMap, zeroObj, isZero_zeroObj, hasZeroObject, binaryBicone,
hasBinaryBiproducts.
General submodule lemmas: iSupIndep_prod, iSup_prod_eq_top, isInternal_prod.
Base change: prodBaseChange, prodBaseChange_tmul, prodBaseChange_tmul_pair,
prodBaseChange_symm_tmul, prodBaseChange_sigmaQR, sigmaQR_prodBaseChange_symm,
map_sigma_prodPiece, prodBaseChange_baseChange_inl,
prodBaseChange_baseChange_inr, baseChange_fst, baseChange_snd.
QHodgeStructure: prod, prod_H, inlHom, inrHom, fstHom, sndHom,
inlHom_toLinearMap, inrHom_toLinearMap, fstHom_toLinearMap,
sndHom_toLinearMap, fstHom_comp_inlHom, sndHom_comp_inrHom,
fstHom_comp_inrHom, sndHom_comp_inlHom, inlHom_fstHom_add_inrHom_sndHom, zero.
Other: instModuleFinitePUnit.

## 6. Natural next steps

- Sibling Abelian.lean: kernels/cokernels; this file's `HodgeHom.map_H_eq`-style
  strictness (from Rigidity) + biproducts mean `Abelian (HodgeStructCat n)`
  needs only (co)kernel constructions + normal-mono/epi facts.
- `biprod X Y ≅ of (X.carrier × Y.carrier)` canonical iso lemmas if the paper
  wants to compute with Mathlib's `⊞` notation.
- Upstream candidates: `iSupIndep_prod` / `iSup_prod_eq_top` /
  `isInternal_prod` (self-contained, human-defensible, same class as the
  biSup lemma); `Module.Finite ℚ PUnit` generalizes to
  `Module.Finite R M [Subsingleton M]` — trivial PR.
- Finite biproducts (`HasFiniteBiproducts`) follow from binary + zero via
  Mathlib's `hasBiproductsOfShape_finite` machinery if ever needed.
