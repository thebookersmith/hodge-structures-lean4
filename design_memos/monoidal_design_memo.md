# Design memo: `HodgePilot/Monoidal.lean` — unitors, associator, categorical zigzags

Targets (task brief, priority order): (1) left/right unitors as bijective
`HodgeHom`s + isos, (2) associator as bijective `HodgeHom` + iso, (3)
categorical zigzag identities, (4, stretch) `MonoidalCategory` instance.
**1–3 shipped green** (`lake build HodgePilot.Monoidal`, 8570 jobs; all 21 new
declarations on exactly `[propext, Classical.choice, Quot.sound]`); **4
descoped** (see §6). This memo records the design as actually compiled. Every
Mathlib name was grep-verified against the pinned checkout at
`hodge_pilot\.lake\packages\mathlib`.

## 0. What shipped, at a glance

`HodgePilot/Monoidal.lean` (imports `HodgePilot.Rigidity` only), six sections:

1. `Pointwise`: `baseChange_lid_tensorEquiv`, `baseChange_rid_tensorEquiv`
   (unitor action = scalar `TensorProduct.rid ℚ ℂ u • z`),
   `baseChange_assoc_tensorEquiv` (the two `tensorEquiv` composites agree
   through `TensorProduct.assoc`; core is `mul_assoc`),
   `baseChange_map_tensorEquiv` (`map φ ψ` base-changes factorwise).
2. `HomOps`: `HodgeHom.castWeight` (re-index a morphism along `n = n'`; both
   endpoint structures `weightCast`, data unchanged, `maps_pieces :=
   f.maps_pieces` typechecks because `weightCast` leaves `H` untouched);
   `HodgeHom.tensorHom` (tensor of morphisms, works across *different* weights
   `n`, `m`).
3. `Unitors`: `QHodgeStructure.leftUnitorHom : HodgeHom
   ((hodgeUnit.tensor h).weightCast (zero_add n)) h` with `toLinearMap :=
   (TensorProduct.lid ℚ V).toLinearMap`; `rightUnitorHom` (via `rid`,
   `add_zero n`); `_bijective` lemmas (`LinearEquiv.bijective`);
   `leftUnitorInv`/`rightUnitorInv` via `HodgeHom.inverse … rfl`.
4. `UnitorIso` (universe-`u` section): `leftUnitorIso`/`rightUnitorIso` in
   `HodgeStructCat`, doubleDualIso pattern verbatim.
5. `Assoc` + `AssocIso`: `assoc_summand_le` (the workhorse),
   `QHodgeStructure.assocHom : HodgeHom (((h.tensor k).tensor l).weightCast
   (add_assoc n m p)) (h.tensor (k.tensor l))`, `assocHom_bijective`,
   `assocInv`, `assocIso`.
6. `Zigzag`: `evalHom_assocHom_coevalHom'` (V version) and
   `evalHom_assocHom_coevalHom` (V^* version): triangle identities as
   equalities of `HodgeHom` composites, e.g.
   `((id ⊗ ev).cast) ∘ (α.cast) ∘ ((coev ⊗ id).cast) = ρ⁻¹ ∘ λ`.

## 1. THE key scope insight: `≤` suffices — no piece-level equality anywhere

The brief's "hard core" (piece-level equality of the two double sups via
regrouping/flat triple-sup) was **never needed**. `HodgeHom.maps_pieces` only
demands `map (H pq) ≤ H' pq`; since `lid`/`rid`/`assoc` are bijective,
`HodgeHom.map_H_eq` (Rigidity) upgrades to equality for free downstream.
Every stripe proof here is an *elementwise* chase through one summand:

```
intro w hw
obtain ⟨t, ht, rfl⟩ := Submodule.mem_map.mp hw   -- outer .map (baseChange)
obtain ⟨s, hs, rfl⟩ := Submodule.mem_map.mp ht   -- inner .map (tensorEquiv)
obtain ⟨u, rfl⟩ := LinearMap.mem_range.mp hs     -- range (mapIncl …)
clear hw ht hs                                    -- ESSENTIAL, see §5.1
induction u using TensorProduct.induction_on …
```

zero/add cases are `simp only [map_zero/map_add]` + `zero_mem`/`add_mem`; the
tmul case normalizes with
`simp only [TensorProduct.mapIncl, TensorProduct.map_tmul,
Submodule.coe_subtype, LinearEquiv.coe_coe]` (Rigidity precedent), rewrites by
the pointwise lemma, and closes by membership.

## 2. Unitors: the unit's single piece kills all but one summand

`maps_pieces` at `pq`: after `rw [tensorPiece_def …]; simp_rw
[Submodule.map_iSup]; iSup₂_le`, case-split `x.1 = (0,0)` (left; `x.2` for
right):

* off `(0,0)`: `rw [show hodgeUnit.H x.1 = ⊥ by rw [hodgeUnit_H, if_neg hx1],
  TensorProduct.range_mapIncl, Submodule.map₂_bot_left, Submodule.map_bot,
  Submodule.map_bot]; exact bot_le`. (Rewriting the submodule under the
  dependent `mapIncl` is fine — `tensorPiece_supported` precedent; the memo-§5
  hazard is about `↑(x i) ∈ A i` coercions, not this.)
* at `(0,0)`: `x.2 = pq` by component `omega` (extract with the
  `congrArg Prod.fst`/ascription trick), then the elementwise chase; tmul core
  is `baseChange_lid_tensorEquiv` + `Submodule.smul_mem _ _ (hx2 ▸ z.2)`.

The brief's suggested "characterize `tensorPiece hodgeUnit h pq`" lemma was
skipped — unnecessary under the `≤`-only design.

## 3. Associator: the `comap` transposition for the nested sup

LHS summands contain `mapIncl (tensorPiece h k uv) (l.H ef)` — the first
factor is a sup, and sup-membership cannot be destructured elementwise. Fix
(`assoc_summand_le`): after the outer chase reaches
`s : ↥(tensorPiece h k uv)`, `z : ↥(l.H ef)`, transpose to

```
tensorPiece h k uv ≤ Submodule.comap
  (assocBC ∘ₗ (tensorEquiv (V⊗W) X).toLinearMap ∘ₗ (TensorProduct.mk ℂ _ _).flip ↑z)
  (tensorPiece h (k.tensor l) pq)
```

which `iSup₂_le` dispatches summand-by-summand; inside, a second elementwise
chase + `baseChange_assoc_tensorEquiv` lands the reassociated element in the
`(y.1, y.2 + ef)` summand of the RHS (condition `rw [← add_assoc, hy]; exact
hx` — generic `add_assoc` works on `ℤ × ℤ`). Extract at the end with
`hkey s.2`, `rw [Submodule.mem_comap]`, `simpa only [LinearMap.comp_apply,
LinearMap.flip_apply, TensorProduct.mk_apply, LinearEquiv.coe_coe]`.

## 4. Zigzags: the defeq gamble PAID OFF, first try

The composites need intermediate objects like
`(((h.tensor h.dual).weightCast e₁).tensor h).weightCast (zero_add n)` to
unify with `(((h.tensor h.dual).tensor h).weightCast (add_assoc …)).weightCast e₂`.
**They do, with zero help**: `weightCast` re-packages fields (`H` untouched),
`tensorPiece` only reads `.H`, and the `Prop` fields unify by definitional
proof irrelevance. Both zigzag statements elaborated on the first build.
The proofs are two lines each:
`apply HodgeStructCat.hodgeHom_ext; exact evalHom_assoc_coevalHom(') h` — the
composite `toLinearMap`s are *definitionally* Mathlib's
`lTensor`/`rTensor`/`assoc` composites (`LinearMap.lTensor f`
IS `TensorProduct.map id f` by delta; `HodgeHom.id`'s map IS `LinearMap.id`;
`inverse`'s map IS the coerced `.symm`). Weight-cast proofs in statements:
`(show n + (-n + n) = n by omega)`.

## 5. Compile-time fixes (the only two error classes; everything else first-try)

1. **`induction` after `obtain … rfl` pollutes IHs.** The spent hypotheses
   (`hw ht hs` after the three destructurings) mention the induction variable,
   so `induction u using TensorProduct.induction_on` reverts them into the
   motive and the IHs acquire spurious premises (`Submodule.add_mem _ h₁ h₂`
   then fails with "application type mismatch"). Fix: `clear hw ht hs`
   (resp. `clear hs' ht'`) immediately before every such `induction`. This is
   a NEW repo gotcha — none of the prior files inducted after destructuring.
2. **`(e : _ →ₗ[ℂ] _)` coercions die inside `have`-statements and
   `le_iSup₂ (f := …)` lambdas** — the elaborator can't resolve the codomain
   metavariable without an ambient expected type (symptom: "expected
   `→ₗ[ℂ] ?m.1155`", plus a `le_iSup₂ … rfl` type mismatch whose defeq check
   *timed out at pretty-printing*). Fix: write `.toLinearMap` in every
   standalone statement/f-lambda (Tensor.lean's `conj_symm` already did this);
   the underscore-coercion form is safe only in top-level theorem statements
   where `≤`'s other side pins the types. `LinearEquiv.coe_coe` in the simp
   sets bridges `⇑(e.toLinearMap)` to `⇑e` (the coercion IS `toLinearMap`, so
   the simp pattern matches — Rigidity `hkey` precedent).

## 6. Deviations from the brief / descoped

* No piece-level equality lemmas, no flat-triple-sup regrouping (§1): the
  brief's route 2 "hard core" dissolved under the `≤`-only design. Strictness
  consumers should compose `map_H_eq` with `assocHom_bijective` etc.
* `HodgeHom.castWeight` and `HodgeHom.tensorHom` added (not in the brief's
  target list but required for target 3; they are also fields of any future
  `MonoidalCategoryStruct`).
* **Target 4 (stretch) descoped.** Note: `MonoidalCategory (HodgeStructCat n)`
  is only sensible at `n = 0` (weights add under `⊗`; the category at fixed
  `n ≠ 0` is not closed under tensor). At `n = 0` everything needed is now on
  the shelf: `tensorObj X Y := of _ ((X.str.tensor Y.str).weightCast
  (zero_add 0))`, `tensorHom`, `hodgeUnit`, and the three coherence isos
  (weight-cast to 0 via `castWeight`); pentagon/triangle discharge by
  `hom_ext` against Mathlib's linear-level proofs (grep
  `Mathlib\Algebra\Category\ModuleCat\Monoidal\Basic.lean` for the raw
  identities). Pure bookkeeping, but a nontrivial amount; do it as its own
  session. The graded/all-weights monoidal structure needs a total category
  first.

## 7. Verification status

* `lake build HodgePilot.Monoidal` green (8570 jobs). No file other than
  `HodgePilot/Monoidal.lean` touched; integration (Tier4 audit lines +
  `HodgePilot.lean` import) left downstream, per contract.
* All 21 new declarations checked via a scratch `#print axioms` run: exactly
  `[propext, Classical.choice, Quot.sound]` each.

## 8. Notes for the next session

* **`clear` before `induction` after destructuring** (§5.1) — this will bite
  every future elementwise-chase proof; add it to the reflexes.
* **`.toLinearMap`, not `( : _ →ₗ[ℂ] _)`, in `have`s and `f :=` lambdas**
  (§5.2).
* The `Submodule.comap`-transposition (§3) is THE device for pushing a
  membership goal through a nested sup: bound the sup by
  `comap (linear map in the remaining slots)` and `iSup₂_le`.
* `weightCast`/`tensor`/`castWeight` compose definitionally — build composite
  morphisms freely; the unifier handles the weight bookkeeping (§4). Do not
  introduce `Eq.rec`-based casts.
* Braiding (parallel session) + this file together give all the coherence
  morphisms of a symmetric rigid tensor structure; the natural next theorem is
  the weight-0 `MonoidalCategory` instance (§6), then `RigidCategory`-style
  duality data with the zigzags already in `HodgeHom` form.
