# Design memo: `HodgePilot/Braiding.lean` — the braiding/symmetry layer

Targets (task brief, priority order): (1) pointwise commutation lemma,
(2) piece-level swap, (3) braiding `HodgeHom` + iso in `HodgeStructCat`,
(4) involutivity, (5, stretch) hexagon at the linear level. **All five
shipped green** — `lake build HodgePilot.Braiding` succeeded on the **first
attempt** (8570 jobs, zero fix iterations); all 13 new declarations audit to
exactly `[propext, Classical.choice, Quot.sound]`. Every Mathlib name was
grep-verified against the pinned checkout at
`hodge_pilot\.lake\packages\mathlib`. This file does NOT import or touch
`Monoidal.lean` (parallel agent's territory).

## 0. What shipped, at a glance

`HodgePilot/Braiding.lean` (imports `HodgePilot.Rigidity` only), five sections:

1. `Pointwise`: `baseChange_comm_tensorEquiv` —
   `(comm ℚ V W).toLinearMap.baseChange ℂ (tensorEquiv V W (x ⊗ₜ[ℂ] y)) =
   tensorEquiv W V (y ⊗ₜ[ℂ] x)`. No finiteness assumptions needed.
2. `WeightCast`: `QHodgeStructure.weightCast_weightCast` (casts collapse,
   `rfl`), `QHodgeStructure.weightCast_rfl` (`rfl`), `HodgeHom.weightCast`
   (transport a morphism along a weight equality; fields unchanged) +
   `weightCast_toLinearMap` (`rfl`, `@[simp]`).
3. `Braiding`: `map_baseChange_comm_summand` (per-summand span chase),
   `map_baseChange_comm_tensorPiece` (**onto**, an equality of submodules),
   `QHodgeStructure.braidHom : HodgeHom ((h.tensor k).weightCast (add_comm n m))
   (k.tensor h)` with `toLinearMap := (TensorProduct.comm ℚ V W).toLinearMap`,
   `braidHom_toLinearMap` (`rfl`, `@[simp]`), `braidHom_bijective`,
   `braidHom_comp_braidHom` (linear involutivity), `braidHom_braidHom`
   (`HodgeHom`-level involutivity).
4. `BraidIso` (universe-`u` section): `QHodgeStructure.braidIso :
   HodgeStructCat.of (V ⊗[ℚ] W) ((h.tensor k).weightCast (add_comm n m)) ≅
   HodgeStructCat.of (W ⊗[ℚ] V) (k.tensor h)`, and `braidIso_inv :
   (h.braidIso k).inv = (k.braidHom h).weightCast (add_comm n m)`.
5. `Hexagon`: `braidHom_hexagon` — the hexagon identity for the underlying
   maps of three braidings, proof term `TensorProduct.ext_threefold
   fun _ _ _ => rfl` (yes, literally `rfl` per generator).

## 1. Weight bookkeeping: proof irrelevance does ALL the work

The load-bearing design decision. `HodgeHom` types both endpoints at the same
literal weight, and the two braidings live at different literals (`m + n` vs
`n + m`), so their composite needs a cast. Key facts, all definitional:

* `QHodgeStructure.weightCast` only rewrites the `supported` proof — a `Prop`
  field. By definitional proof irrelevance + structure eta,
  `(h.weightCast e).weightCast e' ≡ h.weightCast (e.trans e') ≡ h` (when the
  endpoints match) are all `rfl`.
* Hence `HodgeHom.weightCast` (same `toLinearMap`, same `maps_pieces` — they
  typecheck unchanged because `(hV.weightCast e).H` is *syntactically* `hV.H`
  after projection reduction).
* Hence the involutivity composite
  `HodgeHom.comp ((k.braidHom h).weightCast (add_comm n m)) (h.braidHom k)`
  **typechecks as written**: the middle objects `k.tensor h` and
  `((k.tensor h).weightCast (add_comm m n)).weightCast (add_comm n m)` unify
  definitionally. No `Eq.rec`, no `cast`, no HEq anywhere in the file.

Which side gets the cast: `braidHom h k` casts its *source*
(`(h.tensor k).weightCast (add_comm n m)`), so its target `k.tensor h` is
bare. This makes `braidHom h k` and `braidIso h k` live at literal weight
`m + n`, and the involutivity statement lives at `m + n` too (the recast
`(k.braidHom h).weightCast (add_comm n m)` brings the reverse braiding from
`n + m` down to `m + n`). One theorem suffices: the other composite is the
same theorem with `(h, k)` instantiated as `(k, h)`.

## 2. Pointwise lemma (target 1): mind the scalar swap

`tensorEquiv V W ((c ⊗ₜ v) ⊗ₜ (d ⊗ₜ w)) = (d * c) ⊗ₜ (v ⊗ w)` but the swapped
route gives `(c * d) ⊗ₜ (w ⊗ v)`, so the `tmul`/`tmul` core of the double
`TensorProduct.induction_on` ends with an explicit `rw [mul_comm d c]` after
`simp only [tensorEquiv_tmul, LinearMap.baseChange_tmul, LinearEquiv.coe_coe,
TensorProduct.comm_tmul]`. Everything else is the `sigmaQR_tensorEquiv`
skeleton verbatim (zero cases by `simp only [zero_tmul, tmul_zero, map_zero]`,
add cases by `rw [add_tmul/tmul_add, map_add ×3, IH, IH]`).

## 3. Piece-level swap (target 2): `Set.image2_swap` is the pivot

`map_baseChange_comm_summand` is `map_sigma_summand` minus the conjugation
complications: `range_mapIncl` → `map₂_eq_span_image2` →
`simp only [Submodule.map_span]` → `congr 1` →
`simp only [Set.image_image2]` → **`rw [Set.image2_swap]`**
(`Data/Set/NAry.lean:86` — this is what implements the factor swap at the set
level; it rewrites the LHS `image2` to run over the swapped sets) →
`Set.image2_congr` → `simp only [TensorProduct.mk_apply, LinearEquiv.coe_coe]`
→ the pointwise lemma. Note the binder order after the swap: the congr
variables are `(a : ℂ⊗W-side) (b : ℂ⊗V-side)` and the closing term is
`baseChange_comm_tensorEquiv V W b a` (arguments reversed).

The sup reindex (`map_baseChange_comm_tensorPiece`) is the
Filtration/tensorPiece_conj_symm pattern with the involution
`x = (ab, cd) ↦ (cd, ab)`: after
`simp_rw [Submodule.map_iSup, map_baseChange_comm_summand]`, both
`le_antisymm` directions use witness `(x.2, x.1)` and the predicate transports
by a bare `rw [add_comm]; exact hx` (`ℤ × ℤ` is an `AddCommGroup`; no
component surgery/omega needed, unlike the conjugation swap). As always:
explicit `(f := fun y (_ : y.1 + y.2 = pq) => …)` in `le_iSup₂`, with the
body written using `.toLinearMap` (unifies fine against the goal's coercion
form). `Prod` eta makes the witness summand match definitionally.

## 4. Involutivity (target 4): Mathlib already has the linear level

**Grep found more than the brief hoped for** (`TensorProduct/Basic.lean:265ff`):
`comm_symm : (comm R M N).symm = comm R N M` is **`rfl`** in this pin, and
`comm_comp_comm : (comm R N M).toLinearMap ∘ₗ (comm R M N).toLinearMap = .id`
exists outright (also `comm_trans_comm`, `comm_comm`). Note `R M N` are
**explicit** there (section `variable (R M N)`), so cite it as
`TensorProduct.comm_comp_comm ℚ V W`.

Consequences:
* `braidHom_comp_braidHom` is a one-term restatement.
* `braidHom_braidHom` (`HodgeHom` level) is
  `HodgeStructCat.hodgeHom_ext` + the same term — the goal after ext is
  defeq to Mathlib's statement through `comp_toLinearMap`/`weightCast_toLinearMap`
  (both `rfl`).
* `braidIso_inv` is `HodgeStructCat.hodgeHom_ext rfl` — because `comm_symm`
  is `rfl`, the inverse produced by `HodgeHom.inverse (comm ℚ V W) rfl` has
  underlying map definitionally equal to `(comm ℚ W V).toLinearMap`.
* `HodgeHom.inverse`'s hypothesis `(e : _ →ₗ[ℚ] _) = f.toLinearMap`
  is discharged by `rfl`: the `LinearEquiv → LinearMap` coercion is
  `toLinearMap`-defeq (`LinearEquiv.toLinearMap_eq_coe` is `rfl` in
  `Algebra/Module/Equiv/Defs.lean:173`).

## 5. Hexagon (target 5): free by `rfl`

`braidHom_hexagon` states, for structures `f, h, k` on `U, V, W`:
`assoc_{V,W,U} ∘ braid_{U, V⊗W} ∘ assoc_{U,V,W} =
(1_V ⊗ braid_{U,W}) ∘ assoc_{V,U,W} ∘ (braid_{U,V} ⊗ 1_W)` for the underlying
linear maps (`lTensor`/`rTensor` for the whiskerings). Proof:
`TensorProduct.ext_threefold fun _ _ _ => rfl` — `assoc_tmul`, `comm_tmul`,
`map_tmul` are all `rfl` in this pin, so both composites reduce on generators.
It is stated with `(f.braidHom (h.tensor k)).toLinearMap` etc. (not bare
`comm`) so it reads as a fact about the Hodge braidings, mirroring the
`evalHom_assoc_coevalHom` precedent. Categorical hexagon (associator
`HodgeHom`s) deliberately NOT built — that composes with `Monoidal.lean`
(the other agent's file) later.

## 6. Deviations from the brief

* None in substance; nothing descoped. All five targets shipped, target 4 at
  both linear and `HodgeHom` levels plus the categorical `braidIso_inv`.
* The brief's suggested helper `weightCast_trans` shipped as the `@[simp]`
  pair `weightCast_weightCast`/`weightCast_rfl` — but note they were not even
  *needed* as rewrites (defeq did everything); they exist as documentation
  and for future `simp` users.
* `Set.image2_swap` was not in any prior memo's verified-API table; added by
  grep (`Data/Set/NAry.lean:86`).

## 7. Verification status

* `lake build HodgePilot.Braiding` green, first attempt, 8570 jobs, no lock
  contention observed with the parallel agent.
* Axiom audit run out-of-repo (scratchpad file + `lake env lean`): all 13
  declarations exactly `[propext, Classical.choice, Quot.sound]`.
* NOT done here (per hard rules): no edits to `Tier4.lean` / `HodgePilot.lean`
  — the 13 `#print axioms` lines and the `import HodgePilot.Braiding` line are
  in the session report for Fable to add; no commit, no push.

## 8. Notes for the next session

* **Proof irrelevance is the weight-cast strategy.** Any future cross-weight
  composite (e.g. monoidal coherence across `weightCast`s, associator ∘ braid
  composites for a `BraidedCategory`-style bundle): do NOT reach for `Eq.rec`
  or object-level casts — compose directly and let defeq collapse the
  `weightCast` stacks; state equalities through `hodgeHom_ext` + `rfl`-defeq
  underlying maps. `HodgeHom.weightCast` is the only transport you need.
* **`comm_symm` is `rfl` in this pin** (so `(comm ℚ V W).symm` and
  `comm ℚ W V` are interchangeable definitionally); `comm_comp_comm` /
  `comm_trans_comm` / `comm_comm` all exist — don't reprove involutivity.
  `comm_comp_comm` takes R M N **explicitly**.
* The braiding + `Monoidal.lean`'s associators/unitors are now the full input
  for a symmetric-monoidal bundling of `HodgeStructCat`; the hexagon and the
  zigzags are already available at the linear level, and `map_H_eq`-style
  strictness means the coherence `maps_pieces` obligations should all be
  equalities transported through the three pointwise `baseChange_*_tensorEquiv`
  lemmas (contraction, conjugation, commutation — a pattern worth abstracting
  if a fourth appears).
