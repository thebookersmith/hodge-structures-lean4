# Design memo — `HodgePilot/Abelian.lean`: the abelian layer

**Date:** 2026-07-07 (night session, seventh module).
**Status:** green, zero sorries, 39 public declarations.
**File:** `HodgePilot/Abelian.lean` (imports `HodgePilot.Rigidity`).
**Scope delivered:** all four priority items — (1) the strictness theorem,
(2) kernel Hodge structure, (3) cokernel Hodge structure, (4) image + coimage
Hodge structures and the coimage→image comparison as a bijective `HodgeHom`
(the abelian-category axiom, at the linear level).

---

## 1. What this module is

The category of pure ℚ-Hodge structures of weight `n` is abelian, and —
crucially, this is the theorem people actually cite — every morphism is
**strict**: the image of each Hodge piece is exactly the part of the target
piece that the map can reach at all,

```
f_ℂ(H^{p,q}(V)) = range f_ℂ ⊓ H^{p,q}(W).
```

This file proves strictness and then cashes it in four times: kernels,
cokernels, images and coimages of `HodgeHom`s all carry induced pure Hodge
structures of the same weight, and coimage→image is a bijective morphism.
Together with `Monoidal.lean`/`Braiding.lean` this closes the last
*mathematical* gap in the "neutral Tannakian category" claim — what remains
is categorical packaging (a bundled `Abelian (HodgeStructCat …)` instance),
which is bookkeeping, not mathematics (see §6).

## 2. The one lemma everything hangs on

`HodgeHom.baseChange_proj_comm`: a morphism of Hodge structures commutes with
the `(p,q)`-projections of the two internal decompositions,

```
π_W^{pq} ∘ f_ℂ = f_ℂ ∘ π_V^{pq}    (stated at the level of ambient coercions).
```

Proof shape (pure `Rigidity.lean` technology, no new machinery):
decompose `u = Σ_ab π_V^{ab} u` by `DirectSum.IsInternal.sum_coe_proj` over
the finite support of the source decomposition
(`WellFoundedGT.finite_ne_bot_of_iSupIndep`); `maps_pieces` puts each image
term in `H^{ab}(W)`; then `proj_of_mem` / `proj_of_mem_ne` collapse
`π_W^{pq}` of the image sum to the single `pq`-term. An off-support `pq`
needs its own branch (`H^{pq}(V) = ⊥` forces both sides to `0`).

Strictness (`HodgeHom.map_H_eq_range_inf`) is then five lines: `⊆` is
`le_inf` of `map_le_range` and `maps_pieces`; for `⊇`, write `w = f_ℂ u` with
`w ∈ H^{p,q}(W)`, and observe `w = π_W^{pq} w = f_ℂ (π_V^{pq} u)`, exhibiting
a preimage *inside* `H^{p,q}(V)`.

Design point: this **generalizes** `HodgeHom.map_H_eq` (Rigidity), which got
piece-surjectivity only for bijective `f` via the modular-lattice sandwich.
The projection route needs no bijectivity anywhere — the sandwich lemma is
now only needed where it was already used.

## 3. The invariance dividend (kernel/cokernel/image/coimage for free)

The commuting lemma immediately yields two invariance facts:

* `ker f_ℂ` is invariant under the source projections
  (`HodgeHom.proj_mem_ker_baseChange`): `f_ℂ x = 0 ⇒ f_ℂ(π^{pq} x) = π^{pq}(f_ℂ x) = 0`;
* `range f_ℂ` is invariant under the target projections
  (`HodgeHom.proj_mem_range_baseChange`): `π^{pq}(f_ℂ u) = f_ℂ(π^{pq} u)`.

So the four sub/quotient structures are all instances of exactly **two new
general lemmas** about internal direct sums (both upstream candidates,
stated for arbitrary rings and index types, `_root_` namespace):

* `DirectSum.IsInternal.comap_of_injective` — an internal decomposition
  `A : ι → Submodule R M` **pulls back** along an injective `j : M' →ₗ[R] M`
  whose range is projection-invariant, to the internal family
  `fun i => (A i).comap j`. (Needs `{i | A i ≠ ⊥}.Finite` for the
  sum-of-projections argument; free in our setting.) Independence: the biSup
  of comaps lands in the comap of the biSup, then independence upstairs plus
  injectivity. Top: decompose `j x`, use invariance to choose preimages of
  the components, and cancel `j`.
* `DirectSum.IsInternal.map_of_surjective` — an internal decomposition
  **pushes forward** along a surjective `π : M →ₗ[R] M''` whose kernel is
  projection-invariant, to `fun i => (A i).map π`. (No finiteness needed.)
  Independence is the interesting half: given `π a = π b` with `a ∈ A i`,
  `b ∈ ⨆_{k≠i} A k`, note `⨆_{k≠i} A k ≤ ker (proj i)` (the same
  `iSup₂_le … proj_of_mem_ne` pattern as Rigidity's annihilator arguments),
  so `π a = π (π^i(a−b)) ∈ π(ker π) = 0` by invariance. Top is
  `map_iSup` + surjectivity, one `calc`.

Note the shape: "sub-Hodge-structure of proj-invariant subspace" and
"quotient Hodge structure by proj-invariant subspace" are the honest
mathematical content; kernel/image (resp. cokernel/coimage) differ only in
*which* invariant subspace and *which* exactness lemma identifies it.

## 4. Base change of kernels and quotients (the Mathlib interface)

The ℚ-spaces underlying the four constructions are `↥(ker f)`,
`W ⧸ range f`, `↥(range f)`, `V ⧸ ker f`; their complexifications are wired
to subspaces/quotients of `ℂ ⊗ V`, `ℂ ⊗ W` by four bridge lemmas:

* `subtype_baseChange_injective` — `p.subtype.baseChange ℂ` is injective.
  Flatness of `ℂ/ℚ`: `Module.Flat.lTensor_preserves_injective_linearMap`
  after `rw [LinearMap.baseChange_eq_ltensor]`. **The instance
  `Module.Flat ℚ ℂ` is found by search** (`Module.Free.of_divisionRing` →
  `Module.Flat.of_free`) — no manual `haveI`.
* `ker_baseChange_eq_range` — `ker (g_ℂ) = range ((ker g).subtype.baseChange ℂ)`.
  This is `Module.Flat.lTensor_exact ℂ (LinearMap.exact_subtype_ker_map g)`
  read through `LinearMap.exact_iff`. Mathlib has no off-the-shelf
  `ker_baseChange`; this two-line derivation is the pinned-version-proof
  pattern (precedent: `Mathlib/Algebra/Module/FinitePresentation.lean`).
* `ker_mkQ_baseChange` / `ker_mkQ_baseChange_subtype` —
  `ker ((range g).mkQ.baseChange ℂ) = range g_ℂ`, and for arbitrary `p`,
  `ker (p.mkQ.baseChange ℂ) = range (p.subtype.baseChange ℂ)`. **Right
  exactness only** (`_root_.lTensor_exact` + `exact_map_mkQ_range` /
  `exact_subtype_mkQ` + `mkQ_surjective`); no flatness enters.
* `range_subtype_baseChange` — `range ((range g).subtype.baseChange ℂ) = range g_ℂ`,
  via `g = subtype ∘ rangeRestrict` (which is `LinearMap.ext fun _ => rfl`),
  `baseChange_comp`, and `range_comp_of_range_eq_top` with surjectivity of
  the base-changed `rangeRestrict`.

`Function.Exact`/`Injective`/`Surjective` statements written with
`baseChange` unify **definitionally** with the `lTensor` lemmas — state what
you need in `baseChange` form and `exact` the `lTensor` fact.

## 5. σ-naturality and conj_symm

`sigmaQR` is `TensorProduct.map conjQ id`, a ℚ-linear map — so for any
ℚ-linear `g`, `σ_W ∘ g_ℂ = g_ℂ ∘ σ_V` (`sigmaQR_baseChange`,
`sigmaQ_baseChange`) is a three-case `TensorProduct.induction_on`. This did
not previously exist in the repo (Dual/Tensor prove σ-naturality only for
their specific equivalences).

`conj_symm` for all four structures reduces to two submodule-level swap
lemmas, proved elementwise with the involution `sigmaQ_sigmaQ`:

* `map_sigmaQ_comap_baseChange` : `σ(comap g_ℂ A) = comap g_ℂ (σ A)`
* `map_sigmaQ_map_baseChange`   : `σ(map g_ℂ A) = map g_ℂ (σ A)`

Each `conj_symm` field is then literally
`rw [swap lemma, hV.conj_symm p q]`. No injectivity or surjectivity of `g`
is needed in either swap lemma.

## 6. The coimage–image comparison, and what "abelian" still needs

`HodgeHom.coimageToImageLinear := (ker f).liftQ f.rangeRestrict …` descends
the corestriction to the quotient. It is a `HodgeHom f.coimage f.image`
(`maps_pieces` is elementwise: the base-changed
`subtype ∘ comparison ∘ mkQ = f` identity, `subtype_coimageToImage_apply`,
plus `f.maps_pieces`), and it is **bijective**
(`ker_liftQ_eq_bot` + `range_liftQ` + `range_rangeRestrict`). By
`HodgeHom.map_H_eq` (Rigidity), a bijective `HodgeHom` maps pieces onto
pieces, so the comparison is an isomorphism of Hodge structures in every
useful sense.

Deliberately **not** done here (candidates for a bookkeeping session, same
verdict as the `MonoidalCategory` instance in the monoidal memo):

* a bundled `CategoryTheory.Abelian (HodgeStructCat …)` instance — needs
  `HodgeStructCat`-level (co)kernel objects, zero morphisms, biproducts, and
  the `IsIso` packaging of the comparison; all plumbing over the content
  proved here (kernel/cokernel objects exist as `QHodgeStructure`s, the
  canonical morphisms exist, the comparison is bijective);
* universal properties (lift/desc through kernels and cokernels as
  `HodgeHom`s) — straightforward from `liftQ`/`codRestrict` plus the same
  elementwise pattern, but cut for scope;
* strictness restated for the Hodge filtration `F^p` (Deligne's usual
  formulation) — follows from the piece version plus `Filtration.lean`, a
  natural first lemma for the next session.

## 7. Public claim calibration

Say: "every morphism of pure ℚ-Hodge structures is strict, and kernels,
cokernels, images and coimages carry induced pure Hodge structures, with the
coimage→image comparison a bijective morphism — the content of abelianness,
formalized." Do **not** claim "the category is abelian in Lean" until the
bundled instance exists; the honest phrase is "abelian layer" or
"abelianness data".

## 8. Gotchas discovered (ledger candidates)

1. **`Submodule.liftQ_mkQ` arity**: the submodule `p` *and* the
   `h : p ≤ ker f` argument are explicit — `Submodule.liftQ_mkQ _ _`
   under-applies (error: "has type ∀ (h : …)"). Pass the same proof term
   used in the `liftQ` definition; proof irrelevance keeps everything defeq.
2. **`h ▸ hab` under binders**: transporting a `Finset` membership along an
   index equality inside a lambda (`fun h => hpq (h ▸ hab)`) fails to
   elaborate (result-type metavariables). Use `fun h => hpq (by rwa [h] at hab)`.
3. **`baseChange` vs `lTensor` are interchangeable at the `⇑`-level**:
   `Function.Exact`/`Injective`/`Surjective` goals stated with `baseChange`
   accept `lTensor` lemmas by `exact` (defeq); for `rw`-style access use
   `LinearMap.baseChange_eq_ltensor` (already in the ledger for
   surjectivity; it works identically for injectivity).
4. **`Module.Flat ℚ ℂ` is instance-derivable** — do not hand-construct.
5. **Do not `rw [← hcomp]` when `hcomp : bigger.comp smaller = g`** to
   introduce a factorization: it rewrites *every* `g`, including occurrences
   inside `range g`/`ker g` in the same statement. Use `calc` and rewrite
   the composite side instead.
6. **Structure-instance field goals beta-reduce**: in a
   `QHodgeStructure … where H pq := …` definition, the `supported`/
   `isInternal`/`conj_symm` goals present `H (p,q)` already unfolded, so
   plain `rw` with submodule-level lemmas matches without `show`
   (held for all six structure instances in this file, first try).
7. `Submodule.disjoint_def`, `Submodule.mem_iSup_of_mem`,
   `Submodule.injective_subtype`, `LinearMap.exact_map_mkQ_range`,
   `LinearMap.exact_subtype_mkQ`, `LinearMap.exact_subtype_ker_map`,
   `LinearMap.surjective_rangeRestrict`, `LinearMap.ker_rangeRestrict`,
   `Submodule.ker_liftQ_eq_bot`, `Submodule.range_liftQ` — all exist under
   exactly these names in the pinned Mathlib (grep-verified).

## 9. Upstream candidates from this module

* `DirectSum.IsInternal.comap_of_injective`,
  `DirectSum.IsInternal.map_of_surjective` (with `IsInternal.proj` /
  `sum_coe_proj` from Rigidity as prerequisites) — small, self-contained,
  human-defensible; natural companions to the already-listed proj lemmas.
* `ker_baseChange_eq_range` / `ker_mkQ_baseChange_subtype` in the general
  `[Module.Flat R A]` setting — Mathlib visibly lacks a named
  `LinearMap.ker_baseChange`; the FinitePresentation file re-derives it
  inline exactly as we do.

## 10. Pipeline note

Seventh module through the memo-first factory; this one was written directly
by the Fable agent (grep-verify-every-name discipline, three build cycles:
one `▸`-elaboration fix, one lint fix, one `liftQ_mkQ`-arity fix — zero
mathematical reworks). The strictness→invariance→two-general-lemmas
factorization was decided before any Lean was written and survived contact
with the compiler unchanged.
