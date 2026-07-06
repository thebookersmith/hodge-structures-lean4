# Design memo: `HodgePilot/Dual.lean` — dual of a pure Hodge structure + internal Hom

Target 1: `QHodgeStructure.dual : QHodgeStructure n V → QHodgeStructure (-n) (Module.Dual ℚ V)`
(classical content `H^{p,q}(V*) ≅ (H^{-p,-q}(V))*`).
Target 2: `QHodgeStructure.hom : QHodgeStructure n V → QHodgeStructure m W →
QHodgeStructure (m - n) (Module.Dual ℚ V ⊗[ℚ] W)`, as the weight-cast of
`h.dual.tensor k`. This completes the Tannakian package (tensor + dual + Hom).

This memo records the design **as actually shipped and compiled green**
(first-attempt compile, zero errors; one lint warning fixed). Every Mathlib
name below was grep-verified against the pinned checkout at
`hodge_pilot\.lake\packages\mathlib` before use.

## 0. What shipped, at a glance

File `HodgePilot/Dual.lean` (imports `HodgePilot.Tensor`), four sections:

1. `SigmaDual` (no finiteness): `sigmaDualFun`, `sigmaDual` (the semilinear
   conjugation `φ ↦ conj ∘ φ ∘ σ` on `Module.Dual ℂ (ℂ ⊗[ℚ] V)`),
   `sigmaDual_sigmaDual` (involution), `map_sigmaDual_dualAnnihilator`
   (`(ann S).map σ* = ann (S.map σ)`).
2. `Bridge` (`[Module.Finite ℚ V]`): `dualEquiv : ℂ ⊗[ℚ] V* ≃ₗ[ℂ] (ℂ ⊗[ℚ] V)*`,
   `dualEquiv_tmul`, `sigmaQR_dualEquiv` (pointwise σ-compatibility),
   `dualEquiv_symm_sigmaDual`, `map_sigmaQ_map_dualEquiv_symm` (submodule level).
3. `DualPieces`: `otherPieces`, `dualPieceAux`, `dualPiece`, independence +
   spanning + internality, `dualPiece_supported`, `dualPiece_conj_symm`,
   `QHodgeStructure.dual`.
4. `Hom`: `QHodgeStructure.weightCast`, `QHodgeStructure.hom`.

## 1. The bridge: Mathlib already has it

**Decision: do NOT build the base-change-of-dual equivalence by hand.**
`Mathlib/LinearAlgebra/Dual/BaseChange.lean` has

| Name | Signature (abridged) | Location |
|---|---|---|
| `IsBaseChange.toDualBaseChange` | `[Free R V] [Module.Finite R V] (ibc : IsBaseChange A j) : A ⊗[R] Dual R V ≃ₗ[A] Dual A W` | `Dual/BaseChange.lean:111` |
| `IsBaseChange.toDualBaseChange_tmul` | `(ibc.toDualBaseChange (a ⊗ₜ f)) (j v) = a * algebraMap R A (f v)` | `:132` |
| `TensorProduct.isBaseChange` | `IsBaseChange S (TensorProduct.mk R S M 1)` — explicit args `(R M S)` | `RingTheory/IsTensorProduct.lean:388` |

so `dualEquiv V := (TensorProduct.isBaseChange ℚ V ℂ).toDualBaseChange`.
The `dualDistrib`/`dualDistribEquivOfBasis` route (`Dual/Lemmas.lean:1093-1193`)
was NOT needed. Instances: `Module.Free ℚ V` is automatic
(`Module.Free.of_divisionRing`, `Basis/VectorSpace.lean:154`, priority 100).

Evaluation lemma (proved, `@[simp]`):
`dualEquiv V (c ⊗ₜ f) (d ⊗ₜ v) = d * c * (f v : ℂ)`. Proof: write
`d ⊗ₜ v = d • (1 ⊗ₜ v)` (`TensorProduct.smul_tmul'` + `mul_one`), apply
`toDualBaseChange_tmul` **by term-mode type ascription** (the statement is
about `toDualBaseChange (c ⊗ₜ f) (mk ℚ ℂ V 1 v)`; ascribing the `dualEquiv`/
`1 ⊗ₜ v` form works by defeq — an `rw` would NOT match syntactically), then
`eq_ratCast (algebraMap ℚ ℂ) (f v)` (`Data/Rat/Cast/Defs.lean:220`) to
normalize `algebraMap ℚ ℂ` to `Rat.cast`, and `ring`.

## 2. The pieces: annihilators, transported

```
otherPieces h x₀ := ⨆ (ab) (_ : ab ≠ x₀), h.H ab
dualPieceAux h pq := (otherPieces h (-pq.1, -pq.2)).dualAnnihilator   -- in Dual ℂ (ℂ ⊗ V)
dualPiece h pq := (dualPieceAux h pq).map ((dualEquiv V).symm : _ →ₗ[ℂ] _)
```

`dualPiece` is written so that `DirectSum.IsInternal.mapEquiv (dualEquiv V).symm`
(from `Tensor.lean`) produces it **syntactically** — same trick as
`tensorPiece`/`regroup`.

**Prod-projection gotcha (real, hit during design):** instantiating a
def-lemma `dualPieceAux h pq = ...(-pq.1, -pq.2)...` at `pq := (p, q)` leaves
unreduced literal projections `(p, q).1` in the goal, which later `rw`s will
not match. Fix: provide **both** `dualPieceAux_def` (general `pq`, for goals
where `pq` is a variable) and `dualPieceAux_pair : dualPieceAux h (p, q) =
(otherPieces h (-p, -q)).dualAnnihilator := rfl` (components pre-reduced, for
goals at literal pairs). Same reason `map_sigmaQ_otherPieces` is stated with
explicit components `(a, b)`/`(b, a)`, not with `x₀`/`(x₀.2, x₀.1)`.

## 3. Internality: the lattice route (chosen), not collectedBasis

`isInternal_dualPieceAux` = `isInternal_submodule_of_iSupIndep_of_iSup_eq_top`
on two separate proofs. **No projections, no bases, no DFinsupp** — pure
annihilator lattice algebra. The Galois-connection API used
(all `LinearAlgebra/Dual/Defs.lean` unless noted):

| Name | Statement | Line |
|---|---|---|
| `Submodule.mem_dualAnnihilator` | `φ ∈ ann W ↔ ∀ w ∈ W, φ w = 0` | :341 |
| `Submodule.dualAnnihilator_bot` | `ann ⊥ = ⊤` | :389 |
| `Submodule.dualAnnihilator_top` | `ann ⊤ = ⊥` | :393 |
| `Submodule.dualAnnihilator_anti` | antitone | :401 |
| `Submodule.dualAnnihilator_sup_eq` | `ann (U ⊔ V) = ann U ⊓ ann V` | :426 |
| `Subspace.dualAnnihilator_inf_eq` | `ann (W ⊓ W') = ann W ⊔ ann W'` — **any** vector space over a field, no finite-dimension hypothesis | `Lemmas.lean:862` |
| `Subspace.dualAnnihilator_iInf_eq` | `[Finite ι]` version (exists at `Lemmas.lean:885` but NOT used — see below) | |

**Independence** (element-free): for `pq ≠ pq₀`, `dualPieceAux h pq ≤
ann (h.H (-pq₀))` by `dualAnnihilator_anti` (the missing piece of `pq` differs
from `-pq₀`, negation injectivity by `Prod.mk.injEq` + `omega`). Then
`ann (otherPieces (-pq₀)) ⊓ ann (H (-pq₀)) = ann (otherPieces ⊔ H) = ann ⊤ = ⊥`
via `otherPieces_sup_eq_top` (case split on `ab = x₀` against
`h.isInternal.submodule_iSup_eq_top`).

**Spanning** (the finite-support argument): with
`hfin : {ab | h.H ab ≠ ⊥}.Finite` from
`WellFoundedGT.finite_ne_bot_of_iSupIndep` (Opposed.lean precedent),

1. `biInf_otherPieces_le : (⨅ x₀ ∈ s, otherPieces h x₀) ≤ ⨆ (ab) (_ : ab ∉ s), h.H ab`
   for every `Finset s`, by `Finset.induction_on` (case names `empty`,
   `insert a s ha ih` — binders are explicit, no `@` needed); the insert step
   is `Finset.iInf_insert` + `inf_le_inf_left _ ih` + the repo lemma
   `biSup_inf_biSup_le_of_iSupIndep` (Internal.lean). NB: `rw [otherPieces_def]`
   before applying the repo lemma — higher-order unification will not see the
   `⨆` pattern through the `otherPieces` def.
2. Hence `⨅ x₀ ∈ hfin.toFinset, otherPieces h x₀ = ⊥` (pieces outside the
   support are `⊥`; `of_not_not` + `Set.Finite.mem_toFinset`).
3. `hdistrib : ann (⨅ x₀ ∈ s, ...) = ⨆ x₀ ∈ s, ann (...)` by a SECOND
   `Finset.induction_on` using only the **pairwise**
   `Subspace.dualAnnihilator_inf_eq` + `Finset.iInf_insert`/`Finset.iSup_insert`
   (`Order/CompleteLattice/Finset.lean:146`, `iInf` via `@[to_dual]`).
   **Deviation from the brief's sketch:** this avoids
   `Subspace.dualAnnihilator_iInf_eq` entirely and with it the
   `iInf_subtype'`/`iSup_subtype'` Finset-to-subtype reindexing — the manual
   induction is shorter and more robust. Empty cases proved explicitly with
   `le_iInf`/`iSup₂_le` + `absurd _ (Finset.notMem_empty _)`, not `simp`.
4. Chain: `⊤ = ann ⊥ = ann (⨅ ...) = ⨆_{x₀ ∈ supp} ann (otherPieces x₀) ≤
   ⨆ pq, dualPieceAux h pq`, the last step with witness `(-x₀.1, -x₀.2)` and
   `dualPieceAux_pair` + `neg_neg, neg_neg` (final `(x₀.1, x₀.2) = x₀` closes
   by definitional Prod eta).

Transport: `isInternal_dualPiece := (isInternal_dualPieceAux h).mapEquiv
(dualEquiv V).symm` — unifies with `dualPiece` by delta+eta, as designed.

## 4. Conjugation: `σ* = conj ∘ · ∘ σ`, three layers

Layer 1 (pointwise, `SigmaDual` section): `sigmaDual V` is a bare structure
instance (`toFun φ x := starRingEnd ℂ (φ (sigmaQR V x))`); semilinearity via
`sigmaQR_smul` (Tier5) + `starRingEnd_self_apply` (`Algebra/Star/Basic.lean:348`
— note `Complex.conj_conj` is only an **alias** of it, :364; use the real name).
Involution `sigmaDual_sigmaDual` from `sigmaQR_involutive`.

Layer 2 (annihilator): `map_sigmaDual_dualAnnihilator :
(ann S).map σ* = ann (S.map σ)`. Elementwise double inclusion; forward uses
`sigmaQR_involutive`, backward exhibits the preimage `σ* ψ` via the involution.
Then `map_sigmaDual_dualPieceAux` is a 4-rewrite chain through
`map_sigmaQ_otherPieces` (the `hswap` reindexing pattern of Filtration.lean,
conditions transported by `Prod.mk.injEq` + `Prod.ext`).

Layer 3 (bridge compatibility): `sigmaQR_dualEquiv :
dualEquiv (σ x) = σ* (dualEquiv x)` by double `TensorProduct.induction_on`
(outer on `x`, inner `LinearMap.ext` + induction on the evaluation point);
core case closes by `dualEquiv_tmul` twice + `map_mul` twice +
`starRingEnd_self_apply` + `map_ratCast` (`Data/Rat/Cast/Defs.lean:217` —
`conj` fixes rational casts; this is where rationality of `f v` enters, i.e.
the mathematical heart of `σ`-equivariance of the bridge). Inverted to
`dualEquiv_symm_sigmaDual` via `apply_symm_apply`/`symm_apply_apply`, then
`map_sigmaQ_map_dualEquiv_symm` at submodule level by `ext` + `rintro`
(membership chase; `exact` handles the LinearEquiv-coercion defeq).

`dualPiece_conj_symm` is then a 4-rewrite chain. `supported` is
`otherPieces_eq_top` (missing piece `⊥` ⇒ `otherPieces = ⊤` ⇒ `ann = ⊥`),
with `show -pq.1 + -pq.2 ≠ n` + `omega` for the weight transport.

## 5. Hom

```
QHodgeStructure.weightCast (h : QHodgeStructure n V) (e : n = n') : QHodgeStructure n' V
QHodgeStructure.hom h k := (h.dual.tensor k).weightCast (by omega)
```

`weightCast` re-packages the record field-by-field (only `supported` mentions
the weight; rewritten with `by rw [e]; exact hpq`) — **no `Eq.rec` in data**,
so downstream defeq is unharmed. `Module.Finite ℚ (Module.Dual ℚ V)` is found
automatically: `Module.dual_finite` (`Dual/Lemmas.lean:149`, needs
`[Projective ℚ V]` ← `Projective.of_free` ← `Free.of_divisionRing`). No new
instance was needed.

## 6. Deviations from the task brief

* Brief suggested `dualPiece` via annihilator internality "as a FINITE
  direct-sum-dual fact" OR collectedBasis. Shipped: the lattice route, with
  finiteness entering only through the two Finset inductions (§3). No
  `dualQuotEquivDualAnnihilator`, no Galois coinsertion machinery, no bases.
* `Subspace.dualAnnihilator_iInf_eq` (suggested) replaced by manual induction
  on the pairwise `dualAnnihilator_inf_eq` (§3.3) — avoids subtype reindexing.
* The brief's `weightCast : n = n' → QHodgeStructure n V → ...` argument order
  flipped to `(h) (e)` for dot-notation ergonomics; same content.
* Both targets shipped; nothing descoped.

## 7. Verification status

* `lake build` fully green (8582 jobs); the only `sorry` warnings are the
  pre-existing intentional ones in `Challenge.lean` (the pure-Mathlib
  challenge file — not part of HodgePilot).
* 19 `#print axioms` lines appended to `Tier4.lean` (sigmaDual through
  QHodgeStructure.hom): all report exactly
  `[propext, Classical.choice, Quot.sound]`.
* `HodgePilot.lean` imports `HodgePilot.Dual`.

## 8. Notes for the next session

* `IsBaseChange.toDualBaseChange` + `TensorProduct.isBaseChange` is THE way to
  base-change duals here; its `_tmul` lemma evaluates only at `j v = 1 ⊗ₜ v`,
  so always derive a two-sided `_tmul` simp lemma first (§1).
* When a def-lemma will be instantiated at literal pairs, state a `_pair`
  variant with the components explicit (§2) — unreduced `(p, q).1` projections
  are the file's main `rw`-mismatch hazard.
* `Subspace.dualAnnihilator_inf_eq` holds for ARBITRARY vector spaces over a
  field (quotient-duality proof) — no `FiniteDimensional` needed anywhere in
  this file beyond the finite support of the decomposition.
* Natural next steps: evaluation/coevaluation morphisms (`V* ⊗ V → 𝟙(0)` as a
  `HodgeHom` into the Tate structure), `dual` involutivity
  `h.dual.dual ≅ h`, and Tate twists `h(m) := h.tensor (tate m)` — all now
  expressible.
