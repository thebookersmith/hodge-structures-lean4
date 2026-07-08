# Design Memo: Algebraic de Rham Cohomology with Hodge Filtration (Summit-1 Block A4)

*2026-07-08. Memo-first recon agent (no shipped module). Repo `hodge_pilot` @ `e72bb71`,
Lean v4.31.0, pinned Mathlib in `.lake/packages/mathlib` (manifest `fabf563a`).
Every load-bearing claim below is grep-verified in the pin; the two risky
constructions are **elaboration-verified by scratch compiles** (`lake env lean`,
zero errors — full compiled sources in §5.2/§5.3).*

**Headline: the classical hard step — well-definedness of the exterior
differential — is DE-RISKED. A complete `d₁ : Ω[B⁄A] →ₗ[A] ⋀[B]²(Ω[B⁄A])`
with its defining formula compiles clean in the pin (probe P1). The de Rham
complex itself is ABSENT from Mathlib and from the pin (re-verified hard), so
Stage 1 is a first-in-Lean flag: the algebraic de Rham complex of a
commutative algebra, d² = 0, and its cohomology as a `CochainComplex
(ModuleCat A) ℕ` — packaging also probe-compiled (P3).**

Also: **summit1_map.md block 3 needs correction** — this pin *contains* Joël
Riou's sheaf cohomology (`Sheaf.H`, Ext-based), a 2026 Čech complex functor,
spectral sequences, derived categories with t-structures, and even a
scheme-level instantiation (`Scheme.EllAdicCohomology`, pro-étale). "No Čech
at all / capstone not built" is stale at this pin. What remains absent is
exactly our target (de Rham anything) plus hypercohomology packaging.

---

## 1. Survey: what is IN THE PIN / PARTIAL / ABSENT

### 1.1 Kähler differentials — IN THE PIN, mature

`Mathlib/RingTheory/Kaehler/Basic.lean` (Cavalleri, Andrew Yang):
- `KaehlerDifferential R S` with notation `Ω[S⁄R]`; instances `Module R`,
  `Module S`, `IsScalarTower R S Ω[S⁄R]`.
- `KaehlerDifferential.D R S : Derivation R S Ω[S⁄R]`;
  `span_range_derivation` (D-image spans over S);
  `linearMapEquivDerivation : (Ω[S⁄R] →ₗ[S] M) ≃ₗ[S] Derivation R S M`
  (universal property).
- **The presentation we build on**: `KaehlerDifferential.kerTotal R S :
  Submodule S (S →₀ S)` = span of three explicit relation families
  (additivity `single x 1 + single y 1 - single (x+y) 1`, Leibniz
  `single y x + single x y - single (x*y) 1`, constants
  `single (algebraMap R S r) 1`), with `quotKerTotalEquiv :
  ((S →₀ S) ⧸ kerTotal R S) ≃ₗ[S] Ω[S⁄R]`, `derivationQuotKerTotal`,
  `kerTotal_eq` (= kernel of `Finsupp.linearCombination S (D R S)`),
  `linearCombination_surjective`, and the `𝖣`-notation compute lemmas
  (`kerTotal_mkQ_single_add/_mul/_algebraMap/_smul`).
- **Functoriality**: `KaehlerDifferential.map R S A B : Ω[A⁄R] →ₗ[A] Ω[B⁄S]`
  (cross-ring, for a square of ring maps) + exactness package:
  `map_surjective`, `exact_mapBaseChange_map` (conormal sequence
  `B ⊗[A] Ω[A⁄R] → Ω[B⁄R] → Ω[B⁄A]`), `exact_kerCotangentToTensor_mapBaseChange`
  (`I/I² → B ⊗ Ω → Ω`), `mapBaseChange_surjective`.
- **Base change**: `Mathlib/RingTheory/Kaehler/TensorProduct.lean`:
  `tensorKaehlerEquivBase : (S ⊗[R] Ω[A⁄R]) ≃ₗ[S] Ω[B⁄S]` and
  `tensorKaehlerEquiv : (B ⊗[A] Ω[A⁄R]) ≃ₗ[B] Ω[B⁄S]` for `B = S ⊗[R] A`;
  `isLocalizedModule_of_isLocalizedModule` (Ω localizes).
- **Polynomial case fully computed**: `Mathlib/RingTheory/Kaehler/Polynomial.lean`:
  `mvPolynomialBasis σ : Basis σ (MvPolynomial σ R) Ω[MvPolynomial σ R⁄R]`
  with `repr_D` = pderiv; single-variable
  `polynomialEquiv : Ω[R[X]⁄R] ≃ₗ[R[X]] R[X]` with
  `polynomial_D_apply` (D P corresponds to `derivative P`) — exactly what the
  H⁰/H¹ examples need.
- **Presentation calculus (Riou)**: `Mathlib/Algebra/Module/Presentation/Differentials.lean`:
  from any `Algebra.Presentation R S ι σ`, a `Module.Presentation` of `Ω[S⁄R]`
  (free on generators ι modulo d(relations)), built on
  `Algebra.Extension.exact_cotangentComplex_toKaehler`
  (`Mathlib/RingTheory/Extension/Cotangent/Basic.lean` — Andrew Yang's
  cotangent-complex layer, also in the pin with `BaseChange`, `Basis`, `Free`).
  The `Module/Presentation/` directory also has `Tensor`, `Cokernel`,
  `DirectSum`, `RestrictScalars`, `Finite`, `Free`, `Tautological` combinators.
- Smooth/étale/unramified theory consuming Ω: `RingTheory/Smooth/Kaehler.lean`,
  `Etale/Kaehler.lean`, `StandardSmoothCotangent.lean` — the commutative-algebra
  hinterland is genuinely deep here.
- **Presheaf level (Riou)**: `Mathlib/Algebra/Category/ModuleCat/Differentials/
  {Basic,Presheaf}.lean` — `CommRingCat.KaehlerDifferential f : ModuleCat B`
  for a morphism `f` of `CommRingCat`; presheaf-of-modules derivations and a
  universal derivation for a morphism of presheaves of rings — **identity-functor
  case constructed, geometric (pullback-functor) case an explicit TODO**. No
  cotangent sheaf on `Scheme` anywhere (`AlgebraicGeometry/` has zero
  `KaehlerDifferential` hits outside `Morphisms/FormallyUnramified.lean`).

**Verdict: everything about Ω¹ we could wish for at ring level, nothing at
scheme level.**

### 1.2 Exterior powers — IN THE PIN, good API; four specific gaps

`Mathlib/LinearAlgebra/ExteriorAlgebra/{Basic,Grading,Basis,OfAlternating}.lean`,
`Mathlib/LinearAlgebra/ExteriorPower/{Basic,Basis,Pairing}.lean` (Sophie Morel,
Riou):
- `⋀[R]^n M` notation for `exteriorPower R n M : Submodule R (ExteriorAlgebra R M)`
  := `range (ι R) ^ n` — an **abbrev** (defeq-transparent). NB the *identifier*
  is namespaced; the notation is global (gotcha G2, §8).
- `exteriorPower.ιMulti R n : M [⋀^Fin n]→ₗ[R] ⋀[R]^n M`; spanning lemmas incl.
  `ιMulti_span_fixedDegree_of_span_eq_top` (pure wedges of a spanning set span —
  we use it with `span_range_derivation`).
- **Universal property**: `alternatingMapLinearEquiv :
  (M [⋀^Fin n]→ₗ[R] N) ≃ₗ[R] (⋀[R]^n M →ₗ[R] N)` + `linearMap_ext`;
  `exteriorPower.presentation R n M : Module.Presentation` (generators = all
  n-tuples, relations add/smul/alternate) + `relationsSolutionEquiv`.
- `exteriorPower.map n f` functorial (same ring) + **`map_surjective`**.
- Algebra-level multiplication toolkit: `ιMulti_mul_ιMulti :
  ιMulti a * ιMulti b = ιMulti (Fin.append a b)`, `ι_sq_zero`,
  `ι_add_mul_swap : ι x * ι y + ι y * ι x = 0`, `ι_mul_prod_list`,
  `SetLike.GradedMonoid` + `gradedAlgebra` instance on `fun i => ⋀[R]^i M`,
  `exteriorPower.oneEquiv : ⋀[R]^1 M ≃ₗ[R] M`.
- `Module.Basis.exteriorPower` (basis of ⋀^n of free, `powersetCard`-indexed);
  `ModuleCat.exteriorPower` functor (`Algebra/Category/ModuleCat/ExteriorPower.lean`).
- Multilinear support: `Module.Basis.ext_multilinear` (equality of multilinear
  maps on basis tuples, `Finite ι` slots, **infinite bases OK**);
  `Basis.multilinearMap` (needs finite bases — NOT usable over `B →₀ B`);
  `MultilinearMap.freeFinsuppEquiv` (Finsupp-target only); curry equivs in
  `Multilinear/Curry.lean`; `AlternatingMap.curryLeft`.

**ABSENT** (grep-verified): (i) base change `S ⊗ ⋀[R]^n M ≃ ⋀[S]^n (S ⊗ M)`;
(ii) cross-ring functoriality of `⋀^n`; (iii) a bundled wedge product
`⋀^p → ⋀^q → ⋀^{p+q}` (buildable in ~15 lines from graded mul — probe P1 ships
the (1,1) case); (iv) the kernel description of `⋀^n(π)` for a surjection π.
None of (i)–(iv) blocks Stage 1 (the presented-module design below dodges all
four); (i)–(ii) become relevant at Stage 2+.

### 1.3 The de Rham complex — ABSENT (re-verified hard)

Grep across the whole pin for `deRham` (case-insensitive), `exteriorDerivative`,
`extDeriv`:
- `Mathlib/RingTheory/Perfectoid/BDeRham.lean` — the p-adic period ring
  `B_dR^+`; unrelated.
- `Mathlib/Analysis/Calculus/DifferentialForm/{Basic,VectorField}.lean` —
  `extDeriv` for *normed-space* differential forms (continuous alternating
  maps, Fréchet calculus). Not algebraic, not manifold-level, no complex, no
  cohomology. Different world; useful only as naming precedent (`extDeriv`,
  `extDeriv_extDeriv_apply`-style names).
- `Mathlib/Data/Fin/Parity.lean` (Kudryashov, 2023): the sign lemma
  `neg_one_pow_succAbove_add_predAbove`, whose file header says verbatim it
  "can be used to prove `d ∘ d = 0` for de Rham cohomologies". **It was written
  for the (never-built) smooth de Rham complex and is used by nothing.** Cite
  it/Kudryashov in our docstring for goodwill if we end up using it (our design
  below does NOT need it — d² = 0 is relation-free in the presented model).

So: no `Ω^n`, no exterior differential, no algebraic de Rham complex, no de
Rham cohomology of any kind, in any form, in the pin. Combined with
summit1_map's external sweep (blocks 5, 6, 8 NO TRACE anywhere), Stage 1 is a
genuine first-in-Lean flag.

### 1.4 Homological algebra — IN THE PIN, very mature

`Mathlib/Algebra/Homology/`:
- `CochainComplex (ModuleCat A) ℕ` via `CochainComplex.of` (probe P3 compiled);
  homology via the `ShortComplex` API (`K.homology n`, `K.cycles n`,
  `homologyMap`, homology functors), `HomologySequence`, `TotalComplex` +
  `HomologicalBicomplex` (for Stage-3 hypercohomology-style double complexes).
- **Truncations (Riou embedding machinery)**: `Embedding/StupidTrunc.lean` —
  `K.stupidTrunc e` (brutal truncation) + `stupidTruncMap` functorial. **The
  inclusion `stupidTrunc e ⟶ K` (for `IsTruncGE`) is an explicit TODO in the
  pin** — the one missing piece for the naive-filtration-as-image definition;
  hand-rollable (§4 Stage 2). Canonical truncations `TruncGE/TruncLE` (with
  homology control) also present. Embeddings: `embeddingUpIntGE p : Embedding
  (up ℕ) (up ℤ)` (IsTruncGE) etc.; a shifted self-embedding of `up ℕ` must be
  hand-rolled (trivial).
- **Spectral sequences ARE in the pin**: `Algebra/Homology/SpectralObject/`
  (Cycles, Differentials, Page, FirstPage, HasSpectralSequence, Homology) and
  `SpectralSequence/Basic.lean` — Riou's machinery, available for a Stage-3
  Hodge–de Rham spectral sequence *statement*.
- `DerivedCategory/` (Basic, Ext + EnoughInjectives, TStructure,
  HomologySequence, …), `HomotopyCategory`, `Localization`,
  `GrothendieckAbelian`.

### 1.5 Sheaf cohomology / hypercohomology / Čech — PARTIAL (better than mapped)

- **IN**: `Mathlib/CategoryTheory/Sites/SheafCohomology/Basic.lean` (Riou 2024):
  `Sheaf.H F n` := Ext from the constant `ULift ℤ` sheaf, for abelian sheaves on
  any site with `[HasSheafify]` + `[HasExt]`; `cohomologyPresheaf`, `H.map`,
  `H.equiv₀` (H⁰ = sections at terminal). `MayerVietoris.lean` alongside.
- **IN**: `Mathlib/CategoryTheory/Sites/SheafCohomology/Cech.lean` (**Riou,
  copyright 2026** — very fresh): `cechComplexFunctor : (Cᵒᵖ ⥤ A) ⥤
  CochainComplex A ℕ` for a family of objects, via `FormalCoproduct` +
  `alternatingCofaceMapComplex`. **Complex only — no Čech-to-derived-functor
  comparison theorem anywhere.**
- **IN (scheme-level precedent!)**: `Mathlib/AlgebraicGeometry/Sites/
  ElladicCohomology.lean` — `Scheme.EllAdicCohomology` (pro-étale site,
  `ℤ_[ℓ]`-sheaf). Proof that the `Sheaf.H` stack instantiates on schemes today.
- **ABSENT**: hypercohomology of a complex of sheaves (zero hits pin-wide);
  cotangent/`Ω` sheaf on schemes; Zariski-site quasi-coherent cohomology;
  Čech↔derived comparison. So scheme-level algebraic de Rham (hypercohomology
  of Ω^•_X) needs: (a) the sheafy Ω (Riou's Presheaf.lean TODO is exactly the
  missing geometric step), (b) hypercohomology packaging. Both are real but
  both now have visible substrate — this is Stage 3, not fantasy.

### 1.6 Čech re-verification (per task)

Prior survey said "no Čech cohomology exists at all" — **stale at this pin**:
the Čech *complex* exists (§1.5). Čech *cohomology* (as derived-functor
comparison, refinement colimits, or for schemes) still absent. Corrected
status: PARTIAL.

---

## 2. Route decision: AFFINE-FIRST — confirmed, with one honest calibration

**Decision: build algebraic de Rham cohomology of a commutative `A`-algebra
`B` as the cohomology of the complex `Ω^•_{B/A}`, purely algebraically, no
sheaves. Scheme-level hypercohomology is Stage 3.** Grounds:

1. Everything Stage 1 needs is in the pin except the complex itself, and the
   hard 30% (well-definedness of d) is now probe-compiled (§5.2).
2. The scheme route is blocked on two absent layers (sheaf Ω, hypercohomology)
   and would inherit them as risk; the affine route feeds it (Stage-3 sheaf Ω
   is glued from Stage-1 algebra objects; `tensorKaehlerEquiv` +
   `isLocalizedModule` are the gluing inputs and are already in the pin).
3. Functoriality in `B` is clean at the algebra level (§3.5), which is what the
   eventual `Scheme`-level pullback needs anyway.

**The honest calibration (naive filtration degeneracy).** The task's expected
recommendation names "the naive/brutal filtration as the Hodge filtration".
Verified mathematical caveat, which the module docs and any public claim MUST
carry: for the *affine-level* complex, the naive filtration
`F^p H^n := im(H^n(σ_{≥p}Ω^•) → H^n(Ω^•))` is **degenerate**:
`F^p H^n = H^n` for `p ≤ n` (degree-n cycles are untouched by the truncation,
so the map on H^n is surjective) and `= 0` for `p > n`. This is correct
mathematics (every affine de Rham class is represented by a closed n-form; the
interesting Hodge filtration on H^n of a *proper* variety lives in the
hypercohomology of the truncated complex, where `H^q(X, Ω^p)`, `q > 0`,
contributes — Stage 3; for open affine varieties Deligne's filtration needs
log compactifications — out of scope). Consequently:
- We still DEFINE the filtration by brutal truncation (it is the definition
  that generalizes verbatim to Stage 3, and it is functorial), and we PROVE
  the degeneracy `F^p H^n = ⊤ (p ≤ n), ⊥ (p > n)` as a theorem — an honest
  sanity result, not a fake headline.
- We NEVER claim "the Hodge filtration recovers H^{p,q}" or any Hodge-theoretic
  content at affine level. Claim discipline in §7.

---

## 3. The verified construction design

### 3.0 Why the "presented complex" design wins (the route decision inside the route)

The classical subtlety: `d : Ω^n → Ω^{n+1}` is only `A`-linear, so no
universal property of `⋀^n` (which classifies `B`-linear maps) applies, and
every naive route hits "characterize the kernel of some surjection onto
`⋀^n Ω`" — exactly gap (iv) of §1.2. Three routes considered:

- **Route B (Module.Presentation calculus)**: compose
  `exteriorPower.presentation` with `Presentation/RestrictScalars`. Feasible
  but the composite relation set is unwieldy; rejected as primary.
- **Route C (EGA-style: polynomial case by basis, then descend along a
  presentation `B = P/J`)**: needs `⋀^n`-of-quotient kernel control (absent)
  and heavy `Fin`-free basis manipulation. Rejected.
- **Route D (WINNER — tuple-presented complex)**: define the degree-n term
  *itself* as a presented module `DR n` = free `B`-module on n-tuples of
  symbols modulo the slot-wise kerTotal relations + alternation. Then **d is
  a generator-level map and d ∘ d = 0 is relation-free** (it falls out of the
  `d(1) = 0` relation, no Koszul signs anywhere in the complex). The
  identification `DR n ≅ ⋀[B]^n Ω` becomes a separable theorem (trivial for
  n = 0, 1; probe-pattern for n = 2; crown for general n), which upgrades "a
  de Rham complex" to "THE de Rham complex" without ever blocking the complex,
  the cohomology, or functoriality. At n = 1 the presentation IS Mathlib's own
  `kerTotal` presentation, so degree ≤ 1 agreement is essentially free.

### 3.1 Terms

```
DRFree n := ((Fin n → B) →₀ B)                    -- free B-module on n-tuples
Rel n : Submodule B (DRFree n) := span B of, for each slot i < n:
  (R1ᵢ) single (update t i (x+y)) 1 − single (update t i x) 1 − single (update t i y) 1
  (R2ᵢ) single (update t i (x*y)) 1 − x • single (update t i y) 1 − y • single (update t i x) 1
  (R3ᵢ) single (update t i (algebraMap A B a)) 1
  (R4)  single t 1                                 for t with t i = t j, i ≠ j
DR n := DRFree n ⧸ Rel n            -- as an abbrev (RatEquiv gotcha R4: abbrev,
                                    --  never def+inferInstanceAs)
```
`[t]` denotes `mkQ (single t 1)`; `single t s` is "s · dt₁∧…∧dtₙ".
- `DR 0 ≅ B`: `Fin 0 → B` is `Unique`; no relations (`Rel 0 = ⊥` — R1–R4 need a
  slot); `Finsupp.LinearEquiv.finsuppUnique`-style equiv.
- `DR 1 ≅ Ω[B⁄A]`: reindex `(Fin 1 → B) ≃ B` (`Finsupp.domLCongr`), then
  relations = exactly `kerTotal A B` (same three families; R4 vacuous at n=1),
  then `quotKerTotalEquiv`. Under this equiv `d⁰` (below) is `D A B`.
- A-module structure on `DR n`: `(B →₀ B)`-style Finsupp modules and their
  quotients carry `Module A` through the tower; package category-level objects
  as `ModuleCat.of A (DR n)` (probe P3 pattern compiled).

Derived small lemmas needed early: generator antisymmetry
`[…x…y…] = −[…y…x…]` (from R4 + R1 by polarization: expand
`[…(x+y)…(x+y)…] = 0`), and slot-smul `[update t i (b*x)]`-expansion via R2/R3
(mirror of `kerTotal_mkQ_single_smul`).

### 3.2 The differential — generator-level, sign-free

```
d n : DR n →ₗ[A] DR (n+1),   d (single t s) := [Fin.cons s t]
```
i.e. `s·dt₁∧…∧dtₙ ↦ 1·ds∧dt₁∧…∧dtₙ`. Construction exactly as probe P1
(§5.2), with `⋀²` replaced by `DR (n+1)`:
1. per-tuple map `B →ₗ[A] DR (n+1)`, `s ↦ [Fin.cons s t]`: additivity is
   relation R1₀ in the target, A-linearity is R2₀+R3₀ (the
   `kerTotal_mkQ_single_smul` derivation, done once as a lemma);
2. assemble over tuples by `Finsupp.lsum ℕ` (probe gotcha G5);
3. descend along `Rel n` via the **killer-submodule trick** (probe P1,
   verbatim pattern): `killer := {x | ∀ b : B, preD (b • x) = 0}` is a
   `B`-submodule; check the four relation families with an arbitrary
   coefficient `b`. The computations are the probe's three cases plus:
   R4 (alternating): `[cons b (t with equal slots)]` dies by R4 in the target;
   the R2ᵢ (i ≥ 1) case needs the generator-antisymmetry lemma to cancel the
   two cross terms (the probe's `wedge_add_swap`/`h2` step, now a relation);
4. descend to the quotient by
   `Submodule.liftQ (Rel n |>.restrictScalars A)` +
   `Submodule.Quotient.restrictScalarsEquiv A` (probe P1 idiom).

**d ∘ d = 0 is nearly free**: on a generator, `d (d (single t s)) =
[cons 1 (cons s t)] = 0` by R3₀ with `a := 1` (`algebraMap A B 1 = 1`); then
A-linear extension via `Submodule.linearMap_qext`/span induction. No signs, no
parity lemma needed.

### 3.3 The complex and its cohomology (probe P3 compiled the packaging)

```
deRhamComplex A B : CochainComplex (ModuleCat A) ℕ :=
  CochainComplex.of (fun n => ModuleCat.of A (DR n)) (fun n => ofHom (d n)) sq
deRhamCohomology A B n : ModuleCat A := (deRhamComplex A B).homology n
```
P3 verified: `CochainComplex.of` in `ModuleCat A` with a genuine
`D A B`-differential, `homology n` and `cycles n` all elaborate (ModuleCat A
abelian ⇒ HasHomology free). Gotcha G3 (§8) for the `of`-squares match
patterns.

`H⁰` statement: `deRhamCohomology A B 0 ≅ ker (D A B)` (as A-module; via
`DR 0 ≅ B`, `DR 1 ≅ Ω`, homology-in-degree-0 = kernel — `CochainComplex` degree
0 has no incoming differential; use the ShortComplex API's
`homologyIsKernel`-style isos or `Submodule`-level `cyclesIso`).

### 3.4 Identification with exterior powers (staged; the crown)

- n = 0, 1: §3.1 (cheap, Stage 1 core).
- n = 2: `DR 2 ≅ ⋀[B]²(Ω[B⁄A])`: forward map by `lsum` on tuple-generators
  `t ↦ ιMulti(D t₀, D t₁)`-style + killer descent (this direction is probe
  P1's machinery again); inverse via `alternatingMapLinearEquiv` from the
  bilinear alternating map built by two nested kerTotal descents
  (`LinearMap.mk₂`). Stage 1 stretch.
- general n (**crown, own run**): forward map as at n = 2 (easy at any n).
  Inverse = the one genuinely hard remaining construction: a B-multilinear
  alternating `Ω^n → DR n`. Verified toolchain: build the multilinear
  "tuple-expansion" `(B →₀ B)^n → DR n` by induction on slots with
  `multilinearCurryLeftEquiv` + `Finsupp.lsum`; descend slot-by-slot (killer
  trick per slot; equalities of (n−1)-ary multilinear maps reduced to basis
  tuples by `Module.Basis.ext_multilinear` with `Finsupp.basisSingleOne` —
  infinite index types are fine there); alternation on general vectors by the
  polarization argument from generator-level R4 (quadratic-expansion over
  span, two-variable `Submodule.span_induction`). Mutual inverse: on spanning
  sets (`span_range_derivation` + `ιMulti_span_fixedDegree_of_span_eq_top`
  one way, generators the other). Sized ≈ 1.5× the Semisimple.lean run.
  NOT load-bearing for the complex, the cohomology, functoriality, or the
  filtration.
- After the crown, optionally transport `d` to `⋀^•`-terms and record
  `d(b₀·dt₁∧…∧dtₙ) = db₀∧dt₁∧…∧dtₙ` in ιMulti form.

### 3.5 Functoriality in B (this is where the presented design pays again)

For `φ : B →ₐ[A] B'`: `DRFree n → DRFree' n` by
`Finsupp.mapDomain (φ ∘ ·)` + `Finsupp.mapRange φ` (A-linear); relations map
into relations (each family is φ-stable since φ is an A-algebra map) ⇒
descends to `DR n →ₗ[A] DR' n`; commutes with `d` on generators ⇒ a chain map
`deRhamMap φ : deRhamComplex A B ⟶ deRhamComplex A B'` (use
`CochainComplex.ofHom`-style constructor / `HomologicalComplex.Hom` degreewise
with the `of`-squares) ⇒ `HodgePilot.deRhamCohomologyMap` via `homologyMap`.
Composition/id laws on generators. **No cross-ring exterior-power API needed**
(dodges §1.2 gaps (i)–(ii)). Under the degree-≤1 isos this recovers
`KaehlerDifferential.map` — record as a compatibility lemma (cuttable).

### 3.6 Hodge (naive) filtration — Stage 1-stretch/Stage 2

Definition: hand-roll `e_p : Embedding (up ℕ) (up ℕ)` with `f := (· + p)`
(mirror `embeddingUp'Add`; `IsRelIff`, `IsTruncGE` instances are one-liners);
`σ≥p K := K.stupidTrunc (e_p)` (pin, functorial via `stupidTruncMap`). The
inclusion `ι_p : K.stupidTrunc e_p ⟶ K` is the pin's TODO — hand-roll
degreewise (`stupidTruncXIso e hi |>.hom` in range, `0` off range —
`isZero_stupidTrunc_X.eq_of_src` closes the squares off-range; in-range squares
from `extend`/`restriction` simp lemmas). Then
```
hodgeFiltration p n : Submodule A (H^n) := range (homologyMap (ι_p) n)  -- ModuleCat-level image
```
functorial in B (stupidTruncMap naturality). Theorem (honest):
`hodgeFiltration p n = ⊤ ↔ p ≤ n` (and `⊥` otherwise) — the affine degeneracy,
§2. If the `ι_p` friction blows up: fallback = define `F^p H^n` only via the
degree-n statement (image of cycles under `homologyπ` restricted along the
boundary submodule characterization) — mathematically equal here, less
generalizable; prefer `ι_p`.

### 3.7 Examples (Stage 1 last core item + Stage 2)

- `H⁰_dR(A[X]/A) ≅ A` for `[IsAddTorsionFree A]`: via `polynomialEquiv`,
  `polynomial_D_apply`, and `Polynomial.derivative_eq_zero` (pin: iff
  `natDegree = 0`, in the `IsAddTorsionFree` section — gotcha G9). Take
  `A = ℚ` as the concrete instance if the general statement fights.
- Stage 2: `H¹_dR(A[X]/A) = 0` for `ℚ`-algebras (formal antiderivative — small
  hand construction, no pin lemma found); `H¹_dR(A[X,X⁻¹]/A) ≅ A·(dX/X)`
  (LaurentPolynomial — the reconstruction campaign already exercises
  `LaurentPolynomial.instHopfAlgebra`; this is the 𝔾ₘ Betti-number-1 flag and
  pairs beautifully with the ℚ(m) Tate objects).

### 3.8 Wedge product / dg-algebra structure (Stage 2, cheap bonus)

Tuple concatenation `DR p × DR q → DR (p+q)`: `single s ⊗ single t ↦
(coeff-product) • [Fin.append]`-style; biadditive + killer-descent per side;
graded Leibniz `d(ω·η) = dω·η + (−1)^p ω·dη` provable on generators (here the
sign DOES appear — `Fin.append`/`Fin.cons` shuffles; this is where
`Fin.Parity` or hand sign-lemmas may earn their keep). First "de Rham dg
structure" in Lean; also feeds cup products later.

---

## 4. Staging

- **Stage 1 (ONE builder run — `HodgePilot/DeRham.lean`)**: §5.1 brief.
  Complex + d²=0 + cohomology + degree-≤1 isos + functoriality + H⁰ example.
- **Stage 1b (crown run)**: `DR n ≅ ⋀[B]^n Ω` general n + transported formulas
  (§3.4). Independent of Stage 2.
- **Stage 2**: filtration via stupidTrunc + degeneracy theorem (§3.6); wedge
  dg-structure (§3.8); H¹ examples (§3.7); base change of the complex
  (Finsupp-level, then `tensorKaehlerEquiv` compatibility in degree 1).
- **Stage 3 (scheme-level, recon-then-build later)**: sheaf Ω via Riou's
  presheaf-differentials TODO (geometric case) or affine-local gluing
  (`isLocalizedModule_of_isLocalizedModule`); hypercohomology packaging
  (absent pin-wide — either injective-resolution `Sheaf.H` of a total object,
  or Čech on affine covers via the 2026 `cechComplexFunctor`); Hodge–de Rham
  spectral sequence STATEMENT via `SpectralObject` machinery; Deligne–Illusie
  degeneration as a Prop-valued statement only (RatEquiv
  `ProperPushforwardDiv` precedent: state, never claim). Do not promise
  Stage 3 shapes until a dedicated memo.

---

## 5. Stage-1 builder brief (ready to hand)

### 5.1 Brief

**Write ONLY `HodgePilot/DeRham.lean`.** Build with
`lake build HodgePilot.DeRham` (no `-j`); grep the WHOLE log for `error`
after every build; write the file early, keep it compiling, cut cleanly.

Import line (all verified in the pin):
```lean
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.RingTheory.Kaehler.Polynomial
import Mathlib.LinearAlgebra.ExteriorPower.Basic
import Mathlib.Algebra.Homology.HomologicalComplex
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Polynomial.Derivative
```
(trim unused at the end; `Kaehler.Polynomial` + `Polynomial.Derivative` only
for deliverable 8).

Deliverables in cut order (later items cut first):
1. `DR`/`DRFree`/`Rel` (abbrev quotient!), generator lemmas, antisymmetry
   lemma, smul lemma (§3.1).
2. `d n : DR n →ₗ[A] DR (n+1)` by the P1 pattern (§3.2); compute lemma
   `d_single`.
3. `d_comp_d = 0`.
4. `deRhamComplex : CochainComplex (ModuleCat A) ℕ` (P3 pattern) +
   `deRhamCohomology n := homology n`.
5. Degree isos: `drZeroEquiv : DR 0 ≃ₗ[?] B`, `drOneEquiv : DR 1 ≃ₗ[B] Ω[B⁄A]`
   + `d⁰ = D` under them.
6. Functoriality: `deRhamMap (φ : B →ₐ[A] B')` chain map + `map_id`,
   `map_comp` + induced `H^n` maps (§3.5).
7. `H⁰ ≅ ker D` (§3.3).
8. Example `H⁰_dR(ℚ[X]/ℚ) ≅ ℚ` (or `[IsAddTorsionFree A]` general) (§3.7).
9. STRETCH: `DR 2 ≅ ⋀[B]² Ω` via the compiled P1 wedge kit (§3.4).
10. STRETCH: filtration `σ≥p` + inclusion + `hodgeFiltration` (§3.6) — only if
    9 lands early; otherwise Stage 2.

Hard rules: never `sorry`; the P1/P3 sources below are COMPILED — lift them
verbatim (they are the starter code); all §8 gotchas apply; do not claim
anything from §7's forbidden list in docstrings.

### 5.2 Compiled starter code — PROBE P1 (d₁ via kerTotal descent; `lake env lean` zero errors at pin)

```lean
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.LinearAlgebra.ExteriorPower.Basic

noncomputable section

open KaehlerDifferential

variable (A B : Type) [CommRing A] [CommRing B] [Algebra A B]

/-- GOTCHA G1: the Clifford tower instance does not fire through the
`ExteriorAlgebra` abbreviation; re-register it. -/
instance : IsScalarTower A B (ExteriorAlgebra B (Ω[B⁄A])) :=
  CliffordAlgebra.instIsScalarTower _

example : Module A (⋀[B]^2 (Ω[B⁄A])) := inferInstance

namespace Probe

lemma mem_two (ω η : Ω[B⁄A]) :
    ExteriorAlgebra.ι B ω * ExteriorAlgebra.ι B η ∈ ⋀[B]^2 (Ω[B⁄A]) := by
  have h1 : ∀ ξ : Ω[B⁄A], ExteriorAlgebra.ι B ξ ∈ ⋀[B]^1 (Ω[B⁄A]) := fun ξ => by
    have : ExteriorAlgebra.ι B ξ ∈
        (LinearMap.range (ExteriorAlgebra.ι B (M := Ω[B⁄A]))) ^ 1 := by
      rw [pow_one]; exact LinearMap.mem_range_self _ _
    exact this
  exact SetLike.mul_mem_graded (h1 ω) (h1 η)

/-- The wedge `ω ∧ η` of two 1-forms, in the second exterior power. -/
def wedge (ω η : Ω[B⁄A]) : ⋀[B]^2 (Ω[B⁄A]) :=
  ⟨ExteriorAlgebra.ι B ω * ExteriorAlgebra.ι B η, mem_two A B ω η⟩

lemma wedge_coe (ω η : Ω[B⁄A]) :
    (wedge A B ω η : ExteriorAlgebra B (Ω[B⁄A])) =
      ExteriorAlgebra.ι B ω * ExteriorAlgebra.ι B η := rfl

lemma wedge_add_left (ω ω' η : Ω[B⁄A]) :
    wedge A B (ω + ω') η = wedge A B ω η + wedge A B ω' η := by
  apply Subtype.ext; simp [wedge_coe, map_add, add_mul]

lemma wedge_smul_left (b : B) (ω η : Ω[B⁄A]) :
    wedge A B (b • ω) η = b • wedge A B ω η := by
  apply Subtype.ext; simp [wedge_coe, map_smul]

lemma wedge_add_right (ω η η' : Ω[B⁄A]) :
    wedge A B ω (η + η') = wedge A B ω η + wedge A B ω η' := by
  apply Subtype.ext; simp [wedge_coe, map_add, mul_add]

lemma wedge_smul_right (b : B) (ω η : Ω[B⁄A]) :
    wedge A B ω (b • η) = b • wedge A B ω η := by
  apply Subtype.ext; simp [wedge_coe, map_smul]

lemma wedge_add_swap (ω η : Ω[B⁄A]) :
    wedge A B ω η + wedge A B η ω = 0 := by
  apply Subtype.ext
  simpa [wedge_coe] using ExteriorAlgebra.ι_add_mul_swap (R := B) ω η

/-- A-scalar (tower) version of left smul. -/
lemma wedge_smul_left_tower (a : A) (ω η : Ω[B⁄A]) :
    wedge A B (a • ω) η = a • wedge A B ω η := by
  rw [← algebraMap_smul B a ω, wedge_smul_left, algebraMap_smul]

/-- Per-generator map: `[t]` with coefficient `s` (= `s·dt`) ↦ `ds ∧ dt`. -/
def preD₁aux (t : B) : B →ₗ[A] ⋀[B]^2 (Ω[B⁄A]) where
  toFun s := wedge A B (D A B s) (D A B t)
  map_add' s s' := by rw [map_add, wedge_add_left]
  map_smul' a s := by
    rw [RingHom.id_apply, Derivation.map_smul_of_tower, wedge_smul_left_tower]

/-- The pre-differential on the free module `B →₀ B`. -/
def preD₁ : (B →₀ B) →ₗ[A] ⋀[B]^2 (Ω[B⁄A]) :=
  Finsupp.lsum ℕ (preD₁aux A B)

@[simp] lemma preD₁_single (t s : B) :
    preD₁ A B (Finsupp.single t s) = wedge A B (D A B s) (D A B t) := by
  rw [preD₁, Finsupp.lsum_single]; rfl

/-- The B-submodule of elements all of whose B-multiples `preD₁` kills. -/
def killer : Submodule B (B →₀ B) where
  carrier := {x | ∀ b : B, preD₁ A B (b • x) = 0}
  zero_mem' := fun b => by rw [smul_zero, map_zero]
  add_mem' := fun {x y} hx hy b => by
    rw [smul_add, map_add, hx b, hy b, add_zero]
  smul_mem' := fun c x hx b => by rw [smul_smul]; exact hx (b * c)

/-- The crux: `kerTotal` is killed (as a B-submodule) by `preD₁`. -/
lemma kerTotal_le_killer : kerTotal A B ≤ killer A B := by
  rw [kerTotal, Submodule.span_le]
  rintro _ ((⟨⟨x, y⟩, rfl⟩ | ⟨⟨x, y⟩, rfl⟩) | ⟨r, rfl⟩) <;> intro b
  · simp only [smul_add, smul_sub, map_add, map_sub, Finsupp.smul_single,
      smul_eq_mul, mul_one, preD₁_single]
    rw [wedge_add_right]; abel
  · simp only [smul_add, smul_sub, map_add, map_sub, Finsupp.smul_single,
      smul_eq_mul, mul_one, preD₁_single, Derivation.leibniz]
    rw [wedge_add_left, wedge_add_left, wedge_add_right,
      wedge_smul_left, wedge_smul_left, wedge_smul_left, wedge_smul_left,
      wedge_smul_right, wedge_smul_right]
    have h1 := wedge_add_swap A B (D A B x) (D A B y)
    have h2 : wedge A B (D A B y) (D A B x) = - wedge A B (D A B x) (D A B y) := by
      rw [eq_neg_iff_add_eq_zero, add_comm]; exact h1
    rw [h2]; module
  · simp only [Finsupp.smul_single, smul_eq_mul, mul_one, preD₁_single,
      Derivation.map_algebraMap]
    apply Subtype.ext; simp [wedge_coe]

lemma preD₁_eq_zero_of_mem_kerTotal (x : B →₀ B) (hx : x ∈ kerTotal A B) :
    preD₁ A B x = 0 := by
  simpa using kerTotal_le_killer A B hx 1

/-- THE EXTERIOR DIFFERENTIAL in degree 1, A-linear. -/
def d₁ : Ω[B⁄A] →ₗ[A] ⋀[B]^2 (Ω[B⁄A]) :=
  (Submodule.liftQ ((kerTotal A B).restrictScalars A) (preD₁ A B)
      (fun x hx => preD₁_eq_zero_of_mem_kerTotal A B x hx)).comp
    ((Submodule.Quotient.restrictScalarsEquiv A (kerTotal A B)).symm.toLinearMap.comp
      ((quotKerTotalEquiv A B).symm.toLinearMap.restrictScalars A))

/-- Defining formula: d₁(s·dt) = ds ∧ dt. -/
lemma d₁_smul_D (s t : B) : d₁ A B (s • D A B t) = wedge A B (D A B s) (D A B t) := by
  have h : (quotKerTotalEquiv A B) (Submodule.Quotient.mk (Finsupp.single t s)) =
      s • D A B t := by
    show (Finsupp.linearCombination B (D A B)) (Finsupp.single t s) = s • D A B t
    simp
  have hsymm : (quotKerTotalEquiv A B).symm (s • D A B t) =
      Submodule.Quotient.mk (Finsupp.single t s) :=
    (LinearEquiv.symm_apply_eq _).mpr h.symm
  simp only [d₁, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
    LinearEquiv.coe_coe, hsymm, Submodule.Quotient.restrictScalarsEquiv_symm_mk,
    Submodule.liftQ_apply, preD₁_single]

/-- d ∘ d = 0 at level 0: d₁(db) = 0. -/
lemma d₁_D (b : B) : d₁ A B (D A B b) = 0 := by
  have := d₁_smul_D A B 1 b
  rw [one_smul] at this
  rw [this]; apply Subtype.ext; simp [wedge_coe]

end Probe
```

### 5.3 Compiled starter code — PROBE P3 (complex packaging; zero errors at pin)

```lean
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.LinearAlgebra.ExteriorPower.Basic
import Mathlib.Algebra.Homology.HomologicalComplex
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.Algebra.Category.ModuleCat.Abelian

noncomputable section
open KaehlerDifferential CategoryTheory

variable (A B : Type) [CommRing A] [CommRing B] [Algebra A B]

instance : IsScalarTower A B (ExteriorAlgebra B (Ω[B⁄A])) :=
  CliffordAlgebra.instIsScalarTower _

example : ModuleCat A := ModuleCat.of A
  ((B →₀ B) ⧸ (KaehlerDifferential.kerTotal A B).restrictScalars A)

-- mock 3-term complex: B --D--> Ω --0--> ⋀²  (real d₁ slots in identically)
def mock : CochainComplex (ModuleCat A) ℕ :=
  CochainComplex.of
    (fun n => match n with
      | 0 => ModuleCat.of A B
      | 1 => ModuleCat.of A (Ω[B⁄A])
      | _ => ModuleCat.of A (⋀[B]^2 (Ω[B⁄A])))
    (fun n => match n with
      | 0 => ModuleCat.ofHom ((D A B).toLinearMap)
      | 1 => 0
      | _ + 2 => 0)
    (fun n => match n with
      | 0 => by rw [Limits.comp_zero]
      | 1 => by rw [Limits.zero_comp]
      | _ + 2 => by rw [Limits.zero_comp])

example (n : ℕ) : ModuleCat A := (mock A B).homology n
example : ModuleCat A := (mock A B).cycles 0
```

---

## 6. Risk register (top 3, each with its probe)

- **R1 — general-n relation-kill bookkeeping** (Stage 1 items 1–3). The P1
  pattern is compiled, but at general n the computations run over
  `Function.update`/`Fin.cons` tuples with a slot index; the R2ᵢ case needs the
  generator-antisymmetry lemma and careful `Finsupp.smul_single` normal forms.
  Not an unknown-API risk — a volume risk. PROBE (first hour of the builder
  run): state and prove the antisymmetry lemma and ONE R2ᵢ kill at general n
  before writing anything else; if it fights for >1h, restrict Stage 1's `d`
  to a `Fin.cons`-front-slot relation set (equivalent presentation, fewer
  update lemmas) — the design allows it since WE choose `Rel n`.
- **R2 — crown iso `DR n ≅ ⋀[B]^n Ω`** (Stage 1b). The multilinear
  tuple-expansion + slotwise descent + polarization-alternation is the one
  construction with no compiled receipt. Deliberately staged OUT of Stage 1;
  nothing in Stages 1–2 depends on it. PROBE before the 1b run: compile the
  n-slot curry skeleton (`multilinearCurryLeftEquiv` + `Finsupp.lsum` for
  n = 3) in scratch.
- **R3 — filtration inclusion `σ≥p K ⟶ K`** (pin TODO, Stage 1 item 10/
  Stage 2). Hand-rolling against Riou's `extend`/`restriction` simp set is
  standard but the eqToHom-shaped `extendXIso` plumbing can bite
  (bundled-boundary/rw ledger gotchas apply). PROBE: build `e_p` and `ι_p` for
  the mock complex of P3 first; degeneracy theorem only after `ι_p` is green.
  Fallback: ship the filtration DEFINITION on `range (homologyMap …)` for the
  `p = n` and `p = n+1` columns only (enough for honest Stage-1 wording).

Sub-risks worth one line each: `DR n` quotient must be an **abbrev** (RatEquiv
gotcha R4 — `QuotientAddGroup`/`Submodule.Quotient` API breaks on `def` +
`inferInstanceAs`); kernel re-check at Finsupp-quotient types has shown no
timeout in probes (unlike the stalk types of RatEquiv) but keep definitional
bridges as standalone generic lemmas per the R2-doctrine; `Polynomial`
example needs `IsAddTorsionFree` not `CharZero` (gotcha G9).

## 7. Entitled public-claim sentence (Stage 1)

> "For any commutative algebra `B` over a commutative ring `A`, we construct
> the algebraic de Rham complex `Ω^•_{B/A}` as a cochain complex of
> `A`-modules — with the exterior differential extending the universal
> derivation and `d ∘ d = 0` — define its de Rham cohomology
> `H^n_dR(B/A)` functorially in `B`, identify the complex in degrees ≤ 1
> with `B` and Mathlib's module of Kähler differentials `Ω[B⁄A]`, and compute
> `H⁰_dR` of a polynomial algebra; to our knowledge this is the first
> algebraic de Rham complex and de Rham cohomology in Lean."

With Stage 1b add: "…whose degree-n terms are identified with the exterior
powers `⋀[B]^n Ω[B⁄A]`." With Stage-1 stretch 10 add: "…equipped with the
(naive) Hodge filtration by brutal truncation, which we prove is the trivial
filtration in the affine case — its nontrivial content is deferred to
scheme-level hypercohomology." NEVER claim: any Hodge-theoretic decomposition
or `H^{p,q}` content at affine level; "Hodge filtration" without the
naive/brutal qualifier and the degeneracy caveat; comparison with singular/
analytic de Rham cohomology; smoothness statements; Hodge–de Rham degeneration
(Deligne–Illusie) in any form; anything scheme-level. The word *Tannakian*
appears nowhere in this campaign.

## 8. New gotchas (ledger candidates)

- **G1 (tower through `ExteriorAlgebra` abbrev)**:
  `IsScalarTower A B (ExteriorAlgebra B M)` does NOT synthesize even though
  `CliffordAlgebra.instIsScalarTower _` proves it — re-register it as an
  instance once per file; `Module A ↥(⋀[B]^n M)` then follows via
  `Submodule.module'`. (Same disease-family as the ledger's
  `inferInstanceAs`-through-`.carrier`.)
- **G2 (`exteriorPower` unfolding)**: the identifier behind `⋀[R]^n M` is
  namespaced — `rw [exteriorPower]` fails with unknown identifier. For
  membership goals use `have : x ∈ (LinearMap.range (ExteriorAlgebra.ι R)) ^ n
  := …; exact this` (abbrev-defeq) and `SetLike.mul_mem_graded` for products;
  `pow_one` for degree 1.
- **G3 (`CochainComplex.of` squares with match-defined d)**: write the
  differential's match with explicit `| 0 | 1 | _ + 2` patterns so `d (n+1)`,
  `d (n+2)` reduce on a VARIABLE index in the square proofs; close squares
  with `rw [Limits.zero_comp]`/`rw [Limits.comp_zero]` — bare
  `exact Limits.zero_comp` gets stuck on `HasZeroMorphisms ?m` metavariables
  and `simp` may report "no progress" on the unreduced match.
- **G4 (`module` tactic)**: after rewriting with an antisymmetry hypothesis,
  `abel` leaves `b • -1 • w` zsmul residue; the `module` tactic closes these
  smul-sign goals in one call.
- **G5 (`Finsupp.lsum ℕ`)**: assemble per-generator A-linear maps with
  `Finsupp.lsum ℕ` (the ℕ instance avoids extra `SMulCommClass` side goals);
  compute with `Finsupp.lsum_single` + `rfl`.
- **G6 (A-linearity across B-structures)**: `Derivation.map_smul_of_tower` for
  `D (a • s) = a • D s`, and bridge A- vs B-smul with
  `algebraMap_smul B a x : algebraMap A B a • x = a • x` (both directions of
  the bridge, before/after the B-linear lemma).
- **G7 (`quotKerTotalEquiv` forward compute)**: the `@[simps!]`-generated
  `quotKerTotalEquiv_apply` is spelled through `QuotientAddGroup.lift` and
  blocks `rw`; instead use
  `show Finsupp.linearCombination B (D A B) (single t s) = _` (defeq) then
  `simp`, and go through `LinearEquiv.symm_apply_eq` for the symm direction.
- **G8 (A-linear descent from a B-submodule quotient)**: the descent idiom is
  `Submodule.liftQ (p.restrictScalars A) f h ∘ₗ
  (Submodule.Quotient.restrictScalarsEquiv A p).symm` — plus the
  killer-submodule trick (`{x | ∀ b : B, f (b • x) = 0}` IS a `B`-submodule)
  to upgrade generator-kills to the full B-span. This pair is the reusable
  pattern for every "A-linear map out of a B-presented module" in this
  campaign.
- **G9 (`Polynomial.derivative_eq_zero`)**: lives in the `[IsAddTorsionFree R]`
  section (not `CharZero`, not field) — state the H⁰ example with
  `IsAddTorsionFree`.
- **G10 (survey-level)**: this pin is far ahead of the July summit map on
  block 3 — `Sheaf.H`, Čech complex functor (Riou 2026), spectral sequences,
  `Scheme.EllAdicCohomology` all present. Re-grep the pin before trusting any
  external absence claim; conversely `hypercohomology`, scheme `Ω`, and
  Čech-comparison remain absent.

## 9. People / credit notes

Joël Riou is upstream author of five of the layers this design touches (sheaf
cohomology, Čech 2026, `Module.Presentation` + differentials-presentation,
exterior-power presentation with Sophie Morel, embedding/truncation machinery)
— the summit map's "person to befriend" verdict is re-confirmed with force.
Credit in docstrings where we build directly on: Riou (presentation calculus,
truncations), Sophie Morel (exterior powers), Andrew Yang (Kähler/cotangent),
Yury Kudryashov (`Fin.Parity` de Rham sign lemma — if used in Stage 2's graded
Leibniz). No collision risk detected: nobody is visibly building algebraic de
Rham anywhere (block A4 NO TRACE re-confirmed at this pin for the complex
itself).
