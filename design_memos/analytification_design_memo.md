# Design memo — Analytification & singular cohomology of complex points (summit-1 block A6)

*2026-07-08. Recon agent (memo-only; no module shipped). Pin: hodge_pilot Mathlib
(manifest fabf563a, Lean v4.31.0), HEAD `e72bb71`. Every load-bearing claim below is
grep-verified in `.lake/packages/mathlib`; the three risky cores are ELABORATION-VERIFIED
via scratch compiles under `lake env lean` (receipts in §4 — all three GREEN, zero sorries).*

---

## 0. Executive summary

**The summit map undersold this block on both flanks.** Singular homology in the pin is
far past "basic directory": it has **homotopy invariance** (Riou/Odermatt 2026) and an
**Eilenberg–Steenrod `HomologyPretheory` packaging**. And a genuine shock:
**abstract sheaf cohomology (`Sheaf.H` = Ext from the constant sheaf), Čech complexes and
Mayer–Vietoris are already in the pin** (Riou, `CategoryTheory/Sites/SheafCohomology/`),
contradicting summit1_map's "stops short of sheaf cohomology". Singular *cohomology*
remains absent under any name — but dualizing the pin's chain functor is nearly free
(Probe C: functor + homotopy invariance in ~45 lines, compiled clean).

**Route decision: Stage 1 = (i) the analytic topology on ℂ-points of affine schemes.**
The classical subtlety (independence of presentation) was probed and RETIRED: with the
right definition (initial topology from evaluation at *every* element) it is a
~25-line theorem, and the whole Stage-1 core — presentation independence, 𝔸ⁿ(ℂ) ≃ₜ ℂⁿ,
functoriality, closed embeddings from surjections, continuous comparison map to the
Zariski spectrum, T2, and the bridge to scheme-theoretic ℂ-points — **is already compiled**
(Probes A and B, §4). Route (ii) singular cohomology is staged second because its compiled
core (Probe C) is so cheap it rides along nearly free, while its *payoff for A6* ("singular
cohomology of complex points") only exists once the analytic space exists. Stage 1 is
shippable in ONE builder run at unusually low risk: ~85% of its target code is
paste-ready compiled starter code (§6).

---

## 1. Survey: ℂ-valued points of schemes

| Item | Status | Evidence (pin module) |
|---|---|---|
| Morphisms `Spec K ⟶ X` ≃ (point, residue-field embedding) | **IN THE PIN** | `AlgebraicGeometry/ResidueField.lean` — `Scheme.SpecToEquivOfField (K) (X) : (Spec (.of K) ⟶ X) ≃ Σ x, X.residueField x ⟶ .of K`, plus `SpecToEquivOfField_eq_iff` helper |
| Same for local rings | IN THE PIN | `AlgebraicGeometry/Stalk.lean` — `SpecToEquivOfLocalRing` |
| K-points ≃ closed points, K alg. closed, X loc. fin. type | **IN THE PIN (2026, Andrew Yang)** | `AlgebraicGeometry/AlgClosed/Basic.lean` — `pointEquivClosedPoint : {p : Spec (.of K) ⟶ X // p ≫ f = 𝟙} ≃ closedPoints X` (Nullstellensatz-grade; also `residueFieldIsoBase`, `ext_of_apply_eq` for reduced/separated). `closedPoints` lives in `Topology/JacobsonSpace.lean` |
| S-scheme / S-morphism typeclasses | IN THE PIN | `AlgebraicGeometry/Over.lean` — `X.Over S`, `X ↘ S`, `Hom.IsOver`, `asOver` |
| Affine n-space as a scheme | IN THE PIN | `AlgebraicGeometry/AffineSpace.lean` — `𝔸(n; S)`, `homOverEquiv` (S-maps into 𝔸ⁿ ≃ n global sections), `SpecIso` |
| Spec fully faithful, with inverse | IN THE PIN | `AlgebraicGeometry/GammaSpecAdjunction.lean` — `Spec.preimage`, `Spec.map_preimage`, `Spec.preimage_map`, `Spec.map_inj`, `Spec.homEquiv`, `Spec.preimage_comp` |
| Products of points `X(Π Rᵢ) → Π X(Rᵢ)` | IN THE PIN | `AlgebraicGeometry/PointsPi.lean` |
| **Any topology on valued points** | **ABSENT** | zero hits for `analytif`/`GAGA`/`euclidean` (case-insensitive) in all of `Mathlib/AlgebraicGeometry` |
| **Transport of euclidean topology of ℂⁿ onto varieties** | **ABSENT** | nothing; nearest patterns are `WeakDual.CharacterSpace` (`Topology/Algebra/Module/Spaces/CharacterSpace.lean`, needs a *topological* algebra — not applicable) and `MvPolynomial.continuous_eval` (`Topology/Algebra/MvPolynomial.lean` — polynomial maps on ℂ^σ are continuous; load-bearing for us) |
| Geometric fibers machinery | IN THE PIN (new dir) | `AlgebraicGeometry/Geometrically/` (geometrically reduced/integral/…) — useful later for `X(ℂ)` vs `X_red(ℂ)` questions |
| Proj / projective spectrum as scheme | IN THE PIN | `AlgebraicGeometry/ProjectiveSpectrum/Scheme.lean` (+ `Proper.lean`) — Stage-3 raw material |

**Conclusion:** the pin has a complete *algebraic* theory of ℂ-valued points and NOTHING
topological about them. Block A6's first half is genuinely unclaimed, and the algebraic
substrate to hang it on is unusually good (better than when summit1_map was compiled).

## 2. Survey: complex manifolds, singular (co)homology, CW/simplicial

### 2a. Complex manifolds — PARTIAL (unchanged from prior survey, one new find)
`IsManifold I ω M` covers analytic manifolds generically; `Geometry/Manifold/Complex.lean`
has maximum-modulus/Liouville; no holomorphic bundles, no Kähler. **New find:**
`Geometry/Manifold/Sheaf/{Basic,Smooth,LocallyRingedSpace}.lean` — the *structure sheaf of
a manifold* exists (`smoothSheaf`, `smoothSheafCommRing`, stalks, evaluation), BUT
`smoothSheaf` **hardcodes smoothness `∞`** (Smooth.lean:95). The holomorphic structure
sheaf 𝓞_X is therefore a *parametrization refactor* (∞ → ω) of existing machinery, not
new mathematics — relevant to A5 later, NOT needed for Stage 1, which never touches
manifolds (the analytic topology is just a topology).

### 2b. Singular homology — IN THE PIN, much stronger than summit1_map recorded
- `AlgebraicTopology/SingularHomology/Basic.lean` (Andrew Yang 2025):
  `singularChainComplexFunctor C : C ⥤ TopCat.{w} ⥤ ChainComplex C ℕ` for ANY preadditive
  `C` with coproducts (coefficients are an *object* of `C`, e.g. `ModuleCat ℚ`), additive,
  `singularHomologyFunctor C n`, adjunction `Hom(Cₙ(-,X), F) ≃ Hom(X, F(Δ[n]))`, and the
  totally-disconnected computation (`H₀ ≅ ∐ R`, `Hₙ = 0`).
- **`SingularHomology/HomotopyInvariance.lean` (Riou/Odermatt 2026): homotopic maps induce
  homotopic chain maps (`TopCat.Homotopy.singularChainComplexFunctorObjMap`) and equal
  maps on homology.** Summit map said "no explicit link to manifolds/homotopy" — stale.
- `AlgebraicTopology/EilenbergSteenrod.lean` (Scharmberg 2026): `HomologyPretheory` —
  bundled functors `Hₚ i : TopPair ⥤ C`, `H i : TopCat ⥤ C`, boundary `δ`, plus
  `IsHomotopyInvariant` typeclass. Homology-flavored (covariant); NO contravariant/
  cohomology counterpart. `Topology/Category/TopPair` exists.
- Simplicial-set homology with its own homotopy invariance:
  `AlgebraicTopology/SimplicialSet/Homology/{Basic,HomologyZero,HomotopyInvariance,Nondegenerate}.lean`
  (`SSet.chainComplexFunctor`); `TopCat.toSSet`/`SSet.toTop`/`sSetTopAdj` in
  `SingularSet.lean` + `SimplicialSet/TopAdj.lean`.

### 2c. Singular cohomology — ABSENT under any name; ingredients COMPLETE
- Zero hits for `singularCohomology` anywhere. No cochain functor on `TopCat`.
- But every ingredient exists: `Algebra/Homology/Opposite.lean` has
  `HomologicalComplex.opFunctor : (HomologicalComplex V c)ᵒᵖ ⥤ HomologicalComplex Vᵒᵖ c.symm`,
  `homologyOp : K.op.homology i ≅ op (K.homology i)` WITH naturality
  (`homologyOp_hom_naturality`), `Homotopy.op` (does NOT swap the two maps);
  `CategoryTheory/Linear/Yoneda.lean` has `linearYoneda` (the ℚ-dual as an additive
  contravariant functor); `Functor.mapHomotopy`, `Homotopy.homologyMap_eq`
  (`Algebra/Homology/Homotopy.lean:754,830`).
- **Defeq bonus (probe-verified `rfl`): `(ComplexShape.down ℕ).symm = ComplexShape.up ℕ`**
  (both `Rel i j := i + 1 = j`) — op-ing a chain complex IS a cochain complex, no
  reindexing layer. Probe C (§4) assembles all of this into
  `singularCochainFunctor : TopCat.{0}ᵒᵖ ⥤ CochainComplex (ModuleCat ℚ) ℕ` and
  `singularCohomologyFunctor n : TopCat.{0}ᵒᵖ ⥤ ModuleCat ℚ` with homotopy invariance —
  45 lines, compiled clean.
- Universal coefficients: **ABSENT** (zero hits). Eilenberg–MacLane spaces: **ABSENT**.
  Cochain machinery precedents that DO exist: `alternatingCofaceMapComplex`
  (`AlgebraicTopology/AlternatingFaceMapComplex.lean`), group cohomology
  (`RepresentationTheory/Homological/GroupCohomology/`), and Ext
  (`CategoryTheory/Abelian/Ext.lean` + Riou's `Algebra/Homology/DerivedCategory/Ext/`
  — Basic, EnoughInjectives, ExactSequences, ExtClass — all in the pin).

### 2d. THE STRATEGIC SURPRISE — abstract sheaf cohomology is IN THE PIN
`CategoryTheory/Sites/SheafCohomology/Basic.lean` (Riou): for any site `(C, J)`,
`Sheaf.H F n : Type w'` := `Ext^n` from the constant abelian sheaf `ℤ` to `F`
(needs `[HasSheafify J AddCommGrpCat] [HasExt (Sheaf J AddCommGrpCat)]`), plus
`cohomologyPresheaf`, vanishing on injectives. `Cech.lean` has `cechComplexFunctor`
(Čech cochain complexes of a cover, via `FormalCoproduct`); `MayerVietoris.lean` exists.
**Consequence for A6/A5:** the moment Stage 1 gives `X(ℂ)` a topology, sheaf cohomology
of the analytic site `Opens X(ℂ)_an` is *definable* with today's Mathlib (modulo instance
checks — see §8 shape 3). Summit1_map block 3 ("capstone not built", "no Čech at all")
is stale and should be corrected at the next map revision.

### 2e. CW / simplicial infrastructure — IN THE PIN (no homology linkage)
`Topology/CWComplex/Classical/{Basic,Finite,Subcomplex,Graph}.lean` (classical, à la
Hatcher) + `Topology/CWComplex/Abstract/Basic.lean` (via `RelativeCellComplex`, i.e.
`AlgebraicTopology/RelativeCellComplex/`). Model categories (`ModelCategory/`, incl.
`Instances.lean`), quasicategories, anodyne extensions, Kan complexes, subdivision — the
simplicial world is deep. Nothing connects CW structures to singular homology yet.
Not needed for Stages 1–2.

---

## 3. Route decision

**(i) Analytic topology on ℂ-points — CHOSEN for Stage 1.**

The deciding design insight: *do not define* the topology via a chosen presentation
(embed in ℂⁿ, then sweat independence). Define it presentation-FREE as the initial
topology from ALL evaluations — i.e. the subspace topology of
`Hom_ℂ-alg(A, ℂ) ↪ (A → ℂ)` with the product topology — and prove the classical
independence statement as a THEOREM: *evaluation at any generating family is inducing*.
The classical proof (every element is a polynomial in the generators; polynomial maps
`ℂ^ι → ℂ` are continuous) formalizes in ~25 lines via
`Algebra.adjoin_range_eq_range_aeval` + `MvPolynomial.comp_aeval_apply` +
`MvPolynomial.continuous_eval` + `induced_mono`/`induced_compose`/`induced_to_pi`
(all pin names, all compiled — Probe A). The feared subtlety is retired.

Why (i) over (ii):
1. **Risk is now lower on (i), not just comparable**: Probes A+B compile the ENTIRE
   Stage-1 deliverable list including the two items that could have sunk it
   (independence; the CommRingCat/Spec bridge, first try green).
2. **Payoff is the block itself**: A6 is titled "analytification and singular cohomology
   *of complex points*". Route (ii) alone produces a functor with nothing new to eat;
   route (i) produces the new mathematical object (first analytic topology on the
   ℂ-points of an algebraic variety in any proof assistant, as far as the summit map and
   this recon can tell) that (ii), A5, and the eventual period comparison all consume.
3. **(ii) rides along nearly free**: its compiled core (Probe C) is 45 lines. Staging it
   second costs essentially nothing and lets Stage 2 land the A6 junction
   `H^n(X(ℂ)_an, ℚ)` in the same run.
4. Route (i) is pure commutative algebra + general topology — the project's proven
   wheelhouse; no derived-category machinery, no universe hazards.

**(ii) Singular cohomology as a functor — Stage 2** (builder brief seed = Probe C
verbatim; add-ons in §5). Additive/ℚ-linear API is automatic since values are
`ModuleCat ℚ` — the "ring-free additive API" requirement is met by construction; cup
products are explicitly out of scope (never claim ring structure).

---

## 4. Probe receipts (all GREEN, `lake env lean` against the pin, 2026-07-08)

Scratch files (shared scratchpad — note gotcha G6):
`...\scratchpad\an_probe_a.lean`, `an_probe_b.lean`, `an_probe_c.lean`.

| Probe | Contents | Result |
|---|---|---|
| **A** (~160 lines) | `CPoints A := A →ₐ[ℂ] ℂ` (abbrev) + initial topology; `isInducing_toPi`/`isEmbedding_toPi`; `T2Space`; `continuous_ev`; `topology_eq_iInf`; **`isInducing_evalGen` + `injective_evalGen` + `isEmbedding_evalGen` (presentation independence)**; `mvPolynomialEquiv`/`mvPolynomialHomeomorph` (`𝔸ⁿ(ℂ) ≃ₜ ℂⁿ`); `comap` + `continuous_comap`; `toZariski` + `continuous_toZariski`; **`isClosedEmbedding_comap`** (surjection ⇒ closed embedding, incl. range = zero locus via `Ideal.Quotient.liftₐ` + `Ideal.quotientKerAlgEquivOfSurjective`) | **compiles clean** (2 cosmetic unused-binder linter warnings; rename binders to `_`) |
| **B** (~45 lines) | `structMor : Spec (.of A) ⟶ Spec (.of ℂ)`; **`bridge : (A →ₐ[ℂ] ℂ) ≃ {p : Spec (.of ℂ) ⟶ Spec (.of A) // p ≫ structMor A = 𝟙}`** via `Spec.preimage`/`Spec.map_inj`/`Spec.preimage_map`, commutes-field by the G6 idiom (`congrArg CommRingCat.Hom.hom` + `RingHom.congr_fun`) | **compiles clean, first try** |
| **C** (~45 lines) | `dualFunctor := (linearYoneda ℚ QMod).obj (of ℚ ℚ)` (additive by `infer_instance`); **`singularCochainFunctor : TopCat.{0}ᵒᵖ ⥤ CochainComplex (ModuleCat ℚ) ℕ`** := chains ⋙ op ⋙ `opFunctor` ⋙ `mapHomologicalComplex`; **`singularCohomologyFunctor n : TopCat.{0}ᵒᵖ ⥤ ModuleCat ℚ`**; `example : (down ℕ).symm = up ℕ := rfl`; **homotopy invariance of cohomology** (3 lines: `Homotopy.op` → `Functor.mapHomotopy` → `homologyMap_eq`) | **compiles clean, zero warnings** |

---

## 5. Staging

**Stage 1 — `HodgePilot/Analytic.lean`** (ONE builder run; brief in §6). Affine
analytification: everything in Probes A+B, plus `comap_id`/`comap_comp`, the GAGA-lite
seed `evAlgHom : A →ₐ[ℂ] C(CPoints A, ℂ)`, and finite-type stretch consequences
(closed embedding into ℂⁿ ⇒ `LocallyCompactSpace`, `SecondCountableTopology`).

**Stage 2 — `HodgePilot/SingularCochain.lean`** (one run). Probe C verbatim, then:
naturality bookkeeping (`singularCohomologyFunctor` applied to `unop`-friendly wrappers);
point computation `H⁰(pt) ≅ ℚ`, `Hⁿ(pt) = 0` (dualize
`singularChainComplexFunctorIsoOfTotallyDisconnectedSpace` through `dualFunctor`,
land on the alternating-const cochain complex; the pin's
`ChainComplex.alternatingConst` + `alternatingConstHomologyZero` are the model — this is
the one genuinely new proof of the stage; cut candidate); homology↔cohomology pairing
DEFERRED (needs `homologyOp` composition — statement-shape only). Tail (the A6 junction,
needs `import HodgePilot.Analytic`):
`def analyticCohomology (A) [CommRing A] [Algebra ℂ A] (n : ℕ) : ModuleCat ℚ :=
  (singularCohomologyFunctor n).obj (op (TopCat.of (CPoints A)))` — "singular cohomology
of the complex points of an affine variety", one line once both stages exist.

**Stage 3 — quasi-projective extension** (≈2 runs; recon-level sketch, probe before
briefing). Step 1: localization compatibility — for `f : A`,
`CPoints A_f ≃ {φ : CPoints A // φ f ≠ 0}` via `IsLocalization.Away.lift`
(`RingTheory/Localization/Away/Basic.lean`), and this is a HOMEOMORPHISM onto the open
subspace (continuity of `φ ↦ (φ f)⁻¹` on the complement of the zero set). Step 2: for
`X` locally of finite type over ℂ, topologize
`X(ℂ) := {p : Spec (.of ℂ) ⟶ X // p ≫ (X ↘ Spec (.of ℂ)) = 𝟙}` by the FINAL topology
from all `U(ℂ) → X(ℂ)`, `U` affine open; prove cover-independence from Step 1 + Stage-1
functoriality; open immersions ⇒ open embeddings on points; connect to
`pointEquivClosedPoint` (AlgClosed) so the carrier can equivalently be `closedPoints X`.
Step 3 (optional flourish): `ℙⁿ(ℂ)` compact — genuinely wants properness input; defer.
The catenary-style dodge here: Stages 1–2 NEVER depend on Stage 3.

**Where A5 hooks in**: §8. Nothing in Stages 1–3 blocks on A5, and vice versa A5's
recon should start from `Sheaf.H` + `toZariski` + `evAlgHom`.

---

## 6. STAGE-1 BUILDER BRIEF — `HodgePilot/Analytic.lean`

**Mission**: the analytic (euclidean) topology on the ℂ-points of an affine scheme, with
presentation independence as the headline. Write the file EARLY, keep it compiling, build
ONLY `lake build HodgePilot.Analytic` (no `-j`), grep the WHOLE log for `error`, scratch
axiom-audit every public declaration. No commits, no edits to any existing file. The main
session adds the import to `HodgePilot.lean`/`Tier4.lean`.

**Starter code (COMPILED 2026-07-08 against the pin — paste, then adapt):** the full
contents of Probe A and Probe B (§4; files named there). Required adaptations:
1. Namespace: `HodgePilot.Analytic` (replace `ProbeAn`/`ProbeBridge`); module docstring
   crediting nobody (fresh content) but citing Serre's GAGA §1 for the classical
   construction; imports: prefer targeted (`Mathlib.Topology.Algebra.MvPolynomial`,
   `Mathlib.RingTheory.Ideal.Quotient.Operations`, `Mathlib.AlgebraicGeometry.GammaSpecAdjunction`,
   `Mathlib.RingTheory.Spectrum.Prime.Topology`, …) but `import Mathlib`-first while
   iterating is fine — the repo's other modules import targeted; match house style.
2. Rename unused binders flagged by the linter (two spots in Probe A: `left_inv φ`
   pattern in `mvPolynomialEquiv` — actually lines 89–90 of the probe, the equiv fields;
   use `_` where flagged).
3. Universe polish (optional): `isInducing_evalGen` currently takes `{ι : Type u}` tied
   to `A : Type u` (compiled); `injective_evalGen` already takes `{ι : Type v}`. Try
   `{ι : Type v}` on the inducing lemma too (the `MvPolynomial ι ℂ` detour elaborates at
   `max` universes); if it fights, keep `Type u` — do not sink time. Same for
   `mvPolynomialHomeomorph` (probe pins `σ : Type 0`; try `Type v`, keep `Type 0` on friction).

**Deliverables in priority order (cut cleanly from the bottom; 1–7 are compiled):**
1. `CPoints`, `toPi`, `instTopCPoints`, `isInducing_toPi`, `injective_toPi`,
   `isEmbedding_toPi`, `T2Space` instance, `continuous_ev`, `topology_eq_iInf`.
2. **`isInducing_evalGen`, `injective_evalGen`, `isEmbedding_evalGen`** (headline).
3. `mvPolynomialEquiv`, `mvPolynomialHomeomorph` (`𝔸ⁿ(ℂ) ≃ₜ ℂⁿ`).
4. `comap`, `continuous_comap`; add trivial `comap_id : comap (AlgHom.id ℂ A) = id := rfl`
   and `comap_comp` (both should be `rfl`; if not, `AlgHom.ext`-level one-liners).
5. `isClosedEmbedding_comap` (surjective case) — includes `range = zero locus`.
6. `toZariski`, `continuous_toZariski`.
7. `structMor`, `bridge` (Probe B). Optionally restate as
   `bridgeHomeomorph`-ready: transport `instTopCPoints` along `bridge` to the subtype of
   scheme maps via `Equiv.toHomeomorphOfIsInducing`-style `TopologicalSpace.induced` —
   ONLY if quick; otherwise leave the transported topology to Stage 3.
8. GAGA-lite seed: `evAlgHom : A →ₐ[ℂ] C(CPoints A, ℂ)` — carrier
   `fun a => ⟨fun φ => φ a, continuous_ev a⟩`; algebra structure on `C(X, ℂ)` is
   `ContinuousMap.algebra`; hom laws are `ContinuousMap.ext` + `map_*`. (New, easy.)
9. STRETCH (finite type ⇒ good topology): under `[Algebra.FiniteType ℂ A]`, obtain
   `n` and surjective `π : MvPolynomial (Fin n) ℂ →ₐ[ℂ] A` from
   `Algebra.FiniteType.iff_quotient_mvPolynomial''` (double-prime = the `Fin n`
   version, `RingTheory/FiniteType.lean:174`; read-verified), compose
   `isClosedEmbedding_comap π` with `mvPolynomialHomeomorph` to get a closed embedding
   `CPoints A ↪ (Fin n → ℂ)`; conclude `LocallyCompactSpace (CPoints A)`
   (`Topology.IsClosedEmbedding.locallyCompactSpace`,
   `Topology/Compactness/LocallyCompact.lean:208`) and `SecondCountableTopology`
   (`Topology.IsEmbedding.secondCountableTopology`, `Topology/Bases.lean:1153`).
   Homeomorph composition: `IsClosedEmbedding` transported along a homeomorphism —
   `Homeomorph.isClosedEmbedding.comp` or compose the underlying maps; if instance
   plumbing fights, ship the closed-embedding statement alone and cut the two instances.
10. STRETCH: `IsOpenEmbedding`/subtype statement for `{φ // φ f ≠ 0}` (Stage-3 seed) —
    only if time remains; this is Stage 3's first lemma anyway.

**Verification protocol**: as always — full-log grep for `error` (failed defs become
sorry-valued and the tail lies); scratch audit file `#print axioms` for every public
declaration; expect exactly `[propext, Classical.choice, Quot.sound]` everywhere
(`bridge`/`isClosedEmbedding_comap` use `Ideal.quotientKerAlgEquivOfSurjective` which is
`Classical.choice`-based — fine); `git status --porcelain` must show only the new file.

**Docstring calibration**: "analytic topology on the ℂ-points of an affine scheme";
NEVER "analytification of a scheme" (that is Stage 3+), never GAGA, never "complex
manifold structure", never anything about smooth/singular points.

---

## 7. Risk register (top 3)

**R1 — Orphan global instance on a raw Mathlib type.** `instTopCPoints` registers a
`TopologicalSpace` on `A →ₐ[ℂ] ℂ` itself (since `CPoints` is an abbrev). If a future
Mathlib bump adds its own topology on `AlgHom` (CharacterSpace-adjacent work is the
plausible source), we collide. *Probe*: grep at every bump for
`instance.*TopologicalSpace.*AlgHom|→ₐ` in the new pin (add to bump-test checklist).
*Mitigation*: single point of registration (only Analytic.lean declares it); fallback is
a one-line switch to a `structure` wrapper — downstream code uses the `CPoints` name
either way. Accepted for Stage 1 (house style favors abbrev; RatEquiv R4 precedent).

**R2 — Stage-3 gluing / cover-independence** (the only remaining real math risk of the
campaign). The final-topology-over-affine-covers design needs the localization lemma
(`CPoints A_f` = open subspace `{φ f ≠ 0}`) and a Zariski-local argument that two covers
induce the same topology. *Probe before briefing Stage 3*: compile the `A_f` equiv via
`IsLocalization.Away.lift` and its `IsOpenEmbedding` — if the equiv fights, an
alternative carrier for Stage 3 is `closedPoints X` (via AlgClosed's
`pointEquivClosedPoint`) with the topology defined by declaring `U(ℂ) ⊆ X(ℂ)` open per
affine `U` — same math, different plumbing. Stage 1–2 are unaffected either way.

**R3 — Kernel-timeout class at CommRingCat/Spec types downstream** (RatEquiv R1–R4
ledger class). Probe B compiled clean, but downstream USE of `bridge` in rw-chains mixing
`Spec.preimage` with `CommRingCat.Hom.hom` at composite types is exactly the shape that
produced 3-minute kernel timeouts in the Div/RatEquiv run. *Mitigation baked into the
brief*: every bridge fact is its own small generic lemma (the "generic rfl + opaque
instantiation" doctrine); Probe B's `change` + term-mode style is the template; never
`show`-unfold at `Spec`-typed goals. *Probe*: none needed now; first Stage-3 use of
`bridge` should be elaboration-probed.

(Watch-item, not top-3: Stage 2's point computation — dualizing the
totally-disconnected iso — is the only unprobed proof in Stage 2; it has a clean cut
line and the `alternatingConst` model to follow.)

---

## 8. GAGA-lite: statement shapes block A5 will actually demand (no more)

A5 (comparison) should NOT be scoped from classical GAGA. What the A4+A6 stack will
actually ask for, in increasing order, with today's pin status:

1. **"Regular functions are continuous"** — `evAlgHom : A →ₐ[ℂ] C(CPoints A, ℂ)`
   (Stage-1 deliverable 8). This is the germ of the analytification morphism on
   structure sheaves. Shape only; injectivity (for reduced A) is a Nullstellensatz
   statement — do NOT claim until someone proves it (Prop-valued TODO à la
   `ProperPushforwardDiv` is acceptable if A5 wants the name early).
2. **The comparison map of spaces** — `toZariski : CPoints A → PrimeSpectrum A`
   continuous (Stage-1 deliverable 6, compiled). Stage-3 version: `X(ℂ)_an → |X|_Zar`.
3. **Sheaf-cohomology comparison, statement shape**:
   `H^n(Opens |X|_Zar, F) ⟶ H^n(Opens X(ℂ)_an, π⁻¹F)` where `H` is the pin's `Sheaf.H`
   on each site. Definability today requires instance checks:
   `HasSheafify (Opens.grothendieckTopology _) AddCommGrpCat` (should hold — Grothendieck
   abelian sheafification is in the pin) and `HasExt` for the sheaf category (via
   `EnoughInjectives`/derived-category route — Riou's `Ext/EnoughInjectives` is in the
   pin; VERIFY by scratch compile before any claim). Functoriality along the continuous
   map needs sites pullback-pushforward transport — PARTIAL in the pin
   (`TopCat.Presheaf` pushforward exists; site-morphism cohomology transport should be
   probed by the A5 recon agent, not assumed).
4. **The singular–sheaf comparison** (`H^n_sing(X_an, ℚ) ≅ H^n(X_an, ℚ_const)`) — the
   honest hard theorem of A5-lite (needs paracompactness/local contractibility input, or
   the Čech route through `cechComplexFunctor` + `MayerVietoris`). Statement-shape only;
   NEVER promise a proof timeline.
5. Full coherent GAGA — out of scope for the program's horizon; never mention in claims.

---

## 9. New gotchas for the ledger (from this recon's compiles)

- **G1 (`inferInstance` in lemma statements poisons `rw`)**: a lemma stated as
  `(inferInstance : TopologicalSpace T) = …` elaborates its LHS to
  `@inferInstance _ inst`, which never matches the bare instance term in goals. State
  topology-equality lemmas with the NAMED instance (`instTopCPoints A = …`); then `rw`
  works everywhere (used by both `isInducing_evalGen` and `isClosedEmbedding_comap`).
- **G2 (explicit-topology `Continuous` goals fight TC)**: in
  `@Continuous _ _ tExplicit _ f` goals, `continuous_const`/`Continuous.add` etc. make
  the elaborator SYNTHESIZE the registered instance and die on "synthesized instance not
  defeq". Don't fight it: restructure the proof so all `Continuous` facts live at
  instance topologies. Here: replace adjoin-induction-with-foreign-topology by the
  polynomial factorization `ev_a = eval p ∘ res` (`Algebra.adjoin_range_eq_range_aeval`
  → `MvPolynomial.comp_aeval_apply` → `MvPolynomial.continuous_eval`) and compare
  topologies with `induced_mono`/`induced_compose`/`induced_to_pi` directly.
- **G3 (`(down ℕ).symm = up ℕ` is `rfl`)**: op-ing chain complexes lands
  *definitionally* in `CochainComplex Vᵒᵖ ℕ`; `HomologicalComplex.opFunctor` composites
  can be type-ascribed with no reindexing (probe-verified `example := rfl`).
- **G4 (`Homotopy.op` does not swap)**: `Homotopy φ₁ φ₂ → Homotopy (op φ₁) (op φ₂)`;
  with `Functor.mapHomotopy` and `Homotopy.homologyMap_eq`, cohomology homotopy
  invariance is three lines, and `Functor.comp`-map defeq lets `exact` close the functor
  form directly.
- **G5 (`.mp` dot-notation on under-applied theorems)**: `AlgHom.mem_range.mp` parses as
  an unknown CONSTANT (`mem_range` takes `φ` explicit); write `(AlgHom.mem_range _).mp`.
- **G6 (shared scratchpad)**: the session scratchpad is shared across concurrent agents
  and the FS is case-insensitive (`probeA.lean` existed; `ProbeA.lean` would clobber it).
  Prefix scratch files uniquely (`an_probe_*.lean` here).
- **G7 (`smoothSheaf` is ∞-hardcoded)**: the manifold structure-sheaf machinery
  (`Geometry/Manifold/Sheaf/Smooth.lean:95`) fixes smoothness at `∞`; the holomorphic
  structure sheaf needs an ω-parametrization refactor upstream — budget it as a real
  (small) work item when A5 gets there, not as free.
- **G8 (summit-map corrections)**: singular homology HAS homotopy invariance +
  Eilenberg–Steenrod packaging; abstract sheaf cohomology + Čech + Mayer–Vietoris EXIST
  (`CategoryTheory/Sites/SheafCohomology/`); K-points ↔ closed-points Nullstellensatz
  machinery EXISTS (`AlgebraicGeometry/AlgClosed/`). Fold into the next summit1_map rev.

---

## 10. Entitled public-claim sentence (what Stage 1 alone earns)

> "For an arbitrary affine scheme of finite type over ℂ — indeed for `Spec A` of any
> commutative ℂ-algebra — we equip the set of ℂ-points `Hom_{ℂ-alg}(A, ℂ)` with its
> analytic (euclidean) topology, defined presentation-freely as the topology of pointwise
> evaluation, and prove the classical independence theorem: evaluation at any generating
> family is a topological embedding, so any presentation by n generators realizes the
> ℂ-points as a subspace of ℂⁿ, with 𝔸ⁿ(ℂ) ≃ ℂⁿ as a homeomorphism; the construction is
> functorial, surjections of algebras induce closed embeddings of point-spaces, the
> comparison map to the Zariski prime spectrum is continuous, and the ℂ-points coincide
> with the scheme-theoretic sections of `Spec A → Spec ℂ`."

Forbidden vocabulary until later stages: "analytification of a scheme" (Stage 3),
"complex manifold structure on X(ℂ)", "GAGA" in any claim, "singular cohomology of
complex points" (Stage-2 junction), and — as always — "Tannakian" outside the standing
"ingredients of" formula (irrelevant here but the rule stands).

Stage-2 sentence it sets up (for calibration, not for use yet): "singular cohomology
with ℚ coefficients as a contravariant functor on topological spaces, homotopy-invariant,
applied to the analytic space of ℂ-points of an affine complex variety."

---

## 11. Cost estimate

Stage 1: **1 builder run**, low variance (≈85% of target code compiled tonight;
declaration estimate 25–35). Stage 2: 1 run (core compiled; point-computation is the
only open proof). Stage 3: ~2 runs after one localization probe. Junction deliverable
`analyticCohomology` (A6 headline) lands with Stage 2.
