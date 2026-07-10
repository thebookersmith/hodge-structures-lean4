# Design memo — the GENERAL-p cycle class wall: Chern-class calculus in ℍ_dR

*2026-07-08, night. Recon agent (memo-only; no module shipped; no repo files touched).
Pin: hodge_pilot Mathlib manifest fabf563a, Lean v4.31.0. This is the fine-grained
pricing of the wall that `comparison_design_memo.md` §10 names as "Chern classes in
H_dR (projective bundle formula + Whitney) or local-cohomology purity" and that
`cycleclass_design_memo.md` §9 sketches coarsely as L4. Every load-bearing pin claim
below is grep-verified in `.lake/packages/mathlib`; the two decisive uncertainties were
COMPILE-PROBED tonight (§4 — probe 1 fully green incl. axioms-clean ℙ¹_ℚ; probe 2 half
green with the one missing instance named). Context assumed: DeRham/DeRhamPresheaf/
DeRhamLocalize/Hyper shipped; S4(iii) scheme-level ℍ_dR and the W2 p=1 dlog route
(siblings in flight) land as briefed.*

---

## 0. Executive verdict (with unit costs)

**The question:** is general-p Chern calculus at this pin "months, factory-compatible"
as currently believed (comparison memo §10), or does it compress, or does it hit a
genuinely-absent wall?

**The verdict: all three, on different named slices.** The wall is not one block. It
splits into five gates plus an endpoint caveat, and tonight's survey + probes settle
which case each is in:

1. **π\* (cohomology pullback along scheme morphisms) — EXISTS-BUT-UNINDEXED;
   compresses to ≈ 1.5–2.5 units.** Compiled receipt tonight (probe 1, fully green):
   the pin has the whole chain — `RepresentablyFlat (Opens.map f)` is an *instance*,
   `Functor.sheafPullback` exists, `PreservesFiniteLimits` closes by one `apply`,
   `Additive` closes by `rfl` + `left_adjoint_additive`, and `Functor.mapExtAddHom`
   then FIRES, giving `Ext F G n →+ Ext (f⁻¹F) (f⁻¹G) n`. For hypercohomology,
   `Functor.mapDerivedCategory` (exact functors induce functors of derived categories,
   with the `Q`-factorization iso) is also in the pin. This RETIRES the wave-2 Betti
   reading "pullback lacks PreservesFiniteLimits AND Additive" — the instances are not
   *registered*, but they are derivable in ~30 lines (probe file is the starter).
   Standalone value independent of everything else in this memo: functoriality of our
   whole cohomology stack.
2. **The spaces ℙⁿ (absolute and over X) — EXISTS-BUT-UNINDEXED; ≈ 0 + base-change
   plumbing.** Compiled tonight, axioms-clean: `ℙ¹_ℚ := Proj (MvPolynomial.homogeneousSubmodule (Fin 2) ℚ)`
   is a one-liner (the grading abbrev just needs `attribute [local instance]`). The pin's
   2025–26 `Proj` API is rich: affine open cover by `Spec (Away f)₀`, `Proj` functoriality,
   `toSpecZero` (proper), and `fromOfGlobalSections` (maps into Proj from graded global
   sections — the universal-property fragment, stated WITHOUT any O(1)). Relative
   ℙⁿ_X = scheme pullback `X ×_{Spec R} ℙⁿ_R` — pullbacks exist. **General ℙ(E) is
   genuinely absent** (no relative Proj, no projective bundles, Grassmannians are a
   functor-of-points set with representability an explicit TODO) **but the exact gluing
   engine is in the pin**: `RelativeGluingData` (Merten 2025, Stacks 01LH) glues
   compatible families over a locally directed cover into `X ⟶ S` — a bounded 3–6-unit
   campaign, not a wall.
3. **The class ξ = c₁(O(1)) ∈ F¹ℍ²_dR(ℙⁿ_X) — bounded, ≈ 1–2 units on top of W2.**
   No twisted sheaf O(1) exists pin-wide and NONE IS NEEDED: the honest source is the
   hyperplane *Cartier divisor* through W2-S4's `CDiv → H¹(O^*) → F¹ℍ²` machinery
   (skyscraper + extClass), or a direct `H¹(O^*)` element. The line-bundle-as-sheaf
   language stays forbidden either way.
4. **Cup structure — THE core, and it SPLITS:**
   - **G-⌣op, the operator "⌣ξ" and the PBF module maps — plausibly buildable at this
     pin, ≈ 6–10 units, HIGH variance, own recon memo required first.** The route that
     avoids both derived-monoidal and the Čech↔derived comparison: replace the de Rham
     complex by its sheaf-level Čech total complex on the standard (n+1)-cover (a
     termwise-`j_*` resolution, quasi-iso checked on stalks), where ξ HAS an honest
     global chain representative (the dlog transition cocycle); "wedge with that
     representative" is then an honest chain map `Tot → Tot[2]`, and ℍ inverts the
     quasi-iso (`Q` inverts quasi-isos; a `hyperHMap`-of-quasi-iso-is-iso lemma is a
     cheap missing convenience in Hyper.lean). Key point: **defining c_i and stating +
     proving the projective bundle formula needs ONLY (π\*, ⌣ξ) as operators** — the
     PBF maps are `x ↦ (⌣ξ)^i(π*x)` and the defining relation of the c_i reads
     `Σ_i (⌣ξ)^{n-i}(π*(c_i(E))) = 0`. No full ring structure is needed for the
     DEFINITION. This is the sharpest finding of the recon.
   - **G-⌣ring, the graded ring structure on ℍ_dR — GENUINELY ABSENT; months+,
     upstream-shaped. THE WALL, precisely named.** Needed for Whitney, the splitting
     principle, products of cycle classes — i.e. for Chern *calculus* as opposed to
     Chern *classes*. The pin's monoidal toolchain goes surprisingly far — sheaf-level
     tensor of ℚ-module sheaves fires TONIGHT (probe 2 green half), complexes-of-sheaves
     tensor is one named instance away (`(curriedTensor (Sheaf …)).Additive`), and
     `Localization/Monoidal` exists — but it stops exactly at the derived boundary:
     **tensoring derived-category MORPHISMS needs K-flat resolutions / a monoidal
     derived category, and the pin has ZERO K-flat theory** (grep receipts §2.6; only
     KInjective/KProjective). The two honest exits are the full Čech↔derived comparison
     (upstream-shaped; Riou is actively landing SheafCohomology files — HIGH collision
     risk) or derived-monoidal (bigger). Neither is unit-costable from here.
5. **The computations (ℍ_dR(𝔸ⁿ), 𝔾ₘ, ℙⁿ; the PBF proof) — months, factory-compatible,
   as believed. ≈ 8–14 units** via the pin's full Mayer–Vietoris LES + our
   DeRhamLocalize, with the algebraic Poincaré lemma for polynomial ℚ-algebras as the
   base case (real, unshipped, same-kind algebra).

**Endpoint caveat, stated bluntly because the mission is the CYCLE CLASS wall:** Chern
classes of vector bundles are NOT yet the cycle class map at p ≥ 2. The p = 1
coincidence (divisors ↔ line-bundle classes) is exactly why W2 works. To get from
c_i(E) to cl(Z) for a codimension-p cycle Z one classically needs either (i)
purity/Gysin via local cohomology — at this pin `LocalCohomology.lean` is 16
definitions with the Koszul characterization and depth literally in TODO comments,
no Koszul complex, no depth, no sheaf-level theory: genuinely far — or (ii) the
K-theoretic dévissage (resolve O_Z by locally frees + Chern character): syzygies,
finite free resolutions, and K₀ are ALL absent pin-wide (grep receipts §2.7), and ch
needs Whitney = G-⌣ring anyway. **So the general-p CYCLE CLASS map is wall-gated
twice over; the compressible prize short of it is definition-grade c_i.**

**One-sentence answer to the brief:** *general-p Chern calculus is NOT a single
"months, factory-compatible" block: a first-in-any-assistant definition-grade Chern
class c_i of vector bundles via the projective bundle formula compresses to a
plannable ≈ 25–40-unit campaign (two gates probe-retired tonight, variance
concentrated in the ⌣ξ-operator stage), while Whitney/splitting-calculus and the
actual cycle class of codim-p cycles hit two genuinely-absent, precisely-named walls —
the multiplicative structure on hypercohomology (K-flat/derived-monoidal or
Čech↔derived, upstream-shaped) and purity-or-dévissage (local cohomology beyond
definitions; K₀/syzygies: nothing at the pin).*

First two probe-able rungs: (1) the π\*-gate — PROBED TONIGHT, GREEN (§4, probe 1);
(2) the ⌣ξ-gate's two openers — sheaf-level Čech-resolution quasi-iso for a 2-open
cover, and the DR graded product — both staged as probes in §6/R2–R3.

---

## 1. What "general-p Chern calculus targeting our ℍ_dR" decomposes into

Grothendieck's axiomatic route (the standard proof-assistant-shaped one) demands, in
dependency order:

| Gate | Content | Case | Price |
|---|---|---|---|
| G-π | π\* : ℍ_dR(X) → ℍ_dR(P) along π : P ⟶ X | exists-but-unindexed (probe 1 GREEN) | 1.5–2.5 u |
| G-ℙ | ℙⁿ_R, ℙⁿ_X; general ℙ(E) | ℙⁿ compiled tonight; ℙ(E) absent but gluing engine in pin | 0–1 u / 3–6 u |
| G-ξ | ξ = c₁(O(1)) ∈ F¹ℍ²(ℙ(E)) | bounded on top of W2 | 1–2 u |
| G-⌣op | the operator ⌣ξ; PBF module maps | plausibly buildable; own memo first | 6–10 u, HIGH var |
| G-ℍℙ | ℍ_dR(𝔸ⁿ/𝔾ₘ/ℙⁿ); PBF proof (MV induction + five lemma) | months, factory-compatible | 8–14 u |
| G-⌣ring | graded ring on ℍ_dR (Whitney, splitting, calculus) | **genuinely absent — named wall** | not unit-costable |
| G-cl | c_i ⇒ cl(Z) for codim-p cycles (purity OR K₀-dévissage) | **genuinely absent — named wall** | not unit-costable |

The load-bearing structural insight (worked out in §3.1): *the definition of c_i and
the statement+proof of the PBF need only the two OPERATORS π\* and ⌣ξ — not the ring
structure.* The ring structure is needed the moment two general classes must be
multiplied (Whitney's right-hand side, splitting-principle arguments, cl(Z)·cl(W)).
That is where the honest wall stands.

## 2. Survey (receipts; paths relative to `.lake/packages/mathlib/Mathlib/`)

### 2.1 "Chern" anywhere — NO
`grep -ril chern` over the whole pin: 4 files, all false positives (Chernoff bounds in
`Probability/Moments/{Basic,SubGaussian}.lean`, `Tactic/DeriveTraversable.lean`, and
the Chern–Gauss–Bonnet *title* in `docs/1000.yaml`). Nothing Chern-mathematical exists.

### 2.2 Projective objects at the pin
- **`Proj 𝒜 : Scheme`** (`AlgebraicGeometry/ProjectiveSpectrum/{Scheme,Basic,…}.lean`)
  for any `GradedRing 𝒜`, with a modern 2025-26 API layer in `Basic.lean`:
  `Proj.basicOpen`, `awayι : Spec (Away f)₀ ⟶ Proj 𝒜` (open immersion),
  `affineOpenCover`, `stalkIso`, `toSpecZero : Proj 𝒜 ⟶ Spec (𝒜 0)` (and `IsProper
  (Proj.toSpecZero 𝒜)` per comparison memo G8), **`fromOfGlobalSections : X ⟶ Proj 𝒜`**
  given `f : A →+* Γ(X,⊤)` with the irrelevant ideal mapping onto ⊤ (+
  `openCoverOfMapIrrelevantEqTop`, `fromOfGlobalSections_preimage_basicOpen`) — the
  maps-to-projective-space universal-property fragment, in graded-ring language, no
  O(1) required. `Functor.lean`: `Proj.map` functoriality along graded homs +
  `mapAffineOpenCover`, `map_comp`, `map_id`.
- **ℙⁿ_R formable NOW**: `MvPolynomial.homogeneousSubmodule` +
  `MvPolynomial.gradedAlgebra` (an `abbrev`, needs `attribute [local instance]`,
  `RingTheory/MvPolynomial/Homogeneous.lean:608`). Probe 1(e): `Proj
  (homogeneousSubmodule (Fin 2) ℚ)` compiles, `#print axioms` = standard three.
- **Relative Proj / ℙ(E) / projective bundle: ZERO.** `grep -rn "relative
  Proj\|RelativeProj"` → nothing; `grep -rn "ProjectiveBundle|projective bundle" -i` →
  nothing.
- **`RelativeGluingData`** (`AlgebraicGeometry/RelativeGluing.lean`, C. Merten 2025,
  Stacks 01LH): glues a compatible family X_i over a locally directed open cover of S
  into `d.glued ⟶ S` with `cover`, `toBase`, `isPullback_natTrans_ι_toBase` — the
  canonical engine for building ℙ(E) from `ℙⁿ_{U_i}` + `Proj.map`-transition isos.
- **Grassmannians** (`RingTheory/Grassmannian.lean`, K. Lau 2025):
  `Module.Grassmannian` = the SET `G(k, M; R)` of submodules with locally-free rank-k
  quotient, + `Grassmannian.functor` (functor of points on CommAlgCat). Explicit
  TODOs: charts, chart subfunctors, "Grassmannians for schemes and quasi-coherent
  sheaf of modules", representability. So: functor-of-points shell only; nothing
  scheme-level. (ℙ(E)-as-functor = `G(1, ·)` is *statable* language-wise but there is
  no representing scheme and no cohomology of a functor — not a route.)
- **Symmetric algebra**: `LinearAlgebra/SymmetricAlgebra/{Basic,Basis}.lean` +
  `RingTheory/Bialgebra/SymmetricAlgebra.lean` exist, BUT **no grading** (grep
  `GradedAlgebra` in those files: zero; `TensorAlgebra/Grading.lean` and
  `ExteriorAlgebra/Grading.lean` both exist, so the descent-of-grading pattern has
  templates). Proj(Sym E) therefore needs us to build the ℕ-grading — bounded algebra,
  or avoid Sym entirely by gluing trivialized pieces (recommended, §3.2).
- **Twisted sheaves / O(1)/ Serre twist: ZERO** (`grep -rn "Twisted|twisted"` over
  `AlgebraicGeometry/`: no hits).

### 2.3 Vector bundles / sheaves of modules
`Algebra/Category/ModuleCat/Sheaf/`: `Abelian`, `Limits`, `Colimits`, `Free`,
`Generators`, **`LocallyFree`** (`IsLocallyFree`, `LocalGeneratorsData`,
`IsLocallyFreeData`, `quasiCoherentData`), **`Quasicoherent`** (presentation-based),
`ChangeOfRings`, `PullbackContinuous`, `PushforwardContinuous`, `Localization`.
`AlgebraicGeometry/Modules/{Presheaf,Sheaf,Tilde}.lean`: `X.Modules` abelian ✓.
**Absent: tensor/monoidal on `SheafOfModules` (no Monoidal file — confirms W2-G7), dual,
rank function, exact sequences of locally frees (no Euler sequence: grep zero), and any
`Pic`.** "Vector bundle" at this pin = `IsLocallyFree` predicate + trivializing
`LocalGeneratorsData` — enough to INDEX a gluing construction of ℙ(E), not enough for
bundle operations (⊕/⊗/det need the missing monoidal layer; c_i via PBF needs none of
those for a fixed E).

### 2.4 Cohomology infrastructure
- `Sheaf.H` (Ext-based) + `H.map` + `H.equiv₀` + full Mayer–Vietoris LES
  (`Sites/SheafCohomology/{Basic,MayerVietoris}.lean`).
- **Čech** (`Sites/SheafCohomology/Cech.lean`, Riou 2026): `cechComplexFunctor :
  (Cᵒᵖ ⥤ A) ⥤ CochainComplex A ℕ` for a family `U : ι → C` — the bare complex, used by
  NOTHING else in the pin (grep: zero call sites), **no comparison with `Sheaf.H` in
  any degree**. (Same finding as W2-G7; re-verified.)
- **Cup products: ZERO** (`grep -rln "cup product|cupProduct|CupProduct"`: nothing).
  Ext has Yoneda composition `Ext.comp` + `Ext.bilinearComp`
  (`DerivedCategory/Ext/Basic.lean:130,404`) — a *composition* product, not a cup
  product on H(X) (the two coincide only given a multiplication on the coefficient
  object, which is exactly gates G-⌣op/G-⌣ring).
- **`Functor.mapExtAddHom`** (`DerivedCategory/Ext/Map.lean:172`; hypotheses exactly
  `[F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]`) and
  **`Functor.mapDerivedCategory`** (`DerivedCategory/ExactFunctor.lean:36`, with
  `mapDerivedCategoryFactors : Q ⋙ F.mapDerivedCategory ≅ F.mapHomologicalComplex ⋙ Q`)
  — the cohomology-and-hypercohomology pullback carriers. Probe 1(d): fires.
- **Sheaf pullback**: `Functor.sheafPullback` + `sheafAdjunctionContinuous`
  (`Sites/Pullback.lean`), `PreservesFiniteLimits` instance under `[RepresentablyFlat
  G]` (SmallCategories section), and — decisive — **`instance : RepresentablyFlat
  (Opens.map f)`** and **`instance : (Opens.map f).IsContinuous`**
  (`Topology/Sheaves/SheafCondition/Sites.lean:179,202`). Probe 1: the whole chain
  compiles for `AddCommGrpCat`-sheaves on `Opens`-sites, including `Additive` (by
  `rfl` on the pushforward + `Adjunction.left_adjoint_additive`,
  `CategoryTheory/Adjunction/Additive.lean:42`).
- **Spectral sequences (unexpected find, nobody's used it)**: Riou's full
  `Algebra/Homology/SpectralObject/` (9 files: pages, differentials, first page,
  `HasSpectralSequence` with first/third-quadrant *convergence-convention* packaging)
  + `SpectralSequence/{Basic,ComplexShape}.lean` (2026) + **the mapping-cone spectral
  object of any filtered ℤ-cochain complex in the homotopy category**
  (`HomotopyCategory/SpectralObject.lean`: "to any functor ι ⥤ CochainComplex C ℤ
  (e.g. a filtered complex), there is an associated spectral object"). Strategic note:
  this is the natural home for eventual Hodge-filtration bookkeeping (and an
  alternative PBF-proof style), but nothing here removes the product gates; treat as a
  later accelerant, not a route.

### 2.5 The monoidal toolchain (for cup structure) — how far the pin goes
- **`Sites/Monoidal.lean`** (Riou 2024): `Sheaf.monoidalCategory J A` (a def, NOT an
  instance) for `A` braided monoidal closed with `HasWeakSheafify` — sheafified Day
  tensor. **Probe 2(a) GREEN**: fires for `Sheaf (Opens.grothendieckTopology X)
  (ModuleCat.{0} ℚ)` under `attribute [local instance]`. File TODO: monoidal-CLOSED on
  sheaves not yet done ("can already be obtained abstractly using
  `Monoidal.Braided.Reflection`").
- **`Algebra/Homology/Monoidal.lean`** (Riou–Morrison): monoidal structure on
  `HomologicalComplex C c` with `c.TensorSigns`; **`instance : TensorSigns
  (ComplexShape.up ℤ)`** ✓ (`ComplexShapeSigns.lean:181`). **Probe 2(b): blocked at
  exactly `(curriedTensor (Sheaf …)).Additive`** — a single named missing instance
  (derivable-with-work: closedness via Braided.Reflection ⇒ left adjoint in each
  variable ⇒ additive). So *underived* tensor of complexes of sheaves = one bounded
  instance-campaign away (0.5–1.5 u, medium variance).
- **`Localization/Monoidal/{Basic,Braided,Functor}.lean`**: monoidal localized
  categories for a monoidal localizing class. For the derived category the quasi-iso
  class is NOT monoidal for the plain tensor without flatness: **K-flat resolutions =
  ZERO pin-wide** (`grep -rln "KFlat|K-flat|kFlat"`: nothing; only
  `HomotopyCategory/{KInjective,KProjective}.lean`, `DerivedCategory/KInjective.lean`,
  `ModelCategory/`). **This is the precise technical content of the G-⌣ring wall.**
- `AddCommGrpCat` itself has NO tensor-monoidal structure at the pin (only
  `Grp/CartesianMonoidal.lean`); `ModuleCat.{u} R` monoidal **insists `R : Type u`**
  (`ModuleCat/Monoidal/Basic.lean:22-24` "we simplify by insisting both universe
  levels are the same") — gotcha CC-G1. Our ℚ/ℂ-linear sheaf tensor therefore lives at
  universe 0 (fine for the project's schemes) or over a ULifted ring.

### 2.6 Route-(d) inventory (local cohomology / purity)
`Algebra/Homology/LocalCohomology.lean`: 16 def/theorem — `localCohomology` as
colimit-of-Ext against powers of an ideal (two models), functoriality, and nothing
else; the file's own docstring lists the Koszul characterization among unproven
alternatives. **Koszul complex: ZERO** (grep "Koszul": TODO comment in
`RingTheory/Regular/RegularSequence.lean:21` — "TODO: Koszul regular sequences, …,
depth" — and a doc mention in LocalCohomology). **Depth: ZERO. Cohen–Macaulay: ZERO.**
No sheaf-level local cohomology, no vanishing theorems, no purity of any kind.
`RingTheory/RegularLocalRing/` is Defs-only (re-verified, matches W2 receipt).

### 2.7 Endpoint inventory (c_i ⇒ cl(Z) dévissage)
**Syzygies / finite free resolutions: ZERO** (grep "syzygy|Syzygy|FreeResolution":
nothing). **K₀ / Grothendieck group of a category: ZERO** (grep hits are substring
noise). **Coherent cohomology in AlgebraicGeometry/: ZERO** (only the site definitions
+ the ℓ-adic shell `Sites/EllladicCohomology`-style files). Chern character: nothing.

### 2.8 Intersection-theory-adjacent
`AlgebraicCycle`: **ZERO at this pin** (Giles' upstream `#37901` is post-pin; the
chow_stage3 report's merged-vs-pin diff stands). Our own carriers — Cycle.lean
(Z^p graded, free on codim-p points, pushforward, degree), Div.lean (`ordAt`),
RatEquiv.lean (`Scheme.ChowGroup` = CH^p with `cycleClass`, `divCycle`) — are the only
cycle-side objects in the ecosystem. Nothing at the pin connects Z^p (p ≥ 2) to any
cohomology; per §0's endpoint caveat that connection is wall-gated, and the honest
device when the time comes is a named Prop in the RatEquiv/Fulton-1.4 style
(`GeneralCycleClassCompatibility`), stated never claimed.

### 2.9 Our stack — what pullback/products it already affords
- `DeRham.lean`: presented complex — `DR A B n` = free B-module on n-tuples mod Kähler
  relations + alternation; `d` generator-level; **`map (n) : DR A B n →ₗ[A] DR A B' n`
  along `φ : B →ₐ[A] B'`** (cross-scheme functoriality seed); wedge exists ONLY as
  1-form × 1-form → ⋀² (`wedge`, `tupleWedge`, `toExt`, lines 743–903). The general
  graded product `DR^p × DR^q → DR^{p+q}` is *tuple concatenation* on generators —
  same-kind algebra, unshipped (CC-S2). Graded-commutativity = a transposition-count
  off alternation; Leibniz = sign bookkeeping through the presentation.
- `DeRhamPresheaf.lean`: `ModuleCat R`-valued presheaves on `X.Opens` and the affine
  site; restriction = `DeRham.map` along `res φ`. Functoriality given: RESTRICTION
  within one X only. Cross-scheme pullback of the presheaf (for `f : X ⟶ Y` over R:
  componentwise `DeRham.map` along `Γ(Y,V) →ₐ[R] Γ(X, f⁻¹V)`) is unshipped same-kind
  algebra — the chain-map half of CC-S1.
- `Hyper.lean`: `hyperH` generic over abelian C ✓ (so instantiable at
  `Sheaf J (ModuleCat.{0} ℚ)` where the monoidal structure lives — the AddCommGrp
  specialization `sheafHyperH` is not the only door). **Missing convenience:
  `hyperHMap` of a quasi-iso is an iso** (no QuasiIso mention in the file; derivable
  from `Q` inverting quasi-isos) — load-bearing for the ⌣ξ route; add in CC-S1 or
  CC-S5's first hour.

## 3. Routes evaluated

### 3.1 (a) Grothendieck axiomatic PBF — RECOMMENDED, with the operator-cup refinement
As §1's gate table. The refinement that makes it plannable: state the PBF as
"`(x_0,…,x_n) ↦ Σ_i (⌣ξ)^i (π* x_i)` is bijective `⊕_i ℍ^{k-2i}(X) → ℍ^k(P(E))`",
and DEFINE `c_i(E)` as the unique coefficients with
`(⌣ξ)^n(π*1) + Σ_{i≥1} (⌣ξ)^{n-i}(π*(c_i E)) = 0`
(uniqueness = PBF-freeness; `π*1`: the unit class exists — ℍ⁰ has a distinguished
element via `hyperHSingleEquiv` + H⁰; no ring structure invoked). Everything is
operators. Whitney and the splitting principle are NOT part of this route's
deliverable and stay behind G-⌣ring — said out loud in the claims ladder.

### 3.2 (b) Splitting-principle-as-definition — REJECTED
Defining c_i via pullback to a flag/full-splitting bundle needs (i) flag bundles =
strictly more relative-Proj-type gluing than ℙ(E) itself, (ii) the PBF (or
Leray–Hirsch) anyway to prove pullback-injectivity and independence, and (iii)
elementary-symmetric reassembly = products of classes = G-⌣ring. Strictly dominates
route (a) in cost at every gate. (Chern "roots" survive as a bookkeeping device for
LATER lemma statements once G-⌣ring falls; not a definition route.)

### 3.3 (c) c₁-only + formal symmetric functions — REJECTED as a general-p definition
Sums-of-line-bundles do not exhaust vector bundles; without splitting-principle
transport (3.2) this defines c_i on a subclass only. Not a definition of the general-p
cycle class or of c_i(E). No honesty-compatible dodge exists here.

### 3.4 (d) Local-cohomology purity — REJECTED at this pin (receipts §2.6)
The distance is not one wall but a stack of them: Koszul complexes (absent) → depth
(absent, TODO'd) → local cohomology beyond definitions (16-decl file) → sheafy local
cohomology (absent) → purity/Gysin (absent). Genuinely-absent, upstream-shaped,
YEARS-flavored at current ecosystem pace. Do not start. (It remains the
mathematically-preferred eventual route to cl(Z) for non-l.c.i. cycles; record, walk
away.)

### 3.5 (e) Statement-grade dodge for SMOOTH subvarieties — NO CHEAP DODGE EXISTS; here is why
The p = 1 miracle that W2 exploits is that divisors form the H⁰ of a cheap quotient
sheaf (`K^*/O^*`) whose connecting map lands in `H¹(O^*)` — one `extClass`
composition. The codim-p analogue of `K^*/O^*` is exactly the local cohomology sheaf
`ℋ^p_Z` (route d), and the analogue of the connecting map is the purity iso — the
absent machinery IS the dodge's content. The other classical smooth-Z shortcut (Koszul
resolution of O_Z + c_p-of-the-conormal via a Thom-class argument) needs both the
missing Koszul complex and cup products. Per the comparison memo §1 honesty boundary
(definitions must be constructed, a Prop-shaped map is not a map), there is no
statement-grade general-p cycle class at this pin. The honest fallbacks: ship c_i(E)
(this campaign), and/or state the named Prop of §2.8. A "cycle class of a smooth
subvariety" claim should NOT be attempted this year at this pin.

### Decision
**Route (a) with the operator-cup refinement.** Sequenced so that every stage short of
the wall is a standalone flag (functoriality; graded-algebra de Rham; 𝔸ⁿ/𝔾ₘ/ℙⁿ
computations; ξ; PBF for ℙⁿ; PBF for ℙ(E); c_i). G-⌣ring and G-cl are named Props /
future campaigns, never claimed.

## 4. Probe receipts (compiled tonight, `lake env lean` at the pin)

Scratch files (shared scratchpad, `chern_` prefix):

| Probe | File | Contents | Result |
|---|---|---|---|
| **1** | `chern_probe_pullback.lean` | (a) `pullbackAb f := (Opens.map f).sheafPullback AddCommGrpCat _ _` for `f : X ⟶ Y` in TopCat; (b) `PreservesFiniteLimits (pullbackAb f)` via `apply Functor.sheafPullbackConstruction.preservesFiniteLimits` under `attribute [local instance] CategoryTheory.Limits.reflectsLimits_of_reflectsIsomorphisms`; (b') `IsLeftAdjoint` from `sheafAdjunctionContinuous` + `PreservesColimitsOfSize.preservesFiniteColimits.{0,0}`; (c) pushforward `Additive` by `map_add := rfl`; (c') pullback `Additive` by `left_adjoint_additive`; (d) **`(pullbackAb f).mapExtAddHom F G n : Ext F G n →+ Ext (f⁻¹F) (f⁻¹G) n` fires**; (e) **`P1Q := Proj (MvPolynomial.homogeneousSubmodule (Fin 2) ℚ) : Scheme`** | **FULLY GREEN** (zero errors; `#print axioms P1Q` = `[propext, Classical.choice, Quot.sound]`). Iterations: namespace `Limits.` on the reflects-lemma; instances must be REGISTERED not `example`d; `set_option maxHeartbeats/synthInstance.maxHeartbeats 2000000` (bare `infer_instance` on the SmallCategories blanket instance dies at whnf even at 2M — use the `apply`, CC-G3); universe metavars on `preservesFiniteColimits` need explicit `.{0,0}` |
| **2** | `chern_probe_monoidal.lean` | (a) `MonoidalCategory (Sheaf (Opens.grothendieckTopology X) (ModuleCat.{0} ℚ))` via `attribute [local instance] Sheaf.monoidalCategory`; (b) `HomologicalComplex.tensorObj` on ℤ-cochain complexes of such sheaves | **(a) GREEN; (b) fails at exactly `(curriedTensor (Sheaf …)).Additive`** — the one named missing instance (§2.5). Also learned: `MonoidalCategory (ModuleCat.{u} ℚ)` does NOT exist for `u ≠ 0` (CC-G1) |

## 5. Staging (CC-S*; per-stage builder briefs; launch gated on Booker + W2/S4 landings)

- **CC-S1 — cohomology pullback / functoriality module** (1.5–2.5 u; launchable NOW,
  independent of everything else; retires the Betti functoriality cut).
  `HodgePilot/PullbackCohomology.lean`. Starter: `chern_probe_pullback.lean` VERBATIM.
  Deliverables: registered instances (exactness + additivity of `pullbackAb`);
  `Sheaf.H`-pullback `H^n(Y,F) →+ H^n(X, f⁻¹F)` via `mapExtAddHom`; constant-sheaf
  compatibility `f⁻¹(const A) ≅ const A` (both sides left-adjoint to Γ:
  `Adjunction.leftAdjointUniq` — do NOT hand-roll); hypercohomology pullback via
  `Functor.mapDerivedCategory` + `mapDerivedCategoryFactors`; the de Rham chain map
  `f⁻¹K_Y ⟶ K_X` for `f : X ⟶ Y` over R (adjoint form `K_Y ⟶ f_*K_X`: componentwise
  `DeRham.map` along the R-algebra maps of sections — set up on `X.Opens` presheaves
  first, transport along sheafification); composite `pullbackHyperH : ℍ^n_dR(Y) →+
  ℍ^n_dR(X)` with `F^p`-preservation (brutal truncation is termwise — pullback maps
  truncation to truncation definitionally). CUT ORDER: F^p-preservation; then the de
  Rham composite (`Sheaf.H` + derived functoriality alone is still a shipped win);
  NEVER cut the instance pack.
- **CC-S2 — graded product on DR** (1.5–2.5 u). `HodgePilot/DeRhamWedge.lean` (do not
  edit DeRham.lean). `mul : DR A B p →ₗ DR A B q →ₗ DR A B (p+q)` by tuple
  concatenation on generators (well-definedness: the Kähler + alternation relations
  slot-by-slot — the same finite check pattern as `d`); unit, associativity,
  graded-commutativity (`mul_comm_sign`), Leibniz `d_mul`; naturality
  `map_mul` (concatenation commutes with `DeRham.map` on generators — near-rfl);
  presheaf upgrade on `X.Opens` (componentwise + `res` naturality). dlog hooks:
  `dlog_mul_dlog`-style convenience ONLY if free. CUT: presheaf upgrade last-in-first-
  out; core `mul`+`d_mul` not cuttable.
- **CC-S3 — 𝔸ⁿ and 𝔾ₘ computations** (2–3 u). The algebraic Poincaré lemma for
  `MvPolynomial (Fin n) R`, R a ℚ-algebra (homotopy/integration operator on the
  presented complex — design the operator on generators `s•dt`, one integration per
  variable, induction on n); `ℍ⁰ = R`, `ℍ^k = 0 (k>0)` for 𝔸ⁿ; Laurent/`𝔾ₘ` case:
  `H¹ = R·dlog t` (uses DeRhamLocalize + CC-S2's product only for statement polish).
  These are standalone flags ("algebraic de Rham cohomology of affine space computed,
  char 0") and the MV base cases. CUT: general n to n=1,2.
- **CC-S4 — ℙⁿ_X and the class ξ** (2–3 u). `P1Q`-pattern `ℙⁿ_R`; `ℙⁿ_X` by scheme
  pullback along `X ⟶ Spec R`; hyperplane Cartier divisor as `H⁰(K^*/O^*)`-datum on
  `ℙⁿ_R` (integrality of `ℙⁿ_R` over integral R: from the pin's
  Proj API + irrelevant-prime arguments — probe first hour; fallback: build the
  `H¹(O^*)` class directly as the extClass image of the standard-cover unit cocycle
  data on ℙ¹, then transport) then `ξ := c₁(…) ∈ F¹ℍ²_dR` via W2-S3. GATED on W2
  landing. CUT: general n to ℙ¹ (all of ℙ¹'s downstream uses survive; PBF induction
  needs general n eventually).
- **CC-S5 — the ⌣ξ recon memo** (1 memo unit + 2 probes; DO NOT launch the build off
  this memo). Deliverable: `cechrep_design_memo.md` pricing the Čech-representative
  route: (i) sheaf-level Čech resolution `F → Tot(∏ j_* F|_{U_i} …)` for a FINITE open
  cover with quasi-iso proof (stalks; check what stalk-exactness detection the pin has
  for `Opens`-site AddCommGrp/ModuleCat sheaves — `Topology/Sheaves/Stalks.lean` has
  the `_of_stalk` family, `Abelian.lean` nearby); (ii) ξ's representative as a global
  section of Tot² (dlog transition cocycle, W2-S1's `map_dlog` naturality); (iii)
  wedge-with-representative as a chain map `Tot → Tot[2]` (componentwise CC-S2 `mul` +
  Čech front/back-face sign discipline); (iv) `hyperHMap`-quasi-iso-is-iso transport.
  PROBES: 2-open-cover resolution quasi-iso on a toy space; the chain-map square in
  lowest degree. Only after this memo does G-⌣op's 6–10-unit price harden.
- **CC-S6 — ℍ_dR(ℙⁿ) by MV induction** (3–5 u; needs S3, S4; S5's operator for the
  generator statements). ℙ¹ first (two affine lines glued along 𝔾ₘ; the pin's MV LES +
  our localization theorem), then the induction. Claims discipline: without S5, state
  DIMENSIONS only; with S5, "free on ξ-powers" as operator-images.
- **CC-S7 — ℙ(E) via RelativeGluing** (3–6 u, medium-high variance; needs S4).
  `LocalGeneratorsData`-indexed family `ℙⁿ_{U_i}` + `Proj.map` transition isos over
  `U_i ∩ U_j` + `RelativeGluingData` ⇒ `P(E) ⟶ X` with pullback-squares to the pieces.
  Design note: work from trivialization DATA (a chosen `LocalGeneratorsData`), prove
  data-independence ONLY at the level of ℍ (via PBF) or defer it as a named lemma —
  do not fight scheme-level uniqueness first.
- **CC-S8 — PBF** (4–8 u, HIGH variance; needs S1–S7). Statement as §3.1. Proof:
  trivializing-cover induction with MV + five lemma (`Preadditive`/LES tooling in
  pin); base case = S6 relativized over affine U (Künneth-free because the fiber
  computation is a DIRECT ℍ-computation over each affine piece via the localization
  theorem — flag this design decision in the S8 brief: no Künneth theorem exists or
  is needed). CUT: general E to trivial E (= "PBF for ℙⁿ_X", still a first).
- **CC-S9 — c_i definition + operator-level identities** (2–3 u; needs S8).
  `chern : (E-data) → ℍ^{2i}_dR(X)` per §3.1; normalization c_0 = 1-class, c_i = 0 for
  i > rank (PBF bounds); pullback-compatibility c_i(f*E) = f\*(c_i E) (operator
  functoriality, S1); p = 1 consistency with W2's c₁ on line-bundle data. Named Props
  (stated, never used, Fulton-1.4 pattern): `WhitneyFormula`, `SplittingPrinciple`,
  `GeneralCycleClassCompatibility`.

**Total to definition-grade c_i: ≈ 25–40 units** (sum of maxima ≈ 40 incl. S5's
midpoint; sum of minima ≈ 25), spread over months at current cadence — consistent with
"months" but now STAGED, with S1–S4+S6 low-variance and the variance concentrated in
S5's verdict and S8. Global cut ladder (bottom = cut first): S9 → S8-general → S7 →
S6-general-n → S5-build. If S5's memo comes back negative, the campaign stops at
"ℍ_dR(ℙⁿ) computed + ξ constructed + functoriality" — all real flags — and G-⌣op moves
to the named-wall column next to G-⌣ring.

## 6. Risk register (with probes)

- **R1 — S4(iii)/W2 interface drift** (affects S4, S6): this memo assumes the in-flight
  siblings' carriers (`ℍ_dR` on which site; ModuleCat-vs-AddCommGrp value category).
  Hyper is category-generic so the risk is plumbing, not math. MITIGATION: CC-S1's
  module works at both value categories; re-check this memo's §5 against the landed
  S4(iii) report before any launch.
- **R2 — Čech-resolution quasi-iso** (S5 probe 1): stalk-exactness detection for
  `Opens`-site sheaves must be located or built (`Topology/Sheaves/Stalks.lean` has
  stalk machinery; sheaves-on-spaces abelian-exactness-via-stalks needs verifying).
  If the pin detects exactness only via `Sheaf.isLocallySurjective`-style tools, the
  quasi-iso proof reroutes through locally-surjective/injective — bounded but fiddly.
- **R3 — DR product well-definedness volume** (S2): the relation-check matrix
  (concatenation vs Kähler relations in every slot) is bigger than `d`'s; the
  presentation was designed for exactly this pattern, but budget the middle third of
  the stage for it. PROBE: `mul` on `DR A B 1 × DR A B 1` vs the shipped `wedge`
  (they must agree through `toExt` — a consistency check that also validates signs).
- **R4 — integrality of ℙⁿ_R / hyperplane-divisor plumbing** (S4): the W2-S4 Cartier
  machinery needs `[IsIntegral (ℙⁿ_R)]`. PROBE (first hour of S4): synthesize/prove it
  for `R = ℚ`, `n = 1` from the pin's Proj API; fallback named in §5.
- **R5 — `RelativeGluingData` fit** (S7): Merten's engine wants a *locally directed*
  cover and equifibered data; trivializing covers are not canonically directed —
  intersect-and-refine plumbing may dominate. PROBE (before S7 launch): glue
  `ℙ⁰(E) = X` itself (rank-1 E, trivial gluing) end-to-end to exercise the API.
- **R6 — Riou collision** (S5/G-⌣ring adjacent): he authored the Čech complex file,
  the monoidal-sites file, AND the spectral-sequence stack, all 2024–26; a
  Čech↔derived comparison PR from him would be both a gift (retires G-⌣ring's gate)
  and a scoop-risk for S5's machinery. Standing order: diff `Sites/SheafCohomology/`
  against upstream master before launching S5's build (15 min, same ritual as
  Raph-DG).
- **R7 — universe rigidity of the monoidal layer** (CC-G1): everything
  product-adjacent must live at universe 0 or ULift the coefficient ring. Our schemes
  are Type-0 objects in practice; declare `u = 0` in all S5+ briefs and move on.

## 7. Entitled-claims ladder (each rung = sayable only after that stage ships + audits)

1. After CC-S1: "pullback maps on sheaf cohomology and on de Rham hypercohomology
   along morphisms of schemes (functoriality of the theory)." NEVER "comparison" in
   any form.
2. After CC-S2: "the algebraic de Rham complex of a commutative algebra as a
   graded-commutative differential algebra, presheaf-compatibly." NO "cohomology
   ring" — the product does NOT descend to ℍ without G-⌣ring, and we do not claim it.
3. After CC-S3: "algebraic de Rham cohomology of affine n-space over a ℚ-algebra
   computed (algebraic Poincaré lemma); de Rham cohomology of 𝔾ₘ computed, generated
   by dlog t."
4. After CC-S4: "projective n-space over a base as Proj, and the hyperplane class in
   `F¹ℍ²_dR(ℙⁿ)`." (For the class: same source-honesty as W2 — it is a Cartier/`H¹(O^*)`
   class; "Picard group"/"line bundle O(1)" remain forbidden.)
5. After CC-S6: "the algebraic de Rham hypercohomology of ℙⁿ computed" — with
   ξ-power generator phrasing ONLY if S5 shipped; dimensions-only otherwise.
6. After CC-S8 (general E): "the projective bundle formula for algebraic de Rham
   hypercohomology, stated and proved via pullback and hyperplane-class operators."
7. After CC-S9: "Chern classes c_i of vector bundles (locally free sheaves of
   modules) in algebraic de Rham hypercohomology, defined by the projective bundle
   formula — to our knowledge the first Chern classes above degree one in any proof
   assistant." IMMEDIATELY followed, always: "The Whitney sum formula and the
   splitting principle are not formalized (they require a multiplicative structure on
   hypercohomology absent from the pinned Mathlib and recorded as named statements),
   and no cycle class map on CH^p for p ≥ 2 is constructed or claimed — the
   Chern-class-to-cycle-class step additionally requires purity or K-theoretic
   dévissage, which exist nowhere in Lean."

FORBIDDEN at every rung: "cup product"/"cohomology ring" (until G-⌣ring falls),
"Whitney", "splitting principle", "Chern character", "Grothendieck–Riemann–Roch",
"intersection theory", "the cycle class map of the Hodge conjecture", "cycle class of
a subvariety" (any p ≥ 2), "Picard group"/"line bundle" as constructed objects, plus
the whole standing list (no unqualified Tannakian, no reconstruction, no Fulton 1.4
proven, no GAGA-as-done, no comparison theorems, no Hodge decomposition, no
Mumford–Tate, no "statable").

## 8. New gotchas (ledger candidates, CC-G*)

- **CC-G1 (ModuleCat monoidal universe rigidity)**: `MonoidalCategory (ModuleCat.{u} R)`
  exists only for `R : Type u` (file header says so explicitly). ℚ/ℂ-linear sheaf
  tensor ⇒ universe 0, or `ULift` the ring. Probe-2 receipt.
- **CC-G2 (`Sheaf.monoidalCategory` is a def)**: `attribute [local instance]
  Sheaf.monoidalCategory` makes `MonoidalCategory (Sheaf (Opens.grothendieckTopology X)
  (ModuleCat.{0} ℚ))` synthesize (probe-green). The complexes-of-sheaves tensor then
  fails at exactly `(curriedTensor (Sheaf …)).Additive` — derivable via monoidal-closed
  reflection (`Monoidal.Braided.Reflection`, per the file's own TODO), not registered.
- **CC-G3 (sheafPullback exactness: apply, don't synthesize)**: the SmallCategories
  blanket instance dies at whnf even with 2M heartbeats when reached through
  `infer_instance` on a `def`-wrapped functor; the working incantation is
  `attribute [local instance] CategoryTheory.Limits.reflectsLimits_of_reflectsIsomorphisms in
  instance : PreservesFiniteLimits … := by unfold …; apply
  Functor.sheafPullbackConstruction.preservesFiniteLimits`. Register the instances
  once per module; downstream `mapExtAddHom` then fires by synthesis.
- **CC-G4 (adjoint additivity pattern)**: pushforward `Additive` is `map_add := rfl`;
  pullback `Additive` is `(….sheafAdjunctionContinuous …).left_adjoint_additive`.
  `PreservesColimitsOfSize.preservesFiniteColimits` MUST get explicit universes
  (`.{0,0}`) or the declaration dies on universe metavariables.
- **CC-G5 (doc-comment vs `attribute … in`)**: a `/-- … -/` doc comment cannot precede
  `attribute [...] in` (parse error "expected 'lemma'") — same family as the
  set_option-before-docstring gotcha; use plain `--` comments on probe decls.
- **CC-G6 (ℙⁿ formation)**: `MvPolynomial.gradedAlgebra` is an `abbrev`, NOT an
  instance — `attribute [local instance]` it, then
  `Proj (MvPolynomial.homogeneousSubmodule (Fin (n+1)) R) : Scheme` elaborates
  directly, axioms-clean. No `GradedRing` plumbing needed beyond that.
- **CC-G7 (survey)**: pin has NO Chern anything, NO relative Proj / ℙ(E) / projective
  bundles, NO O(1)/twisted sheaves, NO grading on SymmetricAlgebra (Tensor/Exterior
  have Grading files — descent template), NO tensor on SheafOfModules, NO cup
  products, NO Čech↔derived comparison (bare `cechComplexFunctor` only, zero call
  sites), NO K-flat, NO Koszul complex (TODO comment only), NO depth, NO syzygies/
  free resolutions, NO K₀, NO coherent cohomology, NO AlgebraicCycle; pin HAS
  modern Proj API incl. `fromOfGlobalSections` + `affineOpenCover` + `Proj.map`,
  `RelativeGluingData` (Stacks 01LH), `Module.Grassmannian` (functor-of-points set),
  `MvPolynomial.gradedAlgebra`, `Sites/Monoidal`, `Homology/Monoidal` +
  `TensorSigns (up ℤ)`, `Localization/Monoidal`, full `SpectralObject`/
  `SpectralSequence` machinery incl. the mapping-cone spectral object of filtered
  complexes (Riou, unused pin-wide), `KInjective/KProjective`,
  `RepresentablyFlat (Opens.map f)` + `(Opens.map f).IsContinuous` instances,
  `Functor.sheafPullback` + adjunction, `Functor.mapExtAddHom`,
  `Functor.mapDerivedCategory`, `Ext.bilinearComp`.

## 9. Cost summary

| Slice | Units | Case |
|---|---|---|
| CC-S1 functoriality (π\*) | 1.5–2.5 | exists-but-unindexed (probe 1 GREEN) |
| CC-S2 DR graded product | 1.5–2.5 | same-kind algebra |
| CC-S3 𝔸ⁿ/𝔾ₘ computations | 2–3 | same-kind algebra |
| CC-S4 ℙⁿ_X + ξ | 2–3 (gated on W2) | ℙⁿ compiled tonight; class bounded |
| CC-S5 ⌣ξ recon + probes | 1 + probes | price hardens only after this |
| CC-S5' ⌣ξ build (if memo positive) | 6–10, HIGH var | plausibly buildable, no new upstream math |
| CC-S6 ℍ_dR(ℙⁿ) | 3–5 | months-factory-compatible confirmed |
| CC-S7 ℙ(E) gluing | 3–6 | absent-but-engine-in-pin |
| CC-S8 PBF | 4–8, HIGH var | factory-compatible |
| CC-S9 c_i definition | 2–3 | factory-compatible |
| **Definition-grade c_i total** | **≈ 25–40** | plannable campaign |
| G-⌣ring (Whitney/splitting/calculus) | not unit-costable | **genuinely absent: K-flat/derived-monoidal or Čech↔derived — named wall** |
| G-cl (c_i ⇒ cycle class of cycles, p ≥ 2) | not unit-costable | **genuinely absent: purity (local cohomology defs-only) or K₀+syzygies (zero) — named wall** |
