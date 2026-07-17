# Pure Hodge Structures in Lean 4

[![CI](https://github.com/thebookersmith/pure-hodge-structures-lean4/actions/workflows/ci.yml/badge.svg?branch=main)](https://github.com/thebookersmith/pure-hodge-structures-lean4/actions/workflows/ci.yml)

A Lean 4 / Mathlib formalization of pure rational Hodge structures and the
supporting algebraic and analytic geometry, developed as the foundation of a
long-running program toward a fully-constructed *statement* of the Hodge
conjecture in Lean. To our knowledge, based on a search first conducted
2026-07-01, this is the first formalization of pure Hodge structures in any
proof assistant.

Every declaration is checked by the Lean kernel and depends on at most Lean and
Mathlib's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`) —
never `sorryAx`. There has never been a `sorry` in the load-bearing path, and
raw full-build axiom-audit logs are committed under [`audit/`](audit/) at each
HEAD.

The authoritative, per-claim, machine-readable scope statement is
[`formalization.yaml`](formalization.yaml) (mathlib-initiative format, v0.3).
Treat that file — not this prose — as the live ledger of exactly what is proved,
what is merely constructed, and what is explicitly *not* claimed. This README
gives the human-readable tour and the honesty boundaries; `formalization.yaml`
governs on any conflict.

**This is a research library under active development, not a finished theory.**
The pure-Hodge-structure core is stable; the geometry campaign toward
cohomological realizations is being built outward and is best read together with
the [What is NOT claimed](#what-is-not-claimed) section, which is as important as
anything the library *does* prove.

---

## Contents

- [What is NOT claimed](#what-is-not-claimed)
- [Scope: what the library builds](#scope-what-the-library-builds)
- [Correctness: kernel audit, CI, and the falsifiability device](#correctness-kernel-audit-ci-and-the-falsifiability-device)
- [Tool and computational resource disclosure](#tool-and-computational-resource-disclosure)
- [Building](#building)
- [Repository layout](#repository-layout)
- [Authorship and citation](#authorship-and-citation)
- [License](#license)

---

## What is NOT claimed

This section is deliberately prominent. The library reaches into the immediate
neighborhood of some very large theorems, and the single most important thing a
reader can know is exactly where the constructed objects stop and the classical
theorems begin. Everything below is a *non-claim*: a place where we build maps,
objects, or definitions but do **not** assert the theorem a hasty reader might
expect.

- **The Hodge conjecture is not statable-in-Lean here, and we do not say it is.**
  We do not claim the Hodge conjecture is "now statable." The geometry campaign
  constructs both sides of a Betti–de Rham comparison and a junction morphism
  between them, but a fully-constructed statement of the conjecture is not in
  this library.

- **No comparison theorem, and no comparison isomorphism.** Where the two sides
  of a would-be Betti–de Rham comparison meet, we construct *maps* (the junction
  morphism, the first Chern class map). We do **not** claim any of these maps is
  an isomorphism, and iso-ness is explicitly disclaimed. No de Rham comparison
  theorem, no GAGA-style comparison, no "de Rham's theorem" is proved or
  possessed. The `(2πi)^p` normalization convention is adopted (2026-07-15,
  `TateTwistLayer`); whether the constructed junction realizes it is the live
  unproved computational goal `OfficialJunctionEvaluation`, a named `Prop` that
  is stated, never proved.

- **No GAGA as a theorem.** No analytification-of-schemes-as-a-functor, no
  coherent-sheaf comparison, no Serre GAGA statement is proved. GAGA appears only
  as historical context and as the (unproved, unused) name of the iso-ness that
  the constructed maps are *not* asserted to have.

- **No Hodge decomposition.** The library defines pure Hodge structures
  abstractly (a bigrading of a complexification with conjugation symmetry) and
  builds de Rham and analytic cohomology objects, but it does **not** produce a
  Hodge decomposition on any cohomology theory. No Hodge structure is put on any
  constructed cohomology group.

- **"Neutral Tannakian category" is only ever "the ingredients of."** At weight 0
  the category of pure rational Hodge structures is assembled, as bundled Mathlib
  instances, with the full ingredient list of a neutral Tannakian category
  (abelian, rigid symmetric monoidal, with a faithful exact monoidal fiber
  functor to ℚ-vector spaces). We say "the ingredients of a neutral Tannakian
  category." We do **not** claim a Tannakian category in Mathlib's sense (there is
  no such class in Mathlib), and we prove **no Tannaka reconstruction or duality
  theorem**.

- **No reconstruction, no duality theorem.** The coefficient coalgebra, its
  commutative Hopf algebra, and the associated affine group scheme (functor of
  points) are constructed. **No reconstruction theorem** relating the category to
  the representations of that group is proved or claimed.

- **"Mumford–Tate" is used only with its definitional caveat.** The library
  defines a "Mumford–Tate group scheme" (`MumfordTate.lean`) strictly in the
  sense of its design memo — the affine group scheme of the coefficient Hopf
  algebra — with anchor calibrations. Its agreement with the *classical*
  Mumford–Tate group (the Zariski closure of the Deligne-torus image) is **not
  proven and not asserted anywhere**; the Deligne-torus side is not formalized,
  and every use of the name carries this caveat.

- **No category-level semisimplicity.** We prove an object-level splitting
  property (every polarized object splits every monomorphism into it and
  decomposes as a finite biproduct of simples). We do **not** assert that any
  category is semisimple.

- **The first Chern class map is a `p = 1` map, hedged.** `chernOneF` is a
  constructed map from `H¹` of the units sheaf into the first Hodge-filtration
  step `F¹` of scheme-level de Rham hypercohomology. It is, to our knowledge, the
  first map of cycle-class kind into a cohomology theory in a proof assistant.
  We do **not** identify its source with the Picard group or the Chow group, and
  it is not "the cycle class map of the Hodge conjecture."

- **The manifold dimension is a relative dimension, never Krull dimension.** The
  complex-manifold structure on the ℂ-points of a smooth affine presentation
  carries a relative dimension equal to the rank of the presentation. We never
  phrase this as "dim X" in the Krull sense.

- **Sheaf-cohomology carriers are not called "singular cohomology."** The library
  contains two deliberately distinct cohomology carriers on the analytic
  point-spaces: a singular-cohomology functor (ℚ-dual of Mathlib's singular chain
  complex) and Ext-based sheaf cohomology of constant coefficients. **No
  agreement between the two carriers is asserted in any positive degree**; the
  degree-0 comparison is proved (`SingularDegreeZero`), and agreement in all
  degrees is the named unproved P4. We never use "singular
  cohomology" to name the sheaf-theoretic objects.

- **The de Rham filtration is the naive/brutal filtration.** The filtration by
  brutal truncation carries the naive/brutal qualifier throughout. No
  degeneration, no Hodge-theoretic content, and no comparison is claimed for it.

- **Named-hypothesis inputs are hypotheses, not existence theorems.** Where the
  junction and predicate-shape constructions take analytic inputs, those inputs
  are explicit named hypotheses of *definitions*. No `∃`-Prop asserts their
  existence; nothing here is a vacuously-satisfiable statement dressed as a
  theorem.

- **Explicitly unproved, stated-only propositions.** Fulton's Prop. 1.4
  (proper-pushforward compatibility) is stated as an explicit unproved
  proposition and used nowhere. The classical isomorphism statement that would
  certify a comparison (the analytic–algebraic comparison isomorphism) is, where
  it appears, a named Prop-valued statement that is never proved and never used
  inside any definition.

- **What the library *does* claim, affirmatively.** The value here is not an
  assumption of anything hard: the library *prices* each classical reading of
  its constructed objects as an explicit, named, unproved `Prop` (a comparison
  isomorphism, a junction evaluation, a nonvanishing) rather than assuming it.
  The measurements — which readings need which classical inputs, and where the
  normalization conventions must live — are themselves kernel-checked theorems.
  In short: before attacking the conjecture, the constructed objects can be
  *measured*, and the measurements are proved.

If you find any claim in this repository that overreaches relative to this
section, that is a bug in the prose; please open an issue.

---

## Scope: what the library builds

The library has grown well beyond the original pilot. The tour below is
organized by layer; for the exhaustive, per-declaration statement of scope and
fidelity, read [`formalization.yaml`](formalization.yaml). A single headline
figure: as of the latest audit witness in [`audit/`](audit/), the library
comprises **5,166 kernel-audited declarations** across over one hundred files,
all on the standard three axioms with zero sorries. That number grows; the
`audit/` logs and `formalization.yaml` are the live source of truth, and this
README hardcodes no other counts.

### The pure-Hodge-structure core

- **`QHodgeStructure n V`** — a pure rational Hodge structure of weight `n` on a
  finite-dimensional ℚ-vector space: a family `H (p,q)` of ℂ-submodules of the
  complexification `ℂ ⊗[ℚ] V`, supported on `p + q = n`, forming an internal
  direct sum (`DirectSum.IsInternal`), symmetric under the semilinear conjugation
  `σ`. The semilinear conjugation is built up in stages (real, complex-semilinear,
  rational-coefficient) and packaged as a semilinear equivalence.
- **Examples**: the Tate structures `ℚ(m)`, and a weight-1 elliptic-curve-type
  structure (the first genuinely two-piece example).
- **The Hodge filtration and the structure theorems**: the decreasing filtration
  `F^p`, and the classical equivalence between the bigraded decomposition and the
  `n`-opposed filtration in **both directions with both round trips** (Deligne,
  *Théorie de Hodge II*, §1.2.5) — including the supporting lattice lemma
  `biSup_inf_biSup_le_of_iSupIndep`, which appears to be new to Mathlib and is an
  upstreaming candidate.
- **Polarizations**: the Hodge–Riemann bilinear relations (orthogonality and
  positivity), with both example structures polarized; the splitting theorem
  (every sub-Hodge-structure of a polarized structure is a direct summand via its
  polarization-orthogonal complement); and the stability of polarizations under
  tensor product and dual (`PolarizationTensor`).
- **Integral Hodge structures**: `ZHodgeStructure` over finite free ℤ-modules and
  the integral Tate structure `ℤ(m)`.

### The tensor tower and bundled category instances

Tensor products (weight `n × m → n+m`), duals and internal Hom (dual pieces via
annihilators), Tate twists, evaluation/coevaluation and the double-dual
isomorphism with zigzag identities; associators, unitors and braiding as
morphisms of Hodge structures with the pentagon, triangle and hexagon laws.
These assemble into bundled Mathlib instances: a `MonoidalCategory` (at weight 0),
an `Abelian` instance for every weight and universe, and `BraidedCategory` /
`SymmetricCategory` instances at weight 0, with a faithful, exact, braided
monoidal forgetful **fiber functor** to `ModuleCat ℚ`. At weight 0 this is the
full ingredient list of a neutral Tannakian category, realized as bundled
instances on the single weight-0 category `HodgeStructCat 0` — where the
house-style `NeutralTannakianCategory` instance itself lives — (see the
non-claim above — "ingredients of," never a Tannakian category, never
reconstruction). A graded total category `HodgeStruct`
(all weights, weight as data, bundled `RigidCategory` instance) and a
finitely-supported-families variant `HodgeFamily` (simultaneously abelian and
symmetric monoidal, with its own bundled `RigidCategory` and an exact fiber
functor) round out the tower. A house-style `NeutralTannakianCategory` typeclass
is offered as an **upstream proposal** (not Mathlib-accepted), of which the
weight-0 category is a verified instance.

### Track B: the coefficient Hopf algebra and its group scheme

Right comodules over a coalgebra (no comodule API previously existed in Mathlib)
and their bundled category; the coefficient coalgebra of a fiber functor,
constructed as a coend, carrying a commutative bialgebra structure over ℚ and
completed to a **Hopf algebra** by an antipode from duality of Hodge structures;
and the **affine group scheme** associated to that Hopf algebra, presented via its
functor of points (points in a commutative ℚ-algebra form a group under
convolution, functorially). The **tensor subcategory generated by an object**,
with its **comparison functor** to finite-dimensional comodules over the
coefficient Hopf algebra (`GeneratedSub`), is constructed at framework level — a
constructed functor, with **no reconstruction theorem** relating the category to
the representations of the group. A **Mumford–Tate definition module**
(`MumfordTate`) records the definitional layer. This is infrastructure toward a
Mumford–Tate definition — with **no reconstruction theorem and no Mumford–Tate
claim** in the classical sense; the term is used only with its definitional caveat
(see the non-claims above).

### Algebraic cycles and Chow groups

The graded groups of algebraic cycles on a scheme (free abelian on codimension-`p`
points over Noetherian schemes; pushforward along closed immersions; degree on
zero-cycles), building on and crediting R. D. Giles's cycle-carrier and
order-of-vanishing infrastructure in Mathlib; the order of vanishing at
codimension-one points and the divisor of a rational function (with local
finiteness for arbitrary Noetherian schemes); rational equivalence; and the Chow
group `CH^p(X)` as a quotient with its cycle-class map.

### The geometry campaign toward cohomological realizations

This is the newest and most active layer. It constructs, on the algebraic side:
the algebraic de Rham complex of a commutative algebra with its exterior
differential (`d ∘ d = 0`), de Rham cohomology functorial in the algebra, and the
identification of its degree-`n` term with the `n`-th exterior power of the Kähler
differentials at every degree (`DeRham.exteriorPowerEquiv`, an explicit `B`-linear
equivalence with both round trips — an internal identification of two presentations
of the same ring-level object, with no analytic or Hodge-theoretic content); the
de Rham presheaf on the
small affine Zariski site with the localization theorem; and the **de Rham sheaf
complex of a scheme** (sheaf condition proved via localization), with scheme-level
**de Rham hypercohomology and its Hodge filtration by brutal truncation**. On the
analytic side: the analytic (euclidean) topology on the ℂ-points of a commutative
ℂ-algebra, presentation-independent and functorial, with finite-type point-spaces
Hausdorff, locally compact and second countable; the holomorphic structure sheaf
and holomorphic differential forms with the one-variable disc Poincaré lemma; and
the Fréchet calculus identifying the analytic derivative with the algebraic
Jacobian of a submersive presentation.

Two carriers are then built on the analytic point-spaces — a **singular
cohomology** functor (ℚ-dual of Mathlib's singular chain complex, homotopy-
invariant and natural) and **Ext-based sheaf cohomology** of constant ℚ- and
ℂ-coefficients — as *deliberately distinct* objects, with no agreement in
positive degree asserted (the degree-0 comparison is proved in
`SingularDegreeZero`; all-degree agreement is the named unproved P4).
Hypercohomology of complexes over any abelian category is
constructed (provably extending Mathlib's sheaf cohomology), with the brutal
filtration.

On top of these:

- The **first Chern class map** `chernOneF`, from `H¹` of the units sheaf into the
  first Hodge-filtration step `F¹` of scheme-level de Rham hypercohomology
  (kernel-verified `F¹` membership) — to our knowledge the first map of
  cycle-class kind into a cohomology theory in a proof assistant; the `p = 1`
  logarithmic-differential slice, with **no** Picard/Chow identification claimed.
- The **junction**: a *constructed* morphism (`deRhamJunctionAn`,
  `junctionToBettiOfInputs`) between the de Rham and analytic sides, taking the
  analytic constructions as explicit **named-hypothesis inputs** — a constructed
  map shape, with **iso-ness explicitly not claimed** and nothing asserted to
  exist beyond what is built.
- In dimension one, the constant sheaf ℂ is proved to resolve by the holomorphic
  de Rham complex (analytic-side-internal; no algebraic–analytic comparison).
- At smooth-scheme scope, the constant sheaf ℂ on the analytic point-space of
  **any** ℂ-scheme whose structure morphism is smooth of relative dimension `d` is
  proved to be resolved by the chartwise analytic de Rham complex — the chartwise
  augmentation is proved to be a **quasi-isomorphism** (`ChartsResolution`),
  transporting the model-space polydisc resolution through the glued charts, so
  that sheaf cohomology of ℂ there is computed by the hypercohomology of that
  complex. This is analytic-side-internal: no algebraic–analytic comparison of any
  kind is asserted, and "resolution" is used at exactly this scope and no broader.
- On ℂⁿ for every n, closed jointly-analytic forms of positive degree on
  polydiscs, sup-norm balls, and disc-star-shaped opens have jointly-analytic
  primitives (the several-variables holomorphic Poincaré lemma at exactly that
  scope; analytic-side-internal, no sheaf-level or comparison statement).
- Cartier divisors `CDiv X = H⁰(X, K*/O_X*)` with the class map to `H¹(X, O_X*)`
  (a divisor class is trivial iff it is the divisor of a rational function) and
  the composite divisor-level class into `F¹ℍ²_dR` — with no Picard group
  constructed and the Cartier-vs-Weil relationships carried only as named,
  unproved, unused Props.
- A Hodge-class predicate SHAPE and a conjecture SHAPE on fully constructed
  carriers (`HodgePredicate.lean`), with the two remaining analytic inputs as
  named hypotheses of definitions and the cycle-class map as an explicit
  parameter — **types pinned, nothing asserted to exist, and nothing there makes
  the Hodge conjecture statable.**
- The **localized realization** (`ComparisonLocalize`): the realization of
  localized algebraic differential forms as holomorphic forms on non-vanishing
  loci, and the comparison morphism at the genuine algebraic de Rham sheaf source
  on affine `N`-space — a *constructed* chain map, with **no comparison theorem
  stated or approached** and iso-ness not claimed.
- The **smooth-affine Hodge-class predicate with every input constructed**
  (`HodgeFlagAffine`, `HodgeFlagCertified`): for a smooth affine ℂ-scheme, the
  predicate of `HodgePredicate` is instantiated with *every* object and *every*
  map in the membership constructed — the comparison chain map `u` built chartwise
  from the localized realization, the junction assembled from it, and the analytic
  augmentation `e` proved to be a resolution at this scope (consuming
  `ChartsResolution`, in `HodgeFlagCertified`). The cycle-class map remains an
  explicit free parameter, never an existence-`Prop`, and no cycle-class map at a
  general `p` is constructed; **no junction composite is claimed to be an
  isomorphism** (that is the unproved comparison statement), and **nothing here
  makes the Hodge conjecture statable.**
- The **smooth-proper Hodge-class predicate with every input constructed**
  (`PointEvalOpen`, `LocalChartRealize`, `ProperFormsAssembly`,
  `HodgeFlagProper` — campaign rungs R1–R4): the affine restriction is removed.
  Per-chart section realizations over arbitrary Zariski opens assemble, through
  the same whisker/dense-subsite-adjunction pattern, into a comparison chain map
  at scheme generality (`formsInputProper`), and the certified predicate is
  instantiated at it: `IsHodgeClassProper`, for a ℂ-scheme whose structure
  morphism is smooth of relative dimension `d` and proper, with the analytic
  input certified at exactly the `ChartsResolution.quasiIso_augmentSingleCharts`
  scope. The classical *filtration-form* reading of this predicate (rational
  classes landing in F^p, where on algebraic de Rham cohomology F^p is the
  brutal-truncation image **by definition** — Grothendieck 1966; Deligne LNM
  900 §1) is exactly as strong as the named unproved `Prop` P2 (comparison)
  plus the canonicity of the constructed inputs, and no stronger; the further
  reading as the Clay-text (p,p)-*decomposition* condition additionally costs
  exactly the named `Prop`s P6 (the Hodge–de Rham package: degeneration AND
  opposedness, two independent clauses) and P7 (the truncation-level filtered
  comparison, which bare P2 does not imply); properness is
  carried by the definition and consumed by nothing in its body (it is this
  pin's weakening of the classical projectivity hypothesis); **no map out of
  the algebraic de Rham side is claimed to be an isomorphism or
  quasi-isomorphism**, and **nothing here makes the Hodge conjecture
  statable.**

**Complex-manifold structure on smooth ℂ-schemes' point spaces.** Slice charts
on the ℂ-points of a submersive presentation, via the analytic inverse function
theorem, assemble into a bundled `IsManifold ω` instance, and the affine-stage
charts glue over affine opens: the analytic point-space of **any** scheme whose
structure morphism to `Spec ℂ` is smooth of relative dimension `d` is a
`d`-dimensional ℂ-analytic manifold (`ChartsGlue.lean`), with the affine-space
and 𝔾ₘ anchors instantiated at relative dimension = rank of the presentation
(**never** a Krull "dim X" claim).

### What is explicitly not yet formalized

Per `formalization.yaml`: any Tannaka reconstruction/duality theorem (no such
claim is made); Fulton Prop. 1.4 (stated as an explicit unproved proposition);
variations of Hodge structure; any Hodge structure on a cohomology theory; any
algebraic–analytic comparison or degeneration theorem; and the Picard/Chow
identification of the `c₁` source.

---

## Correctness: kernel audit, CI, and the falsifiability device

Formalization means that correctness does not rest on trusting the authors — human
or AI. Three independent artifacts back that up.

**Kernel checking and axiom hygiene.** Lean's kernel does not trust its
elaborator, its tactics, or the process (human or AI) that produced a proof term;
it independently rechecks each declaration. A proof that type-checks is correct
relative to its stated axioms. On top of that, axiom hygiene is *audited, not
assumed*: `HodgePilot/Tier4.lean` runs `#print axioms` over every listed
declaration, and every one depends on at most the three standard Lean/Mathlib
axioms — `propext`, `Classical.choice`, `Quot.sound` — and never `sorryAx`. There
has never been a `sorry` in the load-bearing path.

**On-disk audit witnesses.** The `audit/` directory holds raw, unedited full-build
logs capturing the complete `#print axioms` output, committed at each HEAD so the
axiom-cleanliness claim has a witness independent of CI and of any session's
self-report. The standing practice is: each integration re-runs the full build at
the new HEAD and commits the log before pushing.

**Continuous integration.** Every push and pull request to `main` runs a full
`lake build` via [`leanprover/lean-action`](https://github.com/leanprover/lean-action)
with Mathlib cache support; the CI badge at the top of this README reflects the
`main` branch. Building `Tier4.lean` — hence the axiom audit — is part of CI.

**The Challenge / Solution falsifiability device.** `Challenge.lean` imports
**only Mathlib** and restates nine headline results — the Deligne 1.2.5 forward
direction, opposedness, the supporting lattice lemma, tensor products, the
splitting theorem from a polarization (the semisimplicity engine), Osgood's
lemma, the one-variable holomorphic Poincaré lemma, the manifold flag on the
ℂ-points of a standard smooth presentation, and the ℚ-valued Čech–Goursat
coboundary theorem on open convex covers of ℂ (a ℚ-valued Čech 1-cocycle is a
coboundary — the wall-closing chain-calculus core) — using nothing but Mathlib
declarations, with `sorry` placeholders. `Solution.lean`
states the byte-identical theorems and proves each one from the library. Building
`Solution` — or running [`leanprover/comparator`](https://github.com/leanprover/comparator)
against [`comparator.json`](comparator.json) — gives an adversarial, kernel-level
certificate that the project proves exactly what these pure-Mathlib statements
say. If it did not, `Solution` would fail to build.

The extension pair `ChallengeExt.lean` / `SolutionExt.lean` (paired by
[`comparator_ext.json`](comparator_ext.json)) does the same for forty-two
headline flags that have no pure-Mathlib spelling — the c₁ map into F¹, the
manifold theorems (affine and all-smooth-scheme), the one-variable resolution,
the junction shapes with their named-hypothesis inputs carried as explicit
binders, the abelian instance, the neutral-Tannakian ingredient list at weight
0 (unbundled into Mathlib vocabulary), the categorical splitting isomorphism,
the Chow group's defining relation, the algebraic de Rham `H⁰` computations,
E1-fullness of the comparison functor at polarizable words, the certified
marriage, the proper-scope marriage (the smooth-proper Hodge-class predicate
is the registry predicate at the constructed data — properness carried,
consumed by nothing), the staged comodule equivalence at per-object
polarizability (constructed-coalgebra codomain; not a reconstruction
statement), the metrizable-scope acyclicity of the sheafified cochain sheaves,
the degreewise sections-versus-cochains identification at paracompact scope
(group-level, one degree at a time; no cohomology-level statement), the
unconditional space-level descent equivalence at metrizable
strongly-locally-contractible scope (sheaf cohomology of the constant ℚ-sheaf
from the global sections of the sheafified cochain complex; no identification
with singular cohomology is stated or implied), the proven site agreement of
the Cartier divisor groups, the divisor cycle-class site-move receipt at the
first-Chern-class carrier, the pairing-shaped assignment on divisor data with
principal vanishing in both slots (not claimed to be the cup product, not
identified with any classical intersection pairing, no canonicity claimed),
unconditional fullness of the comparison functor, the functor-level
comodule equivalence at polarizable scope (plain ℚ-linear; the
monoidal/tensor structures of the two sides are not compared), the
point-divisor cycle class of the projective line in F¹ of its degree-2
algebraic de Rham hypercohomology (membership **by construction** — the
codomain of the shipped map is the filtration step; not claimed nonzero; no
Picard identification), its degree-4 self-pairing value in F² (membership by
construction; not the cup product, not identified with any classical
intersection pairing, no canonicity claimed; not claimed nonzero —
classically the genuine degree-4 cohomology of a curve vanishes, and no
degree-4 nonvanishing will ever be attempted on ℙ¹), the deliberately-trivial
zero-acceptance calibration receipt (entitled exactly as "the zero class is
accepted" and no more), the ring-level two-chart residue nonvanishing (three
named rings only — no scheme, no sheaf, no site, no cohomology group), the
chart isomorphism of the projective line's standard chart ring onto a
one-variable polynomial ring (a ℂ-algebra isomorphism; no smoothness
statement of any kind), and the nonvanishing of the point-divisor class — a
nonzero class in `H¹(X, O^*)` in the sense of Mathlib's `Sheaf.H` (no Picard
group constructed, no degree homomorphism, no comparison with any other
presentation of `H¹`) — packaged with its negative control (the principal
divisor class of the same coordinate function IS zero) and its
`rfl` statement-drift guards, the degree-1 vanishing of the structure-sheaf
carrier at every affine open of ℙ¹ (Mathlib's `Sheaf.H'` sense; nothing
claimed for any other scheme, sheaf, cohomology theory, or non-affine open —
no Serre vanishing in any generality), the vanishing of `H¹(ℙ¹, 𝒪-carrier)`
together with the retirement of the named interference-exclusion `Prop` (the
map `H¹(𝒪) → H¹(Ω¹)` kills every class; constructed carriers only, no
comparison with any other cohomology theory), the retirement of the named
truncation-detection `Prop` (the degree-2 hypercohomology of the
`σ≥1`-truncated de Rham complex is `H¹` of the development's Ω¹-sheaf;
site/carrier bookkeeping, not a comparison), the graded-`c₁`-is-dlog identity
(under that bridge the truncated first-Chern representative of every divisor
class is the `dlog`-induced map on `H¹`), the unconditional nonvanishing of
the `σ≥1`-level representative of the point-divisor cycle class with its
edge-class identification pinned at `ε = 1` (the `σ≥1`-truncated level only;
no canonicity for the exhibited choices), the full-carrier nonvanishing —
`dinfCycleClass` is nonzero in the FULL degree-2 de Rham hypercohomology
carrier, unconditionally — with its negative control (principal classes stay
zero in the full carrier) and `rfl` drift-guard (the constructed carrier
only: no identification with `H²` of any other cohomology theory), the two
strict separations of image subgroups of the exclusion engine
(principal-data image strictly below divisor-data image, at the units
carrier and at the truncated de Rham carrier; certified image-subgroup
statements on constructed carriers — NOT a Chow-variety enumeration, NOT a
classical bounded-degree exclusion), the projectivity-quantified
statement-scope variant with its ℙ¹ receipts (the drift-guard is
definitional agreement on schemes carrying both hypothesis sets, NOT a scope
implication; projective-implies-proper remains unformalized; the witness
predicate carries no claimed equivalence to any classical or pin notion),
the equivalence of the junction-evaluation receipt with its
truncated-witness spelling (an `Iff` of two named unproved `Prop`s — no
junction value computed, neither `Prop` proved, with the `(2πi)^p`
convention adopted (2026-07-15, `TateTwistLayer`) and the receipt that the
constructed junction realizes it (`OfficialJunctionEvaluation`) a named
unproved `Prop`), the chart-generic degree-1 vanishing of the
analytic constant-sheaf carrier at every chart-image open of the projective
line's analytic point-space (Mathlib's `Sheaf.H'` sense; nothing claimed for
any other space, sheaf, cohomology theory, or non-chart open — no Serre
vanishing in any generality), the unconditional wall theorem that the Betti
edge class is nonzero (a nonzero class in the degree-2 sheaf cohomology of the
constant ℚ-sheaf carrier — "Betti" a gloss for constant-sheaf cohomology, no
identification with any other cohomology theory, no junction value computed,
the `2πi` fork untouched), and the twisted mirror of that junction-evaluation
equivalence for the official edge-level receipt (the parked residual
`OfficialEdgeEvaluation` is stated-never-proved, so only its proved
equivalence to the official goal is certified — neither `Prop` proved, the
`(2πi)^p` convention adopted and `OfficialJunctionEvaluation` still a named
unproved `Prop`). These statements
reference project-constructed carriers, so, unlike `Challenge.lean`, the
extension imports `HodgePilot`: the certified claim is "the shipped declaration
inhabits this stated type" (existence flags in `Nonempty` form), which is the
maximal faithfulness available for objects Mathlib does not yet contain. Each
statement carries its full non-claims calibration in its docstring, and
`Challenge.lean` closes with a comment block recording exactly why these flags
admit no Mathlib-only restatement.

**If you are reviewing this repository for correctness**, the artifacts to check
first are: the axiom audit in `HodgePilot/Tier4.lean` and the witness logs in
`audit/`; the CI status; and `Solution.lean` / `comparator.json`. Read the
statements against the mathematics — the kernel guarantees a proof matches its
stated type, not that the type is the right definition.

---

## Tool and computational resource disclosure

This library was produced through human-directed, AI-assisted formalization. This
disclosure is written in the spirit of the **Leiden Declaration on Artificial
Intelligence and Mathematics** (June 2026, DOI
[10.5281/zenodo.20302944](https://doi.org/10.5281/zenodo.20302944); endorsed by
the IMU), whose five values — proof-as-certainty, attribution and accountability,
transparency, shared standards, and community autonomy — this project takes as its
standard, including the Declaration's call for a named tool-and-resource
disclosure and for a human who bears full responsibility for correctness and
attribution.

- **Tools used.** The Lean 4 code and its supporting mathematical design were
  developed with **Claude (Anthropic)** — across several model tiers — driving a
  memo-first pipeline within Claude Code, on a consumer Windows laptop with hosted
  models only. For each module, a design memo fixing the mathematical decisions
  and the Mathlib API signatures is produced first; a drafting agent writes the
  Lean file; and the file is compiled, repaired, integrated, and axiom-audited.
- **Human direction and accountability.** Booker Smith originated and directs the
  project, scopes each module, reviews the direction, the design decisions, and
  every public-facing artifact, and signs off on every release. He is the sole
  voice in all community interaction and takes personal responsibility for the
  released content, including its correctness and its attribution.
- **Every claim is kernel-checked.** No mathematical assertion in this library
  rests on the reliability of the AI. Every declaration is rechecked by the Lean
  kernel and axiom-audited (see [Correctness](#correctness-kernel-audit-ci-and-the-falsifiability-device)),
  and the headline results are additionally pinned by the pure-Mathlib
  Challenge/Solution device. This directly answers the definitional-quality
  question raised by Ilin and Nugent, *Sorries Are Not the Hard Part*
  ([arXiv:2606.13925](https://arxiv.org/abs/2606.13925)): the hard part is whether
  the *statements* are the right ones. Our controls for that are the human review
  of every definition, the kernel audit, the on-disk witnesses, and the
  falsifiability device — and we take that standard as the bar this project must
  answer to.
- **Full methodology.** The per-module division of labor is documented in
  per-module design memos (maintained internally; available to reviewers on
  request) and in the `automation` section of
  [`formalization.yaml`](formalization.yaml); the full methodology, with a
  curated selection of the memos, will appear with the forthcoming paper.
- **Upstreaming.** Any contribution derived from this repository that is proposed
  for Mathlib will be labeled and handled under Mathlib's policy on LLM-assisted
  contributions (including the `LLM-generated` label and any associated review
  requirements) at the time of submission.

---

## Building

Requires [`elan`](https://github.com/leanprover/elan) (the Lean version manager);
it installs the correct toolchain automatically from `lean-toolchain`.

```sh
git clone https://github.com/thebookersmith/pure-hodge-structures-lean4.git
cd pure-hodge-structures-lean4
lake exe cache get   # fetch Mathlib's prebuilt olean cache (recommended)
lake build
```

- **Lean toolchain**: `leanprover/lean4:v4.31.0` (see `lean-toolchain`).
- **Mathlib**: pinned to `v4.31.0` in `lakefile.toml`, resolved in
  `lake-manifest.json`.
- **Default targets**: `HodgePilot` (the library), plus `Challenge` /
  `Solution` and `ChallengeExt` / `SolutionExt` (the falsifiability device
  and its extension).

The first build fetches and compiles Mathlib and its dependencies unless the
prebuilt `.olean` cache is available (`lake exe cache get` fetches it, and is
strongly recommended); CI uses `leanprover/lean-action` with Mathlib cache
support to avoid rebuilding Mathlib from source.

**Windows note (short paths / `MAX_PATH`).** Clone to a short path (e.g.
`C:\projects\`). Mathlib's build tree contains very long file names, and a deep
clone directory can exceed the legacy 260-character `MAX_PATH` limit, which
surfaces as `cache`/build errors like "The system cannot find the path
specified." Alternatively, enable Windows long paths
(`git config core.longpaths true` plus the `LongPathsEnabled` registry setting).

---

## Repository layout

The root `HodgePilot.lean` imports every module below it; `HodgePilot/Tier4.lean`
holds the `#print axioms` audit over the whole library. The `TierN` names reflect
the order in which the original pilot was built (each tier a checkpoint against a
fixed design plan); they are not a public-facing API grouping and may be
reorganized as the library matures. Later modules are named by content. For the
current module list and their per-declaration mapping to classical sources, see
the `alignment` section of [`formalization.yaml`](formalization.yaml); the
directory itself is the definitive index.

```
HodgePilot.lean          -- root module, imports every file below
HodgePilot/
  Tier0..Tier8, Internal, Morphisms, Filtration, Opposed,
  CategoryInstance, Forget, ZHodge, Polarization
                          -- the pure-Hodge-structure core and its category
  Tier4.lean              -- axiom audit (#print axioms) over the whole library
  Tensor, Dual, Rigidity, Monoidal, Braiding, Coherence,
  Abelian, AbelianInstance, Additive, Symmetric, Graded,
  GradedFin, GradedFinTensor, GradedFinExact, GradedFinRigid,
  InternalPi, Semisimple, SemisimplePack, Tannakian
                          -- the tensor tower and bundled category instances
  Comodule, ComodCat, CoeffCoalgebra, CoeffHopf, CoeffAntipode,
  CoeffAnchors, CoeffGroupScheme, MumfordTate
                          -- Track B: comodules, coefficient Hopf algebra,
                             affine group scheme, Mumford-Tate definition
                             (memo-sense; classical agreement NOT claimed)
  Cycle, Div, RatEquiv    -- algebraic cycles, divisors, Chow groups
  DeRham, DeRhamPresheaf, DeRhamLocalize, DeRhamSheaf
                          -- algebraic / sheaf-level de Rham cohomology + F^p
  Analytic, AnalyticGlue, ComparisonAffine
                          -- analytic topology on ℂ-points
  HolomorphicSheaf, DiscResolution, JacobianBridge,
  PolydiscCauchy, PolydiscCauchy2, PolydiscPoincare
                          -- holomorphic sheaf theory, Poincaré (dim 1),
                             SCV incl. the polydisc Poincaré lemma (all n)
  SliceChart, ChartsSmoothAffine, ChartsStandardSmooth, ChartsGlue
                          -- slice charts + the complex-manifold instance,
                             glued to all smooth C-schemes
  SingularCohomology, Betti, Hyper, HyperPullback,
  StalkDetect, PullbackCohomology, PullbackExact
                          -- the two cohomology carriers + hypercohomology
  DLog, CycleClassOne, CartierClass
                          -- logarithmic differential, first Chern class map,
                             Cartier-divisor-level class into F^1
  Junction, JunctionForms -- the constructed de Rham <-> analytic junction
                             + the global-forms hookup of its u-slot
  HodgePredicate          -- the Hodge-class predicate SHAPE and conjecture
                             SHAPE (inputs as named hypotheses; see above)
```

---

## Authorship and citation

Developed by Booker Smith (bookers7@gmail.com,
[github.com/thebookersmith](https://github.com/thebookersmith)), working with
Claude (Anthropic). See the [Tool and computational resource
disclosure](#tool-and-computational-resource-disclosure) above and the git
history for the division of labor commit-by-commit — each AI-assisted commit
carries a `Co-Authored-By: Claude ... <noreply@anthropic.com>` trailer.

The development was shaped by discussion on the Lean Zulip (Simone Melchiorre
Chiarello's complexification-toward-Hodge-theory proposal; Joël Riou's pointer to
Deligne's `n`-opposed filtrations), and builds on and credits R. D. Giles's
algebraic-cycle infrastructure in Mathlib. `or4nge19`'s independent in-progress
work on abstract `n`-opposed filtrations was found during due diligence,
acknowledged, and not used as a basis. Full acknowledgements are in
`formalization.yaml`.

To cite this software, see [`CITATION.cff`](CITATION.cff).

## License

Apache License 2.0. See [`LICENSE`](LICENSE). This matches Mathlib's own license,
on which this project depends.
