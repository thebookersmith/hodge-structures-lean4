import Mathlib
import HodgePilot

/-! # Challenge extension: the headline flags

Extends the falsifiability device (`Challenge.lean` / `Solution.lean` /
`comparator.json`) with the headline results that have no pure-Mathlib
spelling: the geometry flags A–D (the c₁ map, the two manifold theorems, the
n = 1 resolution, the junction shapes), the flags E–M (the abelian
instance, the neutral-Tannakian ingredient list at weight 0, the categorical
splitting, the Chow group's defining relation, the algebraic de Rham `H⁰`
computations, E1-fullness of the comparison functor at polarizable words,
the certified marriage, the proper-scope marriage, and the staged comodule
equivalence at polarizable objects), the flags N–U (the metrizable-scope
acyclicity of the sheafified cochain sheaves, the degreewise
sections-versus-cochains identification at paracompact scope, the
unconditional space-level descent equivalence, the proven site agreement of
the Cartier divisor groups, the divisor cycle-class site-move receipt, the
pairing-shaped assignment on divisor data with principal vanishing in both
slots, unconditional fullness of the comparison functor, and the
functor-level comodule equivalence at polarizable scope), and the flags
V–Z2 (the ℙ¹ golden-path headliners: the point-divisor cycle class of
the projective line in `F¹` with membership by construction, its degree-4
self-pairing value in `F²` with membership by construction, the
deliberately-trivial zero-acceptance calibration receipt, the ring-level
two-chart residue nonvanishing, the chart isomorphism of the standard
chart ring, and the nonvanishing of the point-divisor class in
`H^1(X, O^*)` in the sense of Mathlib's `Sheaf.H`, with its falsifier
suite), and the flags AA–AI (the interference-and-nonvanishing arc with
its consumers: the affine vanishing of the structure-sheaf carrier at
every affine open of ℙ¹, the `H¹(ℙ¹, 𝒪-carrier)` vanishing with the
retirement of the named interference-exclusion `Prop`, the retirement of
the named truncation-detection `Prop`, the graded-`c₁`-is-dlog identity,
the unconditional `σ≥1`-level nonvanishing with its edge-class
identification, the FULL degree-2 nonvanishing of the point-divisor
cycle class with its falsifier suite, the two strict separations of the
exclusion engine's image subgroups, the projectivity-quantified
statement-scope variant with its ℙ¹ receipts, and the
junction-evaluation receipt equivalence). Statements here
carry `sorry`;
`SolutionExt.lean` states the identical theorems witnessed by the shipped
declarations; `comparator_ext.json` pairs them.

## Device-faithfulness note

The pure-Mathlib challenges of `Challenge.lean` (Challenges 1–8) restate
their claims in **pure Mathlib** (only `import Mathlib`), because their
subjects — bigradings of `ℂ ⊗[ℚ] V`, polarization data, functions on `ℂⁿ`,
ℂ-points of a Mathlib presentation — are expressible with Mathlib
primitives alone.  The flags below are about **objects the project
constructs** (`unitsAffineH`, `hyperHdR`, `hodgeFiltrationDR`, `CPoints`,
`SPoints`, `IsManifold` on the ℂ-points atlases, `anTop`, `bettiC`, the
analytic/algebraic de Rham complexes, the junction template, the category
`HodgeStructCat`, the cycle/Chow tower, the Hodge-class predicates, the
comparison functor `toComod`, the sheafified cochain complex and its
global-sections layer, the constant `ℚ`-sheaf carrier, the Cartier divisor
groups on their two sites, the ℤ-module pairing carriers, the
projective-line object `p1` with its divisor datum and classes, the chart
rings `HomogeneousLocalization.Away`, the presented Kähler-form modules of
the two-chart triple, the smooth-proper Hodge-class predicate at the
zero class, the structure-sheaf carrier `deRhamSheafSpace φC 0` with its
free-Yoneda anchors, the `σ≥1`-truncated hypercohomology carriers and
their truncation bridges, the exclusion engine's image subgroups, the
projectivity-witness and statement-scope predicates, and the named
junction-evaluation receipt `Prop`s).  None of
these has a pure-Mathlib spelling —
they are precisely the project's new-to-the-ecosystem content.  So, unlike
the pure-Mathlib challenges, these challenge statements **must import
`HodgePilot`**: the honest
device shape here is "the shipped declaration inhabits this stated type",
certified by a `theorem` whose statement is (definitionally) the shipped
declaration's type and whose `SolutionExt` witness is the shipped declaration
itself.  This is a genuine divergence from the pure-Mathlib restatement
pattern; it is the maximal faithfulness available for constructed objects.
A comparator that wants a Mathlib-only surface for these flags cannot have
one without first upstreaming the carriers.  For this reason the extension
lives in its own module pair — `Challenge.lean` itself remains
imports-Mathlib-only, exactly as `formalization.yaml` documents it.

Each theorem's docstring states precisely what IS and what is NOT claimed.
Every disclaimer is copied from the source module's own claim-discipline
section (verbatim in substance), so the device carries the same calibrations
the modules do.

**Integration status.**  Every flag statement below references a declaration
shipped and imported by the `HodgePilot` root, per `formalization.yaml` and
the full-build axiom witness `audit/axiom_audit_full_build_2026-07-15_4646.log`,
in which each referenced declaration appears with the standard axiom
footprint.
-/

noncomputable section

open CategoryTheory MonoidalCategory Limits AlgebraicGeometry TopologicalSpace
  Opposite HomogeneousLocalization
open HodgePilot HodgePilot.Analytic HodgePilot.Betti HodgePilot.DeRhamPresheaf
  HodgePilot.DeRhamSheaf HodgePilot.Hyper HodgePilot.StalkDetect HodgePilot.Junction
  HodgePilot.DLog HodgePilot.CycleClassOne HodgePilot.ChartsSmoothAffine
  HodgePilot.ChartsGlue HodgePilot.DiscResolution
  HodgePilot.HodgeFlagCertified HodgePilot.HodgeFlagAffine
  HodgePilot.HodgeFlagProper HodgePilot.HodgePredicate
  HodgePilot.AnalyticFormsCharts
  HodgePilot.SingularResolution HodgePilot.CochainAcyclic HodgePilot.CochainGlobal
  HodgePilot.AcyclicDescent HodgePilot.DescentUnconditional
  HodgePilot.CartierClass HodgePilot.CycCarrier HodgePilot.CyclePairing
  HodgePilot.ProjectiveLine HodgePilot.ProjectiveLineUnits
  HodgePilot.CalibrationZero HodgePilot.TwoChartResidue
  HodgePilot.ProjectiveLineGraded HodgePilot.ProjectiveLineDetection
  HodgePilot.AffineVanishing HodgePilot.InterferenceProof
  HodgePilot.GradedEdgeProof HodgePilot.FullNonvanishing
  HodgePilot.ExclusionEngine HodgePilot.ProjectivityWitness
  HodgePilot.StatementScope HodgePilot.PredicateAcceptance
  HodgePilot.JunctionEvaluation
open scoped Manifold ContDiff

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 1000000

attribute [local instance] MvPolynomial.gradedAlgebra

universe u v

namespace ChallengeExt

/-! ## Flag A — the first Chern class map into `F^1` (`CycleClassOne.lean`)

Source: `HodgePilot.CycleClassOne.chernOneF`.
-/

/-- **Challenge A** (first Chern class map, landing in `F^1` by construction).
For a scheme `X` with a base ring hom `φ : R →+* Γ(X, ⊤)`, there is an additive
map
`c₁ : H^1(X, O_X^*) →+ F^1 ℍ^2_dR(X)`
from the sheaf cohomology of the units sheaf on the small affine Zariski site
into the first step of the **naive (brutal-truncation)** Hodge filtration of the
algebraic de Rham hypercohomology — the `F^1`-membership holding by construction
(the map factors through the brutal truncation `σ≥1 Ω^•`).

WHAT IS CLAIMED: exactly the existence (stated in Nonempty form) of this additive map with this codomain,
via dlog.  WHAT IS NOT CLAIMED, each calibration load-bearing and copied from
`CycleClassOne.lean`'s own claim-discipline section:
* the source is the sheaf cohomology `H^1` of the units sheaf **on the small
  affine Zariski site**; its identification with `H^1` on the small Zariski site
  is NOT provided;
* `H^1(X, O_X^*)` is classically the Picard group, but **no Picard group is
  constructed and no such identification is claimed** (no `Pic`, no line
  bundles, no tensor product of sheaves of modules appear anywhere);
* the target filtration is the **naive** (brutal-truncation) filtration; **no
  degeneration, no Hodge decomposition, and no comparison theorem with any
  other cohomology theory** is formalized, claimed, or implied;
* this is **not** a cycle class map on a Chow group (no `CH^1`, no divisors, no
  rational equivalence); nothing here makes the Hodge conjecture statable. -/
theorem chernOneF_exists
    {R : Type*} [CommRing R] {X : Scheme} (φ : R →+* Γ(X, ⊤)) :
    Nonempty (unitsAffineH X 1 →+ hodgeFiltrationDR φ 1 2) :=
  sorry

/-! ## Flag B — the manifold theorem for smooth affine ℂ-schemes
(`ChartsSmoothAffine.lean`)

Source: `HodgePilot.ChartsSmoothAffine.isManifold_smoothAffineScheme`.
-/

/-- **Challenge B** (manifold flag, smooth affine ℂ-scheme). If the structure
morphism `Spec S ⟶ Spec ℂ` is smooth of relative dimension `d`
(`AlgebraicGeometry.SmoothOfRelativeDimension d`), then the analytic space of
ℂ-points `CPoints S` is a `d`-dimensional ℂ-analytic (`ω`) manifold modeled on
`ℂᵈ`, with respect to the atlas of patch charts
(`chartedSpaceSmoothAffineScheme`).

WHAT IS CLAIMED: exactly `IsManifold 𝓘(ℂ, Fin d → ℂ) ω (CPoints S)` for that
atlas.  WHAT IS NOT CLAIMED, copied from the module's scope-discipline section:
* here `d` is the **relative dimension** of the smooth structure (the rank of
  the Kähler module Ω¹ on each patch); **no Krull-dimension statement** is made
  or claimed anywhere;
* only the charted-space and `IsManifold` structures are constructed: **no
  analytic-space or structure-sheaf refinement**, no smooth-locus statement for
  non-smooth schemes, and **no relation of these manifolds to any cohomological
  structure** is made or claimed. -/
theorem manifold_smoothAffineScheme
    (S : Type) [CommRing S] [Algebra ℂ S] (d : ℕ)
    [SmoothOfRelativeDimension d (structMor S)] :
    @IsManifold ℂ _ (Fin d → ℂ) _ _ (Fin d → ℂ) _ 𝓘(ℂ, Fin d → ℂ) ω (CPoints S) _
      (chartedSpaceSmoothAffineScheme S d) :=
  sorry

/-- **Challenge B2** (manifold flag, all smooth ℂ-schemes; `ChartsGlue.lean`).
If the structure morphism `sX : X ⟶ Spec ℂ` of a scheme `X` is smooth of
relative dimension `d`, the analytic point-space `SPoints sX` (the
scheme-theoretic ℂ-points with the final topology from all affine charts) is a
`d`-dimensional ℂ-analytic (`ω`) manifold modeled on `ℂᵈ`, with respect to the
glued atlas (`chartedSpaceSPointsSmooth`).

WHAT IS CLAIMED: exactly `IsManifold 𝓘(ℂ, Fin d → ℂ) ω (SPoints sX)` for the
glued atlas.  WHAT IS NOT CLAIMED, copied from `ChartsGlue.lean`'s own
scope-discipline section: `d` is the **relative dimension** throughout (**no
Krull-dimension statement** is made or claimed anywhere); the charted-space
and `IsManifold` structures are the only structures constructed (**no
analytic-space or structure-sheaf refinement** on `SPoints sX`, no smooth-locus
statement for non-smooth `X`, **no relation to any cohomological structure**,
and **no comparison theorem of any kind** is stated, implied, or approached). -/
theorem manifold_sPointsSmooth
    {X : Scheme} (sX : X ⟶ Spec (CommRingCat.of ℂ)) (d : ℕ)
    [SmoothOfRelativeDimension d sX] :
    @IsManifold ℂ _ (Fin d → ℂ) _ _ (Fin d → ℂ) _ 𝓘(ℂ, Fin d → ℂ) ω
      (SPoints sX) _ (chartedSpaceSPointsSmooth sX d) :=
  sorry

/-! ## Flag C — the n = 1 resolution theorem (`DiscResolution.lean`)

Source: `HodgePilot.DiscResolution.analyticDeRhamEquiv`.
-/

/-- **Challenge C** (the one-variable resolution: sheaf cohomology of the
constant sheaf `ℂ` on the complex plane is computed by the holomorphic de Rham
complex). For every `m`, there is an additive equivalence
`H^m(ℂ, ℂ) ≃+ ℍ^m(ℂ, Ω^•_an)`
between the sheaf cohomology of the constant sheaf `ℂ` on the complex plane
(the model space `Fin 1 → ℂ`, one complex variable) and the hypercohomology of
the holomorphic de Rham complex.

WHAT IS CLAIMED: exactly the existence (in Nonempty form) of this additive equivalence, on ONE space, in ONE complex
variable (`n = 1`).  WHAT IS NOT CLAIMED, copied verbatim in substance from the
module's claim-discipline section:
* **BOTH SIDES are analytic-side sheaf-theoretic objects on the same space**
  (sheaf cohomology of the constant sheaf, and hypercohomology of the analytic
  complex); **no comparison of any kind with any algebraic or singular theory is
  stated, proved, claimed, or implied**;
* "`ℂ`"/"Betti" names the constant abelian sheaf of `HodgePilot.Betti` and
  nothing else — **no relation to singular cohomology** is asserted;
* **no several-complex-variables statement** is made (everything is `n = 1`);
  the arbitrary-open-subset instantiation is a future stage, not claimed here;
* nothing here makes the Hodge conjecture statable. -/
theorem analyticDeRhamEquiv_exists (m : ℕ) :
    Nonempty (bettiC (TopCat.of (Fin 1 → ℂ)) m ≃+
      spaceHyperH (TopCat.of (Fin 1 → ℂ))
        (zConstSheaf (Opens.grothendieckTopology (TopCat.of (Fin 1 → ℂ))))
        (holomorphicDeRhamComplexZ 1) (m : ℤ)) :=
  sorry

/-! ## Flag D — the junction shape, with the named inputs as hypotheses
(`Junction.lean`)

Sources: `HodgePilot.Junction.deRhamJunctionAn` and
`HodgePilot.Junction.junctionToBettiOfInputs`.

**The named-hypothesis caveat is carried IN THE STATEMENT ITSELF**: the two
missing analytic inputs — the algebraic-to-analytic forms chain map `u`, and
(for the second entry) the analytic Poincaré resolution quasi-isomorphism `e` —
appear as explicit binders.  Nothing asserts their existence for any `A`; they
name precisely what the chartwise-forms and analytic-resolution campaigns must
construct.  Every map produced is a plain additive map; **no claim is made
anywhere that any of it is an isomorphism, and no comparison theorem of any kind
is stated, implied, or approached**.
-/

/-- **Challenge D1** (the affine de Rham junction, forms input as a hypothesis).
For affine `A` over ℂ, GIVEN a complex `K` of abelian sheaves on the analytic
point-space `(Spec A)(ℂ)_an` and a chain map
`u : Ω^•-space ⟶ π_*K` (the algebraic-to-analytic forms input, **hypothesized,
not constructed**), there is an additive map
`ℍ^n_dR-space(Spec A) →+ ℍ^n((Spec A)(ℂ)_an, K)`
transporting space-side algebraic de Rham hypercohomology to the analytic side
along the comparison map `π`.

The chain map `u` is an INPUT appearing as a binder of THIS statement: nothing
here asserts its existence.  A constructed additive map; **no claim is made that
it is an isomorphism**.  The source is the *space-side* presentation
`hyperHdRSpace`; its agreement with the site-level `hyperHdR` is the named
documentation `Prop` `HodgePilot.DeRhamSheaf.HyperHdRSpaceAgreement` (stated
elsewhere, proved in `HodgePilot.DeRhamSpaceAgree.hyperHdRSpaceAgreement`,
never used, and not used here). -/
theorem deRhamJunctionAn_exists
    (A : Type) [CommRing A] [Algebra ℂ A]
    (K : CochainComplex (Sheaf (Opens.grothendieckTopology (anTop A))
      AddCommGrpCat.{0}) ℤ)
    (u : reindexZ (deRhamSheafComplexSpaceN (cRingHom (structMor A))) ⟶
      ((pushforwardAb (analyticToZariskiHom A)).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj K)
    (n : ℤ) :
    Nonempty (hyperHdRSpace (cRingHom (structMor A)) n →+
      spaceHyperH (anTop A) (zConstSheaf _) K n) :=
  sorry

/-- **Challenge D2** (the junction toward the constant sheaf, BOTH named inputs
as hypotheses). For affine `A` over ℂ, GIVEN (i) a complex `K` on the analytic
point-space with a chain map `u : Ω^•-space ⟶ π_*K` (the algebraic-to-analytic
forms input) and (ii) a quasi-isomorphism `e : ℂ_const[0] ⟶ K` (the analytic
Poincaré resolution input), there is an additive map
`ℍ^n_dR-space(Spec A) →+ H^n((Spec A)(ℂ)_an, ℂ)`
from space-side algebraic de Rham hypercohomology to the sheaf cohomology of the
constant sheaf `ℂ` on the analytic point-space.

**Both hypotheses `u` and `e` are inputs appearing as binders of THIS
statement**: nothing here asserts that such `K`, `u`, `e` exist for any `A`;
they name precisely the two remaining constructions (the chartwise analytic de
Rham complex with its forms morphism, and its analytic Poincaré resolution) that
future campaigns must supply.  "`ℂ`"/"Betti" is only a gloss for sheaf
cohomology of a constant sheaf — **not singular cohomology**.  A constructed
additive map; **no claim is made that it is an isomorphism, and no comparison
theorem is stated or implied**; nothing here makes the Hodge conjecture
statable. -/
theorem junctionToBettiOfInputs_exists
    (A : Type) [CommRing A] [Algebra ℂ A]
    (K : CochainComplex (Sheaf (Opens.grothendieckTopology (anTop A))
      AddCommGrpCat.{0}) ℤ)
    (u : reindexZ (deRhamSheafComplexSpaceN (cRingHom (structMor A))) ⟶
      ((pushforwardAb (analyticToZariskiHom A)).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj K)
    (e : (CochainComplex.singleFunctor
        (Sheaf (Opens.grothendieckTopology (anTop A)) AddCommGrpCat.{0}) 0).obj
          (bettiSheafC (anTop A)) ⟶ K)
    [QuasiIso e] (n : ℕ) :
    Nonempty (hyperHdRSpace (cRingHom (structMor A)) (n : ℤ) →+ bettiC (anTop A) n) :=
  sorry

/-! ## Flag E — the abelian instance (`AbelianInstance.lean`)

Source: `HodgePilot.HodgeStructCat.abelian`.
-/

/-- **Challenge E** (the abelian instance). The category `HodgeStructCat n`
of pure rational Hodge structures of weight `n` — objects: finite-dimensional
ℚ-vector spaces with an internal, weight-`n`-supported,
conjugation-symmetric bigrading of the complexification; morphisms: ℚ-linear
maps whose complexification preserves every piece — is an abelian category,
at every weight and universe.

WHAT IS CLAIMED: exactly the existence (in `Nonempty` form, since `Abelian`
carries data) of an `Abelian` instance on the project's category.  WHAT IS
NOT CLAIMED: no semisimplicity of the category (see Flag G for the honest
splitting content), and no statement about any category Mathlib itself
defines. -/
theorem hodgeStructCat_abelian_exists (n : ℤ) :
    Nonempty (Abelian (HodgeStructCat.{u} n)) :=
  sorry

/-! ## Flag F — the neutral-Tannakian ingredient list at weight `0`
(`Tannakian.lean` and its imports)

Source: `HodgePilot.HodgeStructCat.neutralTannakian` — unbundled here into
Mathlib vocabulary, because the `NeutralTannakianCategory` class itself is
the project's proposal (pinned Mathlib has no Tannakian-category class).
-/

/-- **Challenge F** (the neutral-Tannakian ingredient list at weight `0`,
Deligne–Milne Def. 2.19, unbundled into pure-Mathlib vocabulary over the
project's category). The category of pure rational Hodge structures of
weight `0` is abelian and `ℚ`-linear, symmetric monoidal with `ℚ`-bilinear
tensor product, rigid; the endomorphisms of its unit object are exactly the
scalars `ℚ`; and it admits a fiber functor to `ModuleCat ℚ` — a faithful,
additive, `ℚ`-linear, exact, braided monoidal functor.

WHAT IS CLAIMED: exactly this conjunction (instances in `Nonempty` form).
WHAT IS NOT CLAIMED: **no Tannaka reconstruction or duality theorem** — the
existence of the ingredient list is certified, not any consequence Deligne–
Milne draw from it; Mathlib has no Tannakian-category class, and the
project's proposed class packaging this list is deliberately NOT used in
this statement. -/
theorem tannakian_ingredients_weight_zero :
    Nonempty (Abelian (HodgeStructCat.{0} 0)) ∧
    Nonempty (CategoryTheory.Linear ℚ (HodgeStructCat.{0} 0)) ∧
    Nonempty (SymmetricCategory (HodgeStructCat.{0} 0)) ∧
    Nonempty (MonoidalPreadditive (HodgeStructCat.{0} 0)) ∧
    Nonempty (MonoidalLinear ℚ (HodgeStructCat.{0} 0)) ∧
    Nonempty (RigidCategory (HodgeStructCat.{0} 0)) ∧
    Function.Bijective (algebraMap ℚ (End (𝟙_ (HodgeStructCat.{0} 0)))) ∧
    ∃ F : HodgeStructCat.{0} 0 ⥤ ModuleCat.{0} ℚ,
      Nonempty F.Braided ∧ Nonempty F.Faithful ∧ Nonempty F.Additive ∧
        Nonempty (F.Linear ℚ) ∧ Nonempty (PreservesFiniteLimits F) ∧
        Nonempty (PreservesFiniteColimits F) :=
  sorry

/-! ## Flag G — the splitting theorem, categorical packaging
(`Semisimple.lean`)

Source: `HodgePilot.Polarization.splitIso`.  The rational-complementarity
content of the splitting theorem is restated in **pure Mathlib** as
Challenge 5 of `Challenge.lean`; this flag certifies its categorical
packaging on the project's carriers.
-/

/-- **Challenge G** (the splitting theorem, packaged in the abelian
category). For a polarized pure rational Hodge structure `(h, P)` of weight
`n` and a sub-Hodge-structure `N`, the direct sum of the induced structures
on `N` and on its polarization-orthogonal complement is isomorphic to `h` in
`HodgeStructCat n`.

WHAT IS CLAIMED: the existence of this isomorphism (`Nonempty` form).  WHAT
IS NOT CLAIMED: **no category-level semisimplicity** is asserted (Mathlib's
pinned version has no semisimple-category API); the honest semisimplicity
content is exactly this splitting, whose rational core is Challenge 5 of the
pure-Mathlib pair. -/
theorem polarization_splitIso_exists {n : ℤ} {V : Type u}
    [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V]
    {h : QHodgeStructure n V} (P : Polarization h) (N : SubHodge h) :
    Nonempty (HodgeStructCat.of
        (↥N.toSubmodule × ↥(P.orthoComplement N).toSubmodule)
        ((h.sub N).prod (h.sub (P.orthoComplement N)))
      ≅ HodgeStructCat.of V h) :=
  sorry

/-! ## Flag H — the Chow group and its defining relation (`RatEquiv.lean`)

Sources: `HodgePilot.Scheme.ChowGroup`, `HodgePilot.Scheme.cycleClass_divCycle`.
-/

/-- **Challenge H** (the Chow group's defining relation). On a Noetherian
scheme `X`, the class map `Z^p(X) →+ CH^p(X)` into the project's Chow group
`ChowGroup X p = Z^p(X) ⧸ Rat^p(X)` kills the divisor of every nonzero
rational function `f ∈ κ(w)` at a point `w` of codimension `p − 1` — the
zero-equivalence theorem, i.e. the defining relation of `CH^p(X)`.

WHAT IS CLAIMED: exactly this vanishing, for the project's `divCycle`
(the unconditional divisor, with Stacks-31.26.4-style finite support proved
on any Noetherian `X`), `cyclesOfCodim` and `rationallyTrivial`.  WHAT IS
NOT CLAIMED, copied from `RatEquiv.lean`'s own discipline: **no proper
pushforward** (Fulton Prop. 1.4 is an explicitly named *unproved* statement
in the source, `ProperPushforwardDiv`), no intersection theory, and no
relation of the Chow group to any cohomology (the c₁ target of Flag A is not
a Chow group; no cycle class map on `CH^p` is constructed for `p > 1`). -/
theorem chow_cycleClass_divCycle {X : Scheme.{u}}
    [AlgebraicGeometry.IsNoetherian X] {p : ℕ∞}
    {w : X} {f : X.residueField w} (hf : f ≠ 0)
    (hw : Scheme.codim w + 1 = p)
    (hmem : Scheme.divCycle w f hf ∈ Scheme.cyclesOfCodim X p) :
    Scheme.cycleClass X p ⟨Scheme.divCycle w f hf, hmem⟩ = 0 :=
  sorry

/-! ## Flag I — algebraic de Rham cohomology and its `H⁰` computations
(`DeRham.lean`)

Sources: `HodgePilot.deRhamCohomology`, `HodgePilot.deRhamH0Iso`,
`HodgePilot.deRhamH0PolynomialIso`.
-/

/-- **Challenge I1** (`H⁰_dR` is the kernel of the universal derivation).
For any commutative algebra `B` over a commutative ring `A`, the degree-zero
cohomology of the project's algebraic de Rham complex is the kernel of
Mathlib's universal derivation `D : B → Ω[B⁄A]` — the closed 0-forms.

WHAT IS CLAIMED: the existence of this `A`-module isomorphism (`Nonempty`
form).  WHAT IS NOT CLAIMED, copied from `DeRham.lean`'s claim discipline:
everything is ring-level ("affine"); **no Hodge-theoretic content, no
comparison with singular/analytic cohomology, no smoothness and no
degeneration statement** is formalized or claimed. -/
theorem deRhamH0_kerD_exists (A : Type u) (B : Type v) [CommRing A]
    [CommRing B] [Algebra A B] :
    Nonempty (deRhamCohomology A B 0
      ≅ ModuleCat.of A (LinearMap.ker (KaehlerDifferential.D A B).toLinearMap)) :=
  sorry

/-- **Challenge I2** (`H⁰_dR(A[X]/A) ≅ A`). Over an add-torsion-free
commutative ring `A`, the degree-zero algebraic de Rham cohomology of the
polynomial algebra `A[X]` is `A` itself: the only polynomials with vanishing
exterior differential are the constants.

Same claim ceilings as Challenge I1. -/
theorem deRhamH0_polynomial_exists (A : Type u) [CommRing A]
    [IsAddTorsionFree A] :
    Nonempty (deRhamCohomology A (Polynomial A) 0 ≅ ModuleCat.of A A) :=
  sorry

/-! ## Flag J — fullness of the comparison functor at polarizable words
(`ComodFull.lean`)

Source: `HodgePilot.toComod_full_of_polarizable` (Stage-6 item E1, which
proved and retired the named `Prop` `ToComodFullAtPolarizableWords`).
-/

/-- **Challenge J** (E1: fullness of the comparison functor for polarizable
`V`). For a polarizable weight-`0` Hodge structure `V`, every morphism of
transported comodules between members of the tensor subcategory `⟨V⟩`
generated by `V` is the image of a morphism of `⟨V⟩` under the comparison
functor `toComod V`.

WHAT IS CLAIMED: exactly this fullness (with faithfulness unconditional in
the source, `toComod_faithful`).  WHAT IS NOT CLAIMED, copied verbatim in
substance from `ComodFull.lean`'s standing claim ceilings: **no essential
surjectivity, no equivalence of categories, and no Tannaka-type or
reconstruction-type statement** is proved or claimed; the agreement of the
licensed name `mumfordTateGroup` with the classical Mumford–Tate group is
**not proven** and not asserted anywhere in the development; no
category-level semisimplicity is asserted; nothing here makes the Hodge
conjecture statable. -/
theorem comod_full_at_polarizable (V : HodgeStructCat.{0} 0)
    (hV : V.Polarizable) (X Y : GeneratedSub V)
    (φ : (toComod V).obj X ⟶ (toComod V).obj Y) :
    ∃ f : X ⟶ Y, (toComod V).map f = φ :=
  sorry

/-! ## Flag K — the certified marriage (`HodgeFlagCertified.lean`)

Source: `HodgePilot.HodgeFlagCertified.isHodgeClassAffineCertified_iff_isHodgeClassAffine`
(an `Iff.rfl` in the source — the certification is definitional).
-/

/-- **Challenge K** (the certified marriage). For an affine ℂ-scheme `X`
whose structure morphism is smooth of relative dimension `d`, the certified
Hodge-class predicate at smooth-affine scope — the membership spelled
through the **proven** resolution equivalence
(`ChartsResolution.quasiIso_augmentSingleCharts`: the constant sheaf `ℂ` on
`SPoints sX` is resolved by the chartwise analytic de Rham complex at
exactly this scope) — is equivalent to wave 11's `IsHodgeClassAffine`, whose
rung was *inputs constructed, `e` uncertified*.  So that flag is
retroactively certified at its own scope.

WHAT IS CLAIMED: exactly this equivalence (definitional in the source).
WHAT IS NOT CLAIMED, copied from the source module's rung: **no claim is
made that any junction composite — or any map out of the algebraic de Rham
side — is an isomorphism** (that is exactly the named unproved `Prop` P2);
the relation of either predicate to the classical rational-`F^p` condition
on weight-`2p` classes — the *filtration form*, which on algebraic de Rham
cohomology is the brutal-truncation image by definition — is exactly as
strong as P2 plus the canonicity of the constructed inputs, and no
stronger (the `(p,p)`-decomposition reading additionally costs exactly the
named unproved `Prop`s P6 and P7 of `HodgePilot.HodgePredicate`); "Betti" is a gloss for sheaf cohomology
of a constant sheaf, never singular cohomology; nothing here makes the Hodge
conjecture statable. -/
theorem certified_flag_marriage {X : Scheme}
    (sX : X ⟶ Spec (CommRingCat.of ℂ)) (d : ℕ) [IsAffine X]
    [SmoothOfRelativeDimension d sX] (p : ℕ)
    (c : bettiQ (TopCat.of (SPoints sX)) (2 * p)) :
    IsHodgeClassAffineCertified sX d p c ↔ IsHodgeClassAffine sX d p c :=
  sorry

/-! ## Flag L — the proper-scope marriage (`HodgeFlagProper.lean`)

Source:
`HodgePilot.HodgeFlagProper.isHodgeClassProper_iff_isHodgeClassOfInputsProper`
(an `Iff.rfl` in the source — the marriage is definitional).
-/

/-- **Challenge L** (the proper-scope marriage). For a ℂ-scheme `X` whose
structure morphism `g` is smooth of relative dimension `d` and proper, the
Hodge-class predicate at smooth-proper scope with every input constructed —
`HodgeFlagProper.IsHodgeClassProper`, the closing of the proper-scope wall
— IS the registry predicate `HodgePredicate.IsHodgeClassOfInputsProper` at
the constructed data: `T := SPoints g`, `π := sPointsToZariski g`,
`K := analyticDeRhamComplexChartsZ g d`, `u := formsInputProper g d`,
`e := augmentSingleCharts g d` — the mirror at proper scope of Flag K's
marriage.  The `AlgebraicGeometry.Smooth g` hypothesis is derivable from
the relative-dimension hypothesis
(`AlgebraicGeometry.SmoothOfRelativeDimension.smooth`); it is carried
explicitly so the statement elaborates at the binders of
`HodgePilot.HodgePredicate`.

WHAT IS CLAIMED: exactly this equivalence (definitional in the source) —
every input slot of the proper shape is instantiated at a constructed
object or map, and the analytic input is certified at exactly the scope of
`ChartsResolution.quasiIso_augmentSingleCharts` (the constant sheaf `ℂ` on
`SPoints g` is resolved by the chartwise analytic de Rham complex, for `g`
smooth of relative dimension `d`, and no broader).  WHAT IS NOT CLAIMED,
each calibration load-bearing and copied from `HodgeFlagProper.lean`'s own
claim-discipline sections:
* the canonicity of the constructed inputs is not proven, and the named
  unproved `Prop`s P2 and P6/P7 of `HodgePilot.HodgePredicate` are
  untouched; the relation of `IsHodgeClassProper` to the classical
  rational-`F^p` condition on weight-`2p` classes — the *filtration
  form*, which on algebraic de Rham cohomology is the brutal-truncation
  image by definition — is exactly as strong as P2 (the comparison
  statement — **no claim is made that the junction composite, or any map
  out of the algebraic de Rham side, is an isomorphism** — no comparison
  theorem is stated, implied, or approached) plus the canonicity of the
  constructed inputs, and no stronger; the `(p,p)`-decomposition reading
  additionally costs exactly P6 and P7;
* the properness hypothesis is the classical statement's hypothesis on
  `X`; it is carried by the definition and **used by nothing in its body**
  — it is this pin's weakening of the classical statement's *projectivity*
  hypothesis: this Mathlib pin has no projectivity predicate for schemes;
  every smooth projective complex variety is smooth and proper, so the
  hypotheses cover the objects of the classical statement, and no
  quantification over all `X` is asserted anywhere;
* *Betti* is, as everywhere in this project, a gloss for sheaf cohomology
  of a constant sheaf, never singular cohomology (the singular reading
  additionally requires the named `Prop` P4 of
  `HodgePilot.HodgePredicate`, untouched here); nothing here makes the
  Hodge conjecture statable. -/
theorem proper_flag_marriage {X : Scheme.{0}}
    (g : X ⟶ Spec (CommRingCat.of ℂ)) (d : ℕ)
    [SmoothOfRelativeDimension d g] [AlgebraicGeometry.Smooth g]
    [AlgebraicGeometry.IsProper g] (p : ℕ)
    (c : bettiQ (TopCat.of (SPoints g)) (2 * p)) :
    IsHodgeClassProper g d p c ↔
      IsHodgeClassOfInputsProper g (sPointsToZariski g)
        (analyticDeRhamComplexChartsZ g d) (formsInputProper g d)
        (augmentSingleCharts g d) p c :=
  sorry

/-! ## Flag M — the staged equivalence at polarizable scope
(`ComodSurj.lean`)

Source: `HodgePilot.toComod_isEquivalence_of_polarizable` (Track-B item E4,
built on E1's fullness — Flag J — and E3's essential surjectivity at the
same per-object polarizability hypothesis).
-/

/-- **Challenge M** (E4: the staged equivalence at polarizable scope). For
a polarizable weight-`0` Hodge structure `V`, the comparison functor
exhibits the generated subcategory `⟨V⟩` as equivalent to the category of
finite-dimensional comodules over its coefficient Hopf algebra (the
'Mumford–Tate' object strictly in the reconstruction-memo-§7 sense; the
definitional caveat below propagates verbatim).

WHAT IS CLAIMED: exactly the existence (in `Nonempty` form, via the pin's
full + faithful + essentially surjective packaging) of an equivalence
`GeneratedSub V ≌ FComodCat ℚ (mtCoalgebra V)`, at the per-object
polarizability hypothesis `hV`.  WHAT IS NOT CLAIMED, each calibration
copied verbatim in substance from `ComodSurj.lean`'s standing claim
ceilings:
* **this is not a Tannaka reconstruction or duality theorem** — the
  codomain `FComodCat ℚ (mtCoalgebra V)` is the category of
  finite-dimensional comodules over the CONSTRUCTED coefficient coalgebra
  of the word diagram of `V` (a staged object built in
  `CoeffCoalgebra.lean`), not the representation category of any group
  recovered from a fiber functor; an equivalence with this staged codomain
  is not a reconstruction statement, and none is asserted; no unqualified
  Tannaka-type or duality-type claim is made;
* the statement carries an explicit per-object polarizability hypothesis;
  **no category-level semisimplicity is asserted anywhere** (the splitting
  steps quantify over the polarized objects actually in hand);
* **CAVEAT (definitional honesty, standing for every use of the licensed
  name):** the agreement of `mumfordTateGroup V` with the *classical*
  Mumford–Tate group of `V` — the smallest ℚ-algebraic subgroup of `GL(V)`
  whose real points contain the image of the Deligne torus, equivalently
  the Zariski closure of that image — is **not proven** and is not
  asserted anywhere in this development; the name is used strictly in the
  memo-§7 sense;
* nothing here makes the Hodge conjecture statable. -/
theorem comod_equivalence_at_polarizable (V : HodgeStructCat.{0} 0)
    (hV : V.Polarizable) :
    Nonempty (GeneratedSub V ≌ FComodCat.{0} ℚ (mtCoalgebra V)) :=
  sorry

/-! ## Flag N — metrizable-scope acyclicity of the sheafified cochain sheaves
(`CochainAcyclic.lean`)

Source: `HodgePilot.CochainAcyclic.subsingleton_H_sheafifiedCochain_of_metrizable`.
-/

/-- **Challenge N** (S5e acyclicity at metrizable scope). On a metrizable
space `X`, every sheafified cochain sheaf `(sheafifiedCochainComplex X).X k`
has subsingleton sheaf cohomology `Sheaf.H _ (m + 1)` in every positive
degree — metrizability supplies Hausdorffness, paracompactness of the space,
and paracompactness of every open.

WHAT IS CLAIMED: exactly this subsingleton statement, at exactly these
hypotheses.  WHAT IS NOT CLAIMED, copied verbatim in substance from
`CochainAcyclic.lean`'s own claim-discipline section:
* nothing is asserted at bare-paracompact scope (the source's
  paracompact-Hausdorff headline carries an every-open-paracompact
  hypothesis, discharged here by metrizability), and no sheaf other than the
  sheafified cochain sheaves and the flasque sheaves of the source's class
  engine is claimed to be flasque or to have subsingleton cohomology;
* the sheaf-level carriers are the **sheafified cochain sheaves** of
  `HodgePilot.SingularResolution` — they are not singular-cochain objects
  and are never called singular;
* **no comparison map is constructed or used and no comparison statement
  appears**: nothing here identifies sheaf cohomology with singular
  cohomology in any degree — that identification remains the named, future,
  unproven and undeclared Prop (`SingularSheafComparison`, the P4-Prop of
  the commentary in `HodgePilot.HodgePredicate`), untouched;
* nothing here makes the Hodge conjecture statable. -/
theorem sheafifiedCochain_acyclic_of_metrizable (X : TopCat.{0})
    [MetrizableSpace ↑X] (k m : ℕ) :
    Subsingleton (Sheaf.H ((sheafifiedCochainComplex X).X k) (m + 1)) :=
  sorry

/-! ## Flag O — the degreewise sections-versus-cochains identification at
paracompact scope (`CochainGlobal.lean`)

Source: `HodgePilot.CochainGlobal.gammaQuotientEquiv`.
-/

/-- **Challenge O** (the degreewise identification, group-level, one degree
at a time). On a paracompact Hausdorff space, the global sections of the
`n`-th sheafified cochain sheaf are identified, as an abelian group, with
the global singular `n`-cochains modulo the locally-zero ones.

WHAT IS CLAIMED: exactly the existence (in `Nonempty` form) of this additive
equivalence, at exactly this scope and exactly degreewise.  WHAT IS NOT
CLAIMED, copied verbatim in substance from `CochainGlobal.lean`'s own
what-remains-open section:
* **no statement about the cohomology of either complex is made anywhere**:
  the source's comparison chain map is NOT claimed to be a
  quasi-isomorphism; the locally-zero subcomplex is NOT claimed to be
  cohomologically trivial; no map, iso, or identification between
  cohomology groups of any kind appears (the cohomological triviality of
  the locally-zero subcomplex is classically equivalent to
  small-simplices/barycentric-subdivision content which this Mathlib pin
  does not contain);
* in particular nothing here identifies sheaf cohomology with singular
  cohomology in any degree: that identification remains the named, future,
  unproven and undeclared Prop (`SingularSheafComparison`, the P4-Prop of
  the commentary in `HodgePilot.HodgePredicate`), which in addition needs
  the descent assembly — untouched;
* the word "singular" refers exclusively to the genuine presheaf-level
  singular-cochain objects (`singularPresheafComplex` and its sections);
  the sheaf-level carriers are sheafified cochain sheaves and are never
  called singular;
* nothing here makes the Hodge conjecture statable. -/
theorem gammaQuotientEquiv_exists (X : TopCat.{0})
    [ParacompactSpace ↑X] [T2Space ↑X] (n : ℕ) :
    Nonempty ((↑(((singularPresheafComplex X).X n).obj (op (⊤ : Opens X)))
        ⧸ locallyZeroSubgroup X n)
      ≃+ ↑(((sheafifiedCochainComplex X).X n).1.obj (op (⊤ : Opens X)))) :=
  sorry

/-! ## Flag P — the unconditional space-level descent equivalence
(`DescentUnconditional.lean`)

Source: `HodgePilot.DescentUnconditional.unconditionalSpaceDescentEquiv`.
-/

/-- **Challenge P** (unconditional descent at metrizable scope). On a
metrizable, strongly locally contractible space, the sheaf cohomology
`Sheaf.H (constQSheaf X) (n + 1)` of the constant `ℚ`-sheaf is additively
equivalent to the `(n + 1)`-st cohomology of the global-sections complex
`Γ(⊤, 𝒮^•)` of the sheafified cochain complex, with no acyclicity or
exactness hypothesis left: metrizability discharges Hausdorffness and both
paracompactness hypotheses, and strong local contractibility supplies the
stalkwise exactness inputs.

WHAT IS CLAIMED: exactly the existence (in `Nonempty` form) of this additive
equivalence, at exactly these hypotheses.  WHAT IS NOT CLAIMED, copied
verbatim in substance from `DescentUnconditional.lean`'s own
claim-discipline section:
* **no identification with singular cohomology is stated or implied — the
  sheafified complex's global sections are not singular cochains**: no
  singular-cochain object appears on either side of the equivalence, and
  the identification of sheaf cohomology with singular cohomology remains
  the named, future, unproven and undeclared Prop
  (`SingularSheafComparison`, the P4-Prop of the commentary in
  `HodgePilot.HodgePredicate`), untouched;
* the sheaf-level carriers throughout are the sheafified cochain sheaves of
  `HodgePilot.SingularResolution` and are never called singular;
* nothing here makes the Hodge conjecture statable. -/
theorem unconditionalSpaceDescentEquiv_exists (X : TopCat.{0})
    [StronglyLocallyContractibleSpace ↑X] [MetrizableSpace ↑X] (n : ℕ) :
    Nonempty
      ((↥(sectionsCocycles (⊤ : Opens X) (sheafifiedCochainComplex X) (n + 1)) ⧸
        ((sectionsCoboundaries (⊤ : Opens X) (sheafifiedCochainComplex X) n).addSubgroupOf
          (sectionsCocycles (⊤ : Opens X) (sheafifiedCochainComplex X) (n + 1)))) ≃+
        Sheaf.H (constQSheaf X) (n + 1)) :=
  sorry

/-! ## Flag Q — the proven site agreement of the Cartier divisor groups
(`CycCarrier.lean`)

Source: `HodgePilot.CycCarrier.cdivSiteAgreement` — the proof of the named
`Prop` `CartierClass.CDivSiteAgreement`, stated in `CartierClass.lean`,
where its docstring (written before the proving module) records it as
deferred.
-/

/-- **Challenge Q** (site agreement of the Cartier divisor groups). For an
integral scheme `X`, the named `Prop` `CartierClass.CDivSiteAgreement`
holds: the Cartier divisor groups computed on the small Zariski site
(`CDiv X`) and on the small affine Zariski site (`CDivAffine X`, the home
site of the first Chern class map) agree additively — the `Ext`-transport
along the dense-subsite equivalence.

WHAT IS CLAIMED: exactly this agreement — two presentations of the same
object.  WHAT IS NOT CLAIMED, copied from `CycCarrier.lean`'s own
claim-discipline section: everything in the source module is
transport/equivalence plumbing between categories and sites that present
the same objects, and nothing stronger — its maps move classes between
carriers; they do not multiply them; **no cup product and no intersection
product on any (hyper)cohomology carrier is constructed, claimed, or
implied anywhere in this development** (the constructed pairing-shaped
assignment of `CyclePairing.lean` is Flag S, with its own ceilings, and is
NOT claimed to be either); no comparison theorem with any other cohomology
theory is stated, implied, or approached — the site move is between two
presentations of the same sheaf-theoretic data; nothing here makes the
Hodge conjecture statable. -/
theorem cdiv_site_agreement (X : Scheme.{u}) [IsIntegral X] :
    CDivSiteAgreement X :=
  sorry

/-! ## Flag R — the divisor cycle-class site-move receipt (`CycCarrier.lean`)

Source: `HodgePilot.CycCarrier.cdivCycleClass_siteMove`.
-/

/-- **Challenge R** (the full landing receipt at `chernOneF`'s home). For an
integral scheme `X` with a base ring hom `φ : R →+* Γ(X, ⊤)`, the
divisor-level cycle class (in `F¹ ℍ²_dR`, the home of
`CycleClassOne.chernOneF`) of small-site divisor data moved to the small
affine Zariski site is the first Chern class of its moved divisor class.

WHAT IS CLAIMED: exactly this equation — transport bookkeeping only: no new
class is constructed, and no pairing of any kind appears in it.  WHAT IS
NOT CLAIMED, each calibration copied from the source modules' own
claim-discipline sections (`CycCarrier.lean`, `CartierClass.lean`):
* the target filtration is the **naive** (brutal-truncation) filtration;
  **no degeneration, no Hodge decomposition, and no comparison theorem with
  any other cohomology theory** is formalized, claimed, or implied;
* `H^1(X, O_X^*)` is *classically* the Picard group, but **no Picard group
  is constructed and no such identification is claimed**;
* this is a cycle class map on the **Cartier divisor** group; it is *not* a
  cycle class map on a Chow group (the identification of Cartier divisor
  classes with Weil-divisor classes is NOT formalized);
* the site move is between two presentations of the same sheaf-theoretic
  data; no cup product and no intersection product on any carrier is
  constructed, claimed, or implied;
* nothing here makes the Hodge conjecture statable. -/
theorem cdivCycleClass_site_move (X : Scheme.{u}) [IsIntegral X]
    {R : Type v} [CommRing R] (φ : R →+* Γ(X, ⊤)) (x : CDiv X) :
    cdivCycleClass X φ (cdivSiteEquiv X x) =
      chernOneF φ (unitsHSiteEquiv X 1 (cdivClass X x)) :=
  sorry

/-! ## Flag S — the constructed pairing-shaped assignment on divisor data,
with principal vanishing in both slots (`CyclePairing.lean`)

Sources: `HodgePilot.CyclePairing.pairedClassHom` (the pairing, additive in
the second slot), `HodgePilot.CyclePairing.pairedClass_divOf_left` and
`HodgePilot.CyclePairing.pairedDivClass_divOf_right` (the two
principal-vanishing receipts, at genuine divisors of rational functions).
-/

/-- **Challenge S** (the pairing-shaped assignment, with principal vanishing
in both slots). For an integral scheme `X` (universe 0), there is an
assignment `P` taking divisor data `x : pairAnchor X ⟶ divisorsMod X` (a map
into the third object of the named Cartier short exact sequence
`cartierSCMod X`) to an additive map from degree-1 classes
`Ext (pairAnchor X) (unitsMod X) 1` to degree-2 classes
`Ext (pairAnchor X) (pairedTarget X) 2`, such that
* (left-slot principal vanishing) the divisor of a rational function, fed
  through `pairData`, has vanishing value against every second-slot input;
* (right-slot principal vanishing) the value at any first-slot divisor
  class against the moved divisor class of the divisor of a rational
  function vanishes.

WHAT IS CLAIMED: exactly the existence (in `∃` form) of one such assignment
— the shipped witness is the Yoneda splice of the second-slot class with
the extension class of the `tensorSheafify`-image of the pulled-back
Cartier sequence, its short-exactness input discharged, not hypothesized.
WHAT IS NOT CLAIMED, each clause load-bearing and copied verbatim in
substance from `CyclePairing.lean`'s own claim-discipline section:
* what is constructed is **a** pairing-shaped assignment: additive in the
  second slot, with principal vanishing in each slot.  Additivity in the
  FIRST slot is NOT proved anywhere in this development; it is recorded as
  the named `Prop` `CyclePairing.PairingLeftAdditive` (stated, never
  proved, never consumed);
* **this assignment is NOT claimed to be the cup product.**  No cup product
  on any carrier exists anywhere in this development, and none is implied;
* **it is NOT identified with any classical intersection pairing**, nor
  with any product structure on any cohomology theory; the word
  "intersection" occurs in the source module only inside this negation;
* **no canonicity is claimed**: the construction depends on the exhibited
  choices (the named Cartier sequence, the unitor-built comparison, the
  landing route of the source's `pairedClassInto`), and nothing here states
  that these choices are canonical, unique, or agree with any classically
  constructed pairing;
* no comparison theorem of any kind is stated, implied, or approached; no
  singular or Betti carrier is touched (both slots live on sheaf-theoretic
  carriers of the same scheme); there is no Hodge-theoretic content here;
* nothing here makes the Hodge conjecture statable. -/
theorem pairedClass_exists_with_principal_vanishing (X : Scheme.{0})
    [IsIntegral X] :
    ∃ P : (pairAnchor X ⟶ divisorsMod X) →
        (Abelian.Ext (pairAnchor X) (unitsMod X) 1 →+
          Abelian.Ext (pairAnchor X) (pairedTarget X) 2),
      (∀ (f : Additive (X.functionField)ˣ)
        (e₂ : Abelian.Ext (pairAnchor X) (unitsMod X) 1),
        P (pairData X (divOf X f)) e₂ = 0) ∧
      (∀ (d : CDiv X) (f : Additive (X.functionField)ˣ),
        P (pairData X d)
          ((cdivMoveIn X (divOf X f)).comp (cartierδMod X) (zero_add 1)) = 0) :=
  sorry

/-! ## Flag T — unconditional fullness of the comparison functor
(`ComodFull.lean`)

Source: `HodgePilot.toComod_full` (which proved and retired the named `Prop`
`ToComodFullAtPolarizableWords`; Flag J's polarizable-scope form is kept in
the source as a corollary).
-/

/-- **Challenge T** (fullness of the comparison functor — unconditional).
For every weight-`0` rational Hodge structure `V`, with **no polarizability
hypothesis**, every morphism of transported comodules between members of
the tensor subcategory `⟨V⟩` generated by `V` is the image of a morphism of
`⟨V⟩` under the comparison functor `toComod V`.

WHAT IS CLAIMED: exactly this fullness.  Together with the unconditional
`toComod_faithful` of the source development, the comparison functor is
fully faithful unconditionally; polarizability is consumed only by
essential surjectivity (classically expected: only essential surjectivity
needs the semisimplicity that polarizations provide).  WHAT IS NOT CLAIMED,
copied verbatim in substance from `ComodFull.lean`'s standing claim
ceilings:
* **no essential surjectivity and no equivalence of categories is proved in
  the source module** (those are Flags M and U, at their own per-object
  polarizability hypothesis); no Tannaka-type or reconstruction-type
  statement is proved or claimed anywhere;
* the agreement of the licensed name `mumfordTateGroup` with the classical
  Mumford–Tate group is **not proven** and not asserted anywhere in the
  development; no category-level semisimplicity is asserted;
* nothing here makes the Hodge conjecture statable. -/
theorem comod_full_unconditional (V : HodgeStructCat.{0} 0)
    (X Y : GeneratedSub V) (φ : (toComod V).obj X ⟶ (toComod V).obj Y) :
    ∃ f : X ⟶ Y, (toComod V).map f = φ :=
  sorry

/-! ## Flag U — the functor-level equivalence at polarizable scope
(`ComodSurj.lean`)

Source: `HodgePilot.toComod_isEquivalence` (Flag M certifies the `Nonempty`
packaging `toComod_isEquivalence_of_polarizable`; this flag certifies the
functor-level form: the comparison functor ITSELF is the equivalence).
-/

/-- **Challenge U** (E4, functor-level: the comparison functor is an
equivalence at polarizable scope). For a polarizable weight-`0` Hodge
structure `V`, the comparison functor `toComod V` itself is full, faithful
and essentially surjective — an equivalence of `⟨V⟩` onto the staged
codomain `FComodCat ℚ (mtCoalgebra V)`.  Fullness and faithfulness hold
unconditionally (Flag T); the polarizability hypothesis is consumed only by
essential surjectivity.

WHAT IS CLAIMED: exactly `(toComod V).IsEquivalence` at the per-object
polarizability hypothesis `hV`.  WHAT IS NOT CLAIMED, each calibration
copied verbatim in substance from `ComodSurj.lean`'s standing claim
ceilings:
* **this is not a Tannaka reconstruction or duality theorem** — the
  codomain is the category of finite-dimensional comodules over the
  CONSTRUCTED coefficient coalgebra of the word diagram of `V` (a staged
  object built in `CoeffCoalgebra.lean`, recovered from the word fiber
  functor as its coend — that much IS constructed and is not disclaimed);
  what is NOT claimed is the strong Tannakian content: no `Aut^⊗(ω)`
  identification and no tensor content is claimed;
* **the equivalence is plain `ℚ`-linear; the monoidal/tensor structures of
  the two sides are not compared** (equivalently, the codomain is comodules
  over the coalgebra underlying the constructed Hopf algebra);
* the statement carries an explicit per-object polarizability hypothesis;
  **no category-level semisimplicity is asserted anywhere**;
* **CAVEAT (definitional honesty, standing for every use of the licensed
  name):** the agreement of `mumfordTateGroup V` with the *classical*
  Mumford–Tate group of `V` — the smallest ℚ-algebraic subgroup of `GL(V)`
  whose real points contain the image of the Deligne torus, equivalently
  the Zariski closure of that image — is **not proven** and is not asserted
  anywhere in this development; the name is used strictly in the memo-§7
  sense;
* nothing here makes the Hodge conjecture statable. -/
theorem comod_isEquivalence_at_polarizable (V : HodgeStructCat.{0} 0)
    (hV : V.Polarizable) : (toComod V).IsEquivalence :=
  sorry

/-! ## Flag V — the point-divisor cycle class of the projective line in `F¹`
(`ProjectiveLine.lean`)

Source: `HodgePilot.ProjectiveLine.dinfCycleClass` with its membership
receipt `HodgePilot.ProjectiveLine.dinfCycleClass_mem` (golden-path wave 1).
-/

/-- **Challenge V** (the point-divisor cycle class of ℙ¹, in `F¹` of the
degree-2 de Rham hypercohomology, membership by construction). For
`p1 = Proj ℂ[X₀, X₁]` (the pin's only ℙⁿ-shaped object) and the
point-divisor datum `dinf` glued via the pin's Mayer–Vietoris sheaf
condition, the divisor-level cycle class `dinfCycleClass` — the shipped
`cdivCycleClassC` at the structure morphism, evaluated at the moved datum
`dinfAffine` — lies in the first step of the naive Hodge filtration of the
degree-2 algebraic de Rham hypercohomology of `p1`.

WHAT IS CLAIMED: exactly this membership, and it holds **by construction**
— the codomain of the shipped map is the filtration step
(`CartierClass.cdivCycleClass_mem`); this is a definitional receipt, not a
computation.  WHAT IS NOT CLAIMED, each calibration copied verbatim in
substance from `ProjectiveLine.lean`'s own claim-discipline section:
* `dinfCycleClass` is **not claimed to be nonzero** — for all this
  statement says, it could be zero (the nonvanishing of Flag Z2 lives on
  the `H¹(X, O^*)` carrier and is NOT transported along the cycle-class
  map here);
* classically the glued datum presents the divisor of a point; **no such
  identification is stated**: no Weil divisor is attached to it
  (`CartierClass.CartierWeilComparison` remains an unproved named `Prop`),
  no order of vanishing is computed, and `dinf` itself is not claimed to
  be nonzero;
* the target filtration is the **naive** (brutal-truncation) filtration;
  **no degeneration, no Hodge decomposition, and no comparison theorem
  with any other cohomology theory** is formalized, claimed, or implied;
* `H¹(X, O^*)` is *classically* the Picard group, but **no Picard group is
  constructed and no such identification is claimed**;
* nothing here makes the Hodge conjecture statable. -/
theorem dinfCycleClass_mem_F1 :
    (dinfCycleClass : hyperHdR (cRingHom ProjectiveLine.structMor) 2) ∈
      hodgeFiltrationDR (cRingHom ProjectiveLine.structMor) 1 2 :=
  sorry

/-! ## Flag W — the degree-4 self-pairing value of the point divisor in `F²`
(`ProjectiveLine.lean`)

Source: `HodgePilot.ProjectiveLine.dinfPairedInto` with its membership
receipt `HodgePilot.ProjectiveLine.dinfPairedInto_mem` (golden-path wave 1;
the pairing consumed is Flag S's, whose ceilings all apply).
-/

/-- **Challenge W** (the landed self-pairing of the point divisor of ℙ¹, in
`F²` of the degree-4 hypercohomology, membership by construction). The
shipped `pairedClassInto` at the structure morphism of `p1`, evaluated at
the divisor data of `dinf` in both slots (two copies of the same
point-divisor datum), lies in the second step of the naive filtration of
the degree-4 hypercohomology carrier.

WHAT IS CLAIMED: exactly this membership, and it holds **by construction**
— the codomain of the shipped landing is the filtration subtype
(`CyclePairing.pairedIntoFull_mem`); a definitional receipt, not a
computation.  WHAT IS NOT CLAIMED, each calibration load-bearing, copied
from `ProjectiveLine.lean` and `CyclePairing.lean` and extended by the
project's standing negative-calibration discipline:
* the pairing evaluated here is the constructed pairing-shaped assignment
  of Flag S, with every one of its ceilings: it is **NOT the cup
  product**, it is **NOT identified with any classical intersection
  pairing**, and **no canonicity is claimed** for the exhibited choices;
* `dinfPairedInto` is **not claimed to be nonzero** — and, beyond the
  usual silence, the project records the opposite expectation: for the
  genuine degree-4 cohomology group of a curve the classical expectation
  for this self-pairing value is ZERO (classically `H⁴` of a curve
  vanishes), so **no degree-4 nonvanishing will ever be attempted on ℙ¹
  in this development** — this membership is a landing receipt for the
  pairing machinery, not a step toward a degree-4 nonvanishing;
* the filtration is the **naive** (brutal-truncation) filtration; no
  degeneration, no Hodge decomposition, and no comparison theorem with
  any other cohomology theory is formalized, claimed, or implied;
* nothing here makes the Hodge conjecture statable. -/
theorem dinfPairedInto_mem_F2 :
    (dinfPairedInto : affineZHyperH p1 (pairAnchorAffine p1)
        (reindexZ (deRhamSheafZComplexN (cRingHom ProjectiveLine.structMor))) 4) ∈
      affineZHodgeFiltration p1 (pairAnchorAffine p1)
        (reindexZ (deRhamSheafZComplexN (cRingHom ProjectiveLine.structMor))) 2 4 :=
  sorry

/-! ## Flag X — the zero class is accepted (`CalibrationZero.lean`)

Source: `HodgePilot.CalibrationZero.isHodgeClassProper_zero` (the first
nonvacuity calibration receipt, outside-review guard N5).
-/

/-- **Challenge X** (the zero class is accepted — deliberately trivial).
For every ℂ-scheme with smooth-proper structure morphism, every relative
dimension `d` and every `p`, the zero Betti class satisfies the
Hodge-class predicate at smooth-proper scope:
`HodgeFlagProper.IsHodgeClassProper g d p 0`.

**Deliberately trivial**, and entitled exactly as such, verbatim from
`CalibrationZero.lean`: the images of `0` under the predicate's maps are
`0`, and `0` lies in every subgroup image.  This flag entitles exactly the
sentence "the zero class is accepted" and no more: it says nothing about
any nonzero class, it does not calibrate the predicate's extension beyond
nonemptiness of the accepted set, and it proves no nonvanishing of any
class in any carrier.  It is the first nonvacuity calibration receipt of
the golden-path campaign, certified here so the device records the
calibration ladder's rungs at their honest heights.  Nothing here makes
the Hodge conjecture statable. -/
theorem isHodgeClassProper_zero_accepted {X : Scheme.{0}}
    (g : X ⟶ Spec (CommRingCat.of ℂ)) (d : ℕ) [SmoothOfRelativeDimension d g]
    [AlgebraicGeometry.IsProper g] (p : ℕ) :
    IsHodgeClassProper g d p 0 :=
  sorry

/-! ## Flag Y — the two-chart residue nonvanishing, at ring level
(`TwoChartResidue.lean`)

Source: `HodgePilot.TwoChartResidue.edgeClass_ne_zero` (ℙ¹ golden-path W3
Step 1, ring level).
-/

/-- **Challenge Y** (the ring-level two-chart residue nonvanishing). Over
every nontrivial commutative base ring `A`, the class of `dz/z` in the
cokernel of the two-chart difference map on presented degree-1 Kähler
forms is nonzero — the residue functional (the `T⁰`-coefficient of the
Euler lift, keyed so `dz/z` has residue `1`) kills every form extending to
either chart.

WHAT IS CLAIMED: exactly this nonvanishing of a cokernel class.  WHAT IS
NOT CLAIMED, copied verbatim in substance from `TwoChartResidue.lean`'s
own what-it-is-not section — everything lives on exactly **three named
rings**: the two chart polynomial rings `A[X]` (coordinates `z` and `w`)
and the overlap Laurent ring `A[T;T⁻¹]`:
* **no scheme, no ℙ¹ object, no sheaf, no site, no hypercohomology, and
  no Mayer–Vietoris statement of any kind is constructed, stated, or
  claimed** — the three rings are *classically* the two affine chart
  coordinate rings of the projective line and their overlap, and the
  difference map is *classically* the degree-1 edge of a two-chart
  Mayer–Vietoris comparison, but those readings are citations, not
  content;
* the nonvanishing is about the cokernel of an explicit `A`-linear map
  between presented modules of 1-forms; **no nonvanishing of any
  cohomology group is claimed** and no cohomology group is constructed;
* this is exactly the ring-level input a future graded-level rung would
  consume; that rung does not exist in this development;
* no comparison with any other cohomology theory is stated or implied;
  nothing here makes the Hodge conjecture statable. -/
theorem two_chart_edgeClass_ne_zero (A : Type u) [CommRing A] [Nontrivial A] :
    edgeClass A ≠ 0 :=
  sorry

/-! ## Flag Z1 — the chart ring of the projective line is a polynomial ring
(`ProjectiveLineUnits.lean`)

Source: `HodgePilot.ProjectiveLineUnits.awayXZeroPolyEquiv` (golden-path
wave 2, Part 1 headline — G1e).
-/

/-- **Challenge Z1** (the chart isomorphism). The chart ring
`(ℂ[X₀,X₁]_{X₀})₀` of the standard chart `D₊(X₀)` of the projective
line — the pin's `HomogeneousLocalization.Away` at `X₀` — is `ℂ`-algebra
isomorphic to the polynomial ring in one variable over `ℂ`.

WHAT IS CLAIMED: exactly the existence (in `Nonempty` form) of this
isomorphism of `ℂ`-algebras, at the single grade-zero `ℂ`-structure of
`ProjectiveLineUnits.instAlgebraAwayC` (the variable corresponds to the
coordinate fraction `X₁/X₀`, an exhibited choice — **no canonicity is
claimed** for it).  WHAT IS NOT CLAIMED, copied from
`ProjectiveLineUnits.lean`'s own claim-discipline section: this is an
exhibited isomorphism of `ℂ`-algebras of the named chart ring and nothing
more — **no smoothness statement of any kind is made** in the source
module or certified here; nothing here makes the Hodge conjecture
statable. -/
theorem awayXZeroPolyEquiv_exists :
    Nonempty (Away (MvPolynomial.homogeneousSubmodule (Fin 2) ℂ) (MvPolynomial.X 0)
      ≃ₐ[ℂ] MvPolynomial (Fin 1) ℂ) :=
  sorry

/-! ## Flag Z2 — the nonvanishing of the point-divisor class, with its
falsifier suite (`ProjectiveLineUnits.lean`)

Sources: `HodgePilot.ProjectiveLineUnits.dinfClass_ne_zero` (THE
nonvanishing, golden-path wave 2), with the negative control
`HodgePilot.ProjectiveLineUnits.cdivClass_divOf_zElt` and the
statement-drift guards `HodgePilot.ProjectiveLineUnits.dinf_receipt` /
`HodgePilot.ProjectiveLineUnits.dinfClass_receipt` as conjoined witnesses
(Flag S's multiple-witness shape).
-/

set_option backward.isDefEq.respectTransparency false in
/-- **Challenge Z2** (the nonvanishing of the point-divisor class, with
its falsifier suite). For the projective line `p1`, conjointly:
* **the nonvanishing**: the class `dinfClass` of the point-divisor datum
  `dinf` is nonzero — the entitlement, verbatim from
  `ProjectiveLineUnits.lean`: **a nonzero class in `H^1(X, O^*)` in the
  sense of Mathlib's `Sheaf.H`**, for `X` the projective line;
* **the negative control**: the divisor class of the SAME coordinate
  function `zeltK` (as a principal divisor) IS zero — a proof scheme that
  secretly proved "every class is nonzero" would collide with this
  conjunct;
* **the statement-drift guards**: the subject `dinf` is wave 1's literal
  Mayer–Vietoris glue datum, and `dinfClass` is wave 1's literal divisor
  class — both definitionally (`rfl`-receipts in the source), so the
  nonvanishing cannot silently drift to a different object.

WHAT IS CLAIMED: exactly the conjunction above.  WHAT IS NOT CLAIMED, each
calibration load-bearing and copied verbatim in substance from
`ProjectiveLineUnits.lean`'s own claim-discipline section:
* `H^1(X, O^*)` is *classically* the Picard group; **no Picard group is
  constructed and no such identification is claimed**;
* **no degree homomorphism is constructed**; no comparison with any other
  cohomology theory — or any other presentation of `H^1` — is stated,
  implied, or approached;
* no Weil divisor, order of vanishing, or valuation appears anywhere (the
  route is valuation-free: non-principality through section-level
  extraction and the chart isomorphism of Flag Z1);
* nothing here makes the Hodge conjecture statable. -/
theorem dinfClass_ne_zero_with_falsifiers :
    dinfClass ≠ 0 ∧
    cdivClass p1 (divOf p1 zeltK) = 0 ∧
    dinf = (cdivSectionsEquiv p1).symm
      ((divisorsAb p1).obj.map (homOfLE U0_sup_U1.ge).op
        (dinfGlued : (divisorsAb p1).obj.obj (op (U0 ⊔ U1)))) ∧
    dinfClass = cdivClass p1 dinf :=
  sorry

/-! ## Flag AA — the affine vanishing of the structure-sheaf carrier
(`AffineVanishing.lean`)

Source: `HodgePilot.AffineVanishing.subsingleton_hPrimeOne_affine`
(golden-path interference wave, stage 1; the architecture follows Brian
Nugent's mathlib4 affine-vanishing PR chain — #36345 with #35790/#35785/
#36218 — and Kempf (1980), credited in the source module's docstring).
-/

/-- **Challenge AA** (degree-1 vanishing of the structure-sheaf carrier at
every affine open of ℙ¹). For every affine open `V` of `p1 = Proj ℂ[X₀, X₁]`,
the degree-1 per-object sheaf cohomology
`H'¹(V, 𝒪) = Ext (freeYonedaSheaf JP1 V) 𝒪 1` of the structure-sheaf carrier
`𝒪 := DeRhamSheaf.deRhamSheafSpace φC 0` is a subsingleton, in the sense of
Mathlib's `Sheaf.H'` (`Ext` at the free-Yoneda anchor).

WHAT IS CLAIMED: exactly this vanishing, at exactly these hypotheses.  WHAT
IS NOT CLAIMED, copied verbatim in substance from `AffineVanishing.lean`'s
own claim-discipline section:
* everything proved is about the named carrier
  `DeRhamSheaf.deRhamSheafSpace φC 0` on the underlying space of `p1`, at
  affine opens of `p1`, in the sense of Mathlib's `Sheaf.H'` — **nothing is
  claimed for any other scheme, any other sheaf, any other cohomology
  theory, or any non-affine open**;
* **no Serre-vanishing statement in any generality is stated or implied**;
  no comparison with Čech, derived-functor-on-modules, or analytic
  cohomology appears;
* nothing here makes the Hodge conjecture statable. -/
theorem subsingleton_hPrimeOne_affine {V : Scheme.Opens p1}
    (hV : IsAffineOpen V) :
    Subsingleton (Abelian.Ext (freeYonedaSheaf JP1 V) structO 1) :=
  sorry

/-! ## Flag AB — `H¹(ℙ¹, 𝒪-carrier)` vanishes, and the named `Prop`
`InterferenceExclusion` is retired (`InterferenceProof.lean`)

Sources: `HodgePilot.InterferenceProof.subsingleton_H_one_structO` and
`HodgePilot.InterferenceProof.interferenceExclusion` — the proof of the
named `Prop` `ProjectiveLineGraded.InterferenceExclusion`, whose docstring,
written before the proving module, records it as the honest wall (the
`GradedTruncationDetection` retirement pattern).
-/

set_option backward.isDefEq.respectTransparency false in
/-- **Challenge AB** (the interference exclusion, with the `H¹`-vanishing
that powers it). Conjointly: the first cohomology of the structure-sheaf
carrier of the projective line is a subsingleton in the sense of Mathlib's
`Sheaf.H`, and W3's named `Prop` `InterferenceExclusion` holds at its
literal spelling — the map `H¹(𝒪) → H¹(Ω¹)` induced by the exterior
differential kills every class.

WHAT IS CLAIMED: exactly this conjunction.  WHAT IS NOT CLAIMED, copied
verbatim in substance from `InterferenceProof.lean`'s own claim-discipline
section:
* everything is about the named constructed carriers of this development
  (`DeRhamSheaf.deRhamSheafSpace φC 0` and the Ω¹-sheaf of
  `ProjectiveLineGraded`); **no comparison with any other cohomology theory
  — classical, analytic, singular, Čech, or derived-functor-on-modules — is
  stated, implied, or approached**;
* **no Serre vanishing in any generality is claimed**: the vanishing inputs
  are exactly stage 1's per-affine statements (Flag AA) on this one scheme
  and this one carrier;
* nothing here makes the Hodge conjecture statable. -/
theorem interferenceExclusion_with_H1_vanishing :
    Subsingleton (Sheaf.H (deRhamSheafSpace φC 0) 1) ∧
    InterferenceExclusion :=
  sorry

/-! ## Flag AC — W3's parked `Prop` `GradedTruncationDetection`, proved
(`ProjectiveLineDetection.lean`)

Source: `HodgePilot.ProjectiveLineDetection.gradedTruncationDetection` — the
proof of the named `Prop` `ProjectiveLineGraded.GradedTruncationDetection`,
whose "neither statement is proved" docstring predates the proving module
(the `HyperHdRSpaceAgreement`/`DeRhamSpaceAgree` retirement pattern).
-/

/-- **Challenge AC** (the truncation bridge: W3's parked named `Prop`
holds). The degree-2 hypercohomology of the `σ≥1`-truncated (reindexed)
de Rham complex of `ℙ¹` on the small affine Zariski site is additively
equivalent to `H¹` of the space-side Ω¹-sheaf — the named `Prop`
`GradedTruncationDetection` carries a proof term.

WHAT IS CLAIMED: exactly the existence of this additive equivalence (the
`Prop` is the `Nonempty` form).  WHAT IS NOT CLAIMED, copied verbatim in
substance from `ProjectiveLineDetection.lean`'s own claim-discipline
section:
* the bridge identifies the truncated hypercohomology with `H¹` of the
  Ω¹-sheaf **of this development**, on the underlying space of `p1`; **no
  comparison with any other cohomology theory — classical, analytic, Čech,
  or otherwise — is stated, implied, or approached**;
* the structural clarification is docstring-verbatim in the source: at the
  TRUNCATED level there is no interference term; the passage to the full
  `ℍ²` was gated on `InterferenceExclusion` — retired as Flag AB, with the
  lift certified as Flag AF;
* the filtration is the **naive** (brutal-truncation) filtration
  throughout; no degeneration statement, no `H^{p,q}`, no Hodge-theoretic
  content; `H¹(X, 𝒪^*)` is *classically* the Picard group and `H¹(X, Ω¹)`
  is *classically* the home of the first Chern class of a point — **no such
  identification is constructed or claimed**;
* nothing here makes the Hodge conjecture statable. -/
theorem graded_truncation_detection : GradedTruncationDetection :=
  sorry

/-! ## Flag AD — the graded `c₁` is dlog (`ProjectiveLineDetection.lean`)

Source: `HodgePilot.ProjectiveLineDetection.truncationBridgeAff_chernOneTrunc`
(THE KEY IDENTITY of the detection module, site level).
-/

set_option backward.isDefEq.respectTransparency false in
/-- **Challenge AD** (the graded-`c₁`-is-dlog identity). Under the
truncation bridge on the small affine Zariski site, the `σ≥1`-level
representative of the first Chern class map is the `dlog`-induced map on
`H¹` — for every class `x` of `H¹(ℙ¹, 𝒪^*)` (every divisor class, not just
the point divisor's),
`truncationBridgeAff (chernOneTrunc φC x) = Sheaf.H.map (dlogSheaf φC) 1 x`.

WHAT IS CLAIMED: exactly this identity.  WHAT IS NOT CLAIMED — the ceilings
of `ProjectiveLineDetection.lean` apply verbatim, as in Flag AC:
* the identification is between two presentations of the constructed
  carriers (site, carrier and anchor bookkeeping); **no comparison with any
  other cohomology theory is stated, implied, or approached**;
* the filtration is the **naive** (brutal-truncation) filtration; no
  degeneration statement, no `H^{p,q}`, no Hodge-theoretic content;
  `H¹(X, 𝒪^*)` is *classically* the Picard group and `H¹(X, Ω¹)` is
  *classically* the home of the first Chern class of a point — **no such
  identification is constructed or claimed**;
* nothing here makes the Hodge conjecture statable. -/
theorem truncationBridgeAff_chernOneTrunc (x : unitsAffineH p1 1) :
    truncationBridgeAff (chernOneTrunc φC x) =
      Sheaf.H.map (dlogSheaf φC) 1 x :=
  sorry

/-! ## Flag AE — the unconditional graded nonvanishing, with the edge-class
identification pinned (`GradedEdgeProof.lean`)

Sources: `HodgePilot.GradedEdgeProof.truncationBridge_dinfCycleClassTrunc_eq_edgeClassH`
(the identification, sign pinned to `ε = 1`) and
`HodgePilot.GradedEdgeProof.dinfCycleClassTrunc_ne_zero` (the unconditional
nonvanishing — the retirement of the named `Prop`
`GradedEdgeIdentification`, discharged into the shipped conditional).
-/

set_option backward.isDefEq.respectTransparency false in
/-- **Challenge AE** (the unconditional graded nonvanishing, with the edge
identification pinned). Conjointly: the truncation-bridge image of the
canonical `σ≥1`-level representative of `dinfCycleClass` IS W3's edge class
`edgeClassH` — on the nose, no sign (`ε = 1`) — and that representative is
NONZERO, unconditionally.

WHAT IS CLAIMED: exactly this conjunction.  WHAT IS NOT CLAIMED, each
calibration copied verbatim in substance from `GradedEdgeProof.lean`'s own
claim-discipline section:
* **the nonvanishing obtained here is at the `σ≥1`-TRUNCATED level only**:
  `dinfCycleClassTrunc ≠ 0` in the degree-2 hypercohomology of the
  truncated complex.  This flag does not itself assert `dinfCycleClass ≠ 0`
  in `ℍ²_dR(ℙ¹)` — in the source module that passage was gated on the
  then-unproved `InterferenceExclusion` (since retired, Flag AB), and the
  truncated-to-full lift is the separate Flag AF, certified from the
  separate lift module;
* every equivalence used is transport between two presentations of the
  same sheaf-theoretic data (site, carrier and anchor bookkeeping); **no
  comparison with any other cohomology theory — classical, analytic, Čech,
  or otherwise — is stated, implied, or approached**, and no acyclicity
  statement of any kind appears in the source module;
* the pinned sign `ε = 1` is an artifact of the exhibited choices (wave 1's
  `U0`-first glue orientation and W3's calibration); **no canonicity is
  claimed** for those choices;
* `H¹(X, 𝒪^*)` is *classically* the Picard group and `H¹(X, Ω¹)` is
  *classically* the home of the first Chern class of a point; **no such
  identification is constructed or claimed**.  Nothing here makes the Hodge
  conjecture statable. -/
theorem dinfCycleClassTrunc_ne_zero_with_identification :
    truncationBridge dinfCycleClassTrunc = edgeClassH ∧
    dinfCycleClassTrunc ≠ 0 :=
  sorry

/-! ## Flag AF — THE full nonvanishing: `dinfCycleClass ≠ 0` in the FULL
degree-2 carrier, with its falsifier suite (`FullNonvanishing.lean`)

Sources: `HodgePilot.FullNonvanishing.dinfCycleClass_coe_ne_zero` (THE
THEOREM), with the negative control
`HodgePilot.FullNonvanishing.principal_cycleClass_coe_eq_zero` and the
statement-drift guard `HodgePilot.FullNonvanishing.dinfCycleClass_receipt`
(Flag Z2's multiple-witness shape).
-/

set_option backward.isDefEq.respectTransparency false in
/-- **Challenge AF** (THE full nonvanishing, with its falsifier suite).
Conjointly:
* **the nonvanishing**: the underlying class of wave 1's `F¹`-landed cycle
  class of the point divisor is nonzero in
  `hyperHdR (cRingHom structMor) 2` — the FULL (untruncated) degree-2
  de Rham hypercohomology carrier of the projective line — UNCONDITIONALLY;
* **the negative control**: principal-divisor classes stay zero in the full
  carrier — a lift that secretly sent every divisor class to a nonzero full
  class would collide with this conjunct; rational equivalence at `p = 1`
  survives the truncated-to-full passage;
* **the statement-drift guard**: `dinfCycleClass` is wave 1's literal
  `cdivCycleClassC` at the point-divisor datum (a `rfl` receipt in the
  source), so the nonvanishing cannot silently drift to a different object.

WHAT IS CLAIMED: exactly the conjunction above.  WHAT IS NOT CLAIMED, each
clause load-bearing and copied verbatim in substance from
`FullNonvanishing.lean`'s own claim-discipline section:
* the nonvanishing is exactly: the underlying class of wave 1's literal
  `ProjectiveLine.dinfCycleClass` is nonzero in
  `DeRhamSheaf.hyperHdR (cRingHom structMor) 2` — **the degree-2
  hypercohomology carrier constructed by this development** (shifted homs
  out of the constant sheaf in the standard derived category of abelian
  sheaves on the small affine Zariski site of `p1`), with its naive
  (brutal-truncation) filtration.  **No identification of this carrier with
  `H²` of any other cohomology theory — classical, analytic, singular,
  Čech, or derived-functor-on-modules — is constructed, stated, implied, or
  approached.**  No comparison theorem is claimed anywhere;
* no degeneration statement, no `H^{p,q}`, no Hodge-theoretic content; the
  filtration remains the naive one.  No Serre vanishing in any generality:
  the vanishing input is exactly the interference-proof statement (Flag AB)
  on this one scheme and this one carrier;
* nothing here makes the Hodge conjecture statable. -/
theorem dinfCycleClass_coe_ne_zero_with_falsifiers :
    (dinfCycleClass : hyperHdR (cRingHom ProjectiveLine.structMor) 2) ≠ 0 ∧
    (∀ y : Sheaf.H (KUnitsAffine p1) 0,
      ((cdivCycleClassC ProjectiveLine.structMor
          (Sheaf.H.map (divisorsπAffine p1) 0 y) :
        hodgeFiltrationDRC ProjectiveLine.structMor 1 2) :
          hyperHdR (cRingHom ProjectiveLine.structMor) 2) = 0) ∧
    dinfCycleClass = cdivCycleClassC ProjectiveLine.structMor dinfAffine :=
  sorry

/-! ## Flag AG — the two strict separations of the exclusion engine
(`ExclusionEngine.lean`)

Sources: `HodgePilot.ExclusionEngine.principalClassImage_lt_divisorClassImage_p1`
(units carrier) and
`HodgePilot.ExclusionEngine.principalTruncImage_lt_divisorTruncImage`
(`σ≥1`-truncated de Rham carrier) — lane B's first two kernel-checked
nonvacuous exclusion specimens.
-/

/-- **Challenge AG** (the two strict separations of image subgroups). On
`ℙ¹`, conjointly: the image subgroup of the principal-data assignment is
strictly contained in the image subgroup of the divisor-data assignment,
(i) at the units carrier `H¹(ℙ¹, O^*)` — witnessed by `dinfClass`, whose
nonvanishing is wave W2's — and (ii) at the `σ≥1`-truncated degree-2
de Rham carrier — witnessed by the unconditionally nonzero
`dinfCycleClassTrunc` (Flag AE).  The inverted-loss shape in both: the
witnessing class is HIT by the full divisor-data family and EXCLUDED from
its principal-data subfamily.

WHAT IS CLAIMED: exactly these two strict inclusions of `AddSubgroup`s.
WHAT IS NOT CLAIMED, each clause load-bearing and copied verbatim in
substance from `ExclusionEngine.lean`'s own claim-discipline section:
* every image subgroup here is the image of an **explicitly constructed**
  assignment map of this development.  **This is NOT a Chow-variety
  enumeration**: no Chow variety, no Hilbert scheme, no parameter space of
  algebraic cycles is constructed, consumed, or approximated anywhere;
* an exclusion certificate here says: this class of the constructed carrier
  is not in the additive closure of the image of this constructed family.
  **It is NOT the classical bounded-degree exclusion** ("no algebraic cycle
  of degree ≤ d represents c") — that classical statement enters the source
  module only as the subject of named bridge `Prop`s, never proved and
  never consumed;
* none of the maps whose images are separated here is a cycle class map on
  a Chow group, and no identification with any classical assignment is
  stated or implied; no cup product, no intersection product, no comparison
  map or comparison theorem with any other cohomology theory; the
  filtrations are the naive (brutal-truncation) filtrations throughout; no
  canonicity is claimed for any exhibited choice;
* the nonvanishing facts consumed (`dinfClass_ne_zero`,
  `dinfCycleClassTrunc_ne_zero`) are consumed at exactly their shipped
  entitlements — the units-carrier and `σ≥1`-truncated-carrier statements —
  and nothing stronger is derived from them;
* nothing here makes the Hodge conjecture statable. -/
theorem exclusion_strict_separations_p1 :
    principalClassImage p1 < divisorClassImage p1 ∧
    principalTruncImage < divisorTruncImage :=
  sorry

/-! ## Flag AH — the projectivity-quantified statement-scope variant, with
the `ℙ¹` receipts (`StatementScope.lean`)

Sources: `HodgePilot.StatementScope.isHodgeClassOfInputsProjective_iff_proper`
(the definitional drift-guard mentioning the new predicate SHAPE
`IsHodgeClassOfInputsProjective`), `HodgePilot.StatementScope.projectiveScope_p1`
and `HodgePilot.StatementScope.properBinders_p1` (the `ℙ¹` receipts).
-/

/-- **Challenge AH** (the projectivity-quantified statement-scope variant,
with the `ℙ¹` receipts). Conjointly:
* **the drift-guard pinning the variant to its proper-scope sibling**: on
  any scheme carrying BOTH the projective-scope hypotheses
  (`[SmoothOfRelativeDimension d g]` plus the projectivity witness) and the
  proper-scope hypotheses (`[Smooth g]`, `[IsProper g]`), the membership
  condition of `IsHodgeClassOfInputsProjective` — the Hodge-class predicate
  SHAPE at the classically-intended quantifier scope — agrees with
  `IsHodgeClassOfInputsProper` (definitional in the source; **NOT a scope
  theorem**);
* **the `ℙ¹` scope receipt**: the projective line satisfies the
  projective-scope quantifier hypotheses, with both ingredients already on
  disk (the smoothness instance and the identity-closed-immersion witness);
* **the `ℙ¹` proper-binders receipt**: the proper-scope binders also
  synthesize on the projective line.

WHAT IS CLAIMED: exactly this conjunction.  WHAT IS NOT CLAIMED, copied
verbatim in substance from `StatementScope.lean`'s own scope-discipline
sections (with `ProjectivityWitness.lean`'s ceilings riding along):
* the projectivity witness `IsProjectiveWitnessedOver` is a named predicate
  with **no claimed equivalence to any classical or pin notion** of
  projectivity, in either direction;
* classically, projective over `ℂ` implies proper (EGA II 5.5.3); **that
  implication is NOT formalized in this development, is not claimed, and
  nothing here derives the proper-scope hypotheses from the
  projective-scope ones or conversely** — the two statement variants are
  NOT claimed to be equivalent, their quantifier scopes are formally
  incomparable here, and the drift-guard holds only on schemes already
  carrying both hypothesis sets (`Iff.rfl` in the source: the scope
  hypotheses are used by neither body);
* the receipts are per-`X` receipts at `ℙ¹` only; no other scheme is
  claimed to satisfy either scope;
* the shapes are `Prop`-valued definitions parameterized over inputs whose
  existence is nowhere asserted (`T`, `π`, `K`, `u`, `e` — the input
  discipline of `HodgePilot.HodgePredicate` applies verbatim, including the
  named `Prop`s P1–P7 governing the classical reading); no instantiation of
  either shape is claimed to exist; nothing here makes the Hodge conjecture
  statable. -/
theorem projective_scope_variant_with_p1_receipts :
    (∀ {X : Scheme.{0}} (g : X ⟶ Spec (CommRingCat.of ℂ)) (d : ℕ)
      [SmoothOfRelativeDimension d g] [AlgebraicGeometry.Smooth g]
      [AlgebraicGeometry.IsProper g] (hproj : IsProjectiveWitnessedOver g)
      {T : TopCat.{0}} (π : T ⟶ (X : TopCat))
      (K : CochainComplex (Sheaf (Opens.grothendieckTopology T)
        AddCommGrpCat.{0}) ℤ)
      (u : reindexZ (deRhamSheafComplexSpaceN (cRingHom g)) ⟶
        ((pushforwardAb π).mapHomologicalComplex (ComplexShape.up ℤ)).obj K)
      (e : (CochainComplex.singleFunctor
          (Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{0}) 0).obj
            (bettiSheafC T) ⟶ K)
      (p : ℕ) (c : bettiQ T (2 * p)),
      IsHodgeClassOfInputsProjective g d hproj π K u e p c ↔
        IsHodgeClassOfInputsProper g π K u e p c) ∧
    (SmoothOfRelativeDimension 1 ProjectiveLine.structMor ∧
      IsProjectiveWitnessedOver ProjectiveLine.structMor) ∧
    (AlgebraicGeometry.Smooth ProjectiveLine.structMor ∧
      AlgebraicGeometry.IsProper ProjectiveLine.structMor) :=
  sorry

/-! ## Flag AI — the junction-evaluation receipt equivalence
(`JunctionEvaluation.lean`)

Source: `HodgePilot.JunctionEvaluation.dinfJunctionEvaluation_iff_trunc`
(the shipped factoring lemma of `AcceptanceReceipts`, read as an `Iff` of
the two named `Prop`s).
-/

set_option backward.isDefEq.respectTransparency false in
/-- **Challenge AI** (the junction-evaluation receipt equivalence). The
named unproved receipt `PredicateAcceptance.DinfJunctionEvaluation` — the
junction-evaluation computation gating the acceptance rung — is EQUIVALENT,
not merely implied, to its truncated-witness spelling
`DinfJunctionEvaluationTrunc`: the same evaluation stated at the explicit
`σ≥1`-representative, whose site-side source complex is concentrated in the
`Ω¹`-degree with the representative identified as the site-moved
`dlog`-image of wave 2's literal `dinfClass`.

WHAT IS CLAIMED: exactly this equivalence of the two named `Prop`s.  **No
junction value is computed.**  WHAT IS NOT CLAIMED / NOT PROVED, copied
verbatim in substance from `JunctionEvaluation.lean`'s own entitlement
section:
* `DinfJunctionEvaluation` in any spelling; the `2πi`-twisted variant
  `DinfJunctionEvaluationTwisted`; any junction value in the analytic
  carrier; nonvanishing of `bettiEdgeClass` or of its `ℂ`-image (the named
  gap `PredicateAcceptance.BettiEdgeNonvanishing` — stated there, never
  proved, never assumed, never used); any unconditional acceptance beyond
  the zero class; that any junction map is an isomorphism or
  quasi-isomorphism (exactly P2 of `HodgePilot.HodgePredicate`);
* **the normalization fork is honest and unresolved**, docstring-verbatim
  from the source: which spelling — the `2πi`-twisted one, the untwisted
  one, or (only if the constructed carriers degenerate) both — holds for
  the constructed junction is exactly the parked computation; the classical
  `2πi` bookkeeping (a logarithm branch per slit open, `d log = dz/z`,
  monodromy `2πi`, the `(2πi)^p` factor at `p = 1`) is MOTIVATION recorded
  in a docstring, not a theorem, premise, or axiom of this development, and
  no classical fact is imported;
* any comparison between the constant-sheaf carrier and singular cohomology
  (*Betti* is, as everywhere in this project, a gloss for sheaf cohomology
  of a constant sheaf); any identification of the constructed carriers or
  maps with classical cohomology;
* nothing here makes the Hodge conjecture statable. -/
theorem dinfJunctionEvaluation_iff_trunc :
    DinfJunctionEvaluation ↔ DinfJunctionEvaluationTrunc :=
  sorry

/-! ## Flag AJ — the chart-generic degree-1 vanishing of the analytic
constant-sheaf carrier (`AnalyticWallB.lean`)

Source: `HodgePilot.AnalyticWallB.subsingleton_hPrimeOne_chartOpen` (Wall
Leg B, the chart-generic engine fact that discharges both parked analytic
chart-vanishing receipts of `HodgePilot.AnalyticWallA`).
-/

/-- **Challenge AJ** (degree-1 vanishing of the analytic constant-sheaf
carrier at every chart-image open of `anP1`). For every open `V` of the
analytic point-space `anP1` that is the range of an open embedding `e` of
`ℂ` (a chart image), the degree-1 per-object sheaf cohomology
`H'¹(V, FqAn) = Ext (freeYonedaSheaf JAn V) FqAn 1` of the ℚ-constant carrier
sheaf `FqAn` is a subsingleton, in the sense of Mathlib's `Sheaf.H'` (`Ext`
at the free-Yoneda anchor of `V`) — proved by the degree-one brick through
the injective presentation of `FqAn`, with the arbitrary-index gluing of
Mathlib's sheaf API and the Goursat coboundary in place of the affine
template's finite subcover and Serre-style Čech correction.

WHAT IS CLAIMED: exactly this vanishing, at exactly these hypotheses.  WHAT
IS NOT CLAIMED, copied verbatim in substance from `AnalyticWallB.lean`'s own
claim-discipline section:
* everything is about the named carrier `FqAn` on the analytic point-space
  `anP1`, at chart-image opens, in the sense of Mathlib's `Sheaf.H'` —
  **nothing is claimed for any other space, any other sheaf, any other
  cohomology theory, or any non-chart open**;
* **no Serre-vanishing statement in any generality is stated or implied**; no
  comparison with Čech, derived-functor-on-modules, singular, or algebraic
  cohomology appears — "analytic" names the constant-sheaf carrier and
  nothing else;
* nothing here makes the Hodge conjecture statable. -/
theorem subsingleton_hPrimeOne_chartOpen {V : Opens ↑anP1}
    (e : ℂ → ↑anP1) (he : Topology.IsOpenEmbedding e)
    (hrange : Set.range e = (V : Set ↑anP1)) :
    Subsingleton (Abelian.Ext (freeYonedaSheaf JAn V) FqAn 1) :=
  sorry

/-! ## Flag AK — the unconditional wall theorem: the Betti edge class is
nonzero (`AnalyticWallB.lean`)

Source: `HodgePilot.AnalyticWallB.bettiEdgeClass_ne_zero` (Wall Leg C, fired
from both discharged Leg-B receipts — the unconditional nonvanishing that
retires the named gap `PredicateAcceptance.BettiEdgeNonvanishing` at its
literal spelling and makes the fork-closing ℂ-image nonvanishing
unconditional).  Its exact twin is the `≠ 0` proposition itself, in the
direct-statement style of the project's other nonvanishing flags (Y, Z2, AE,
AF); the shipped theorem is a data-free `Prop`, so a `Nonempty` wrapper would
break the exact-twin match the comparator enforces.
-/

/-- **Challenge AK** (the Betti edge class is nonzero, unconditionally — the
wall theorem). The Betti-side edge class `PredicateAcceptance.bettiEdgeClass`
of the projective line — the double Mayer–Vietoris edge of the mixed `1`/`0`
section, carried into the degree-2 sheaf cohomology of the ℚ-constant carrier
sheaf — is nonzero, with no hypothesis: the chart-generic analytic vanishing
receipts (Flag AJ) discharge Leg B, so the Leg-C conditional of
`HodgePilot.AnalyticWallA` fires.

WHAT IS CLAIMED: exactly this unconditional nonvanishing,
`bettiEdgeClass ≠ 0`.  WHAT IS NOT CLAIMED, copied verbatim in substance from
the wall modules' own claim-discipline sections:
* "Betti" is, as everywhere in this project, a gloss for **sheaf cohomology
  of a constant sheaf**, never singular cohomology; the carrier is the
  constructed constant-`ℚ`-sheaf carrier and **no identification with `H²`
  of any other cohomology theory — classical, analytic, singular, Čech, or
  derived-functor-on-modules — is constructed, stated, implied, or
  approached**;
* the nonvanishing is of the edge class in the constructed carrier; **no
  junction value is computed** and the `2πi` normalization fork is untouched
  (that is the separate parked receipt, Flag AL); no comparison theorem of
  any kind is stated, implied, or approached;
* nothing here makes the Hodge conjecture statable. -/
theorem bettiEdgeClass_ne_zero :
    PredicateAcceptance.bettiEdgeClass ≠ 0 :=
  sorry

/-! ## Flag AL — the official (twisted) edge-level junction-evaluation receipt
equivalence (`OfficialEvaluation.lean`)

Source: `HodgePilot.OfficialEvaluation.officialJunctionEvaluation_iff_edge`
(the module's composite reduction — the twisted mirror of Flag AI's
untwisted `dinfJunctionEvaluation_iff_trunc`).

**Why an equivalence, not the receipt itself.** `OfficialEdgeEvaluation` is
the acceptance campaign's parked residual: a named `Prop`, **stated, never
proved, never assumed** in the development (consumed only as the explicit
hypothesis of the narrowed acceptance conditionals).  It therefore has no
witness, and the device — whose `SolutionExt` proves every flag with the
permitted axioms and never `sorry` — admits no direct flag for it.  The
convention's handling of an open receipt is Flag AI's: certify the **proved**
equivalence relating it to the official goal, never the open `Prop` on its
own.  This flag is that treatment applied to `OfficialEdgeEvaluation`.
-/

set_option backward.isDefEq.respectTransparency false in
/-- **Challenge AL** (the official receipt is equivalent to its edge-level
spelling). The `2πi`-twisted official junction-evaluation receipt
`TateTwistLayer.OfficialJunctionEvaluation` — the normalization ruling's
official computational goal of the acceptance campaign — is EQUIVALENT, not
merely implied, to the edge-level receipt `OfficialEdgeEvaluation`: the same
twisted evaluation with both sides in normal form (left the three-transpose
junction value at the transported `σ≥1` `dlog` representative; right the
augmentation-pushed `2πi`-scaled ℂ-side double Mayer–Vietoris edge).

WHAT IS CLAIMED: exactly this equivalence of the two named `Prop`s.  **No
junction value is computed, and NEITHER `Prop` is proved** —
`OfficialEdgeEvaluation` is the parked residual (stated, never proved, never
assumed).  WHAT IS NOT CLAIMED / NOT PROVED, copied verbatim in substance
from `OfficialEvaluation.lean`'s own entitlement section:
* `OfficialJunctionEvaluation` in any spelling; the historical untwisted
  receipt `PredicateAcceptance.DinfJunctionEvaluation` in any spelling; any
  junction value in the analytic carrier; that any junction map is an
  isomorphism or quasi-isomorphism (exactly P2 of
  `HodgePilot.HodgePredicate`);
* the missing slit-open logarithm/primitive layer (`d log = dz/z` per branch,
  branch difference `2πi`) — named as MISSING in the source, not supplied;
  the classical `2πi` bookkeeping is docstring MOTIVATION, not a theorem,
  premise, or axiom of this development, and the normalization fork remains
  honestly unresolved;
* nonvanishing of `bettiEdgeClass`, `bettiEdgeClassC`, or any `ℂ`-image — the
  edge nonvanishing itself is the separate wall theorem (Flag AK), and is
  NOT transported here;
* any comparison between the constant-sheaf carrier and singular cohomology
  ("Betti" is a gloss for sheaf cohomology of a constant sheaf); nothing here
  makes the Hodge conjecture statable. -/
theorem officialJunctionEvaluation_iff_edge :
    TateTwistLayer.OfficialJunctionEvaluation ↔
      OfficialEvaluation.OfficialEdgeEvaluation :=
  sorry

end ChallengeExt
