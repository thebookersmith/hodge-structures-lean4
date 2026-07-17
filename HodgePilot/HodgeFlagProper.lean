import HodgePilot.ProperFormsAssembly
import HodgePilot.HodgeFlagCertified

/-! # The proper-scope flag: the Hodge-class predicate at smooth-proper
# scope, with the forms input constructed

Rung R4 of the proper-scope campaign — the finisher.  (Campaign rungs
are labelled R1–R4 to avoid collision with the classical named `Prop`s
P1–P6 of `HodgePilot.HodgePredicate`, which are unrelated.)
`HodgePilot.HodgeFlagCertified.IsHodgeClassProperCertified` shipped the
Hodge-class predicate SHAPE at smooth-proper scope with every input slot
instantiated at constructed (and, for the augmentation, certified) data
EXCEPT the forms input `u`, which remained a hypothesis: it was
constructed only at affine scope
(`HodgePilot.HodgeFlagAffine.formsInputCharts`, whose realization
calculus is keyed at the global section ring).  Rungs R1–R3
(`HodgePilot.PointEvalOpen`, `HodgePilot.LocalChartRealize`,
`HodgePilot.ProperFormsAssembly`) re-keyed that calculus at arbitrary
Zariski opens and assembled, per open `W`, the additive map
`secRealizeFamilyHom p W` into the compatible-families subgroup — the
exact per-open component shape of a presheaf-level comparison.  This
file packages those components through the whisker/dense-subsite-
adjunction pattern of `HodgePilot.HodgeFlagAffine` §12 (which is
scope-generic; only its per-open components consumed affineness, and
those are here replaced) into the chain map `formsInputProper`, and
instantiates the certified predicate at it: `IsHodgeClassProper`.

**Every object and every map in the resulting membership is
constructed.**  What that does NOT buy, stated once and repeated at the
flag: the canonicity of the constructed inputs is not proven, the named
unproved `Prop`s P2 (the comparison statement) and P6/P7 (the
`(p,p)`-decomposition package) of `HodgePilot.HodgePredicate` are
untouched, and **no claim is made that any map involved is (or induces)
an isomorphism or a quasi-isomorphism** — no comparison theorem is
stated, implied, or approached.  Nothing here makes the
Hodge conjecture statable.

## Main definitions

* `comparisonPresheafChartsProper` — the presheaf-level comparison on
  all Zariski opens of a ℂ-scheme (components
  `ProperFormsAssembly.secRealizeFamilyHom`; naturality from
  `secRealizeChartOpen_res`), with its d-square
  `comparisonPresheafChartsProper_square` (from
  `secRealizeChartOpen_d`);
* `comparisonSiteChartsProper` / `comparisonSheafChartsProper` — the
  whisker to the small affine Zariski site and the transpose along the
  dense-subsite adjunction;
* `chartsChainMapNProper` / `formsInputProper` — **the comparison chain
  map at smooth-proper scope** (the `u`-slot of
  `IsHodgeClassProperCertified`, now constructed);
* `IsHodgeClassProper` — **the Hodge-class predicate at smooth-proper
  scope with every input constructed**:
  `IsHodgeClassProperCertified g d (formsInputProper g d)`, with
  receipts `isHodgeClassProper_def` and
  `isHodgeClassProper_iff_isHodgeClassOfInputsProper`;
* `hodgeShapeProperOfInput` — the conjecture shape over a cycle-class
  input `cyc` at the constructed forms input (NOT the Hodge conjecture;
  no instantiation of it is claimed to exist).

## The rung (what this file is entitled to claim, in full)

For a ℂ-scheme `X` with structure morphism `g` smooth of relative
dimension `d` and proper, the Hodge-class predicate of this development
is defined with every object and every map in its membership
constructed, and with the analytic input certified at exactly the scope
of `ChartsResolution.quasiIso_augmentSingleCharts` (the constant sheaf
`ℂ` on `SPoints g` is resolved by the chartwise analytic de Rham
complex, for `g` smooth of relative dimension `d`, and no broader).
The relation of `IsHodgeClassProper` to the classical rational-`F^p`
condition on weight-`2p` classes — the *filtration form* of the
Hodge-class condition, which on algebraic de Rham cohomology is the
brutal-truncation image by definition (Grothendieck 1966; Deligne
LNM 900 §1) — is exactly as strong as the named unproved `Prop` P2 of
`HodgePilot.HodgePredicate` plus the canonicity of the constructed
inputs, and no stronger; its further reading as the Clay-text
`(p,p)`-*decomposition* condition is additionally exactly as strong as
P6 and P7, and no stronger.  Properness is this pin's
weakening of the classical statement's *projectivity* hypothesis,
carried by the definition and used by nothing in its body.  Nothing
here makes the Hodge conjecture statable.

## Claim discipline

Every map below is a constructed morphism of presheaves, sheaves, or
complexes, or a constructed predicate on constructed carriers; **no map
out of the algebraic de Rham side is claimed to be an isomorphism or a
quasi-isomorphism**, and no comparison theorem is proved or claimed; the
comparison map is constructed, not claimed to be an isomorphism.
"Resolution" is cited at exactly the proven scope of
`HodgePilot.ChartsResolution`, by theorem name.  *Betti* is, as
everywhere in this project, a gloss for sheaf cohomology of a constant
sheaf, never singular cohomology (the singular reading additionally
requires the named `Prop` P4 of `HodgePilot.HodgePredicate`, untouched
here).  This Mathlib pin has no projectivity predicate for schemes;
every smooth projective complex variety is smooth and proper, so the
hypotheses cover the objects of the classical statement, and no
quantification over all `X` is asserted anywhere.  Nothing here makes
the Hodge conjecture statable.

## Credits

The whisker/adjunction chain-map pattern mirrored in §§1–3 is
`HodgePilot.HodgeFlagAffine` §12 (there with affine-keyed components);
the per-open components are `HodgePilot.ProperFormsAssembly` on
`HodgePilot.LocalChartRealize` / `HodgePilot.PointEvalOpen`; the
certified predicate and the proper shapes are
`HodgePilot.HodgeFlagCertified` on
`HodgePilot.ChartsResolution` (Joël Riou's points-of-sites machinery)
and `HodgePilot.HodgePredicate`; the junction template is
`HodgePilot.Junction`; the de Rham sheaf complex is
`HodgePilot.DeRhamSheaf` (on Andrew Yang's small affine Zariski site);
the reindexing compatibility is `HodgePilot.JunctionForms`.
-/

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 1000000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry

noncomputable section

namespace HodgePilot.HodgeFlagProper

open HodgePilot HodgePilot.Hyper HodgePilot.Betti HodgePilot.Analytic
open HodgePilot.Junction HodgePilot.JunctionForms HodgePilot.HodgePredicate
open HodgePilot.DeRham HodgePilot.DeRhamPresheaf HodgePilot.DeRhamSheaf
open HodgePilot.ChartsGlue HodgePilot.ChartsSmoothAffine
open HodgePilot.AnalyticFormsCharts HodgePilot.StalkDetect
open HodgePilot.HodgeFlagAffine HodgePilot.ProperFormsAssembly
open HodgePilot.HodgeFlagCertified

/-! ## 1. The presheaf-level comparison on all Zariski opens, at scheme
generality

The mirror of `HodgePilot.HodgeFlagAffine.comparisonPresheafCharts` with
the affine-keyed per-open components replaced by the scheme-generic
`ProperFormsAssembly.secRealizeFamilyHom`.  No affineness, smoothness,
or properness hypothesis appears in §§1–3. -/

section PresheafComparison

variable {X : Scheme} (sX : X ⟶ Spec (CommRingCat.of ℂ)) (d : ℕ)

/-- **The presheaf-level comparison on all Zariski opens of a ℂ-scheme**:
from the de Rham presheaf of the scheme (as abelian groups) to the
inverse image of the chartwise-forms presheaf — over each open `W`, the
compatible family of per-chart section realizations
(`ProperFormsAssembly.secRealizeFamilyHom`).  A constructed morphism of
presheaves; no claim is made that it is an isomorphism. -/
def comparisonPresheafChartsProper (p : ℕ) :
    (presheafOpens (cRingHom sX) p ⋙
        forget₂ (ModuleCat.{0} ℂ) AddCommGrpCat.{0}) ⟶
      (Opens.map (sPointsToZariski sX)).op ⋙ formPresheafChartsAb sX d p where
  app U := AddCommGrpCat.ofHom (secRealizeFamilyHom (d := d) p (unop U))
  naturality U V i := by
    ext x
    refine Subtype.ext (funext fun c => ?_)
    show secRealizeChartOpen c p (unop V)
        (DeRham.map (res (cRingHom sX) i.unop.le) p x) =
      (omegaSheaf d (FormSpace d p)).presheaf.map
        (homOfLE (imageOpen_mono c (pullbackOpen_mono i.unop.le))).op
        (secRealizeChartOpen c p (unop U) x)
    exact secRealizeChartOpen_res c p i.unop.le x

/-- Component receipt: the per-open component of the presheaf-level
comparison is exactly the assembled family map of
`HodgePilot.ProperFormsAssembly`. -/
theorem comparisonPresheafChartsProper_app (p : ℕ) (U : (X.Opens)ᵒᵖ) :
    (comparisonPresheafChartsProper sX d p).app U =
      AddCommGrpCat.ofHom (secRealizeFamilyHom (d := d) p (unop U)) := rfl

/-- The d-square of the presheaf-level comparison (from
`ProperFormsAssembly.secRealizeChartOpen_d`). -/
theorem comparisonPresheafChartsProper_square (p : ℕ) :
    Functor.whiskerRight (dOpens (cRingHom sX) p)
        (forget₂ (ModuleCat.{0} ℂ) AddCommGrpCat.{0}) ≫
        comparisonPresheafChartsProper sX d (p + 1) =
      comparisonPresheafChartsProper sX d p ≫
        Functor.whiskerLeft (Opens.map (sPointsToZariski sX)).op
          (dPresheafChartsAb sX d p) := by
  ext U x
  refine Subtype.ext (funext fun c => ?_)
  show secRealizeChartOpen c (p + 1) (unop U)
      (DeRham.d ℂ (Sec (cRingHom sX) (unop U)) p x) =
    dSection (secRealizeChartOpen c p (unop U) x)
  exact (secRealizeChartOpen_d c p (unop U) x).symm

end PresheafComparison

/-! ## 2. The site-level comparison and its d-square -/

section SiteComparison

variable {X : Scheme} (sX : X ⟶ Spec (CommRingCat.of ℂ)) (d : ℕ)

/-- The site-level comparison: the de Rham sheaf on the small affine
Zariski site into the site restriction of the pushforward of the
chartwise forms sheaf (the whisker of the presheaf-level comparison along
the site inclusion — the `HodgeFlagAffine` §12 pattern, which is
scope-generic). -/
def comparisonSiteChartsProper (p : ℕ) :
    deRhamSheafAb (cRingHom sX) p ⟶
      (Scheme.AffineZariskiSite.sheafEquiv (X := X)
          (A := AddCommGrpCat.{0})).inverse.obj
        ((pushforwardAb (sPointsToZariski sX)).obj (formSheafChartsAb sX d p)) :=
  ⟨Functor.whiskerLeft (Scheme.AffineZariskiSite.toOpensFunctor X).op
    (comparisonPresheafChartsProper sX d p)⟩

/-- The d-square of the site-level comparison. -/
theorem comparisonSiteChartsProper_square (p : ℕ) :
    dSheafAb (cRingHom sX) p ≫ comparisonSiteChartsProper sX d (p + 1) =
      comparisonSiteChartsProper sX d p ≫
        (Scheme.AffineZariskiSite.sheafEquiv (X := X)
            (A := AddCommGrpCat.{0})).inverse.map
          ((pushforwardAb (sPointsToZariski sX)).map (dSheafFormsCharts sX d p)) := by
  apply Sheaf.hom_ext
  have h := congrArg
    (Functor.whiskerLeft (Scheme.AffineZariskiSite.toOpensFunctor X).op)
    (comparisonPresheafChartsProper_square sX d p)
  rw [Functor.whiskerLeft_comp, Functor.whiskerLeft_comp] at h
  exact h

end SiteComparison

/-! ## 3. The sheaf-level comparison and the chain map -/

section ChainMap

variable {X : Scheme} (sX : X ⟶ Spec (CommRingCat.of ℂ)) (d : ℕ)

/-- The sheaf-level comparison on the space side, by the dense-subsite
adjunction: from the transported de Rham sheaf to the pushforward of the
chartwise forms sheaf.  A constructed morphism of sheaves; no claim is
made that it is an isomorphism. -/
def comparisonSheafChartsProper (p : ℕ) :
    (Scheme.AffineZariskiSite.sheafEquiv (X := X)
        (A := AddCommGrpCat.{0})).functor.obj (deRhamSheafAb (cRingHom sX) p) ⟶
      (pushforwardAb (sPointsToZariski sX)).obj (formSheafChartsAb sX d p) :=
  ((Scheme.AffineZariskiSite.sheafEquiv (X := X)
      (A := AddCommGrpCat.{0})).toAdjunction.homEquiv _ _).symm
    (comparisonSiteChartsProper sX d p)

/-- **The comparison chain map on the algebraic de Rham sheaf complex at
scheme generality** (ℕ-indexed): from the space-side de Rham sheaf
complex of `X` to the pushforward of the chartwise analytic de Rham
complex along the comparison map `π`.  A constructed morphism of
complexes; **no claim is made that it is (or induces) an isomorphism or
a quasi-isomorphism.** -/
def chartsChainMapNProper :
    deRhamSheafComplexSpaceN (cRingHom sX) ⟶
      ((pushforwardAb (sPointsToZariski sX)).mapHomologicalComplex
        (ComplexShape.up ℕ)).obj (analyticDeRhamComplexChartsN sX d) where
  f p := comparisonSheafChartsProper sX d p
  comm' p q hpq := by
    obtain rfl : p + 1 = q := hpq
    have hsrc : (deRhamSheafComplexSpaceN (cRingHom sX)).d p (p + 1) =
        (Scheme.AffineZariskiSite.sheafEquiv (X := X)
          (A := AddCommGrpCat.{0})).functor.map (dSheafAb (cRingHom sX) p) := by
      show (Scheme.AffineZariskiSite.sheafEquiv (X := X)
          (A := AddCommGrpCat.{0})).functor.map
          ((deRhamSheafComplexN (cRingHom sX)).d p (p + 1)) = _
      rw [deRhamSheafComplexN_d]
      rfl
    have htgt : ((((pushforwardAb (sPointsToZariski sX)).mapHomologicalComplex
          (ComplexShape.up ℕ)).obj (analyticDeRhamComplexChartsN sX d)).d p
          (p + 1)) =
        (pushforwardAb (sPointsToZariski sX)).map (dSheafFormsCharts sX d p) := by
      show (pushforwardAb (sPointsToZariski sX)).map
          ((analyticDeRhamComplexChartsN sX d).d p (p + 1)) = _
      rw [analyticDeRhamComplexChartsN_d]
      rfl
    have h1 := (Adjunction.homEquiv_naturality_left_symm
      (adj := (Scheme.AffineZariskiSite.sheafEquiv (X := X)
        (A := AddCommGrpCat.{0})).toAdjunction)
      (dSheafAb (cRingHom sX) p) (comparisonSiteChartsProper sX d (p + 1))).symm
    have h2 := congrArg
      ((Scheme.AffineZariskiSite.sheafEquiv (X := X)
        (A := AddCommGrpCat.{0})).toAdjunction.homEquiv _ _).symm
      (comparisonSiteChartsProper_square sX d p)
    have h3 := Adjunction.homEquiv_naturality_right_symm
      (adj := (Scheme.AffineZariskiSite.sheafEquiv (X := X)
        (A := AddCommGrpCat.{0})).toAdjunction)
      (comparisonSiteChartsProper sX d p)
      ((pushforwardAb (sPointsToZariski sX)).map (dSheafFormsCharts sX d p))
    rw [hsrc, htgt]
    exact (h1.trans (h2.trans h3)).symm

end ChainMap

/-! ## 4. The forms input at smooth-proper scope -/

section FormsInput

variable {X : Scheme}

/-- **The comparison chain map at smooth scope** — the forms input `u` of
the proper-scope campaign, constructed: from the space-side algebraic de
Rham sheaf complex of `X` to the pushforward along `π` of the chartwise
analytic de Rham complex, assembled from the per-chart section
realizations over arbitrary Zariski opens
(`HodgePilot.ProperFormsAssembly`, campaign rungs R1–R3) through the
whisker/dense-subsite-adjunction pattern of `HodgePilot.HodgeFlagAffine`
§12.  A constructed morphism of complexes; **no claim is made that it is
(or induces) an isomorphism or a quasi-isomorphism**; no comparison
theorem is stated, implied, or approached.  The smoothness hypothesis is
carried to key the map at the scope of the flag below (the assembly in
§§1–3 is scheme-generic and consumes it nowhere); the canonicity of this
construction is not proven, and nothing here bears on the named unproved
`Prop` P2 of `HodgePilot.HodgePredicate`. -/
def formsInputProper (g : X ⟶ Spec (CommRingCat.of ℂ)) (d : ℕ)
    [SmoothOfRelativeDimension d g] :
    Hyper.reindexZ (deRhamSheafComplexSpaceN (cRingHom g)) ⟶
      ((pushforwardAb (sPointsToZariski g)).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj (analyticDeRhamComplexChartsZ g d) :=
  Hyper.reindexZMap (chartsChainMapNProper g d) ≫
    reindexZCompatHom (pushforwardAb (sPointsToZariski g))
      (analyticDeRhamComplexChartsN g d)

end FormsInput

/-! ## 5. The flag: the Hodge-class predicate at smooth-proper scope
(the closing of the proper-scope wall) -/

section Flag

variable {X : Scheme.{0}}

/-- **The Hodge-class predicate at smooth-proper scope, with every input
constructed and the analytic input certified** — the closing of the
proper-scope wall: `HodgeFlagCertified.IsHodgeClassProperCertified`
instantiated at the **constructed** forms input `formsInputProper g d`.
For a ℂ-scheme `X` whose structure morphism `g` is smooth of relative
dimension `d` and proper, a rational class `c : H^{2p}(X_an, ℚ)`
(sheaf-Betti carrier on the analytic point-space) satisfies
`IsHodgeClassProper g d p c` iff the image of `c` under the coefficient
change `ℚ → ℂ` followed by the proven additive equivalence
`ChartsResolution.analyticDeRhamChartsEquiv` lies in the image, under
the junction at the constructed forms input, of the space-side naive
(brutal-truncation) filtration `HodgePredicate.dRSpaceFiltrationC` cut
at `(p : ℤ)`, in cohomological degree `((2 * p : ℕ) : ℤ)`.

**Every object and every map in the membership is constructed**, and
the analytic input is certified at exactly the scope of
`ChartsResolution.quasiIso_augmentSingleCharts` (the constant sheaf `ℂ`
on `SPoints g` for `g` smooth of relative dimension `d`, and no
broader).  The forms input `u` — a hypothesis at every previous proper
rung — is here the constructed `formsInputProper g d`.  What that does
NOT buy: the canonicity of the constructed inputs is not proven, and
the named unproved `Prop`s P2 and P6/P7 of `HodgePilot.HodgePredicate`
are untouched.  This definition is **not** the classical Hodge condition
as stated: its relation to the classical rational-`F^p` condition on
weight-`2p` classes — the *filtration form*, which on algebraic de Rham
cohomology is the brutal-truncation image by definition (Grothendieck
1966; Deligne LNM 900 §1) — is exactly as strong as P2 (the comparison
statement — **no claim is made that the junction composite, or any map
out of the algebraic de Rham side, is an isomorphism**) plus the
canonicity of the constructed inputs, and no stronger; its further
reading as the Clay-text `(p,p)`-*decomposition* condition is
additionally exactly as strong as P6 and P7, and no stronger.  The properness hypothesis is the
classical statement's hypothesis on `X`; it is carried by the
definition and used by nothing in its body — it is this pin's weakening
of the classical statement's *projectivity* hypothesis.  This Mathlib
pin has no projectivity predicate for schemes; every smooth projective
complex variety is smooth and proper, so the hypotheses cover the
objects of the classical statement, and no quantification over all `X`
is asserted anywhere.  *Betti* is, as everywhere in this project, a
gloss for sheaf cohomology of a constant sheaf, never singular
cohomology (the singular reading additionally requires the named `Prop`
P4 of `HodgePilot.HodgePredicate`, untouched here).  Nothing here makes
the Hodge conjecture statable.

**Legacy v1 (untwisted)** — per the 2026-07-15 Tate-twist rebase (outside
review #8), the official-convention twin is
`HodgePilot.TwistedPredicate.IsHodgeClassProperTwisted` (registry
re-export: `TwistedPredicate.LegacyIsHodgeClassProper`); this untwisted
spelling is kept verbatim as the historical variant. -/
def IsHodgeClassProper (g : X ⟶ Spec (CommRingCat.of ℂ)) (d : ℕ)
    [SmoothOfRelativeDimension d g] [AlgebraicGeometry.IsProper g] (p : ℕ)
    (c : bettiQ (TopCat.of (SPoints g)) (2 * p)) : Prop :=
  IsHodgeClassProperCertified g d (formsInputProper g d) p c

/-- Definitional receipt: `IsHodgeClassProper` is literally the certified
proper predicate at the constructed forms input. -/
theorem isHodgeClassProper_def (g : X ⟶ Spec (CommRingCat.of ℂ)) (d : ℕ)
    [SmoothOfRelativeDimension d g] [AlgebraicGeometry.IsProper g] (p : ℕ)
    (c : bettiQ (TopCat.of (SPoints g)) (2 * p)) :
    IsHodgeClassProper g d p c ↔
      IsHodgeClassProperCertified g d (formsInputProper g d) p c :=
  Iff.rfl

/-- The flag is `HodgePredicate.IsHodgeClassOfInputsProper` at the
constructed data (definitionally, along the certified identification
`HodgeFlagCertified.isHodgeClassProperCertified_iff_isHodgeClassOfInputsProper`):
`T := SPoints g`, `π := sPointsToZariski g`,
`K := analyticDeRhamComplexChartsZ g d`, `u := formsInputProper g d`,
`e := augmentSingleCharts g d` — every input slot of the proper shape is
instantiated at a constructed object or map.  The
`AlgebraicGeometry.Smooth g` hypothesis is derivable from the
relative-dimension hypothesis
(`AlgebraicGeometry.SmoothOfRelativeDimension.smooth`); it is carried
explicitly so the statement elaborates at the binders of
`HodgePilot.HodgePredicate`. -/
theorem isHodgeClassProper_iff_isHodgeClassOfInputsProper
    (g : X ⟶ Spec (CommRingCat.of ℂ)) (d : ℕ)
    [SmoothOfRelativeDimension d g] [AlgebraicGeometry.Smooth g]
    [AlgebraicGeometry.IsProper g] (p : ℕ)
    (c : bettiQ (TopCat.of (SPoints g)) (2 * p)) :
    IsHodgeClassProper g d p c ↔
      IsHodgeClassOfInputsProper g (sPointsToZariski g)
        (analyticDeRhamComplexChartsZ g d) (formsInputProper g d)
        (augmentSingleCharts g d) p c :=
  Iff.rfl

/-- **The conjecture shape at smooth-proper scope, over a cycle-class
input, at the constructed forms input** — *this definition is
parameterized over the cycle-class input `cyc` and is NOT the Hodge
conjecture; no instantiation of it is claimed to exist.*

Given a *cycle-class input* `cyc : CH^p(X) →+ H^{2p}(X_an, ℚ)` (a free
parameter, deliberately never an existence-`Prop`, and **not**
`HodgePilot.Scheme.cycleClass` — see `HodgePilot.HodgePredicate`), the
shape asserts that every class accepted by `IsHodgeClassProper` is,
after clearing denominators, in the image of `cyc`: the
**denominator-cleared ℚ-span** form `∃ m ≠ 0, ∃ z, m • c = cyc z`.  The
span clause must never be "simplified" to `∃ z, c = cyc z` — on these
additive-only carriers that would render the *integral* analogue of the
classical statement, which is classically false (Atiyah–Hirzebruch; see
the quantifier discipline of `HodgePilot.HodgePredicate`; the
proven-equivalent ℚ-span reading on the ℚ-module structure is
`HodgePilot.BettiQModule`).  The Noetherian hypothesis of the Chow
carrier is carried explicitly, as in
`HodgePilot.HodgeFlagCertified.hodgeShapeProperCertifiedOfInput`, of
which this is the instantiation at `u := formsInputProper g d`
(`hodgeShapeProperOfInput_iff_hodgeShapeProperCertifiedOfInput`); the
scheme is a variable, so no quantification over all `X` is asserted.
Relative to the certified shape, only `cyc` remains hypothesized.
Nothing here makes the Hodge conjecture statable. -/
def hodgeShapeProperOfInput [AlgebraicGeometry.IsNoetherian X]
    (g : X ⟶ Spec (CommRingCat.of ℂ)) (d : ℕ)
    [SmoothOfRelativeDimension d g] [AlgebraicGeometry.IsProper g] (p : ℕ)
    (cyc : Scheme.ChowGroup X (p : ℕ∞) →+
      bettiQ (TopCat.of (SPoints g)) (2 * p)) : Prop :=
  hodgeShapeProperCertifiedOfInput g d (formsInputProper g d) p cyc

/-- Definitional receipt: the conjecture shape at the constructed forms
input is the certified proper shape at that input. -/
theorem hodgeShapeProperOfInput_iff_hodgeShapeProperCertifiedOfInput
    [AlgebraicGeometry.IsNoetherian X] (g : X ⟶ Spec (CommRingCat.of ℂ))
    (d : ℕ) [SmoothOfRelativeDimension d g] [AlgebraicGeometry.IsProper g]
    (p : ℕ)
    (cyc : Scheme.ChowGroup X (p : ℕ∞) →+
      bettiQ (TopCat.of (SPoints g)) (2 * p)) :
    hodgeShapeProperOfInput g d p cyc ↔
      hodgeShapeProperCertifiedOfInput g d (formsInputProper g d) p cyc :=
  Iff.rfl

end Flag

end HodgePilot.HodgeFlagProper

end
