import HodgePilot.TateTwistLayer
import HodgePilot.CalibrationZero
import HodgePilot.StatementScope

/-! # The `(2πi)^p`-twisted Hodge-class predicate family (official convention)

The `(2πi)^p`-twisted Hodge-class predicate family, the conditional old-new
equivalence, and the rebased projective-line acceptance, ALONGSIDE the untwisted
(legacy v1) family — the Tate-twist rebase adopted from outside review #8
(2026-07-15).  This module is ADDITIVE: it edits or deletes no audited decl; the
untwisted family is marked legacy v1 and re-exported unchanged.

The twist is the EXPLICIT additive map `TateTwistLayer.scalePowTwoPiI T (2*p) p`
(coefficient-functorial `z ↦ (2πi)^p·z` on the constant-sheaf carrier); the
predicate stays scalar-free.  The old-new equivalence is a NAMED conditional
`Prop` gated on the C-linear closure of the filtration target — never
definitional (review #8's explicit warning).  *Betti* is, as everywhere in this
project, a gloss for sheaf cohomology of a constant sheaf, never singular
cohomology; no map is claimed to be an isomorphism or quasi-isomorphism; the
classical `(2πi)^p` twist is convention recorded in docstrings, not a theorem,
premise or axiom.  Nothing here makes the Hodge conjecture statable. -/

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 1000000

noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry

attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgePilot

namespace TwistedPredicate

open HodgePilot.Hyper HodgePilot.Betti HodgePilot.Analytic
open HodgePilot.DeRhamPresheaf HodgePilot.DeRhamSheaf HodgePilot.Junction
open HodgePilot.ChartsResolution HodgePilot.HodgePredicate
open HodgePilot.HodgeFlagAffine HodgePilot.HodgeFlagCertified
open HodgePilot.HodgeFlagProper HodgePilot.TateTwistLayer
open HodgePilot.JunctionEvaluation
open HodgePilot.AnalyticFormsCharts (analyticDeRhamComplexChartsZ augmentSingleCharts)

/-! ## 1. The twisted Betti legs

`u^tw_p(c) = officialScaleFactor p · u(c)` (review #8), realized as the explicit
additive twist `scalePowTwoPiI T (2*p) p` composed after the untwisted `ℚ → ℂ`
coefficient change.  The twist lives on the constant-sheaf coefficient carrier
and is applied BEFORE the augmentation input, which is the canonical place: the
`(2πi)^p` factor is a datum of the Betti (constant-sheaf) realization. -/

section Legs

variable (T : TopCat.{0})

/-- **The twisted `ℚ → ℂ` Betti leg** on any space `T`: the untwisted
coefficient change `Betti.toComplexCoeffs` followed by the explicit `(2πi)^p`
twist `TateTwistLayer.scalePowTwoPiI` — reviewer #8's `u^tw_p(c) =
(2πi)^p · u(c)`, additively.  A constructed additive map; **no claim is made
that it is an isomorphism**.  *Betti* is sheaf cohomology of a constant sheaf. -/
def toComplexCoeffsTwisted (p : ℕ) : bettiQ T (2 * p) →+ bettiC T (2 * p) :=
  (scalePowTwoPiI T (2 * p) p).comp (toComplexCoeffs T (2 * p))

/-- Evaluation receipt. -/
theorem toComplexCoeffsTwisted_apply (p : ℕ) (c : bettiQ T (2 * p)) :
    toComplexCoeffsTwisted T p c =
      scalePowTwoPiI T (2 * p) p (toComplexCoeffs T (2 * p) c) := rfl

/-- Degree-0 consistency (`(2πi)^0 = 1`): at `p = 0` the twisted leg is the
untwisted one — the leg-level echo of `officialScaleFactor_zero`. -/
theorem toComplexCoeffsTwisted_zero_leg (c : bettiQ T 0) :
    toComplexCoeffsTwisted T 0 c = toComplexCoeffs T 0 c := by
  show scalePowTwoPiI T (2 * 0) 0 (toComplexCoeffs T (2 * 0) c) = _
  rw [scalePowTwoPiI_zero_apply]

/-- The twisted leg sends `0` to `0` (additivity bookkeeping). -/
theorem toComplexCoeffsTwisted_zero (p : ℕ) :
    toComplexCoeffsTwisted T p 0 = 0 := map_zero _

/-- **The twisted Betti-side leg of the common target** on any space `T`, for a
complex `K` and augmentation input `e`: the untwisted `HodgePredicate.uLegSpace`
composite with the explicit `(2πi)^p` twist inserted on the constant-sheaf
carrier (immediately after the `ℚ → ℂ` coefficient change, before transport
along `e`).  A constructed additive map; **no claim is made that it is an
isomorphism**.  (Body copies `HodgePredicate.uLegSpace` verbatim with one
`.comp (scalePowTwoPiI …)`; the morning session may instead factor `uLegSpace`'s
tail once and reuse it.) -/
def uLegSpaceTwisted
    (K : CochainComplex (Sheaf (Opens.grothendieckTopology T)
      AddCommGrpCat.{0}) ℤ)
    (e : (CochainComplex.singleFunctor
        (Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{0}) 0).obj
          (bettiSheafC T) ⟶ K)
    (p : ℕ) :
    bettiQ T (2 * p) →+ spaceHyperH T (zConstSheaf _) K (2 * p) :=
  ((sheafHyperHMap (Opens.grothendieckTopology T) (zConstSheaf _) e
      ((2 * p : ℕ) : ℤ)).comp
    (sheafHyperHSingleEquiv (Opens.grothendieckTopology T)
      (bettiSheafC T) (2 * p)).toAddMonoidHom).comp
  (toComplexCoeffsTwisted T p)

/-- Drift-guard receipt: the twisted space leg is the untwisted `uLegSpace`
tail applied to the twisted coefficient leg. -/
theorem uLegSpaceTwisted_apply
    (K : CochainComplex (Sheaf (Opens.grothendieckTopology T)
      AddCommGrpCat.{0}) ℤ)
    (e : (CochainComplex.singleFunctor
        (Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{0}) 0).obj
          (bettiSheafC T) ⟶ K)
    (p : ℕ) (c : bettiQ T (2 * p)) :
    uLegSpaceTwisted T K e p c =
      sheafHyperHMap (Opens.grothendieckTopology T) (zConstSheaf _) e
        ((2 * p : ℕ) : ℤ)
        (sheafHyperHSingleEquiv (Opens.grothendieckTopology T)
          (bettiSheafC T) (2 * p)
          (toComplexCoeffsTwisted T p c)) := rfl

end Legs

/-! ## 2. The twisted predicate family

Twisted twins of `HodgeFlagAffine.IsHodgeClassAffine`,
`HodgeFlagCertified.IsHodgeClass{Affine,Proper}Certified`,
`HodgeFlagProper.IsHodgeClassProper`, `HodgePredicate.IsHodgeClassOfInputsProper`
and `StatementScope.IsHodgeClassOfInputsProjective`, each with the untwisted
Betti leg replaced by the twisted one.  Every scope hypothesis, disclaimer and
negation of the untwisted twin applies verbatim. -/

section CertifiedFlags

variable {X : Scheme} (sX : X ⟶ Spec (CommRingCat.of ℂ)) (d : ℕ)

/-- **The twisted Hodge-class predicate at smooth-affine certified scope**: the
certified-equivalence image of the *twisted* `ℚ → ℂ` leg of `c` lies in the
image of the naive (brutal-truncation) filtration under the junction on the
constructed forms input.  The `(2πi)^p` twist is the adopted convention's
factor, carried by the explicit additive `scalePowTwoPiI`; the membership is
scalar-free.  Every object and every map is constructed; **no claim is made that
any junction map is an isomorphism** (that is exactly P2 of
`HodgePilot.HodgePredicate`); *Betti* is sheaf cohomology of a constant sheaf.
Its relation to the classical rational-`F^p` condition is governed by the named
`Prop`s of `HodgePilot.HodgePredicate` exactly as for the untwisted twin.
Nothing here makes the Hodge conjecture statable. -/
def IsHodgeClassAffineCertifiedTwisted [IsAffine X]
    [SmoothOfRelativeDimension d sX] (p : ℕ)
    (c : bettiQ (TopCat.of (SPoints sX)) (2 * p)) : Prop :=
  analyticDeRhamChartsEquiv sX d (2 * p)
      (toComplexCoeffsTwisted (TopCat.of (SPoints sX)) p c) ∈
    (dRSpaceFiltrationC sX (p : ℤ) ((2 * p : ℕ) : ℤ)).map
      (junctionCharts sX d ((2 * p : ℕ) : ℤ))

/-- Definitional receipt. -/
theorem isHodgeClassAffineCertifiedTwisted_def [IsAffine X]
    [SmoothOfRelativeDimension d sX] (p : ℕ)
    (c : bettiQ (TopCat.of (SPoints sX)) (2 * p)) :
    IsHodgeClassAffineCertifiedTwisted sX d p c ↔
      analyticDeRhamChartsEquiv sX d (2 * p)
          (toComplexCoeffsTwisted (TopCat.of (SPoints sX)) p c) ∈
        (dRSpaceFiltrationC sX (p : ℤ) ((2 * p : ℕ) : ℤ)).map
          (junctionCharts sX d ((2 * p : ℕ) : ℤ)) :=
  Iff.rfl

end CertifiedFlags

section ProperFlags

variable {X : Scheme.{0}}

/-- **The twisted Hodge-class predicate SHAPE at smooth-proper certified scope**,
over a hypothesized forms input `u`: the certified-equivalence image of the
*twisted* `ℚ → ℂ` leg lies in the image of the naive filtration under the de Rham
junction at `u`.  Twin of `HodgeFlagCertified.IsHodgeClassProperCertified` with
the explicit `(2πi)^p` twist; all its disclaimers apply verbatim.  Nothing here
makes the Hodge conjecture statable. -/
def IsHodgeClassProperCertifiedTwisted (g : X ⟶ Spec (CommRingCat.of ℂ)) (d : ℕ)
    [SmoothOfRelativeDimension d g] [AlgebraicGeometry.IsProper g]
    (u : Hyper.reindexZ (DeRhamSheaf.deRhamSheafComplexSpaceN (cRingHom g)) ⟶
      ((pushforwardAb (sPointsToZariski g)).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj (analyticDeRhamComplexChartsZ g d))
    (p : ℕ) (c : bettiQ (TopCat.of (SPoints g)) (2 * p)) : Prop :=
  analyticDeRhamChartsEquiv g d (2 * p)
      (toComplexCoeffsTwisted (TopCat.of (SPoints g)) p c) ∈
    (dRSpaceFiltrationC g (p : ℤ) ((2 * p : ℕ) : ℤ)).map
      (deRhamJunction (cRingHom g) (sPointsToZariski g)
        (analyticDeRhamComplexChartsZ g d) u ((2 * p : ℕ) : ℤ))

/-- **The twisted Hodge-class predicate at smooth-proper scope, every input
constructed** — twin of `HodgeFlagProper.IsHodgeClassProper` at the constructed
forms input `formsInputProper g d`, with the explicit `(2πi)^p` twist.  This is
the LIVE predicate rebased onto the adopted convention; all disclaimers of the
untwisted twin apply verbatim.  Nothing here makes the Hodge conjecture
statable. -/
def IsHodgeClassProperTwisted (g : X ⟶ Spec (CommRingCat.of ℂ)) (d : ℕ)
    [SmoothOfRelativeDimension d g] [AlgebraicGeometry.IsProper g] (p : ℕ)
    (c : bettiQ (TopCat.of (SPoints g)) (2 * p)) : Prop :=
  IsHodgeClassProperCertifiedTwisted g d (formsInputProper g d) p c

/-- Definitional receipt: the twisted proper flag is the twisted certified flag
at the constructed forms input. -/
theorem isHodgeClassProperTwisted_def (g : X ⟶ Spec (CommRingCat.of ℂ)) (d : ℕ)
    [SmoothOfRelativeDimension d g] [AlgebraicGeometry.IsProper g] (p : ℕ)
    (c : bettiQ (TopCat.of (SPoints g)) (2 * p)) :
    IsHodgeClassProperTwisted g d p c ↔
      IsHodgeClassProperCertifiedTwisted g d (formsInputProper g d) p c :=
  Iff.rfl

/-- **The twisted Hodge-class predicate SHAPE for a smooth proper scheme, the
entire analytic side hypothesized** — twin of
`HodgePredicate.IsHodgeClassOfInputsProper`, with the *twisted* space leg
`uLegSpaceTwisted`.  Every input `T, π, K, u, e` is a hypothesis; nothing
asserts any exists for any `X`.  Nothing here makes the Hodge conjecture
statable. -/
def IsHodgeClassOfInputsProperTwisted (g : X ⟶ Spec (CommRingCat.of ℂ))
    [AlgebraicGeometry.Smooth g] [AlgebraicGeometry.IsProper g]
    {T : TopCat.{0}} (π : T ⟶ (X : TopCat))
    (K : CochainComplex (Sheaf (Opens.grothendieckTopology T)
      AddCommGrpCat.{0}) ℤ)
    (u : Hyper.reindexZ (DeRhamSheaf.deRhamSheafComplexSpaceN (cRingHom g)) ⟶
      ((pushforwardAb π).mapHomologicalComplex (ComplexShape.up ℤ)).obj K)
    (e : (CochainComplex.singleFunctor
        (Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{0}) 0).obj
          (bettiSheafC T) ⟶ K)
    (p : ℕ) (c : bettiQ T (2 * p)) : Prop :=
  uLegSpaceTwisted T K e p c ∈
    (dRSpaceFiltrationC g (p : ℤ) ((2 * p : ℕ) : ℤ)).map
      (deRhamJunction (cRingHom g) π K u ((2 * p : ℕ) : ℤ))

/-- **The twisted certified proper flag is the twisted generic shape at the
constructed-and-certified analytic side** (definitionally, along
`HodgeFlagCertified.uLegSpace_augmentSingleCharts`, which is `rfl`; the twist is
inserted identically on both sides).  Twin of
`isHodgeClassProperCertified_iff_isHodgeClassOfInputsProper`.  RISK 1: if this
`Iff.rfl` fails under the sheafification transparency setting, route it through a
one-line `uLegSpaceTwisted_augmentSingleCharts` bridge (see plan §3f-1). -/
theorem isHodgeClassProperCertifiedTwisted_iff_ofInputs
    (g : X ⟶ Spec (CommRingCat.of ℂ)) (d : ℕ)
    [SmoothOfRelativeDimension d g] [AlgebraicGeometry.Smooth g]
    [AlgebraicGeometry.IsProper g]
    (u : Hyper.reindexZ (DeRhamSheaf.deRhamSheafComplexSpaceN (cRingHom g)) ⟶
      ((pushforwardAb (sPointsToZariski g)).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj (analyticDeRhamComplexChartsZ g d))
    (p : ℕ) (c : bettiQ (TopCat.of (SPoints g)) (2 * p)) :
    IsHodgeClassProperCertifiedTwisted g d u p c ↔
      IsHodgeClassOfInputsProperTwisted g (sPointsToZariski g)
        (analyticDeRhamComplexChartsZ g d) u (augmentSingleCharts g d) p c :=
  Iff.rfl

end ProperFlags

section ProjectiveFlag

open HodgePilot.ProjectivityWitness

variable {X : Scheme.{0}}

/-- **The twisted Hodge-class predicate SHAPE at projective scope** — twin of
`StatementScope.IsHodgeClassOfInputsProjective`, body identical to the twisted
proper shape, quantifier scope `[SmoothOfRelativeDimension d g]` plus
`IsProjectiveWitnessedOver g` (the witness carried and used by nothing in the
body).  The proper-scope twin remains the broader-stated variant; the scope
relation is NOT formalized.  Nothing here makes the Hodge conjecture statable. -/
def IsHodgeClassOfInputsProjectiveTwisted (g : X ⟶ Spec (CommRingCat.of ℂ))
    (d : ℕ) [SmoothOfRelativeDimension d g] (_hproj : IsProjectiveWitnessedOver g)
    {T : TopCat.{0}} (π : T ⟶ (X : TopCat))
    (K : CochainComplex (Sheaf (Opens.grothendieckTopology T)
      AddCommGrpCat.{0}) ℤ)
    (u : Hyper.reindexZ (DeRhamSheaf.deRhamSheafComplexSpaceN (cRingHom g)) ⟶
      ((pushforwardAb π).mapHomologicalComplex (ComplexShape.up ℤ)).obj K)
    (e : (CochainComplex.singleFunctor
        (Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{0}) 0).obj
          (bettiSheafC T) ⟶ K)
    (p : ℕ) (c : bettiQ T (2 * p)) : Prop :=
  uLegSpaceTwisted T K e p c ∈
    (dRSpaceFiltrationC g (p : ℤ) ((2 * p : ℕ) : ℤ)).map
      (deRhamJunction (cRingHom g) π K u ((2 * p : ℕ) : ℤ))

/-- Definitional-agreement drift-guard, NOT a scope theorem (mirror of
`StatementScope.isHodgeClassOfInputsProjective_iff_proper`): on a scheme carrying
both scope hypothesis sets, the twisted projective and proper shapes agree
definitionally (`Iff.rfl`). -/
theorem isHodgeClassProjectiveTwisted_iff_proper
    (g : X ⟶ Spec (CommRingCat.of ℂ)) (d : ℕ)
    [SmoothOfRelativeDimension d g] [AlgebraicGeometry.Smooth g]
    [AlgebraicGeometry.IsProper g] (hproj : IsProjectiveWitnessedOver g)
    {T : TopCat.{0}} (π : T ⟶ (X : TopCat))
    (K : CochainComplex (Sheaf (Opens.grothendieckTopology T)
      AddCommGrpCat.{0}) ℤ)
    (u : Hyper.reindexZ (DeRhamSheaf.deRhamSheafComplexSpaceN (cRingHom g)) ⟶
      ((pushforwardAb π).mapHomologicalComplex (ComplexShape.up ℤ)).obj K)
    (e : (CochainComplex.singleFunctor
        (Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{0}) 0).obj
          (bettiSheafC T) ⟶ K)
    (p : ℕ) (c : bettiQ T (2 * p)) :
    IsHodgeClassOfInputsProjectiveTwisted g d hproj π K u e p c ↔
      IsHodgeClassOfInputsProperTwisted g π K u e p c :=
  Iff.rfl

end ProjectiveFlag

/-! ## 3. The old-new equivalence — a NAMED conditional `Prop`, never definitional

Review #8's explicit warning: because the carriers are additive-only, the
twisted and untwisted predicates must NOT be identified by definitional equality.
The `(2πi)^p` twist transports to a scaling `drScale` on the de Rham space, and
the two predicates coincide EXACTLY on the hypothesis that the junction image of
the filtration is closed under it — the C-linear closure of the filtration
target (classically `F^p` is a ℂ-subspace, so its junction image is closed under
the nonzero scalar `(2πi)^p` and its inverse).  That hypothesis is a NAMED
`Prop`, stated, never proved, never assumed, never used.

The scale operator and the invariance gate live on the analytic-charts
hypercohomology (the junction codomain, where the filtration image lies); an
earlier draft mis-typed them on the algebraic domain and could not elaborate. -/

section Equivalence

variable {X : Scheme.{0}}

/-- **The transported `(2πi)^p` twist on the analytic-charts hypercohomology
carrier (the junction codomain)**: the coefficient twist `scalePowTwoPiI`
conjugated across the constructed additive equivalence
`analyticDeRhamChartsEquiv`.  A constructed additive endomorphism; no
claim about it beyond its construction, and it is NOT claimed to fix or move any
particular class. -/
def drScale (g : X ⟶ Spec (CommRingCat.of ℂ)) (d : ℕ)
    [SmoothOfRelativeDimension d g] (p : ℕ) :
    spaceHyperH (TopCat.of (SPoints g)) (zConstSheaf _)
        (analyticDeRhamComplexChartsZ g d) ((2 * p : ℕ) : ℤ) →+
      spaceHyperH (TopCat.of (SPoints g)) (zConstSheaf _)
        (analyticDeRhamComplexChartsZ g d) ((2 * p : ℕ) : ℤ) :=
  ((analyticDeRhamChartsEquiv g d (2 * p)).toAddMonoidHom.comp
    (scalePowTwoPiI (TopCat.of (SPoints g)) (2 * p) p)).comp
      (analyticDeRhamChartsEquiv g d (2 * p)).symm.toAddMonoidHom

/-- **The twisted leg is `drScale` of the untwisted leg**: the certified-image
of the twisted `ℚ → ℂ` leg equals `drScale` applied to the certified-image of the
untwisted leg.  Conjugation bookkeeping (`apply_symm_apply`).  RISK 2: the
`AddEquiv`/`AddSubgroup.mem_map` motive interplay may need term-mode care (plan
§3f-2). -/
theorem twistedLeg_eq_drScale_untwistedLeg (g : X ⟶ Spec (CommRingCat.of ℂ))
    (d : ℕ) [SmoothOfRelativeDimension d g] (p : ℕ)
    (c : bettiQ (TopCat.of (SPoints g)) (2 * p)) :
    analyticDeRhamChartsEquiv g d (2 * p)
        (toComplexCoeffsTwisted (TopCat.of (SPoints g)) p c) =
      drScale g d p
        (analyticDeRhamChartsEquiv g d (2 * p)
          (toComplexCoeffs (TopCat.of (SPoints g)) (2 * p) c)) := by
  show analyticDeRhamChartsEquiv g d (2 * p)
      (scalePowTwoPiI (TopCat.of (SPoints g)) (2 * p) p
        (toComplexCoeffs (TopCat.of (SPoints g)) (2 * p) c)) = _
  show _ =
    analyticDeRhamChartsEquiv g d (2 * p)
      (scalePowTwoPiI (TopCat.of (SPoints g)) (2 * p) p
        ((analyticDeRhamChartsEquiv g d (2 * p)).symm
          (analyticDeRhamChartsEquiv g d (2 * p)
            (toComplexCoeffs (TopCat.of (SPoints g)) (2 * p) c))))
  rw [(analyticDeRhamChartsEquiv g d (2 * p)).symm_apply_apply]

/-- **Named unproved `Prop` (registry style) — the C-linear closure of the
filtration target**: the junction image of the naive filtration is invariant
under the transported `(2πi)^p` twist `drScale`.  This is EXACTLY the classical
fact that `F^p` is a ℂ-subspace (so its image under the ℂ-linear comparison is
closed under multiplication by the nonzero scalar `(2πi)^p` and its inverse),
which is NOT encoded in the additive-only carriers of this development.  Stated,
never proved, never assumed, never used; consumed only as the explicit
hypothesis of the conditional equivalence below.  Nothing here makes the Hodge
conjecture statable. -/
def FiltrationImageScaleInvariant (g : X ⟶ Spec (CommRingCat.of ℂ)) (d : ℕ)
    [SmoothOfRelativeDimension d g] [AlgebraicGeometry.IsProper g]
    (u : Hyper.reindexZ (DeRhamSheaf.deRhamSheafComplexSpaceN (cRingHom g)) ⟶
      ((pushforwardAb (sPointsToZariski g)).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj (analyticDeRhamComplexChartsZ g d))
    (p : ℕ) : Prop :=
  ∀ x : spaceHyperH (TopCat.of (SPoints g)) (zConstSheaf _)
      (analyticDeRhamComplexChartsZ g d) ((2 * p : ℕ) : ℤ),
    (drScale g d p x ∈
        (dRSpaceFiltrationC g (p : ℤ) ((2 * p : ℕ) : ℤ)).map
          (deRhamJunction (cRingHom g) (sPointsToZariski g)
            (analyticDeRhamComplexChartsZ g d) u ((2 * p : ℕ) : ℤ))) ↔
      (x ∈
        (dRSpaceFiltrationC g (p : ℤ) ((2 * p : ℕ) : ℤ)).map
          (deRhamJunction (cRingHom g) (sPointsToZariski g)
            (analyticDeRhamComplexChartsZ g d) u ((2 * p : ℕ) : ℤ)))

/-- **The twisted and untwisted certified proper predicates agree UNDER the
C-linear-closure hypothesis** — never definitionally.  Given
`FiltrationImageScaleInvariant`, `IsHodgeClassProperCertifiedTwisted` and
`IsHodgeClassProperCertified` coincide.  This is the only equivalence between the
two spellings the packet states, and it is gated on the named `Prop` above.
Nothing here makes the Hodge conjecture statable. -/
theorem isHodgeClassProperCertifiedTwisted_iff_certified_of_scaleInvariant
    (g : X ⟶ Spec (CommRingCat.of ℂ)) (d : ℕ)
    [SmoothOfRelativeDimension d g] [AlgebraicGeometry.IsProper g]
    (u : Hyper.reindexZ (DeRhamSheaf.deRhamSheafComplexSpaceN (cRingHom g)) ⟶
      ((pushforwardAb (sPointsToZariski g)).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj (analyticDeRhamComplexChartsZ g d))
    (p : ℕ) (c : bettiQ (TopCat.of (SPoints g)) (2 * p))
    (hinv : FiltrationImageScaleInvariant g d u p) :
    IsHodgeClassProperCertifiedTwisted g d u p c ↔
      IsHodgeClassProperCertified g d u p c := by
  show analyticDeRhamChartsEquiv g d (2 * p)
      (toComplexCoeffsTwisted (TopCat.of (SPoints g)) p c) ∈ _ ↔ _
  rw [twistedLeg_eq_drScale_untwistedLeg g d p c]
  exact hinv _

/-- The proper-flag corollary at the constructed forms input. -/
theorem isHodgeClassProperTwisted_iff_proper_of_scaleInvariant
    (g : X ⟶ Spec (CommRingCat.of ℂ)) (d : ℕ)
    [SmoothOfRelativeDimension d g] [AlgebraicGeometry.IsProper g] (p : ℕ)
    (c : bettiQ (TopCat.of (SPoints g)) (2 * p))
    (hinv : FiltrationImageScaleInvariant g d (formsInputProper g d) p) :
    IsHodgeClassProperTwisted g d p c ↔ IsHodgeClassProper g d p c :=
  isHodgeClassProperCertifiedTwisted_iff_certified_of_scaleInvariant g d
    (formsInputProper g d) p c hinv

end Equivalence

/-! ## 4. The rebased projective-line acceptance (onto `OfficialJunctionEvaluation`)

The golden-path P1 acceptance, rebased from the untwisted receipt onto the
official (twisted) one.  Receipt 1 (`AcceptanceReceipts.dinfSpaceFiltration`) is
already landed and twist-neutral, so — exactly as in the untwisted twin — the
twisted acceptance needs only the twisted junction-evaluation receipt. -/

section Acceptance

open HodgePilot.ProjectiveLine HodgePilot.PredicateAcceptance
open HodgePilot.AcceptanceReceipts

set_option backward.isDefEq.respectTransparency false in
/-- **The acceptance rung, rebased onto the official convention**: given
`TateTwistLayer.OfficialJunctionEvaluation` (the `2πi`-twisted
junction-evaluation receipt, the official computational goal), the *twisted*
Hodge-class predicate at smooth-proper scope accepts the Betti edge class at
`p = 1` on the projective line.  Twin of
`PredicateAcceptance.isHodgeClassProper_bettiEdge_of_receipts` /
`AcceptanceReceipts.isHodgeClassProper_bettiEdge_of_junctionEvaluation`, on the
twisted target; the filtration-transport receipt is discharged by the landed
`dinfSpaceFiltration`.  It does NOT assert the receipt, does NOT assert
`bettiEdgeClass` nonzero (the named gap `BettiEdgeNonvanishing`, untouched here;
since 2026-07-15 PROVED unconditionally at `AnalyticWallB.bettiEdgeNonvanishing`), and
nothing here makes the Hodge conjecture statable.  RISK 3: the
`scalePowTwoPiI_one` bridge may need to be applied term-mode if `rw` is opaque
under the transparency setting (plan §3f-3). -/
theorem isHodgeClassProperTwisted_bettiEdge_of_official
    (heval : TateTwistLayer.OfficialJunctionEvaluation) :
    IsHodgeClassProperTwisted ProjectiveLine.structMor 1 1
      PredicateAcceptance.bettiEdgeClass := by
  -- Unfold the twisted proper flag to the certified membership at `formsInputProper`.
  show analyticDeRhamChartsEquiv ProjectiveLine.structMor 1 (2 * 1)
      (toComplexCoeffsTwisted (TopCat.of (SPoints ProjectiveLine.structMor)) 1
        PredicateAcceptance.bettiEdgeClass) ∈ _
  refine AddSubgroup.mem_map.mpr
    ⟨PredicateAcceptance.dinfCycleClassSpace, dinfSpaceFiltration, ?_⟩
  -- goal: deRhamJunction … dinfCycleClassSpace
  --        = analyticDeRhamChartsEquiv … (scalePowTwoPiI … 1 (toComplexCoeffs … bettiEdgeClass))
  -- `heval : DinfJunctionEvaluationTwisted` gives the RHS with `scaleTwoPiI`;
  -- `scalePowTwoPiI_one` bridges `scalePowTwoPiI … 1 = scaleTwoPiI …`.
  refine heval.trans ?_
  refine congrArg (analyticDeRhamChartsEquiv ProjectiveLine.structMor 1 (2 * 1)) ?_
  show scaleTwoPiI (TopCat.of (SPoints ProjectiveLine.structMor)) (2 * 1)
      (toComplexCoeffs (TopCat.of (SPoints ProjectiveLine.structMor)) (2 * 1)
        PredicateAcceptance.bettiEdgeClass) =
    scalePowTwoPiI (TopCat.of (SPoints ProjectiveLine.structMor)) (2 * 1) 1
      (toComplexCoeffs (TopCat.of (SPoints ProjectiveLine.structMor)) (2 * 1)
        PredicateAcceptance.bettiEdgeClass)
  rw [scalePowTwoPiI_one]

set_option backward.isDefEq.respectTransparency false in
/-- **The ℤ-span corollary at the official convention**: the twisted receipt
yields acceptance of EVERY ℤ-multiple of the Betti edge class, witnessed by the
corresponding ℤ-multiple of `dinfCycleClassSpace`.  Reuses the shipped
`TateTwistLayer.officialJunctionEvaluation_zsmul`.  `k = 0` accepts the zero
class (also `isHodgeClassProperTwisted_zero`); asserts no class nonzero; nothing
here makes the Hodge conjecture statable. -/
theorem isHodgeClassProperTwisted_bettiEdge_zsmul_of_official
    (heval : TateTwistLayer.OfficialJunctionEvaluation) (k : ℤ) :
    IsHodgeClassProperTwisted ProjectiveLine.structMor 1 1
      (k • PredicateAcceptance.bettiEdgeClass) := by
  have hmem : PredicateAcceptance.dinfCycleClassSpace ∈
      dRSpaceFiltrationC ProjectiveLine.structMor ((1 : ℕ) : ℤ)
        ((2 * 1 : ℕ) : ℤ) := dinfSpaceFiltration
  show analyticDeRhamChartsEquiv ProjectiveLine.structMor 1 (2 * 1)
      (toComplexCoeffsTwisted (TopCat.of (SPoints ProjectiveLine.structMor)) 1
        (k • PredicateAcceptance.bettiEdgeClass)) ∈ _
  refine AddSubgroup.mem_map.mpr
    ⟨k • PredicateAcceptance.dinfCycleClassSpace, zsmul_mem hmem k, ?_⟩
  -- `officialJunctionEvaluation_zsmul heval k` (shipped in `TateTwistLayer`) is
  -- the k-scaled twisted receipt, already packaging the additivity bookkeeping;
  -- `scalePowTwoPiI_one` bridges the `scalePowTwoPiI … 1` of
  -- `toComplexCoeffsTwisted` to `scaleTwoPiI …`.  (`heval : OfficialJunctionEvaluation`
  -- is defeq `DinfJunctionEvaluationTwisted`, so it passes directly.)
  refine (TateTwistLayer.officialJunctionEvaluation_zsmul heval k).trans ?_
  refine congrArg (analyticDeRhamChartsEquiv ProjectiveLine.structMor 1 (2 * 1)) ?_
  show scaleTwoPiI (TopCat.of (SPoints ProjectiveLine.structMor)) (2 * 1)
      (toComplexCoeffs (TopCat.of (SPoints ProjectiveLine.structMor)) (2 * 1)
        (k • PredicateAcceptance.bettiEdgeClass)) =
    scalePowTwoPiI (TopCat.of (SPoints ProjectiveLine.structMor)) (2 * 1) 1
      (toComplexCoeffs (TopCat.of (SPoints ProjectiveLine.structMor)) (2 * 1)
        (k • PredicateAcceptance.bettiEdgeClass))
  rw [scalePowTwoPiI_one]

/-- **The zero class is accepted by the twisted predicate** (nonvacuity guard,
twisted twin of `CalibrationZero.isHodgeClassProper_zero`): the images of `0` are
`0`, and `0` lies in every subgroup image.  Deliberately trivial. -/
theorem isHodgeClassProperTwisted_zero (g : X ⟶ Spec (CommRingCat.of ℂ)) (d : ℕ)
    [SmoothOfRelativeDimension d g] [AlgebraicGeometry.IsProper g] (p : ℕ) :
    IsHodgeClassProperTwisted g d p 0 := by
  show analyticDeRhamChartsEquiv g d (2 * p)
      (toComplexCoeffsTwisted (TopCat.of (SPoints g)) p 0) ∈ _
  rw [toComplexCoeffsTwisted_zero, map_zero]
  exact AddSubgroup.zero_mem _

set_option backward.isDefEq.respectTransparency false in
/-- Definitional-agreement drift-guard (twin of
`PredicateAcceptance.isHodgeClassProper_bettiEdge_iff`): the twisted acceptance
target unfolds to exactly the membership whose witness
`isHodgeClassProperTwisted_bettiEdge_of_official` supplies. -/
theorem isHodgeClassProperTwisted_bettiEdge_iff :
    IsHodgeClassProperTwisted ProjectiveLine.structMor 1 1
        PredicateAcceptance.bettiEdgeClass ↔
      analyticDeRhamChartsEquiv ProjectiveLine.structMor 1 (2 * 1)
          (toComplexCoeffsTwisted (TopCat.of (SPoints ProjectiveLine.structMor)) 1
            PredicateAcceptance.bettiEdgeClass) ∈
        (dRSpaceFiltrationC ProjectiveLine.structMor ((1 : ℕ) : ℤ)
            ((2 * 1 : ℕ) : ℤ)).map
          (deRhamJunction (cRingHom ProjectiveLine.structMor)
            (sPointsToZariski ProjectiveLine.structMor)
            (analyticDeRhamComplexChartsZ ProjectiveLine.structMor 1)
            (formsInputProper ProjectiveLine.structMor 1)
            ((2 * 1 : ℕ) : ℤ)) :=
  Iff.rfl

end Acceptance

/-! ## 5. Legacy v1 doc-markings (registry style; edit no committed file)

The `HistoricalUntwistedJunctionEvaluation` pattern applied to the predicate
family: registry re-exports that mark the untwisted predicate as legacy v1 and
point to its twisted twin.  Consumed by nothing. -/

section Legacy

variable {X : Scheme.{0}}

/-- **LEGACY v1 — the untwisted Hodge-class predicate at smooth-proper scope**
(`HodgeFlagProper.IsHodgeClassProper`, re-exported verbatim).  Per the 2026-07-15
Tate-twist normalization ruling, the official-convention predicate is
`IsHodgeClassProperTwisted` (this module); the untwisted spelling is kept,
never edited, as the historical/broader-stated variant.  Consumed by nothing;
asserts nothing new.  Nothing here makes the Hodge conjecture statable. -/
abbrev LegacyIsHodgeClassProper (g : X ⟶ Spec (CommRingCat.of ℂ)) (d : ℕ)
    [SmoothOfRelativeDimension d g] [AlgebraicGeometry.IsProper g] (p : ℕ)
    (c : bettiQ (TopCat.of (SPoints g)) (2 * p)) : Prop :=
  HodgeFlagProper.IsHodgeClassProper g d p c

/-- Drift guard: the legacy re-export is the untwisted proper predicate,
verbatim. -/
theorem legacyIsHodgeClassProper_def (g : X ⟶ Spec (CommRingCat.of ℂ)) (d : ℕ)
    [SmoothOfRelativeDimension d g] [AlgebraicGeometry.IsProper g] (p : ℕ)
    (c : bettiQ (TopCat.of (SPoints g)) (2 * p)) :
    LegacyIsHodgeClassProper g d p c ↔ HodgeFlagProper.IsHodgeClassProper g d p c :=
  Iff.rfl

end Legacy

end TwistedPredicate

end HodgePilot

end
