import HodgePilot.AcceptanceReceipts

/-! # The junction-evaluation receipt: re-spelled at the truncated witness,
# the acceptance conditional narrowed onto it, and the two candidate
# normalizations of the evaluation stated side by side

`HodgePilot.AcceptanceReceipts` left the acceptance rung of the projective
line conditional on ONE named receipt,
`PredicateAcceptance.DinfJunctionEvaluation` (the junction-evaluation
computation: the junction at the constructed forms input sends the
space-side cycle-class witness `dinfCycleClassSpace` to the
certified-equivalence image of the `ℚ → ℂ` image of `bettiEdgeClass`).
**This module does NOT prove that receipt.**  What it proves:

* **The truncated-witness re-spelling** (`DinfJunctionEvaluationTrunc`,
  `dinfJunctionEvaluation_iff_trunc`): the receipt is EQUIVALENT — not
  merely implied — to the same evaluation stated at the explicit
  `σ≥1`-representative `AcceptanceReceipts.dinfCycleClassSpaceTrunc`, by
  the shipped factoring lemma
  (`AcceptanceReceipts.deRhamJunction_dinfCycleClassSpace_factors`).  The
  re-spelling is not logically weaker; its value is the spelling: the
  witness is the P3 transport of wave 1's canonical `σ≥1`-representative,
  whose site-side source complex is concentrated in the `Ω¹`-degree
  (`ProjectiveLineDetection.isZero_truncOne_X`, `truncOneIso`) and whose
  representative is identified with the site-moved `dlog`-image of wave
  2's literal `dinfClass`
  (`ProjectiveLineDetection.truncationBridge_dinfCycleClassTrunc`) — the
  future evaluation starts from a one-term complex at a `dlog` datum.
* **The narrowed acceptance conditional**
  (`isHodgeClassProper_bettiEdge_of_junctionEvaluationTrunc`): acceptance
  of the Betti edge class from the truncated-witness spelling alone, and
  its ℤ-span corollary
  (`isHodgeClassProper_bettiEdge_zsmul_of_junctionEvaluation`): the
  original receipt yields acceptance of EVERY ℤ-multiple of
  `bettiEdgeClass`.
* **The Betti-carrier spelling**
  (`dinfJunctionEvaluation_iff_bettiCarrier`): the receipt restated with
  the certified equivalence inverted — the junction value pulled back to
  the constant-sheaf carrier equals the `ℚ → ℂ` image of the edge class
  (the spelling in which the receipt will meet the analytic-wall
  campaign).
* **The twisted variant** (`DinfJunctionEvaluationTwisted`, a second
  named unproved `Prop`, registry style): the same evaluation with the
  analytic-side target scaled by `2πi` (`scaleTwoPiI`, the
  cohomology-functorial image of the coefficient homomorphism
  `z ↦ 2πi·z`).  Classical Čech–de Rham bookkeeping on the classical
  model — a logarithm branch per slit open, `d log = dz/z`, monodromy
  `2πi` — predicts that a `dlog`-normalized cycle-class datum evaluates
  to `2πi` times the image of a rational (ℚ) Mayer–Vietoris generator in
  degree 2 (the constructed carriers are `bettiQ`→`bettiC`; no integral
  lattice is built) (the `(2πi)^p` factor at `p = 1`; the degree-0 evaluation
  banked by the golden-path auxiliary wave is consistent: `(2πi)^0 = 1`).
  Whether the untwisted or the twisted spelling (or, if the constructed
  carriers degenerate, both) holds for THIS development's constructed
  junction is exactly the parked computation; **neither is proved, and no
  classical fact is imported**.  The bridge lemmas make the fork honest:
  * `dinfJunctionEvaluation_iff_scale_fixed_of_twisted` — under the
    twisted receipt, the untwisted receipt is equivalent to the
    `2πi`-scaling FIXING the `ℂ`-image of the edge class;
  * `twisted_iff_of_image_eq_zero` — if that image vanishes, the two
    spellings are equivalent (they differ at all only through the
    unresolved nonvanishing question — which is the separate named gap
    `PredicateAcceptance.BettiEdgeNonvanishing`, untouched).

## What is and is not proved (entitlement, in full)

PROVED: the equivalence of `DinfJunctionEvaluation` with its
truncated-witness and Betti-carrier spellings; acceptance of
`bettiEdgeClass` (and of each `k • bettiEdgeClass`, `k : ℤ`) from the
receipt in any of the equivalent spellings; the two bridge lemmas
between the untwisted and twisted spellings.  NOT PROVED, NOT CLAIMED:
`DinfJunctionEvaluation` in any spelling; `DinfJunctionEvaluationTwisted`;
any junction value in the analytic carrier; nonvanishing of
`bettiEdgeClass` or of its `ℂ`-image (named gap
`PredicateAcceptance.BettiEdgeNonvanishing` — stated there, never proved,
never assumed, never used HERE; since 2026-07-15 PROVED unconditionally
at `AnalyticWallB.bettiEdgeNonvanishing`); any unconditional acceptance beyond
`HodgePilot.CalibrationZero`'s zero class; that any junction map is an
isomorphism or quasi-isomorphism (exactly P2 of
`HodgePilot.HodgePredicate`); any comparison between the constant-sheaf
carrier and singular cohomology (*Betti* is, as everywhere in this
project, a gloss for sheaf cohomology of a constant sheaf); any
identification of the constructed carriers or maps with classical
cohomology — the classical `2πi` bookkeeping above is MOTIVATION recorded
in a docstring, not a theorem, premise, or axiom of this development.
Nothing here makes the Hodge conjecture statable.

## Credits

The factoring lemma, the transported witness and the one-receipt
conditional are `HodgePilot.AcceptanceReceipts`; the receipt `Prop`s, the
edge class and the acceptance shape are `HodgePilot.PredicateAcceptance`;
the junction template is `HodgePilot.Junction` on Joël Riou's `Ext`,
derived-category and sites infrastructure and Andrew Yang's small affine
Zariski site; the certified equivalence is
`HodgePilot.ChartsResolution`; the constant-sheaf carriers and the
coefficient-change pattern mirrored by `scaleTwoPiI` are
`HodgePilot.Betti`; the `σ≥1`-representative and its `dlog`
identification are `HodgePilot.ProjectiveLineDetection`; the divisor
datum and its cycle class are `HodgePilot.ProjectiveLine` (wave 1). -/

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 1000000

noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry

attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgePilot

namespace JunctionEvaluation

open HodgePilot.Hyper HodgePilot.DeRhamSheaf HodgePilot.DeRhamPresheaf
open HodgePilot.Junction HodgePilot.Analytic HodgePilot.AnalyticFormsCharts
open HodgePilot.ChartsResolution HodgePilot.HodgeFlagAffine
open HodgePilot.HodgeFlagProper
open HodgePilot.ProjectiveLine HodgePilot.Betti HodgePilot.HodgePredicate

/-! ## 1. The `2πi` coefficient scaling on the complex-coefficient carrier

The mirror of `HodgePilot.Betti.toComplexCoeffs`: the additive
endomorphism of `H^n(X, ℂ)` induced by the coefficient homomorphism
`z ↦ 2πi·z` (an additive map; no module structure on the cohomology
carrier is used or claimed). -/

section Scale

universe u

/-- The complex number `2πi`. -/
def twoPiI : ℂ := 2 * Real.pi * Complex.I

/-- Drift guard (definitional receipt). -/
theorem twoPiI_def : twoPiI = 2 * Real.pi * Complex.I := rfl

/-- The coefficient homomorphism `z ↦ 2πi·z` on `ULift ℂ`, as a morphism
of additive groups (the `HodgePilot.Betti.coeffHom` pattern:
`AddMonoidHom.mulLeft`, transported along `AddEquiv.ulift` in both
directions). -/
def twoPiCoeffHom :
    AddCommGrpCat.of (ULift.{u} ℂ) ⟶ AddCommGrpCat.of (ULift.{u} ℂ) :=
  AddCommGrpCat.ofHom
    (AddEquiv.ulift.symm.toAddMonoidHom.comp
      ((AddMonoidHom.mulLeft twoPiI).comp AddEquiv.ulift.toAddMonoidHom))

/-- Evaluation receipt for the coefficient homomorphism. -/
theorem twoPiCoeffHom_apply (z : ℂ) :
    (twoPiCoeffHom.{u}).hom (ULift.up z) = ULift.up (twoPiI * z) := rfl

/-- **The `2πi`-scaling on complex-coefficient sheaf cohomology**:
`H^n(X, ℂ) →+ H^n(X, ℂ)`, induced by the constant-sheaf functor applied
to the coefficient homomorphism `z ↦ 2πi·z` — the exact construction
pattern of `HodgePilot.Betti.toComplexCoeffs`.  A constructed additive
map on the constant-sheaf carrier; nothing is claimed about it beyond
its construction. -/
def scaleTwoPiI (X : TopCat.{u}) (n : ℕ) : bettiC X n →+ bettiC X n :=
  Sheaf.H.map ((constantSheaf _ _).map (twoPiCoeffHom.{u})) n

/-- Drift guard (definitional receipt). -/
theorem scaleTwoPiI_def (X : TopCat.{u}) (n : ℕ) :
    scaleTwoPiI X n =
      Sheaf.H.map ((constantSheaf _ _).map (twoPiCoeffHom.{u})) n := rfl

end Scale

/-! ## 2. The receipt at the truncated witness -/

section Trunc

set_option backward.isDefEq.respectTransparency false in
/-- Drift guard (definitional receipt): the named receipt consumed by
this module, at its literal spelling in
`HodgePilot.PredicateAcceptance`. -/
theorem dinfJunctionEvaluation_receipt :
    PredicateAcceptance.DinfJunctionEvaluation =
      (deRhamJunction (cRingHom ProjectiveLine.structMor)
          (sPointsToZariski ProjectiveLine.structMor)
          (analyticDeRhamComplexChartsZ ProjectiveLine.structMor 1)
          (formsInputProper ProjectiveLine.structMor 1) ((2 * 1 : ℕ) : ℤ)
          PredicateAcceptance.dinfCycleClassSpace =
        analyticDeRhamChartsEquiv ProjectiveLine.structMor 1 (2 * 1)
          (toComplexCoeffs (TopCat.of (SPoints ProjectiveLine.structMor))
            (2 * 1) PredicateAcceptance.bettiEdgeClass)) := rfl

set_option backward.isDefEq.respectTransparency false in
/-- **Named unproved `Prop` — the junction-evaluation receipt at the
truncated witness** (the PARKED residual of this wave, re-spelled): the
junction of the truncation-inclusion composite, evaluated at the explicit
`σ≥1`-representative `AcceptanceReceipts.dinfCycleClassSpaceTrunc`,
equals the certified-equivalence image of the `ℚ → ℂ` image of the Betti
edge class.  EQUIVALENT to `PredicateAcceptance.DinfJunctionEvaluation`
(`dinfJunctionEvaluation_iff_trunc` below) — not weaker; the value is the
spelling: the witness is the P3 transport of wave 1's canonical
`σ≥1`-representative, whose site-side source complex is concentrated in
the `Ω¹`-degree (`ProjectiveLineDetection.isZero_truncOne_X`,
`truncOneIso`) with the representative identified as the site-moved
`dlog`-image of `dinfClass`
(`ProjectiveLineDetection.truncationBridge_dinfCycleClassTrunc`).  The
remaining computation is the documented blocking spelling: three nested
adjunction transposes — sheafification (the constant-sheaf unit inside
the Betti edge datum), dense subsite (the transpose inside
`HodgeFlagProper.comparisonSheafChartsProper`), pull–push (the counit leg
of `Junction.junctionHyperH`) — plus the chart-realization evaluation
(`LocalChartRealize`/`ProperFormsAssembly` at the `dlog` datum), at
degree `2`; this pin ships no logarithm/primitive layer on the slit
opens, and the normalization fork of §4 is unresolved.  Stated, never
proved, never assumed; consumed only as the explicit hypothesis of the
conditional theorems below.  Nothing here makes the Hodge conjecture
statable. -/
def DinfJunctionEvaluationTrunc : Prop :=
  junctionHyperH (sPointsToZariski ProjectiveLine.structMor)
      (brutalTruncGE (Hyper.reindexZ
        (deRhamSheafComplexSpaceN (cRingHom ProjectiveLine.structMor))) 1)
      (analyticDeRhamComplexChartsZ ProjectiveLine.structMor 1)
      (ιBrutalTruncGE (Hyper.reindexZ
          (deRhamSheafComplexSpaceN (cRingHom ProjectiveLine.structMor))) 1 ≫
        formsInputProper ProjectiveLine.structMor 1) 2
      AcceptanceReceipts.dinfCycleClassSpaceTrunc =
    analyticDeRhamChartsEquiv ProjectiveLine.structMor 1 (2 * 1)
      (toComplexCoeffs (TopCat.of (SPoints ProjectiveLine.structMor)) (2 * 1)
        PredicateAcceptance.bettiEdgeClass)

set_option backward.isDefEq.respectTransparency false in
/-- **The receipt is equivalent to its truncated-witness spelling** — the
shipped factoring lemma
(`AcceptanceReceipts.deRhamJunction_dinfCycleClassSpace_factors`), read
as an equivalence of the two named `Prop`s.  No junction value is
computed. -/
theorem dinfJunctionEvaluation_iff_trunc :
    PredicateAcceptance.DinfJunctionEvaluation ↔ DinfJunctionEvaluationTrunc :=
  ⟨fun h => (AcceptanceReceipts.deRhamJunction_dinfCycleClassSpace_factors).symm.trans h,
   fun h => (AcceptanceReceipts.deRhamJunction_dinfCycleClassSpace_factors).trans h⟩

set_option backward.isDefEq.respectTransparency false in
/-- **The Betti-carrier spelling of the receipt**: the junction value at
`dinfCycleClassSpace`, pulled back along the (invertible) certified
equivalence to the constant-sheaf carrier, equals the `ℚ → ℂ` image of
the Betti edge class.  Pure equivalence bookkeeping; no junction value is
computed, and no claim is made that any junction map is an isomorphism
(that is exactly P2 of `HodgePilot.HodgePredicate` — the equivalence
inverted here is the analytic-side resolution equivalence of
`HodgePilot.ChartsResolution`, not a comparison). -/
theorem dinfJunctionEvaluation_iff_bettiCarrier :
    PredicateAcceptance.DinfJunctionEvaluation ↔
      (analyticDeRhamChartsEquiv ProjectiveLine.structMor 1 (2 * 1)).symm
          (deRhamJunction (cRingHom ProjectiveLine.structMor)
            (sPointsToZariski ProjectiveLine.structMor)
            (analyticDeRhamComplexChartsZ ProjectiveLine.structMor 1)
            (formsInputProper ProjectiveLine.structMor 1) ((2 * 1 : ℕ) : ℤ)
            PredicateAcceptance.dinfCycleClassSpace) =
        toComplexCoeffs (TopCat.of (SPoints ProjectiveLine.structMor)) (2 * 1)
          PredicateAcceptance.bettiEdgeClass :=
  ⟨fun h =>
    (congrArg (analyticDeRhamChartsEquiv ProjectiveLine.structMor 1 (2 * 1)).symm
      h).trans
      ((analyticDeRhamChartsEquiv ProjectiveLine.structMor 1
        (2 * 1)).symm_apply_apply _),
   fun h =>
    ((analyticDeRhamChartsEquiv ProjectiveLine.structMor 1
      (2 * 1)).apply_symm_apply _).symm.trans
      (congrArg (analyticDeRhamChartsEquiv ProjectiveLine.structMor 1 (2 * 1)) h)⟩

end Trunc

/-! ## 3. The narrowed acceptance conditional and its ℤ-span corollary -/

section Acceptance

set_option backward.isDefEq.respectTransparency false in
/-- **The acceptance rung, conditional on the truncated-witness receipt**:
given `DinfJunctionEvaluationTrunc` (equivalent to the original named
receipt, in the spelling whose source complex is concentrated in the
`Ω¹`-degree at the identified `dlog` representative), the Hodge-class
predicate at smooth-proper scope — every input constructed, the analytic
input certified, the binder pair synthesized with no hypothesized binder
— **accepts the Betti edge class at `p = 1` on the projective line**.

It does NOT assert the receipt; it does NOT assert that the accepted
class is nonzero — nonvanishing of `bettiEdgeClass` is the separate named
gap `PredicateAcceptance.BettiEdgeNonvanishing` (stated, never proved,
never assumed, never used here; since 2026-07-15 PROVED unconditionally at
`AnalyticWallB.bettiEdgeNonvanishing`); the constant-sheaf carrier is never called
singular cohomology; no comparison theorem is stated, implied, or
approached; and nothing here makes the Hodge conjecture statable. -/
theorem isHodgeClassProper_bettiEdge_of_junctionEvaluationTrunc
    (h : DinfJunctionEvaluationTrunc) :
    IsHodgeClassProper ProjectiveLine.structMor 1 1
      PredicateAcceptance.bettiEdgeClass :=
  AcceptanceReceipts.isHodgeClassProper_bettiEdge_of_junctionEvaluation
    (dinfJunctionEvaluation_iff_trunc.mpr h)

set_option backward.isDefEq.respectTransparency false in
/-- **The ℤ-span corollary**: the junction-evaluation receipt yields
acceptance of EVERY ℤ-multiple of the Betti edge class (witnessed by the
corresponding ℤ-multiple of `dinfCycleClassSpace`, which stays in the
naive filtration; additivity of every map involved).  It does NOT assert
the receipt, does NOT assert any class is nonzero (`k = 0` accepts the
zero class, which `HodgePilot.CalibrationZero` accepts unconditionally
anyway), and nothing here makes the Hodge conjecture statable.

**Legacy v1 (untwisted)** — per the 2026-07-15 Tate-twist rebase (outside
review #8), the official-convention twin is
`HodgePilot.TwistedPredicate.isHodgeClassProperTwisted_bettiEdge_zsmul_of_official`;
this untwisted ℤ-span acceptance is kept verbatim as the historical
variant. -/
theorem isHodgeClassProper_bettiEdge_zsmul_of_junctionEvaluation
    (heval : PredicateAcceptance.DinfJunctionEvaluation) (k : ℤ) :
    IsHodgeClassProper ProjectiveLine.structMor 1 1
      (k • PredicateAcceptance.bettiEdgeClass) := by
  have hmem : PredicateAcceptance.dinfCycleClassSpace ∈
      dRSpaceFiltrationC ProjectiveLine.structMor ((1 : ℕ) : ℤ)
        ((2 * 1 : ℕ) : ℤ) :=
    AcceptanceReceipts.dinfSpaceFiltration
  show analyticDeRhamChartsEquiv ProjectiveLine.structMor 1 (2 * 1)
      (toComplexCoeffs (TopCat.of (SPoints ProjectiveLine.structMor)) (2 * 1)
        (k • PredicateAcceptance.bettiEdgeClass)) ∈ _
  refine AddSubgroup.mem_map.mpr
    ⟨k • PredicateAcceptance.dinfCycleClassSpace, zsmul_mem hmem k, ?_⟩
  refine (map_zsmul (deRhamJunction (cRingHom ProjectiveLine.structMor)
      (sPointsToZariski ProjectiveLine.structMor)
      (analyticDeRhamComplexChartsZ ProjectiveLine.structMor 1)
      (formsInputProper ProjectiveLine.structMor 1) ((2 * 1 : ℕ) : ℤ)) k
      PredicateAcceptance.dinfCycleClassSpace).trans ?_
  refine (congrArg (fun t => k • t) heval).trans ?_
  refine (map_zsmul (analyticDeRhamChartsEquiv ProjectiveLine.structMor 1 (2 * 1))
      k (toComplexCoeffs (TopCat.of (SPoints ProjectiveLine.structMor)) (2 * 1)
        PredicateAcceptance.bettiEdgeClass)).symm.trans ?_
  exact congrArg (analyticDeRhamChartsEquiv ProjectiveLine.structMor 1 (2 * 1))
    (map_zsmul (toComplexCoeffs (TopCat.of (SPoints ProjectiveLine.structMor))
      (2 * 1)) k PredicateAcceptance.bettiEdgeClass).symm

end Acceptance

/-! ## 4. The normalization fork: the `2πi`-twisted spelling and the
bridges between the two candidates -/

section Twisted

set_option backward.isDefEq.respectTransparency false in
/-- **Named unproved `Prop` (registry style) — the `2πi`-twisted
junction-evaluation receipt**: identical to
`PredicateAcceptance.DinfJunctionEvaluation` except that the
analytic-side target is scaled by `2πi` (`scaleTwoPiI`).  Motivation
(classical bookkeeping recorded for the future evaluation wave, NOT a
claim of this development): on the classical model a `dlog`-normalized
divisor cycle class evaluates, through any additively-natural composite
into a de Rham resolution of the constant sheaf, to `(2πi)^p` times the
image of a rational (ℚ) Mayer–Vietoris generator — at `p = 1`, to `2πi`
times it (a logarithm branch per slit open, `d log = dz/z`, monodromy
`2πi`); the degree-0 evaluation banked by the golden-path auxiliary wave
is consistent with this (`(2πi)^0 = 1`).  Which spelling — this one, the
untwisted one, or (only if the constructed carriers degenerate) both —
holds for the constructed junction is exactly the parked computation.
This `Prop` yields NO acceptance statement for any rational class: the
predicate consumes the untwisted spelling.  Stated, never proved, never
assumed; consumed only as the explicit hypothesis of the bridge lemmas
below.  No classical fact is imported, no comparison theorem is stated
or implied, and nothing here makes the Hodge conjecture statable. -/
def DinfJunctionEvaluationTwisted : Prop :=
  deRhamJunction (cRingHom ProjectiveLine.structMor)
      (sPointsToZariski ProjectiveLine.structMor)
      (analyticDeRhamComplexChartsZ ProjectiveLine.structMor 1)
      (formsInputProper ProjectiveLine.structMor 1) ((2 * 1 : ℕ) : ℤ)
      PredicateAcceptance.dinfCycleClassSpace =
    analyticDeRhamChartsEquiv ProjectiveLine.structMor 1 (2 * 1)
      (scaleTwoPiI (TopCat.of (SPoints ProjectiveLine.structMor)) (2 * 1)
        (toComplexCoeffs (TopCat.of (SPoints ProjectiveLine.structMor)) (2 * 1)
          PredicateAcceptance.bettiEdgeClass))

set_option backward.isDefEq.respectTransparency false in
/-- **The two candidate normalizations collide only on `2πi`-fixed
points**: under the twisted receipt, the untwisted receipt holds iff the
`2πi`-scaling fixes the `ℂ`-image of the Betti edge class.  (No vanishing
or nonvanishing of that image is proved or claimed in either direction —
nonvanishing of the edge class is the separate named gap
`PredicateAcceptance.BettiEdgeNonvanishing`, untouched.) -/
theorem dinfJunctionEvaluation_iff_scale_fixed_of_twisted
    (htw : DinfJunctionEvaluationTwisted) :
    PredicateAcceptance.DinfJunctionEvaluation ↔
      scaleTwoPiI (TopCat.of (SPoints ProjectiveLine.structMor)) (2 * 1)
          (toComplexCoeffs (TopCat.of (SPoints ProjectiveLine.structMor))
            (2 * 1) PredicateAcceptance.bettiEdgeClass) =
        toComplexCoeffs (TopCat.of (SPoints ProjectiveLine.structMor)) (2 * 1)
          PredicateAcceptance.bettiEdgeClass :=
  ⟨fun h =>
    (analyticDeRhamChartsEquiv ProjectiveLine.structMor 1 (2 * 1)).injective
      (htw.symm.trans h),
   fun h =>
    htw.trans
      (congrArg (analyticDeRhamChartsEquiv ProjectiveLine.structMor 1 (2 * 1)) h)⟩

set_option backward.isDefEq.respectTransparency false in
/-- **The two spellings differ at all only through the unresolved
nonvanishing question**: if the `ℚ → ℂ` image of the Betti edge class
vanishes, the twisted and untwisted receipts are equivalent.  (Vanishing
is neither proved nor claimed; the nonvanishing of the edge class is the
named gap `PredicateAcceptance.BettiEdgeNonvanishing`, and nothing here
touches it.) -/
theorem twisted_iff_of_image_eq_zero
    (h0 : toComplexCoeffs (TopCat.of (SPoints ProjectiveLine.structMor)) (2 * 1)
        PredicateAcceptance.bettiEdgeClass = 0) :
    (DinfJunctionEvaluationTwisted ↔ PredicateAcceptance.DinfJunctionEvaluation) := by
  have hfix : scaleTwoPiI (TopCat.of (SPoints ProjectiveLine.structMor)) (2 * 1)
      (toComplexCoeffs (TopCat.of (SPoints ProjectiveLine.structMor)) (2 * 1)
        PredicateAcceptance.bettiEdgeClass) =
      toComplexCoeffs (TopCat.of (SPoints ProjectiveLine.structMor)) (2 * 1)
        PredicateAcceptance.bettiEdgeClass := by
    rw [h0]
    exact map_zero _
  exact
    ⟨fun htw =>
      htw.trans
        (congrArg (analyticDeRhamChartsEquiv ProjectiveLine.structMor 1 (2 * 1))
          hfix),
     fun h =>
      h.trans
        (congrArg (analyticDeRhamChartsEquiv ProjectiveLine.structMor 1 (2 * 1))
          hfix.symm)⟩

end Twisted

end JunctionEvaluation

end HodgePilot

end
