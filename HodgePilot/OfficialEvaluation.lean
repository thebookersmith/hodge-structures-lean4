import HodgePilot.TwistedPredicate
import HodgePilot.GradedEdgeProof

/-! # The official (twisted) junction-evaluation receipt: re-spellings, the
# `2πi`-edge reduction of the target, and the acceptance conditional narrowed
# onto the reduced receipt

`HodgePilot.TateTwistLayer` recorded the 2026-07-15 normalization ruling: the
OFFICIAL computational goal of the acceptance campaign is the `2πi`-twisted
junction-evaluation receipt `OfficialJunctionEvaluation`
(= `JunctionEvaluation.DinfJunctionEvaluationTwisted`, verbatim), and
`HodgePilot.TwistedPredicate` shipped the consumer
(`isHodgeClassProperTwisted_bettiEdge_of_official`).  **This module does NOT
prove the official receipt.**  What it proves:

* **The truncated-witness re-spelling** (`OfficialJunctionEvaluationTrunc`,
  `officialJunctionEvaluation_iff_trunc`): the official receipt is
  EQUIVALENT — not merely implied — to the same twisted evaluation stated at
  the explicit `σ≥1`-representative
  `AcceptanceReceipts.dinfCycleClassSpaceTrunc`, by the shipped factoring
  lemma (`AcceptanceReceipts.deRhamJunction_dinfCycleClassSpace_factors`),
  and **the Betti-carrier re-spelling**
  (`officialJunctionEvaluation_iff_bettiCarrier`) with the certified
  equivalence inverted — the twisted mirrors of the shipped untwisted
  re-spelling layer (`HodgePilot.JunctionEvaluation` §§2–3).
* **The `2πi`-edge reduction of the TARGET side**
  (`officialTarget_eq_edgeC`): the official receipt's analytic-side target —
  the certified-equivalence image of the `2πi`-scaled `ℚ → ℂ` image of the
  Betti edge class — equals the augmentation-pushed hypercohomology image of
  `bettiEdgeClassC`, the ℂ-coefficient Betti edge class built by the SAME
  double Mayer–Vietoris edge route from the `2πi`-scaled mixed section
  (`mixSectionC`, the image of the mixed `1`/`0` section under the twisted
  coefficient morphism `twistedCoeffSheafHom`).  The engine is a small
  generic calculus (§1): `Ext`-postcomposition with a sheaf morphism commutes
  with the Mayer–Vietoris connecting map (`mvδ_comp_mk₀` — both are
  `Ext`-compositions, so this is associativity), with re-anchoring
  (`extReanchorLeft_comp_mk₀`), and classifies sections through the degree-0
  layer (`h0SectionsEquiv_symm_comp_mk₀`, on W3's sections calculus).
* **The edge-level receipt** (`OfficialEdgeEvaluation`,
  `officialJunctionEvaluation_iff_edge`): the official receipt restated with
  its target in the reduced (augmentation-pushed, `Ext`-splice-explicit)
  spelling — the junction at the truncated `dlog` witness against the
  `2πi`-scaled double-edge class pushed into the analytic de Rham complex.
  EQUIVALENT to the official goal; this is the wave's parked residual (see
  below), and the acceptance conditionals are narrowed onto it
  (`isHodgeClassProperTwisted_bettiEdge_of_edge`, with the ℤ-span
  corollary `isHodgeClassProperTwisted_bettiEdge_zsmul_of_edge`).
* **Component pins and branch-domain receipts** (§6): the scaled mixed
  section restricts to the constant-`2πi` section on the upper component
  and to `0` on the lower (`mixSectionC_restrict_up`/`_lo`, through the
  sheafification-unit naturality receipt
  `twistedCoeffSheafHom_constOne`), and the slit regions are literally
  Mathlib's logarithm branch domains (`slit0_eq_slitPlane`,
  `slit1_eq_neg_preimage_slitPlane`) — the ground on which the missing
  logarithm layer will live; no logarithm statement is made.

## The parked residual (honest status)

`OfficialEdgeEvaluation` — the remaining computation — is the documented
blocking spelling of the evaluation campaign, now with BOTH sides in normal
form: the left side is the junction of the truncation-inclusion composite at
the transported `σ≥1` `dlog` representative (three nested adjunction
transposes: sheafification, dense subsite, pull–push); the right side is the
augmentation-pushed `2πi`-scaled double Mayer–Vietoris edge.  Closing it
still requires (i) transporting the shipped site-level graded edge
identification (`HodgePilot.GradedEdgeProof`) through the junction's three
legs, and (ii) a logarithm/primitive layer on the slit opens (`d log = dz/z`
per slit branch, branch difference `2πi` across the half-plane components) —
which this pin does not ship.  Stated, never proved, never assumed; consumed
only as the explicit hypothesis of the conditional theorems.

## What is and is not proved (entitlement, in full)

PROVED: the equivalence of `OfficialJunctionEvaluation` with its
truncated-witness, Betti-carrier, and edge-level spellings; the target-side
reduction `officialTarget_eq_edgeC` (an equality of two constructed classes
in the analytic-charts hypercohomology carrier — coefficient bookkeeping
through the double-edge construction, no junction value computed); the
generic postcomposition calculus of §1; twisted acceptance of
`bettiEdgeClass` (and of each `k • bettiEdgeClass`, `k : ℤ`) from the
receipt in any of the equivalent spellings; the component pins of the
scaled mixed section (`2πi` on the upper component, `0` on the lower);
the set-level identifications of the slit regions with Mathlib's
`Complex.slitPlane` and its negation preimage.  NOT
PROVED, NOT CLAIMED: `OfficialJunctionEvaluation` in any spelling;
`PredicateAcceptance.DinfJunctionEvaluation` (the historical untwisted
receipt) in any spelling; any junction value in the analytic carrier;
nonvanishing of `bettiEdgeClass`, of `bettiEdgeClassC`, or of any `ℂ`-image
(the named gap `PredicateAcceptance.BettiEdgeNonvanishing` — untouched,
never assumed, never used); any unconditional acceptance beyond
`HodgePilot.CalibrationZero`'s zero class and its twisted twin; that any
junction map is an isomorphism or quasi-isomorphism (exactly P2 of
`HodgePilot.HodgePredicate`); any comparison between the constant-sheaf
carrier and singular cohomology (*Betti* is, as everywhere in this project,
a gloss for sheaf cohomology of a constant sheaf); any logarithm, primitive,
or monodromy statement (the slit-open logarithm layer is named above as
MISSING, not supplied).  No legacy untwisted junction/predicate/acceptance
spelling is consumed (the historical receipt is cited in docstrings only).
Nothing here makes the Hodge conjecture statable.

## Credits

The factoring lemma and the transported truncated witness are
`HodgePilot.AcceptanceReceipts`; the twisted receipt, `scaleTwoPiI` and the
fork trichotomy are `HodgePilot.JunctionEvaluation`; the official-goal
registry is `HodgePilot.TateTwistLayer`; the twisted predicate family and
its acceptance consumer are `HodgePilot.TwistedPredicate`; the edge class,
the mixed section and the receipt `Prop`s are
`HodgePilot.PredicateAcceptance`; the sections calculus and the terminal
anchor are `HodgePilot.ProjectiveLineGraded` (W3) with the classified-
morphism composition law of `HodgePilot.GradedEdgeProof`; the re-anchoring
devices are `HodgePilot.CycCarrier`; the certified equivalence and the
augmentation are `HodgePilot.ChartsResolution` /
`HodgePilot.AnalyticFormsCharts`; `Ext`, the Mayer–Vietoris square, its
`δ`-as-`extClass`-precomposition and `Sheaf.H`/`Sheaf.H'` are Joël Riou's
Mathlib infrastructure; the small affine Zariski site underlying the
junction is Andrew Yang's. -/

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 1000000

noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry Abelian

attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgePilot

namespace OfficialEvaluation

open HodgePilot.Hyper HodgePilot.DeRhamSheaf HodgePilot.DeRhamPresheaf
open HodgePilot.Junction HodgePilot.Analytic HodgePilot.AnalyticFormsCharts
open HodgePilot.ChartsResolution HodgePilot.HodgeFlagAffine
open HodgePilot.HodgeFlagProper
open HodgePilot.ProjectiveLine HodgePilot.Betti HodgePilot.HodgePredicate
open HodgePilot.JunctionEvaluation HodgePilot.TateTwistLayer
open HodgePilot.ProjectiveLineGraded HodgePilot.PredicateAcceptance

/-! ## 1. The generic postcomposition calculus

`Ext`-postcomposition with (the `mk₀`-class of) a sheaf morphism commutes
with every step of the Mayer–Vietoris edge construction: with re-anchoring
(first-argument conjugation), with the connecting map (`δ` is
`Ext`-precomposition with the anchor-sequence extension class, so this is
associativity of `Ext`-composition), and with the degree-0 sections
classification (W3's calculus plus the classified-morphism composition law
of `HodgePilot.GradedEdgeProof`). -/

section GenericReanchor

universe w'' v'' u''

variable {A : Type u''} [Category.{v''} A] [CategoryTheory.Abelian A]
  [HasExt.{w''} A]

/-- Postcomposition commutes with left re-anchoring (associativity of
`Ext`-composition). -/
theorem extReanchorLeft_comp_mk₀ {Z Z' F G : A} (α : Z ≅ Z') (τ : F ⟶ G)
    (n : ℕ) (y : Ext Z F n) :
    (CycCarrier.extReanchorLeft α n y).comp (Ext.mk₀ τ) (add_zero n) =
      CycCarrier.extReanchorLeft α n (y.comp (Ext.mk₀ τ) (add_zero n)) := by
  show ((Ext.mk₀ α.inv).comp y (zero_add n)).comp (Ext.mk₀ τ) (add_zero n) =
    (Ext.mk₀ α.inv).comp (y.comp (Ext.mk₀ τ) (add_zero n)) (zero_add n)
  exact Ext.comp_assoc_of_third_deg_zero _ _ _ (zero_add n)

end GenericReanchor

section GenericSite

universe u

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
variable [HasWeakSheafify J (Type u)] [HasSheafify J AddCommGrpCat.{u}]
variable [HasExt.{u} (Sheaf J AddCommGrpCat.{u})]

set_option backward.isDefEq.respectTransparency false in
/-- **Postcomposition commutes with the Mayer–Vietoris connecting map**:
`δ` is `Ext`-precomposition with the extension class of the anchor
sequence, so postcomposing with a sheaf morphism is associativity of
`Ext`-composition. -/
theorem mvδ_comp_mk₀ (S : J.MayerVietorisSquare)
    {F G : Sheaf J AddCommGrpCat.{u}} (τ : F ⟶ G) (n₀ n₁ : ℕ)
    (h : n₀ + 1 = n₁) (x : Ext (freeYonedaSheaf J S.toSquare.X₁) F n₀) :
    (S.δ F n₀ n₁ h x).comp (Ext.mk₀ τ) (add_zero n₁) =
      S.δ G n₀ n₁ h (x.comp (Ext.mk₀ τ) (add_zero n₀)) := by
  show (S.shortComplex_shortExact.extClass.comp x (by omega)).comp
      (Ext.mk₀ τ) (add_zero n₁) =
    S.shortComplex_shortExact.extClass.comp
      (x.comp (Ext.mk₀ τ) (add_zero n₀)) (by omega)
  exact Ext.comp_assoc_of_third_deg_zero _ _ _ _

omit [HasWeakSheafify J (Type u)] in
set_option backward.isDefEq.respectTransparency false in
/-- Postcomposition classifies through the degree-0 sections layer: the
classified class of a section, postcomposed with (the `mk₀`-class of) a
sheaf morphism, is the classified class of the image section. -/
theorem h0SectionsEquiv_symm_comp_mk₀ {F G : Sheaf J AddCommGrpCat.{u}}
    (τ : F ⟶ G) (U : C) (s : F.obj.obj (op U)) :
    ((h0SectionsEquiv F U).symm s).comp (Ext.mk₀ τ) (add_zero 0) =
      (h0SectionsEquiv G U).symm (τ.hom.app (op U) s) := by
  rw [h0SectionsEquiv_symm_apply, h0SectionsEquiv_symm_apply]
  rw [show ((Ext.mk₀ (sheafHomOfSection F U s)).comp (Ext.mk₀ τ)
      (add_zero 0)) = Ext.mk₀ (sheafHomOfSection F U s ≫ τ) from
    Ext.mk₀_comp_mk₀ _ _]
  rw [GradedEdgeProof.sheafHomOfSection_comp]

end GenericSite

/-! ## 2. The official receipt at the truncated witness, and the
Betti-carrier spelling -/

section Trunc

set_option backward.isDefEq.respectTransparency false in
/-- **Named unproved `Prop` — the official (twisted) junction-evaluation
receipt at the truncated witness**: the junction of the
truncation-inclusion composite, evaluated at the explicit
`σ≥1`-representative `AcceptanceReceipts.dinfCycleClassSpaceTrunc`, equals
the certified-equivalence image of the `2πi`-scaled `ℚ → ℂ` image of the
Betti edge class.  EQUIVALENT to
`TateTwistLayer.OfficialJunctionEvaluation`
(`officialJunctionEvaluation_iff_trunc` below) — the twisted mirror of the
shipped untwisted re-spelling
`JunctionEvaluation.DinfJunctionEvaluationTrunc`.  Stated, never proved,
never assumed; consumed only through the equivalences below.  Nothing here
makes the Hodge conjecture statable. -/
def OfficialJunctionEvaluationTrunc : Prop :=
  junctionHyperH (sPointsToZariski ProjectiveLine.structMor)
      (brutalTruncGE (Hyper.reindexZ
        (deRhamSheafComplexSpaceN (cRingHom ProjectiveLine.structMor))) 1)
      (analyticDeRhamComplexChartsZ ProjectiveLine.structMor 1)
      (ιBrutalTruncGE (Hyper.reindexZ
          (deRhamSheafComplexSpaceN (cRingHom ProjectiveLine.structMor))) 1 ≫
        formsInputProper ProjectiveLine.structMor 1) 2
      AcceptanceReceipts.dinfCycleClassSpaceTrunc =
    analyticDeRhamChartsEquiv ProjectiveLine.structMor 1 (2 * 1)
      (scaleTwoPiI (TopCat.of (SPoints ProjectiveLine.structMor)) (2 * 1)
        (toComplexCoeffs (TopCat.of (SPoints ProjectiveLine.structMor)) (2 * 1)
          PredicateAcceptance.bettiEdgeClass))

set_option backward.isDefEq.respectTransparency false in
/-- **The official receipt is equivalent to its truncated-witness
spelling** — the shipped factoring lemma
(`AcceptanceReceipts.deRhamJunction_dinfCycleClassSpace_factors`), read as
an equivalence of the two named `Prop`s.  No junction value is computed. -/
theorem officialJunctionEvaluation_iff_trunc :
    TateTwistLayer.OfficialJunctionEvaluation ↔ OfficialJunctionEvaluationTrunc :=
  ⟨fun h => (AcceptanceReceipts.deRhamJunction_dinfCycleClassSpace_factors).symm.trans h,
   fun h => (AcceptanceReceipts.deRhamJunction_dinfCycleClassSpace_factors).trans h⟩

set_option backward.isDefEq.respectTransparency false in
/-- **The Betti-carrier spelling of the official receipt**: the junction
value at `dinfCycleClassSpace`, pulled back along the (invertible)
certified equivalence to the constant-sheaf carrier, equals the
`2πi`-scaled `ℚ → ℂ` image of the Betti edge class.  Pure equivalence
bookkeeping; no junction value is computed, and no claim is made that any
junction map is an isomorphism (that is exactly P2 of
`HodgePilot.HodgePredicate` — the equivalence inverted here is the
analytic-side resolution equivalence of `HodgePilot.ChartsResolution`, not
a comparison). -/
theorem officialJunctionEvaluation_iff_bettiCarrier :
    TateTwistLayer.OfficialJunctionEvaluation ↔
      (analyticDeRhamChartsEquiv ProjectiveLine.structMor 1 (2 * 1)).symm
          (deRhamJunction (cRingHom ProjectiveLine.structMor)
            (sPointsToZariski ProjectiveLine.structMor)
            (analyticDeRhamComplexChartsZ ProjectiveLine.structMor 1)
            (formsInputProper ProjectiveLine.structMor 1) ((2 * 1 : ℕ) : ℤ)
            PredicateAcceptance.dinfCycleClassSpace) =
        scaleTwoPiI (TopCat.of (SPoints ProjectiveLine.structMor)) (2 * 1)
          (toComplexCoeffs (TopCat.of (SPoints ProjectiveLine.structMor)) (2 * 1)
            PredicateAcceptance.bettiEdgeClass) :=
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

/-! ## 3. The `2πi`-twisted coefficient morphism and the ℂ-side edge chain

The twisted target's coefficient content, packaged as ONE sheaf morphism
`twistedCoeffSheafHom : ℚ-constant → ℂ-constant` (the `ℚ → ℂ` coefficient
change followed by `z ↦ 2πi·z`), and the ℂ-coefficient Betti edge class
`bettiEdgeClassC` built by the SAME double Mayer–Vietoris route as
`PredicateAcceptance.bettiEdgeClass`, from the image of the mixed section.
**`bettiEdgeClassC` is NOT claimed to be nonzero.** -/

section EdgeC

/-- The ℂ-constant sheaf on the analytic point-space (the `bettiC` carrier
sheaf) — the ℂ-side companion of `PredicateAcceptance.FqAn`. -/
abbrev FcAn : Sheaf JAn AddCommGrpCat.{0} := bettiSheafC anP1

/-- **The twisted coefficient morphism**: the constant-sheaf image of the
`ℚ → ℂ` coefficient change followed by the receipt layer's `z ↦ 2πi·z` —
the entire coefficient content of the official target in one sheaf
morphism. -/
def twistedCoeffSheafHom : FqAn ⟶ FcAn :=
  (constantSheaf JAn AddCommGrpCat.{0}).map
    (Betti.coeffHom.{0} ≫ JunctionEvaluation.twoPiCoeffHom.{0})

/-- Coefficient-level evaluation receipt (drift guard): the underlying
coefficient map sends `q` to `2πi·q`. -/
theorem twistedCoeff_apply (q : ℚ) :
    (Betti.coeffHom.{0} ≫ JunctionEvaluation.twoPiCoeffHom.{0}).hom
        (ULift.up q) =
      ULift.up (JunctionEvaluation.twoPiI * (q : ℂ)) := rfl

set_option backward.isDefEq.respectTransparency false in
/-- **The official target's coefficient content is the twisted coefficient
morphism**: `2πi`-scaling after the `ℚ → ℂ` coefficient change is
`Sheaf.H.map` of `twistedCoeffSheafHom` (functoriality of `Sheaf.H`). -/
theorem scale_toComplexCoeffs_eq_H_map (x : bettiQ anP1 2) :
    scaleTwoPiI (TopCat.of (SPoints ProjectiveLine.structMor)) 2
      (toComplexCoeffs (TopCat.of (SPoints ProjectiveLine.structMor)) 2 x) =
    Sheaf.H.map twistedCoeffSheafHom 2 x := by
  show Sheaf.H.map
      ((constantSheaf JAn AddCommGrpCat.{0}).map
        JunctionEvaluation.twoPiCoeffHom.{0}) 2
      (Sheaf.H.map
        ((constantSheaf JAn AddCommGrpCat.{0}).map Betti.coeffHom.{0}) 2 x) = _
  rw [← Sheaf.H.map_comp_apply, ← Functor.map_comp]
  rfl

/-- The `2πi`-scaled mixed section: the image of the mixed `1`/`0` section
over the disconnected double overlap under the twisted coefficient
morphism (classically `2πi` on the upper component, `0` on the lower). -/
def mixSectionC : FcAn.obj.obj (op (W0 ⊓ W1)) :=
  twistedCoeffSheafHom.hom.app (op (W0 ⊓ W1)) mixSection

/-- The scaled mixed section as a degree-0 class (W3's sections layer). -/
def mixH0C : Ext (freeYonedaSheaf JAn (W0 ⊓ W1)) FcAn 0 :=
  (h0SectionsEquiv FcAn (W0 ⊓ W1)).symm mixSectionC

/-- The ℂ-side inner edge: the Mayer–Vietoris connecting map of the slit
cover at the scaled mixed section. -/
def edgeOneRawC : Ext (freeYonedaSheaf JAn (W0 ⊔ W1)) FcAn 1 :=
  (Opens.mayerVietorisSquare W0 W1).δ FcAn 0 1 rfl mixH0C

/-- The ℂ-side inner edge, re-anchored at the analytic overlap. -/
def edgeOneC : Ext (freeYonedaSheaf JAn (V0 ⊓ V1)) FcAn 1 :=
  CycCarrier.extReanchorLeft
    (eqToIso (congrArg (freeYonedaSheaf JAn) W0_sup_W1)) 1 edgeOneRawC

/-- The ℂ-side outer edge: the connecting map of the two-chart cover at the
re-anchored inner edge. -/
def edgeTwoRawC : Ext (freeYonedaSheaf JAn (V0 ⊔ V1)) FcAn 2 :=
  (Opens.mayerVietorisSquare V0 V1).δ FcAn 1 2 rfl edgeOneC

/-- The ℂ-side outer edge, re-anchored at `⊤`. -/
def edgeTwoC : Ext (freeYonedaSheaf JAn (⊤ : Opens ↑anP1)) FcAn 2 :=
  CycCarrier.extReanchorLeft
    (eqToIso (congrArg (freeYonedaSheaf JAn) V0_sup_V1)) 2 edgeTwoRawC

/-- **The ℂ-coefficient (`2πi`-scaled) Betti edge class**: the double
Mayer–Vietoris edge of the scaled mixed section, carried into `Sheaf.H`
along the terminal anchor — the exact ℂ-side mirror of
`PredicateAcceptance.bettiEdgeClass`.  **Not claimed to be nonzero.** -/
def bettiEdgeClassC : bettiC anP1 2 :=
  hPrimeTopEquivH (⊤ : Opens ↑anP1) (opensTopTerminal anP1) FcAn 2 edgeTwoC

set_option backward.isDefEq.respectTransparency false in
/-- **The twisted coefficient image of the Betti edge class is the ℂ-side
edge class**: `Sheaf.H.map` of the twisted coefficient morphism carries
`bettiEdgeClass` to `bettiEdgeClassC` — postcomposition commutes with every
step of the double-edge construction (§1). -/
theorem H_map_twistedCoeff_bettiEdgeClass :
    Sheaf.H.map twistedCoeffSheafHom 2 PredicateAcceptance.bettiEdgeClass =
      bettiEdgeClassC := by
  have h0 : mixH0.comp (Ext.mk₀ twistedCoeffSheafHom) (add_zero 0) = mixH0C :=
    h0SectionsEquiv_symm_comp_mk₀ twistedCoeffSheafHom (W0 ⊓ W1) mixSection
  have h1 : edgeOneRaw.comp (Ext.mk₀ twistedCoeffSheafHom) (add_zero 1) =
      edgeOneRawC := by
    refine (mvδ_comp_mk₀ (Opens.mayerVietorisSquare W0 W1)
      twistedCoeffSheafHom 0 1 rfl mixH0).trans ?_
    exact congrArg
      (fun t => (Opens.mayerVietorisSquare W0 W1).δ FcAn 0 1 rfl t) h0
  have h2 : edgeOne.comp (Ext.mk₀ twistedCoeffSheafHom) (add_zero 1) =
      edgeOneC := by
    refine (extReanchorLeft_comp_mk₀
      (eqToIso (congrArg (freeYonedaSheaf JAn) W0_sup_W1))
      twistedCoeffSheafHom 1 edgeOneRaw).trans ?_
    exact congrArg
      (fun t => CycCarrier.extReanchorLeft
        (eqToIso (congrArg (freeYonedaSheaf JAn) W0_sup_W1)) 1 t) h1
  have h3 : edgeTwoRaw.comp (Ext.mk₀ twistedCoeffSheafHom) (add_zero 2) =
      edgeTwoRawC := by
    refine (mvδ_comp_mk₀ (Opens.mayerVietorisSquare V0 V1)
      twistedCoeffSheafHom 1 2 rfl edgeOne).trans ?_
    exact congrArg
      (fun t => (Opens.mayerVietorisSquare V0 V1).δ FcAn 1 2 rfl t) h2
  have h4 : edgeTwo.comp (Ext.mk₀ twistedCoeffSheafHom) (add_zero 2) =
      edgeTwoC := by
    refine (extReanchorLeft_comp_mk₀
      (eqToIso (congrArg (freeYonedaSheaf JAn) V0_sup_V1))
      twistedCoeffSheafHom 2 edgeTwoRaw).trans ?_
    exact congrArg
      (fun t => CycCarrier.extReanchorLeft
        (eqToIso (congrArg (freeYonedaSheaf JAn) V0_sup_V1)) 2 t) h3
  show (hPrimeTopEquivH (⊤ : Opens ↑anP1) (opensTopTerminal anP1) FqAn 2
      edgeTwo).comp (Ext.mk₀ twistedCoeffSheafHom) (add_zero 2) =
    bettiEdgeClassC
  refine (extReanchorLeft_comp_mk₀
    (freeYonedaTopSheafIso (J := JAn) (⊤ : Opens ↑anP1)
      (opensTopTerminal anP1)) twistedCoeffSheafHom 2 edgeTwo).trans ?_
  exact congrArg
    (fun t => CycCarrier.extReanchorLeft
      (freeYonedaTopSheafIso (J := JAn) (⊤ : Opens ↑anP1)
        (opensTopTerminal anP1)) 2 t) h4

set_option backward.isDefEq.respectTransparency false in
/-- **The `2πi`-edge reduction of the official target**: the analytic-side
target of the official receipt — the certified-equivalence image of the
`2πi`-scaled `ℚ → ℂ` image of the Betti edge class — is the
augmentation-pushed hypercohomology image of the ℂ-side edge class
`bettiEdgeClassC`.  Coefficient bookkeeping through the double-edge
construction; no junction value is computed. -/
theorem officialTarget_eq_edgeC :
    analyticDeRhamChartsEquiv ProjectiveLine.structMor 1 (2 * 1)
      (scaleTwoPiI (TopCat.of (SPoints ProjectiveLine.structMor)) (2 * 1)
        (toComplexCoeffs (TopCat.of (SPoints ProjectiveLine.structMor)) (2 * 1)
          PredicateAcceptance.bettiEdgeClass)) =
    sheafHyperHMap JAn (zConstSheaf JAn)
      (augmentSingleCharts ProjectiveLine.structMor 1) ((2 : ℕ) : ℤ)
      (sheafHyperHSingleEquiv JAn FcAn 2 bettiEdgeClassC) := by
  show analyticDeRhamChartsEquiv ProjectiveLine.structMor 1 2
      (scaleTwoPiI (TopCat.of (SPoints ProjectiveLine.structMor)) 2
        (toComplexCoeffs (TopCat.of (SPoints ProjectiveLine.structMor)) 2
          PredicateAcceptance.bettiEdgeClass)) = _
  rw [scale_toComplexCoeffs_eq_H_map, H_map_twistedCoeff_bettiEdgeClass]
  exact analyticDeRhamChartsEquiv_apply ProjectiveLine.structMor 1 2
    bettiEdgeClassC

end EdgeC

/-! ## 4. The edge-level receipt (the parked residual) and the reductions -/

section EdgeReceipt

set_option backward.isDefEq.respectTransparency false in
/-- **Named unproved `Prop` — the edge-level official receipt** (this
wave's parked residual): the junction of the truncation-inclusion
composite at the transported `σ≥1` `dlog` representative equals the
augmentation-pushed hypercohomology image of the `2πi`-scaled ℂ-side
double edge class.  EQUIVALENT to `TateTwistLayer.OfficialJunctionEvaluation`
(`officialJunctionEvaluation_iff_edge` below): both sides of the official
receipt are now in normal form — left the three-transpose junction value,
right the `Ext`-splice-explicit `2πi`-edge.  The remaining distance is
documented in the module header (the three transposes on the shipped
graded edge identification, plus the missing slit-open logarithm layer).
Stated, never proved, never assumed; consumed only as the explicit
hypothesis of the conditional theorems below.  Nothing here makes the
Hodge conjecture statable. -/
def OfficialEdgeEvaluation : Prop :=
  junctionHyperH (sPointsToZariski ProjectiveLine.structMor)
      (brutalTruncGE (Hyper.reindexZ
        (deRhamSheafComplexSpaceN (cRingHom ProjectiveLine.structMor))) 1)
      (analyticDeRhamComplexChartsZ ProjectiveLine.structMor 1)
      (ιBrutalTruncGE (Hyper.reindexZ
          (deRhamSheafComplexSpaceN (cRingHom ProjectiveLine.structMor))) 1 ≫
        formsInputProper ProjectiveLine.structMor 1) 2
      AcceptanceReceipts.dinfCycleClassSpaceTrunc =
    sheafHyperHMap JAn (zConstSheaf JAn)
      (augmentSingleCharts ProjectiveLine.structMor 1) ((2 : ℕ) : ℤ)
      (sheafHyperHSingleEquiv JAn FcAn 2 bettiEdgeClassC)

set_option backward.isDefEq.respectTransparency false in
/-- The truncated-witness spelling is equivalent to the edge-level
spelling (the target-side reduction, read as an equivalence of the two
named `Prop`s). -/
theorem officialJunctionEvaluationTrunc_iff_edge :
    OfficialJunctionEvaluationTrunc ↔ OfficialEdgeEvaluation :=
  ⟨fun h => h.trans officialTarget_eq_edgeC,
   fun h => h.trans officialTarget_eq_edgeC.symm⟩

set_option backward.isDefEq.respectTransparency false in
/-- **The official receipt is equivalent to the edge-level receipt** — the
composite reduction of this module. -/
theorem officialJunctionEvaluation_iff_edge :
    TateTwistLayer.OfficialJunctionEvaluation ↔ OfficialEdgeEvaluation :=
  officialJunctionEvaluation_iff_trunc.trans
    officialJunctionEvaluationTrunc_iff_edge

/-- The reduction, implication form: the edge-level receipt yields the
official goal. -/
theorem officialJunctionEvaluation_of_edge (h : OfficialEdgeEvaluation) :
    TateTwistLayer.OfficialJunctionEvaluation :=
  officialJunctionEvaluation_iff_edge.mpr h

end EdgeReceipt

/-! ## 5. The narrowed twisted acceptance conditionals -/

section Acceptance

open HodgePilot.TwistedPredicate

set_option backward.isDefEq.respectTransparency false in
/-- **The twisted acceptance rung, conditional on the truncated-witness
spelling of the official receipt**: given `OfficialJunctionEvaluationTrunc`
(equivalent to the official goal, in the spelling whose source complex is
concentrated in the `Ω¹`-degree at the identified `dlog` representative),
the *twisted* Hodge-class predicate at smooth-proper scope accepts the
Betti edge class at `p = 1` on the projective line.

It does NOT assert the receipt; it does NOT assert that the accepted class
is nonzero — nonvanishing of `bettiEdgeClass` is the separate named gap
`PredicateAcceptance.BettiEdgeNonvanishing` (stated, never proved, never
assumed, never used here; since 2026-07-15 PROVED unconditionally at
`AnalyticWallB.bettiEdgeNonvanishing`); the constant-sheaf carrier is never called singular
cohomology; no comparison theorem is stated, implied, or approached; and
nothing here makes the Hodge conjecture statable. -/
theorem isHodgeClassProperTwisted_bettiEdge_of_officialTrunc
    (h : OfficialJunctionEvaluationTrunc) :
    IsHodgeClassProperTwisted ProjectiveLine.structMor 1 1
      PredicateAcceptance.bettiEdgeClass :=
  isHodgeClassProperTwisted_bettiEdge_of_official
    (officialJunctionEvaluation_iff_trunc.mpr h)

set_option backward.isDefEq.respectTransparency false in
/-- **The twisted acceptance rung, conditional on the edge-level receipt**
(the sharpest conditional this module ships): given
`OfficialEdgeEvaluation`, the twisted Hodge-class predicate at
smooth-proper scope accepts the Betti edge class at `p = 1` on the
projective line.  All disclaimers of
`isHodgeClassProperTwisted_bettiEdge_of_officialTrunc` apply verbatim. -/
theorem isHodgeClassProperTwisted_bettiEdge_of_edge
    (h : OfficialEdgeEvaluation) :
    IsHodgeClassProperTwisted ProjectiveLine.structMor 1 1
      PredicateAcceptance.bettiEdgeClass :=
  isHodgeClassProperTwisted_bettiEdge_of_official
    (officialJunctionEvaluation_of_edge h)

set_option backward.isDefEq.respectTransparency false in
/-- **The ℤ-span corollary at the edge-level receipt**: the edge-level
receipt yields twisted acceptance of EVERY ℤ-multiple of the Betti edge
class (through the shipped official ℤ-span consumer).  `k = 0` accepts the
zero class (also `TwistedPredicate.isHodgeClassProperTwisted_zero`);
asserts no class nonzero; nothing here makes the Hodge conjecture
statable. -/
theorem isHodgeClassProperTwisted_bettiEdge_zsmul_of_edge
    (h : OfficialEdgeEvaluation) (k : ℤ) :
    IsHodgeClassProperTwisted ProjectiveLine.structMor 1 1
      (k • PredicateAcceptance.bettiEdgeClass) :=
  isHodgeClassProperTwisted_bettiEdge_zsmul_of_official
    (officialJunctionEvaluation_of_edge h) k

end Acceptance

/-! ## 6. Component pins of the scaled mixed section

The ℂ-side mixed section is pinned to the classical picture: it restricts
to the constant-`2πi` section on the upper component and to `0` on the
lower — the `2πi`-scaled mirror of the `1`/`0` gluing receipts of
`HodgePilot.PredicateAcceptance` §4. -/

section ComponentPins

/-- The canonical constant section of the ℂ-constant sheaf at value `z`
(the ℂ-side mirror of `PredicateAcceptance.constOne`). -/
def constC (W : Opens ↑anP1) (z : ℂ) : FcAn.obj.obj (op W) :=
  ((sheafificationAdjunction JAn AddCommGrpCat.{0}).unit.app
    ((Functor.const (Opens ↑anP1)ᵒᵖ).obj
      (AddCommGrpCat.of (ULift.{0} ℂ)))).app (op W) (ULift.up z)

set_option backward.isDefEq.respectTransparency false in
/-- **The twisted coefficient morphism carries the constant-`1` section to
the constant-`2πi` section** (naturality of the sheafification unit at the
constant coefficient map). -/
theorem twistedCoeffSheafHom_constOne (W : Opens ↑anP1) :
    twistedCoeffSheafHom.hom.app (op W) (constOne W) =
      constC W JunctionEvaluation.twoPiI := by
  have hnat := (sheafificationAdjunction JAn AddCommGrpCat.{0}).unit.naturality
    ((Functor.const (Opens ↑anP1)ᵒᵖ).map
      (Betti.coeffHom.{0} ≫ JunctionEvaluation.twoPiCoeffHom.{0}))
  have h1 := congrArg
    (fun (t : (Functor.const (Opens ↑anP1)ᵒᵖ).obj
        (AddCommGrpCat.of (ULift.{0} ℚ)) ⟶
        (presheafToSheaf JAn AddCommGrpCat.{0} ⋙
          sheafToPresheaf JAn AddCommGrpCat.{0}).obj
          ((Functor.const (Opens ↑anP1)ᵒᵖ).obj
            (AddCommGrpCat.of (ULift.{0} ℂ)))) =>
      t.app (op W) (ULift.up (1 : ℚ))) hnat
  simp only [NatTrans.comp_app, CategoryTheory.comp_apply] at h1
  refine Eq.trans h1.symm ?_
  show constC W (JunctionEvaluation.twoPiI * ((1 : ℚ) : ℂ)) =
    constC W JunctionEvaluation.twoPiI
  rw [Rat.cast_one, mul_one]

set_option backward.isDefEq.respectTransparency false in
/-- **Upper-component pin**: the scaled mixed section restricts to the
constant-`2πi` section on the upper component. -/
theorem mixSectionC_restrict_up :
    FcAn.obj.map (homOfLE
        (le_sup_left.trans (le_of_eq W0_inf_W1.symm) :
          AUp ≤ W0 ⊓ W1)).op mixSectionC =
      constC AUp JunctionEvaluation.twoPiI := by
  have hle : AUp ≤ W0 ⊓ W1 := le_sup_left.trans (le_of_eq W0_inf_W1.symm)
  have hτ := congrArg (fun t => t mixSection)
    (twistedCoeffSheafHom.hom.naturality (homOfLE hle).op)
  simp only [CategoryTheory.comp_apply] at hτ
  refine Eq.trans hτ.symm ?_
  have hres : FqAn.obj.map (homOfLE hle).op mixSection = constOne AUp := by
    show FqAn.obj.map (homOfLE hle).op
      (FqAn.obj.map (homOfLE (le_of_eq W0_inf_W1)).op mixGlued) = _
    rw [← CategoryTheory.comp_apply, ← Functor.map_comp, ← op_comp]
    rw [show homOfLE hle ≫ homOfLE (le_of_eq W0_inf_W1) =
      (Opens.mayerVietorisSquare AUp BLo).f₂₄ from Subsingleton.elim _ _]
    exact mixGlued_restrict_left
  rw [hres]
  exact twistedCoeffSheafHom_constOne AUp

set_option backward.isDefEq.respectTransparency false in
/-- **Lower-component pin**: the scaled mixed section restricts to `0` on
the lower component. -/
theorem mixSectionC_restrict_lo :
    FcAn.obj.map (homOfLE
        (le_sup_right.trans (le_of_eq W0_inf_W1.symm) :
          BLo ≤ W0 ⊓ W1)).op mixSectionC = 0 := by
  have hle : BLo ≤ W0 ⊓ W1 := le_sup_right.trans (le_of_eq W0_inf_W1.symm)
  have hτ := congrArg (fun t => t mixSection)
    (twistedCoeffSheafHom.hom.naturality (homOfLE hle).op)
  simp only [CategoryTheory.comp_apply] at hτ
  refine Eq.trans hτ.symm ?_
  have hres : FqAn.obj.map (homOfLE hle).op mixSection = 0 := by
    show FqAn.obj.map (homOfLE hle).op
      (FqAn.obj.map (homOfLE (le_of_eq W0_inf_W1)).op mixGlued) = _
    rw [← CategoryTheory.comp_apply, ← Functor.map_comp, ← op_comp]
    rw [show homOfLE hle ≫ homOfLE (le_of_eq W0_inf_W1) =
      (Opens.mayerVietorisSquare AUp BLo).f₃₄ from Subsingleton.elim _ _]
    exact mixGlued_restrict_right
  rw [hres]
  exact map_zero _

/-- **The first slit region is literally Mathlib's `Complex.slitPlane`** —
the domain on which `Complex.log` is holomorphic
(`Complex.hasDerivAt_log`).  Forward-looking receipt for the missing
logarithm layer named in the module header: the slit opens of the edge
construction are branch domains on the nose.  No logarithm, primitive, or
monodromy statement is made here. -/
theorem slit0_eq_slitPlane : slit0 = Complex.slitPlane := by
  ext z
  exact (Set.mem_union _ _ _).trans Complex.mem_slitPlane_iff.symm

/-- **The second slit region is the negation preimage of
`Complex.slitPlane`** — the domain of the rotated branch
`z ↦ log (-z)`.  Forward-looking receipt; no logarithm statement is made
here. -/
theorem slit1_eq_neg_preimage_slitPlane :
    slit1 = (fun z : ℂ => -z) ⁻¹' Complex.slitPlane := by
  ext z
  refine (Set.mem_union _ _ _).trans ?_
  rw [Set.mem_preimage, Complex.mem_slitPlane_iff, Complex.neg_re,
    Complex.neg_im, neg_pos, neg_ne_zero]
  rfl

end ComponentPins

/-! ## 7. Negative control (falsifier)

The ℂ-side edge route inherits the wave-3 falsifier pattern: data
restricted from a covering slit open dies under the inner connecting map —
the scaled edge construction detects only non-extendable data. -/

section Falsifiers

set_option backward.isDefEq.respectTransparency false in
/-- **Negative control**: any ℂ-side degree-0 class restricted from the
first slit open maps to zero under the same inner edge route that carries
the scaled mixed section (`fromBiprod_δ`).  A construction that secretly
sent every overlap class to the same edge class would collide with this
receipt. -/
theorem edgeRouteC_restriction_eq_zero
    (y : Ext (freeYonedaSheaf JAn W0) FcAn 0) :
    (Opens.mayerVietorisSquare W0 W1).δ FcAn 0 1 rfl
      ((FcAn.cohomologyPresheaf 0).map
        ((Opens.mayerVietorisSquare W0 W1).f₁₂).op y) = 0 := by
  have h1 : (FcAn.cohomologyPresheaf 0).map
      ((Opens.mayerVietorisSquare W0 W1).f₁₂).op y =
      (Opens.mayerVietorisSquare W0 W1).fromBiprod FcAn 0
        ((AddCommGrpCat.biprodIsoProd _ _).inv
          ((y, 0) : (FcAn.H' 0 (Opens.mayerVietorisSquare W0 W1).toSquare.X₂) ×
            (FcAn.H' 0 (Opens.mayerVietorisSquare W0 W1).toSquare.X₃))) := by
    rw [(Opens.mayerVietorisSquare W0 W1).fromBiprod_biprodIsoProd_inv_apply
      FcAn y 0, map_zero, sub_zero]
  rw [h1]
  have h2 := congrArg
    (fun (t : ((FcAn.H' 0 (Opens.mayerVietorisSquare W0 W1).toSquare.X₂) ⊞
        (FcAn.H' 0 (Opens.mayerVietorisSquare W0 W1).toSquare.X₃) :
          AddCommGrpCat.{0}) ⟶
        FcAn.H' 1 (Opens.mayerVietorisSquare W0 W1).toSquare.X₄) =>
      t ((AddCommGrpCat.biprodIsoProd _ _).inv
          ((y, 0) : (FcAn.H' 0 (Opens.mayerVietorisSquare W0 W1).toSquare.X₂) ×
            (FcAn.H' 0 (Opens.mayerVietorisSquare W0 W1).toSquare.X₃))))
    ((Opens.mayerVietorisSquare W0 W1).fromBiprod_δ FcAn 0 1 rfl)
  refine h2.trans ?_
  show ((0 : _ ⟶ FcAn.H' 1 (Opens.mayerVietorisSquare W0 W1).toSquare.X₄))
    ((AddCommGrpCat.biprodIsoProd _ _).inv
          ((y, 0) : (FcAn.H' 0 (Opens.mayerVietorisSquare W0 W1).toSquare.X₂) ×
            (FcAn.H' 0 (Opens.mayerVietorisSquare W0 W1).toSquare.X₃))) = 0
  rfl

end Falsifiers

end OfficialEvaluation

end HodgePilot

end
