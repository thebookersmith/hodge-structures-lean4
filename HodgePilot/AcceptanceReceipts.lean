import HodgePilot.PredicateAcceptance
import HodgePilot.HyperPullback
import HodgePilot.ProjectiveLineDetection

/-! # Acceptance receipts for the projective line: the filtration-transport
# receipt proved, the junction evaluation reduced to the truncated
# representative, and acceptance sharpened to one named receipt

`HodgePilot.PredicateAcceptance` proved the acceptance shape
`isHodgeClassProper_bettiEdge_of_receipts`: given the two named receipts
`DinfSpaceFiltration` (filtration transport) and `DinfJunctionEvaluation`
(junction evaluation), the Hodge-class predicate at smooth-proper scope
accepts the constructed Betti edge class at `p = 1` on the projective
line.  This module closes the first receipt and reduces the second:

**Receipt 1 — LANDED.**  `dinfSpaceFiltration` proves
`PredicateAcceptance.DinfSpaceFiltration`: the space-side presentation
`dinfCycleClassSpace` of wave 1's divisor-level cycle class lies in the
space-side naive (brutal-truncation) filtration cut at `1`.  The proof is
a general transport theorem, not a computation: the naive filtration is
carried through the proven P3 site agreement
(`DeRhamSpaceAgree.hyperHdRSpaceEquiv`) by the *shipped* transport devices
of `HodgePilot.HyperPullback` (`hyperHMapOf`, `mapBrutalTruncGE`,
`hyperHMapOf_hodgeFiltration_le` — the functor-vs-brutal-truncation joint
was already on disk; the receipt-closing wave's forecast of that joint as
missing was stale against the repo) together with two new naturality
lemmas for conjugation by isomorphisms (`homAddEquivOfIsos_naturality`,
`hyperHCongr_naturality`) and their filtration corollary
(`hodgeFiltration_congr`).  The scheme-generic statements
(`hyperHdRSpaceEquiv_mem_spaceFiltration`,
`hyperHdRSpaceEquiv_mem_dRSpaceFiltrationC`) hold for every scheme, every
class, every `p`, every `n` — the ℙ¹ receipt is an instantiation.
`spaceTruncTransport`/`spaceTruncTransport_ι` exhibit the transport at
the level of truncated representatives, and
`dinfCycleClassSpaceTrunc`/`dinfCycleClassSpaceTrunc_ι` instantiate them
at `ProjectiveLineDetection.dinfCycleClassTrunc`, wave 1's canonical
`σ≥1`-level representative: the membership is not only proved but
*witnessed* (`dinfSpaceFiltration_witnessed`).

**Receipt 2 — REDUCED, then PARKED.**  The junction-evaluation receipt
`PredicateAcceptance.DinfJunctionEvaluation` (the P2-instance computation:
the junction at the constructed forms input sends `dinfCycleClassSpace`
to the certified-equivalence image of the ℚ→ℂ image of
`bettiEdgeClass`) is **not proved here**.  What is proved
(`deRhamJunction_dinfCycleClassSpace_factors`) is that the junction value
factors through the `σ≥1`-truncated space-side complex at the explicit
representative: the future evaluation may start from
`dinfCycleClassSpaceTrunc`, where the truncated complex is concentrated
in the `Ω¹`-degree (`ProjectiveLineDetection.isZero_truncOne_X`) and the
representative is identified with the site-moved `dlog`-image of wave 2's
literal `dinfClass`
(`ProjectiveLineDetection.truncationBridge_dinfCycleClassTrunc`).  The
exact residual is the named `Prop` `DinfJunctionEvaluation`, verbatim as
stated in `HodgePilot.PredicateAcceptance` — the three nested adjunction
transposes (sheafification, dense subsite, pull–push) plus the
chart-realization evaluation, at degree `2`.

**The sharpened conditional.**  With receipt 1 discharged,
`isHodgeClassProper_bettiEdge_of_junctionEvaluation` states the
acceptance rung with a SINGLE remaining hypothesis: *given the
junction-evaluation receipt, the Hodge-class predicate at smooth-proper
scope — every input constructed, the analytic input certified, the
binder pair synthesized with no hypothesized binder — accepts the Betti
edge class at `p = 1` on the projective line.*

## What is and is not proved (entitlement, in full)

PROVED: naturality of hom-group conjugation and of `hyperHCongr` in the
complex; the naive filtration is preserved by conjugation
(`hodgeFiltration_congr`) and by the P3 site-agreement transport
(`hyperHdRSpaceEquiv_mem_spaceFiltration`, scheme-generic);
`DinfSpaceFiltration` (receipt 1), with an explicit truncated witness;
the junction value at `dinfCycleClassSpace` equals the junction of the
truncation-inclusion composite at that witness; and acceptance of
`bettiEdgeClass` from the single remaining receipt.  NOT PROVED, NOT
CLAIMED: `DinfJunctionEvaluation` (the named residual — nothing here
computes any junction value in the analytic carrier); nonvanishing of
`bettiEdgeClass` (the separate named gap
`PredicateAcceptance.BettiEdgeNonvanishing` — stated, never proved, never
assumed, never used HERE; since 2026-07-15 PROVED unconditionally at
`AnalyticWallB.bettiEdgeNonvanishing`); any unconditional acceptance beyond
`HodgePilot.CalibrationZero`'s zero class; any comparison between the
constant-sheaf carrier and singular cohomology (*Betti* is, as everywhere
in this project, a gloss for sheaf cohomology of a constant sheaf); any
claim that any junction map is an isomorphism or quasi-isomorphism (that
is exactly P2 of `HodgePilot.HodgePredicate`).  The filtration is the
*naive* (brutal-truncation) filtration throughout; no degeneration
statement, no `H^{p,q}`, no Hodge-theoretic content.  Nothing here makes
the Hodge conjecture statable.

## Credits

The derived-category transport (`Functor.mapDerivedCategory` and its
compatibilities), `Ext`, `ShiftedHom` and the stupid-truncation embedding
API are Joël Riou's Mathlib work; the small affine Zariski site and its
dense-subsite equivalence are Andrew Yang's; `hyperHMapOf`,
`mapBrutalTruncGE` and the filtration transport along exact functors are
`HodgePilot.HyperPullback`; the P3 site agreement is
`HodgePilot.DeRhamSpaceAgree`; the truncated representative and the
`Ω¹`-collapse are `HodgePilot.ProjectiveLineDetection`; the junction
template is `HodgePilot.Junction`; the acceptance shape, the Betti edge
class and the two named receipts are `HodgePilot.PredicateAcceptance`;
the divisor datum and its cycle class are `HodgePilot.ProjectiveLine`
(wave 1). -/

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 1000000

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry

attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgePilot

namespace AcceptanceReceipts

open HodgePilot.Hyper HodgePilot.DeRhamSpaceAgree HodgePilot.HyperPullback
open HodgePilot.HodgePredicate

/-! ## 1. Naturality of hom-group conjugation by isomorphisms

The iso-conjugation mirror of the fully-faithful-transport naturality used
by the P3 agreement: conjugating by endpoint isomorphisms commutes with
postcomposition, given the one compatibility square. -/

section Generic

universe v1 u1

variable {C : Type u1} [Category.{v1} C] [Preadditive C]

/-- Naturality of `DeRhamSpaceAgree.homAddEquivOfIsos` in the target:
conjugation by isomorphisms of the endpoints commutes with
postcomposition, given the compatibility square `hg`. -/
theorem homAddEquivOfIsos_naturality {X X' YK YL Y'K Y'L : C}
    (iX : X ≅ X') (iYK : YK ≅ Y'K) (iYL : YL ≅ Y'L)
    (g : YK ⟶ YL) (g' : Y'K ⟶ Y'L)
    (hg : g ≫ iYL.hom = iYK.hom ≫ g') (x : X ⟶ YK) :
    homAddEquivOfIsos iX iYL (x ≫ g) = homAddEquivOfIsos iX iYK x ≫ g' := by
  show iX.inv ≫ (x ≫ g) ≫ iYL.hom = (iX.inv ≫ x ≫ iYK.hom) ≫ g'
  rw [Category.assoc, hg]
  simp only [Category.assoc]

end Generic

/-! ## 2. Naturality of `hyperHCongr` in the complex, and its filtration
corollary -/

section Congr

universe w1 v1 u1

variable {C : Type u1} [Category.{v1} C] [Abelian C] [HasDerivedCategory.{w1} C]

/-- **Naturality of `DeRhamSpaceAgree.hyperHCongr` in the complex**:
conjugating hypercohomology by isomorphisms of the arguments commutes
with `hyperHMap` along chain maps, given the chain-level compatibility
square `hfg`. -/
theorem hyperHCongr_naturality {Z Z' : C} {K₁ K₂ L₁ L₂ : CochainComplex C ℤ}
    (iZ : Z ≅ Z') (iK : K₁ ≅ K₂) (iL : L₁ ≅ L₂) (f : K₁ ⟶ L₁) (g : K₂ ⟶ L₂)
    (hfg : f ≫ iL.hom = iK.hom ≫ g) (n : ℤ) (x : Hyper.hyperH Z K₁ n) :
    hyperHCongr iZ iL n (Hyper.hyperHMap Z f n x) =
      Hyper.hyperHMap Z' g n (hyperHCongr iZ iK n x) := by
  have hsq : (shiftFunctor (DerivedCategory C) n).map (DerivedCategory.Q.map f) ≫
      ((shiftFunctor (DerivedCategory C) n).mapIso
        (DerivedCategory.Q.mapIso iL)).hom =
    ((shiftFunctor (DerivedCategory C) n).mapIso
        (DerivedCategory.Q.mapIso iK)).hom ≫
      (shiftFunctor (DerivedCategory C) n).map (DerivedCategory.Q.map g) := by
    show (shiftFunctor (DerivedCategory C) n).map (DerivedCategory.Q.map f) ≫
        (shiftFunctor (DerivedCategory C) n).map (DerivedCategory.Q.map iL.hom) =
      (shiftFunctor (DerivedCategory C) n).map (DerivedCategory.Q.map iK.hom) ≫
        (shiftFunctor (DerivedCategory C) n).map (DerivedCategory.Q.map g)
    rw [← Functor.map_comp, ← Functor.map_comp, hfg,
      DerivedCategory.Q.map_comp, Functor.map_comp]
  exact homAddEquivOfIsos_naturality
    ((DerivedCategory.singleFunctor C 0).mapIso iZ)
    ((shiftFunctor (DerivedCategory C) n).mapIso (DerivedCategory.Q.mapIso iK))
    ((shiftFunctor (DerivedCategory C) n).mapIso (DerivedCategory.Q.mapIso iL))
    ((shiftFunctor (DerivedCategory C) n).map (DerivedCategory.Q.map f))
    ((shiftFunctor (DerivedCategory C) n).map (DerivedCategory.Q.map g))
    hsq x

/-- **Conjugation preserves the naive filtration**: `hyperHCongr` carries
`F^p ℍ^n(Z, K)` into `F^p ℍ^n(Z', L)`.  (The naive brutal-truncation
filtration of `HodgePilot.Hyper`; no Hodge-theoretic content is
claimed.) -/
theorem hodgeFiltration_congr {Z Z' : C} {K L : CochainComplex C ℤ}
    (iZ : Z ≅ Z') (iK : K ≅ L) (p n : ℤ) (x : Hyper.hyperH Z K n)
    (hx : x ∈ Hyper.hodgeFiltration Z K p n) :
    hyperHCongr iZ iK n x ∈ Hyper.hodgeFiltration Z' L p n := by
  obtain ⟨y, hy⟩ := (Hyper.mem_hodgeFiltration_iff Z K p n x).mp hx
  have hfg : ιBrutalTruncGE K p ≫ iK.hom =
      (((ComplexShape.embeddingUpIntGE p).stupidTruncFunctor C).mapIso iK).hom ≫
        ιBrutalTruncGE L p :=
    (ιBrutalTruncGE_naturality iK.hom p).symm
  refine (Hyper.mem_hodgeFiltration_iff Z' L p n _).mpr
    ⟨hyperHCongr iZ
      (((ComplexShape.embeddingUpIntGE p).stupidTruncFunctor C).mapIso iK) n y,
      ?_⟩
  exact (hyperHCongr_naturality iZ
    (((ComplexShape.embeddingUpIntGE p).stupidTruncFunctor C).mapIso iK) iK
    (ιBrutalTruncGE K p) (ιBrutalTruncGE L p) hfg n y).symm.trans
    (congrArg (fun t => hyperHCongr iZ iK n t) hy)

end Congr

/-! ## 3. The P3 forward map is the shipped transport (receipt), and the
transport of truncated representatives -/

section EquivMapOf

universe w1 w2 v1 v2 u1 u2

variable {C1 : Type u1} [Category.{v1} C1] [Abelian C1] [HasDerivedCategory.{w1} C1]
variable {C2 : Type u2} [Category.{v2} C2] [Abelian C2] [HasDerivedCategory.{w2} C2]
variable (e : C1 ≌ C2) [e.functor.Additive]
  [PreservesFiniteLimits e.functor] [PreservesFiniteColimits e.functor]

set_option backward.isDefEq.respectTransparency false in
/-- Definitional receipt: the forward map of
`DeRhamSpaceAgree.hyperHEquiv` is character-for-character the shipped
transport `HyperPullback.hyperHMapOf` at the equivalence's functor. -/
theorem hyperHEquiv_apply_eq_hyperHMapOf (Z : C1) (K : CochainComplex C1 ℤ)
    (n : ℤ) (x : Hyper.hyperH Z K n) :
    hyperHEquiv e Z K n x = hyperHMapOf e.functor Z K n x := rfl

/-- **Transport of truncated representatives** along an equivalence of
abelian categories and endpoint isomorphisms: the image of a
`σ≥p`-representative under the shipped transport, the truncation
comparison and the conjugation.  The companion equation is
`spaceTruncTransport_ι`. -/
def spaceTruncTransport (Z : C1) (K : CochainComplex C1 ℤ)
    {Z' : C2} {L : CochainComplex C2 ℤ}
    (iZ : e.functor.obj Z ≅ Z')
    (iK : (e.functor.mapHomologicalComplex (ComplexShape.up ℤ)).obj K ≅ L)
    (p n : ℤ) (t : Hyper.hyperH Z (brutalTruncGE K p) n) :
    Hyper.hyperH Z' (brutalTruncGE L p) n :=
  hyperHCongr iZ
    (((ComplexShape.embeddingUpIntGE p).stupidTruncFunctor C2).mapIso iK) n
    (Hyper.hyperHMap (e.functor.obj Z) (mapBrutalTruncGE e.functor K p) n
      (hyperHMapOf e.functor Z (brutalTruncGE K p) n t))

/-- **The transported representative represents the transported class**:
if `t` maps to `x` under the inclusion of the truncation, then
`spaceTruncTransport t` maps to the conjugated transport of `x`. -/
theorem spaceTruncTransport_ι (Z : C1) (K : CochainComplex C1 ℤ)
    {Z' : C2} {L : CochainComplex C2 ℤ}
    (iZ : e.functor.obj Z ≅ Z')
    (iK : (e.functor.mapHomologicalComplex (ComplexShape.up ℤ)).obj K ≅ L)
    (p n : ℤ) (t : Hyper.hyperH Z (brutalTruncGE K p) n)
    (x : Hyper.hyperH Z K n)
    (ht : Hyper.hyperHMap Z (ιBrutalTruncGE K p) n t = x) :
    Hyper.hyperHMap Z' (ιBrutalTruncGE L p) n
        (spaceTruncTransport e Z K iZ iK p n t) =
      hyperHCongr iZ iK n (hyperHMapOf e.functor Z K n x) := by
  have hfg : ιBrutalTruncGE
        ((e.functor.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) p ≫
        iK.hom =
      (((ComplexShape.embeddingUpIntGE p).stupidTruncFunctor C2).mapIso
          iK).hom ≫
        ιBrutalTruncGE L p :=
    (ιBrutalTruncGE_naturality iK.hom p).symm
  refine Eq.trans
    ((hyperHCongr_naturality iZ
      (((ComplexShape.embeddingUpIntGE p).stupidTruncFunctor C2).mapIso iK)
      iK
      (ιBrutalTruncGE
        ((e.functor.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) p)
      (ιBrutalTruncGE L p) hfg n
      (Hyper.hyperHMap (e.functor.obj Z) (mapBrutalTruncGE e.functor K p) n
        (hyperHMapOf e.functor Z (brutalTruncGE K p) n t))).symm) ?_
  refine congrArg (fun q => hyperHCongr iZ iK n q) ?_
  refine Eq.trans (Hyper.hyperHMap_comp (e.functor.obj Z)
    (mapBrutalTruncGE e.functor K p)
    (ιBrutalTruncGE
      ((e.functor.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) p) n
    (hyperHMapOf e.functor Z (brutalTruncGE K p) n t)).symm ?_
  refine Eq.trans (congrArg
    (fun q => Hyper.hyperHMap (e.functor.obj Z) q n
      (hyperHMapOf e.functor Z (brutalTruncGE K p) n t))
    (mapBrutalTruncGE_ι e.functor K p)) ?_
  refine Eq.trans
    (hyperHMapOf_naturality e.functor Z (ιBrutalTruncGE K p) n t).symm ?_
  exact congrArg (fun q => hyperHMapOf e.functor Z K n q) ht

end EquivMapOf

/-! ## 4. The naive filtration transports along the P3 site agreement
(scheme-generic) -/

section SpaceTransport

universe v u

open HodgePilot.DeRhamSheaf

variable {R : Type v} [CommRing R] {X : Scheme.{u}} (φ : R →+* Γ(X, ⊤))

set_option backward.isDefEq.respectTransparency false in
/-- **The naive filtration transports along the P3 site agreement**
(scheme-generic, every base, every degree, every cut): the image under
`DeRhamSpaceAgree.hyperHdRSpaceEquiv` of a class in
`F^p ℍ^n_dR(X)` lies in the space-side naive filtration.  Assembled from
the shipped `HyperPullback.hyperHMapOf_hodgeFiltration_le` and
`hodgeFiltration_congr` above; both sides are the *naive*
(brutal-truncation) filtration, and no Hodge-theoretic content is
claimed. -/
theorem hyperHdRSpaceEquiv_mem_spaceFiltration (p n : ℤ)
    (x : hyperHdR φ n) (hx : x ∈ hodgeFiltrationDR φ p n) :
    hyperHdRSpaceEquiv φ n x ∈
      sheafHodgeFiltration (Opens.grothendieckTopology (X : TopCat))
        (zConstSheaf _) (Hyper.reindexZ (deRhamSheafComplexSpaceN φ)) p n := by
  letI := HasDerivedCategory.standard
    (Sheaf (Scheme.AffineZariskiSite.grothendieckTopology X) AddCommGrpCat.{u})
  letI := HasDerivedCategory.standard
    (Sheaf (Opens.grothendieckTopology (X : TopCat)) AddCommGrpCat.{u})
  haveI : PreservesFiniteLimits (siteToSpaceEquiv X).functor :=
    PreservesLimitsOfSize.preservesFiniteLimits.{0, 0} _
  haveI : PreservesFiniteColimits (siteToSpaceEquiv X).functor :=
    PreservesColimitsOfSize.preservesFiniteColimits.{0, 0} _
  have h1 : hyperHMapOf (siteToSpaceEquiv X).functor
      (Hyper.zConstSheaf (Scheme.AffineZariskiSite.grothendieckTopology X))
      (deRhamSheafComplex φ) n x ∈
      Hyper.hodgeFiltration
        ((siteToSpaceEquiv X).functor.obj
          (Hyper.zConstSheaf (Scheme.AffineZariskiSite.grothendieckTopology X)))
        (((siteToSpaceEquiv X).functor.mapHomologicalComplex
          (ComplexShape.up ℤ)).obj (deRhamSheafComplex φ)) p n :=
    hyperHMapOf_hodgeFiltration_le (siteToSpaceEquiv X).functor
      (Hyper.zConstSheaf (Scheme.AffineZariskiSite.grothendieckTopology X))
      (deRhamSheafComplex φ) p n
      (AddSubgroup.mem_map_of_mem _ hx)
  exact hodgeFiltration_congr (zConstSheafSpaceIso X)
    (mapReindexZIso (siteToSpaceEquiv X).functor (deRhamSheafComplexN φ))
    p n _ h1

end SpaceTransport

section SpaceTransportC

open HodgePilot.DeRhamSheaf HodgePilot.DeRhamPresheaf

variable {X : Scheme.{0}} (g : X ⟶ Spec (CommRingCat.of ℂ))

set_option backward.isDefEq.respectTransparency false in
/-- The ℂ-structure-morphism instantiation: the P3 transport carries
`F^p ℍ^n_dR` into `HodgePredicate.dRSpaceFiltrationC` — the exact
filtration consumed by the Hodge-class predicate.  Scheme-generic; the
projective-line receipt below is an instantiation. -/
theorem hyperHdRSpaceEquiv_mem_dRSpaceFiltrationC (p n : ℤ)
    (x : hyperHdR (cRingHom g) n)
    (hx : x ∈ hodgeFiltrationDR (cRingHom g) p n) :
    hyperHdRSpaceEquiv (cRingHom g) n x ∈ dRSpaceFiltrationC g p n :=
  hyperHdRSpaceEquiv_mem_spaceFiltration (cRingHom g) p n x hx

end SpaceTransportC

/-! ## 5. Receipt 1 — `DinfSpaceFiltration`, proved (and witnessed) -/

section Receipt1

open HodgePilot.DeRhamSheaf HodgePilot.DeRhamPresheaf
open HodgePilot.ProjectiveLine HodgePilot.ProjectiveLineDetection

set_option backward.isDefEq.respectTransparency false in
/-- **Receipt 1, LANDED: the filtration-transport receipt of the
acceptance rung holds.**  The space-side presentation
`PredicateAcceptance.dinfCycleClassSpace` of wave 1's divisor-level cycle
class lies in the space-side naive (brutal-truncation) filtration cut at
`1`, in degree `2` — wave 1's by-construction membership
`dinfCycleClass_mem`, transported along the proven P3 site agreement by
the scheme-generic theorem above.  The filtration is the *naive*
filtration; membership does **not** assert that the class is nonzero, and
no Hodge-theoretic content is claimed.  Nothing here makes the Hodge
conjecture statable. -/
theorem dinfSpaceFiltration : PredicateAcceptance.DinfSpaceFiltration :=
  hyperHdRSpaceEquiv_mem_dRSpaceFiltrationC ProjectiveLine.structMor 1 2
    (dinfCycleClass : hyperHdR (cRingHom ProjectiveLine.structMor) 2)
    dinfCycleClass_mem

set_option backward.isDefEq.respectTransparency false in
/-- **The explicit space-side `σ≥1`-representative of
`dinfCycleClassSpace`**: the transport of
`ProjectiveLineDetection.dinfCycleClassTrunc` (wave 1's canonical
`σ≥1`-level representative, the `chernOneTrunc`-value at the connecting
image of the divisor datum) along the P3 site agreement, at the truncated
level.  **Not claimed to be nonzero.** -/
def dinfCycleClassSpaceTrunc :
    sheafHyperH (Opens.grothendieckTopology (p1 : TopCat))
      (zConstSheaf _)
      (brutalTruncGE (Hyper.reindexZ
        (deRhamSheafComplexSpaceN (cRingHom ProjectiveLine.structMor))) 1) 2 :=
  letI := HasDerivedCategory.standard
    (Sheaf (Scheme.AffineZariskiSite.grothendieckTopology p1) AddCommGrpCat.{0})
  letI := HasDerivedCategory.standard
    (Sheaf (Opens.grothendieckTopology (p1 : TopCat)) AddCommGrpCat.{0})
  haveI : PreservesFiniteLimits (siteToSpaceEquiv p1).functor :=
    PreservesLimitsOfSize.preservesFiniteLimits.{0, 0} _
  haveI : PreservesFiniteColimits (siteToSpaceEquiv p1).functor :=
    PreservesColimitsOfSize.preservesFiniteColimits.{0, 0} _
  spaceTruncTransport (siteToSpaceEquiv p1)
    (Hyper.zConstSheaf (Scheme.AffineZariskiSite.grothendieckTopology p1))
    (deRhamSheafComplex (cRingHom ProjectiveLine.structMor))
    (zConstSheafSpaceIso p1)
    (mapReindexZIso (siteToSpaceEquiv p1).functor
      (deRhamSheafComplexN (cRingHom ProjectiveLine.structMor)))
    1 2 dinfCycleClassTrunc

set_option backward.isDefEq.respectTransparency false in
/-- **The representative receipt**: the image of
`dinfCycleClassSpaceTrunc` under the inclusion of the truncation is
exactly `PredicateAcceptance.dinfCycleClassSpace` — the transported
membership of receipt 1, with the witness exhibited (the transport of
`ProjectiveLineDetection.dinfCycleClassTrunc_ι`). -/
theorem dinfCycleClassSpaceTrunc_ι :
    sheafHyperHMap (Opens.grothendieckTopology (p1 : TopCat))
        (zConstSheaf _)
        (ιBrutalTruncGE (Hyper.reindexZ
          (deRhamSheafComplexSpaceN (cRingHom ProjectiveLine.structMor))) 1) 2
        dinfCycleClassSpaceTrunc =
      PredicateAcceptance.dinfCycleClassSpace := by
  letI := HasDerivedCategory.standard
    (Sheaf (Scheme.AffineZariskiSite.grothendieckTopology p1) AddCommGrpCat.{0})
  letI := HasDerivedCategory.standard
    (Sheaf (Opens.grothendieckTopology (p1 : TopCat)) AddCommGrpCat.{0})
  haveI : PreservesFiniteLimits (siteToSpaceEquiv p1).functor :=
    PreservesLimitsOfSize.preservesFiniteLimits.{0, 0} _
  haveI : PreservesFiniteColimits (siteToSpaceEquiv p1).functor :=
    PreservesColimitsOfSize.preservesFiniteColimits.{0, 0} _
  exact spaceTruncTransport_ι (siteToSpaceEquiv p1)
    (Hyper.zConstSheaf (Scheme.AffineZariskiSite.grothendieckTopology p1))
    (deRhamSheafComplex (cRingHom ProjectiveLine.structMor))
    (zConstSheafSpaceIso p1)
    (mapReindexZIso (siteToSpaceEquiv p1).functor
      (deRhamSheafComplexN (cRingHom ProjectiveLine.structMor)))
    1 2 dinfCycleClassTrunc
    (dinfCycleClass : hyperHdR (cRingHom ProjectiveLine.structMor) 2)
    dinfCycleClassTrunc_ι

/-- Receipt 1 with the witness exhibited: the same membership as
`dinfSpaceFiltration`, proved by exhibiting the explicit transported
`σ≥1`-representative. -/
theorem dinfSpaceFiltration_witnessed : PredicateAcceptance.DinfSpaceFiltration :=
  AddMonoidHom.mem_range.mpr ⟨dinfCycleClassSpaceTrunc, dinfCycleClassSpaceTrunc_ι⟩

end Receipt1

/-! ## 6. Receipt 2 — the junction evaluation, reduced to the truncated
representative and PARKED

The named residual is `PredicateAcceptance.DinfJunctionEvaluation`,
verbatim.  What is proved here: the junction value at
`dinfCycleClassSpace` is the junction of the truncation-inclusion
composite at the explicit representative — the future evaluation starts
at `dinfCycleClassSpaceTrunc`, where the source complex is concentrated
in the `Ω¹`-degree (`ProjectiveLineDetection.isZero_truncOne_X`) and the
representative is the site-moved `dlog`-image of wave 2's literal
`dinfClass` (`ProjectiveLineDetection.truncationBridge_dinfCycleClassTrunc`,
along the affine-site bridge).  No junction value in the analytic carrier
is computed here. -/

section Receipt2

open HodgePilot.DeRhamSheaf HodgePilot.DeRhamPresheaf HodgePilot.Junction
open HodgePilot.Analytic HodgePilot.AnalyticFormsCharts
open HodgePilot.HodgeFlagAffine
open HodgePilot.HodgeFlagProper HodgePilot.ProjectiveLine

set_option backward.isDefEq.respectTransparency false in
/-- **The junction value factors through the truncation at the explicit
representative**: the value of the de Rham junction (at the constructed
forms input, degree `2`) on `dinfCycleClassSpace` equals the junction of
the truncation-inclusion composite evaluated at
`dinfCycleClassSpaceTrunc`.  This is bookkeeping (`hyperHMap`
functoriality), not an evaluation: no junction value in the analytic
carrier is computed, and the named receipt
`PredicateAcceptance.DinfJunctionEvaluation` is untouched. -/
theorem deRhamJunction_dinfCycleClassSpace_factors :
    deRhamJunction (cRingHom ProjectiveLine.structMor)
        (sPointsToZariski ProjectiveLine.structMor)
        (analyticDeRhamComplexChartsZ ProjectiveLine.structMor 1)
        (formsInputProper ProjectiveLine.structMor 1) 2
        PredicateAcceptance.dinfCycleClassSpace =
      junctionHyperH (sPointsToZariski ProjectiveLine.structMor)
        (brutalTruncGE (Hyper.reindexZ
          (deRhamSheafComplexSpaceN (cRingHom ProjectiveLine.structMor))) 1)
        (analyticDeRhamComplexChartsZ ProjectiveLine.structMor 1)
        (ιBrutalTruncGE (Hyper.reindexZ
            (deRhamSheafComplexSpaceN (cRingHom ProjectiveLine.structMor))) 1 ≫
          formsInputProper ProjectiveLine.structMor 1) 2
        dinfCycleClassSpaceTrunc := by
  letI := HasDerivedCategory.standard
    (Sheaf (Opens.grothendieckTopology (p1 : TopCat)) AddCommGrpCat.{0})
  rw [← dinfCycleClassSpaceTrunc_ι]
  rw [junctionHyperH_apply]
  rw [Hyper.hyperHMap_comp]
  rfl

end Receipt2

/-! ## 7. The sharpened conditional: acceptance from ONE named receipt -/

section Acceptance

open HodgePilot.HodgeFlagProper HodgePilot.ProjectiveLine

/-- **The acceptance rung, conditional on a single named receipt**: given
the junction-evaluation receipt
(`PredicateAcceptance.DinfJunctionEvaluation` — the exact residual
spelling, stated verbatim in `HodgePilot.PredicateAcceptance`), the
Hodge-class predicate at smooth-proper scope — every input constructed,
the analytic input certified, the binder pair synthesized with no
hypothesized binder — **accepts the Betti edge class at `p = 1` on the
projective line**.  The filtration-transport receipt is discharged by
`dinfSpaceFiltration` above.

It does NOT assert the junction-evaluation receipt; it does NOT assert
that the accepted class is nonzero — nonvanishing of `bettiEdgeClass` is
the separate named gap `PredicateAcceptance.BettiEdgeNonvanishing`
(stated, never proved, never assumed, never used); the constant-sheaf
carrier is never called singular cohomology; no comparison theorem is
stated, implied, or approached; and nothing here makes the Hodge
conjecture statable.

**Legacy v1 (untwisted)** — per the 2026-07-15 Tate-twist rebase (outside
review #8), the official-convention twin is
`HodgePilot.TwistedPredicate.isHodgeClassProperTwisted_bettiEdge_of_official`;
this untwisted acceptance is kept verbatim as the historical variant. -/
theorem isHodgeClassProper_bettiEdge_of_junctionEvaluation
    (heval : PredicateAcceptance.DinfJunctionEvaluation) :
    IsHodgeClassProper ProjectiveLine.structMor 1 1
      PredicateAcceptance.bettiEdgeClass :=
  PredicateAcceptance.isHodgeClassProper_bettiEdge_of_receipts
    dinfSpaceFiltration heval

end Acceptance

end AcceptanceReceipts

end HodgePilot

end
