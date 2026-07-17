import HodgePilot.HodgeFlagAffine
import HodgePilot.ChartsResolution

/-! # The certified smooth-affine flag: the Hodge-class predicate with the
# analytic input proven to be a resolution at this scope

Statement-assembly stage SA.S7 — the marriage of wave 11's pincer.
`HodgePilot.HodgeFlagAffine` shipped the Hodge-class predicate at
smooth-affine scope (`IsHodgeClassAffine`) with every object and every map
in the membership constructed, but with the augmentation
`e = AnalyticFormsCharts.augmentSingleCharts` consumed as a **plain chain
map** — its declared rung: *inputs constructed, `e` uncertified at this
scope*.  `HodgePilot.ChartsResolution` shipped, in the same wave, exactly
the missing certificate: `quasiIso_augmentSingleCharts` — for a ℂ-scheme
whose structure morphism is smooth of relative dimension `d`, the constant
sheaf `ℂ` on the analytic point-space `SPoints sX` is resolved by the
chartwise analytic de Rham complex (the augmentation is a
quasi-isomorphism at that scope, and no broader) — together with its
packaged consequences `chartsResolutionInput` (the certified e-input) and
`analyticDeRhamChartsEquiv` (sheaf cohomology of `ℂ` on `SPoints sX` is
computed by the hypercohomology of the chartwise complex).  This file
marries the two: **the Hodge-class predicate at smooth-affine scope with
the analytic side certified**.

## Main definitions

* `uLegSpace_augmentSingleCharts` — **the certified-leg identity**: at the
  constructed inputs of `IsHodgeClassAffine`, the Betti-side leg
  `HodgePredicate.uLegSpace` *is* the coefficient change `ℚ → ℂ`
  (`Betti.toComplexCoeffs`) followed by the **proven additive
  equivalence** `ChartsResolution.analyticDeRhamChartsEquiv`
  (definitional; the equivalence's construction consumes
  `ChartsResolution.quasiIso_augmentSingleCharts`);
* `IsHodgeClassAffineCertified` — **the certified flag** (deliverable C1):
  the Hodge-class predicate at smooth-affine scope, with the membership
  spelled through the certified equivalence — every object and every map
  constructed, and the analytic input `e` proven to be a resolution at
  this scope;
* `isHodgeClassAffineCertified_iff_isHodgeClassAffine` — **the
  marriage**: the certified flag is exactly wave 11's
  `HodgeFlagAffine.IsHodgeClassAffine`, so that flag is retroactively
  certified at its own scope;
* `junctionChartsToBetti` / `junctionChartsToBettiFromSite` — **the
  junction continued to constant-sheaf cohomology** (deliverable C2):
  the composite additive maps
  `ℍ^m_dR-space(X) →+ H^m(SPoints sX, ℂ)` and
  `ℍ^m_dR(X) →+ H^m(SPoints sX, ℂ)` — `HodgeFlagAffine.junctionCharts`
  (on the constructed forms input) continued through the **inverse of
  the certified identification** on the analytic side, with the
  round-trip receipt `analyticDeRhamChartsEquiv_junctionChartsToBetti`;
  **no claim is made that either composite is an isomorphism** — that is
  exactly P2;
* `isHodgeClassAffineCertified_iff_mem_junctionChartsToBetti` — the
  certified flag read on the continued junction: membership of the
  ℚ→ℂ-image of the class in the image of `F^p` under
  `junctionChartsToBetti`;
* `hodgeShapeAffineCertifiedOfInput` — **the conjecture shape at the
  certified rung** (deliverable C3), over a cycle-class input `cyc` (a
  free parameter, never an existence-`Prop`), in the denominator-cleared
  ℚ-span form, with the identification
  `hodgeShapeAffineCertifiedOfInput_iff_hodgeShapeAffineOfInput`;
* `IsHodgeClassProperCertified` / `hodgeShapeProperCertifiedOfInput` —
  **the proper-`X` certified shapes** (deliverable C4): the shapes of
  `HodgePredicate.IsHodgeClassOfInputsProper` /
  `hodgeShapeOfInputsProper` with the analytic side instantiated at the
  constructed-and-certified data (`T := SPoints g`,
  `π := sPointsToZariski g`, `K := analyticDeRhamComplexChartsZ`,
  `e := augmentSingleCharts`, certified) — the forms input `u` remains a
  **hypothesis** at proper scope (it is constructed only at affine scope,
  `HodgeFlagAffine.formsInputCharts`); nothing asserts such a `u` exists
  for any proper `X`.

## The rung (what this file is entitled to claim, in full)

This is rung 3 of the statement-assembly ladder: *the common-target
Hodge-class predicate at smooth-affine scope — for an affine ℂ-scheme `X`
whose structure morphism is smooth of relative dimension `d` — with every
object and every map in the membership constructed, and with the analytic
side certified: the analytic input `e = augmentSingleCharts` is **proven**
to be a resolution at this scope
(`ChartsResolution.quasiIso_augmentSingleCharts` — the constant sheaf `ℂ`
on `SPoints sX` is resolved by the chartwise analytic de Rham complex, for
`sX` smooth of relative dimension `d`, and at no broader scope), so the
Betti-side leg factors as the coefficient change `ℚ → ℂ` followed by a
proven additive equivalence.*  What is **not** proved, and is claimed
nowhere: that the junction composite — or any constructed map out of the
algebraic de Rham side — is an isomorphism (P2 of
`HodgePilot.HodgePredicate`, the comparison statement; the only
equivalences used here are `ChartsResolution.analyticDeRhamChartsEquiv`
and `DeRhamSpaceAgree.hyperHdRSpaceEquiv`, both between sheaf-theoretic
carriers on a single side of the junction), the `(p,p)`-decomposition
package (P6 and P7 of `HodgePilot.HodgePredicate` — needed only for the
decomposition-form reading, not for the filtration form), and the
canonicity reading of the constructed inputs.  The relation of
`IsHodgeClassAffineCertified` to the classical rational-`F^p` condition
on weight-`2p` classes — the *filtration form*, which on algebraic
de Rham cohomology is the brutal-truncation image by definition
(Grothendieck 1966; Deligne LNM 900 §1) — is exactly as strong as **P2
plus the canonicity of the constructed inputs**, and no stronger; its
further reading as the Clay-text `(p,p)`-*decomposition* condition is
additionally exactly as strong as **P6 and P7**, and no stronger.  Unlike at the previous rung, the smoothness hypothesis is
load-bearing here: it is consumed by the certification.  Nothing here
makes the Hodge conjecture statable.

## Claim discipline

Every map below is a constructed morphism or a constructed additive map;
**no map out of the algebraic de Rham side is claimed to be an
isomorphism**, and no comparison theorem is proved or claimed; the
comparison map is constructed, not claimed to be an isomorphism.
"Resolution" is claimed at exactly the proven scope of
`HodgePilot.ChartsResolution` (the augmentation over `SPoints sX` of a
smooth ℂ-scheme) and cited by theorem name wherever used.  *Betti* is, as
everywhere in this project, a gloss for sheaf cohomology of a constant
sheaf, never singular cohomology (the singular reading additionally
requires P4, which is untouched here).  The proper-`X` shapes hypothesize
their forms input `u`; nothing asserts it exists for any proper `X`.
Nothing here makes the Hodge conjecture statable.

## Credits

The two married pieces are wave 11's `HodgePilot.HodgeFlagAffine` (the
smooth-affine flag on the constructed forms input; chart realizations on
`HodgePilot.ChartsGlue` / `HodgePilot.ChartsSmoothAffine` /
`HodgePilot.AnalyticFormsCharts`) and `HodgePilot.ChartsResolution` (the
certification, transporting the model-space resolution of
`HodgePilot.PolydiscResolution` through the glued charts on Joël Riou's
points-of-sites machinery); the predicate and shape templates are
`HodgePilot.HodgePredicate`; the junction template is
`HodgePilot.Junction` on Riou's derived-category infrastructure; the
site-to-space agreement is `HodgePilot.DeRhamSpaceAgree`.
-/

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 1000000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry

noncomputable section

namespace HodgePilot.HodgeFlagCertified

open HodgePilot HodgePilot.Hyper HodgePilot.Betti HodgePilot.StalkDetect
open HodgePilot.Junction HodgePilot.HodgePredicate HodgePilot.Analytic
open HodgePilot.DeRhamPresheaf HodgePilot.DeRhamSheaf
open HodgePilot.AnalyticFormsCharts HodgePilot.ChartsResolution
open HodgePilot.HodgeFlagAffine

/-! ## 1. The certified Betti-side leg -/

section CertifiedLeg

variable {X : Scheme} (sX : X ⟶ Spec (CommRingCat.of ℂ)) (d : ℕ)

/-- **The certified-leg identity**: at the constructed inputs of
`HodgeFlagAffine.IsHodgeClassAffine` — the chartwise analytic complex
`K := AnalyticFormsCharts.analyticDeRhamComplexChartsZ` and the
augmentation `e := AnalyticFormsCharts.augmentSingleCharts` — the
Betti-side leg `HodgePredicate.uLegSpace` **is** the coefficient change
`ℚ → ℂ` (`Betti.toComplexCoeffs`) followed by the proven additive
equivalence `ChartsResolution.analyticDeRhamChartsEquiv` (definitional:
both sides are hypercohomology transport along `e` after the
`Sheaf.H`-to-hypercohomology bridge).  This is the certification consumed:
the equivalence exists because `e` is a quasi-isomorphism at this scope
(`ChartsResolution.quasiIso_augmentSingleCharts`), so on the analytic side
of the junction the leg is invertible.  **No claim about any map out of
the algebraic de Rham side is made or implied** — in particular nothing
here bears on P2. -/
theorem uLegSpace_augmentSingleCharts [SmoothOfRelativeDimension d sX] (m : ℕ)
    (c : bettiQ (TopCat.of (SPoints sX)) m) :
    uLegSpace (TopCat.of (SPoints sX)) (analyticDeRhamComplexChartsZ sX d)
        (augmentSingleCharts sX d) m c =
      analyticDeRhamChartsEquiv sX d m
        (toComplexCoeffs (TopCat.of (SPoints sX)) m c) :=
  rfl

end CertifiedLeg

/-! ## 2. The certified flag (deliverable C1) -/

section CertifiedFlag

variable {X : Scheme} (sX : X ⟶ Spec (CommRingCat.of ℂ)) (d : ℕ)

/-- **The Hodge-class predicate at smooth-affine scope, with the analytic
input certified** — rung 3 of the statement-assembly ladder: for an affine
ℂ-scheme `X` whose structure morphism is smooth of relative dimension `d`,
a rational class `c : H^{2p}(X_an, ℚ)` (sheaf-Betti carrier on the
analytic point-space) satisfies `IsHodgeClassAffineCertified sX d p c` iff
the image of `c` under the coefficient change `ℚ → ℂ` followed by the
**proven additive equivalence**
`ChartsResolution.analyticDeRhamChartsEquiv` — the certified
identification `H^{2p}(SPoints sX, ℂ) ≃+ ℍ^{2p}(SPoints sX, Ω^•_an-charts)`
— lies in the image, under the junction at the **constructed** forms input
(`HodgeFlagAffine.junctionCharts`, on `formsInputCharts`), of the
space-side naive (brutal-truncation) filtration
`HodgePredicate.dRSpaceFiltrationC` cut at `(p : ℤ)`, in cohomological
degree `((2 * p : ℕ) : ℤ)`.

**Every object and every map in the membership is constructed, and the
analytic input `e` is proven to be a resolution at this scope**
(`ChartsResolution.quasiIso_augmentSingleCharts`: the constant sheaf `ℂ`
on `SPoints sX` is resolved by the chartwise analytic de Rham complex, for
`sX` smooth of relative dimension `d` — the exactly-proven scope, cited at
that scope and no broader).  By `uLegSpace_augmentSingleCharts` this
membership is definitionally that of
`HodgeFlagAffine.IsHodgeClassAffine`, whose rung was *inputs constructed,
`e` uncertified* — the identification is
`isHodgeClassAffineCertified_iff_isHodgeClassAffine`.  Unlike at that
rung, the smoothness hypothesis is load-bearing here: the certified
equivalence consumes it.

What remains for the classical filtration-form reading is exactly **P2
plus canonicity**: this definition is **not** the classical Hodge
condition as stated, and its relation to the classical rational-`F^p`
condition on weight-`2p` classes — the *filtration form*, which on
algebraic de Rham cohomology is the brutal-truncation image by
definition (Grothendieck 1966; Deligne LNM 900 §1) — is exactly as
strong as the named unproved `Prop` P2 of `HodgePilot.HodgePredicate`
(the comparison statement — **no claim is made that the junction
composite, or any map out of the algebraic de Rham side, is an
isomorphism**; P3 is proved in `HodgePilot.DeRhamSpaceAgree` and P1's
role at this scope is discharged by the certification above) plus the
canonicity of the constructed inputs, and no stronger; its further
reading as the Clay-text `(p,p)`-*decomposition* condition is
additionally exactly as strong as **P6 and P7**, and no stronger.  Nothing here makes
the Hodge conjecture statable. -/
def IsHodgeClassAffineCertified [IsAffine X] [SmoothOfRelativeDimension d sX]
    (p : ℕ) (c : bettiQ (TopCat.of (SPoints sX)) (2 * p)) : Prop :=
  analyticDeRhamChartsEquiv sX d (2 * p)
      (toComplexCoeffs (TopCat.of (SPoints sX)) (2 * p) c) ∈
    (dRSpaceFiltrationC sX (p : ℤ) ((2 * p : ℕ) : ℤ)).map
      (junctionCharts sX d ((2 * p : ℕ) : ℤ))

/-- Definitional receipt: `IsHodgeClassAffineCertified` is literally the
stated membership — the certified-equivalence image of the ℚ→ℂ image of
`c` lies in the image of the naive filtration under the junction on the
constructed forms input. -/
theorem isHodgeClassAffineCertified_def [IsAffine X]
    [SmoothOfRelativeDimension d sX] (p : ℕ)
    (c : bettiQ (TopCat.of (SPoints sX)) (2 * p)) :
    IsHodgeClassAffineCertified sX d p c ↔
      analyticDeRhamChartsEquiv sX d (2 * p)
          (toComplexCoeffs (TopCat.of (SPoints sX)) (2 * p) c) ∈
        (dRSpaceFiltrationC sX (p : ℤ) ((2 * p : ℕ) : ℤ)).map
          (junctionCharts sX d ((2 * p : ℕ) : ℤ)) :=
  Iff.rfl

/-- **The marriage of the wave-11 pincer**: the certified flag is exactly
the smooth-affine flag of `HodgePilot.HodgeFlagAffine` — the two
predicates agree (definitionally, along the certified-leg identity
`uLegSpace_augmentSingleCharts`).  `IsHodgeClassAffine` consumed
`e = augmentSingleCharts` as a plain chain map and declared its rung
*inputs constructed, `e` uncertified at this scope*; this identification
upgrades that rung in place: the analytic input of the smooth-affine flag
**is** a resolution at this scope
(`ChartsResolution.quasiIso_augmentSingleCharts`).  What remains for the
classical filtration-form reading of either predicate is exactly P2 plus
the canonicity of the constructed inputs (the `(p,p)`-decomposition
reading additionally costs exactly P6 and P7); **no claim is made that
any junction composite is an isomorphism**.  Nothing here makes the Hodge conjecture statable. -/
theorem isHodgeClassAffineCertified_iff_isHodgeClassAffine [IsAffine X]
    [SmoothOfRelativeDimension d sX] (p : ℕ)
    (c : bettiQ (TopCat.of (SPoints sX)) (2 * p)) :
    IsHodgeClassAffineCertified sX d p c ↔ IsHodgeClassAffine sX d p c :=
  Iff.rfl

end CertifiedFlag

/-! ## 3. The junction continued to constant-sheaf cohomology
(deliverable C2) -/

section JunctionToBetti

variable {X : Scheme} (sX : X ⟶ Spec (CommRingCat.of ℂ)) (d : ℕ)

/-- **The junction continued to constant-sheaf cohomology at smooth-affine
scope, through the certification**: the composite additive map
`ℍ^m_dR-space(X) →+ H^m(SPoints sX, ℂ)` — the junction on the constructed
forms input (`HodgeFlagAffine.junctionCharts`) followed by the **inverse
of the certified identification**
`ChartsResolution.analyticDeRhamChartsEquiv` (which exists because the
augmentation is a quasi-isomorphism at this scope,
`ChartsResolution.quasiIso_augmentSingleCharts`).  "Betti" names sheaf
cohomology of the constant abelian sheaf of `HodgePilot.Betti` — *not*
singular cohomology.  A constructed additive map; **no claim is made that
the composite is an isomorphism** — that is exactly P2 — and no comparison
theorem is stated or implied. -/
def junctionChartsToBetti [IsAffine X] [SmoothOfRelativeDimension d sX]
    (m : ℕ) :
    DeRhamSheaf.hyperHdRSpace (cRingHom sX) (m : ℤ) →+
      bettiC (TopCat.of (SPoints sX)) m :=
  ((analyticDeRhamChartsEquiv sX d m).symm.toAddMonoidHom).comp
    (junctionCharts sX d (m : ℤ))

/-- Definitional receipt: the continued junction is the certified
identification's inverse applied after the junction. -/
theorem junctionChartsToBetti_apply [IsAffine X]
    [SmoothOfRelativeDimension d sX] (m : ℕ)
    (x : DeRhamSheaf.hyperHdRSpace (cRingHom sX) (m : ℤ)) :
    junctionChartsToBetti sX d m x =
      (analyticDeRhamChartsEquiv sX d m).symm (junctionCharts sX d (m : ℤ) x) :=
  rfl

/-- **The round trip**: composing the continued junction with the
certified identification recovers the wave-11 junction on the chartwise
analytic target — the certified identification changes the target
presentation and nothing else.  (An identity between the two constructed
transports; **no iso-ness of either junction is claimed or implied**.) -/
theorem analyticDeRhamChartsEquiv_junctionChartsToBetti [IsAffine X]
    [SmoothOfRelativeDimension d sX] (m : ℕ)
    (x : DeRhamSheaf.hyperHdRSpace (cRingHom sX) (m : ℤ)) :
    analyticDeRhamChartsEquiv sX d m (junctionChartsToBetti sX d m x) =
      junctionCharts sX d (m : ℤ) x :=
  (analyticDeRhamChartsEquiv sX d m).apply_symm_apply _

/-- The junction continued to constant-sheaf cohomology, from **the
site-level de Rham hypercohomology** (THE de Rham cohomology of this
development, `DeRhamSheaf.hyperHdR`): the composite additive map
`ℍ^m_dR(X) →+ H^m(SPoints sX, ℂ)` of `junctionChartsToBetti` with the
site-to-space agreement equivalence of `HodgePilot.DeRhamSpaceAgree` (P3,
retired there).  A constructed additive map; **no claim is made that it is
an isomorphism**, and no comparison theorem is stated or implied. -/
def junctionChartsToBettiFromSite [IsAffine X]
    [SmoothOfRelativeDimension d sX] (m : ℕ) :
    DeRhamSheaf.hyperHdR (cRingHom sX) (m : ℤ) →+
      bettiC (TopCat.of (SPoints sX)) m :=
  (junctionChartsToBetti sX d m).comp
    (DeRhamSpaceAgree.hyperHdRSpaceEquiv (cRingHom sX) (m : ℤ)).toAddMonoidHom

/-- **The certified flag read on the continued junction**: `c` is a
certified Hodge class iff its ℚ→ℂ image lies in the image of the naive
filtration under `junctionChartsToBetti` — the membership test transported
to the constant-sheaf carrier along the certified identification.
(Membership transport along a proven additive equivalence; **no iso-ness
of any junction composite is claimed** — that is exactly P2.) -/
theorem isHodgeClassAffineCertified_iff_mem_junctionChartsToBetti
    [IsAffine X] [SmoothOfRelativeDimension d sX] (p : ℕ)
    (c : bettiQ (TopCat.of (SPoints sX)) (2 * p)) :
    IsHodgeClassAffineCertified sX d p c ↔
      toComplexCoeffs (TopCat.of (SPoints sX)) (2 * p) c ∈
        (dRSpaceFiltrationC sX (p : ℤ) ((2 * p : ℕ) : ℤ)).map
          (junctionChartsToBetti sX d (2 * p)) := by
  rw [show junctionChartsToBetti sX d (2 * p) =
      ((analyticDeRhamChartsEquiv sX d (2 * p)).symm.toAddMonoidHom).comp
        (junctionCharts sX d ((2 * p : ℕ) : ℤ)) from rfl,
    ← AddSubgroup.map_map, AddSubgroup.mem_map_equiv, AddEquiv.symm_symm]
  exact Iff.rfl

end JunctionToBetti

/-! ## 4. The conjecture shape at the certified rung (deliverable C3) -/

section CertifiedShape

variable {X : Scheme} (sX : X ⟶ Spec (CommRingCat.of ℂ)) (d : ℕ)

/-- **The conjecture shape at smooth-affine scope, at the certified rung,
over a cycle-class input** — *this definition is parameterized over the
cycle-class input `cyc` and is NOT the Hodge conjecture; no instantiation
of it is claimed to exist.*

Given a *cycle-class input* `cyc : CH^p(X) →+ H^{2p}(X_an, ℚ)` (a free
parameter, deliberately never an existence-`Prop`, and **not**
`HodgePilot.Scheme.cycleClass` — see `HodgePilot.HodgePredicate`), the
shape asserts that every class accepted by `IsHodgeClassAffineCertified`
is, after clearing denominators, in the image of `cyc`: the
**denominator-cleared ℚ-span** form `∃ m ≠ 0, ∃ z, m • c = cyc z`.  The
span clause must never be "simplified" to `∃ z, c = cyc z` — on these
additive-only carriers that would render the *integral* analogue of the
classical statement, which is classically false (Atiyah–Hirzebruch; see
the quantifier discipline of `HodgePilot.HodgePredicate`; the
proven-equivalent ℚ-span reading on the ℚ-module structure is
`HodgePilot.BettiQModule`).  The Noetherian hypothesis of the Chow carrier
is carried explicitly, as in `HodgePilot.HodgeFlagAffine`.  This is
`HodgeFlagAffine.hodgeShapeAffineOfInput` verbatim with the certified
flag in the antecedent slot
(`hodgeShapeAffineCertifiedOfInput_iff_hodgeShapeAffineOfInput`); what
remains for the classical filtration-form reading is exactly P2 plus
canonicity (the decomposition reading additionally costs P6 and P7).
Nothing
here makes the Hodge conjecture statable. -/
def hodgeShapeAffineCertifiedOfInput [IsAffine X]
    [SmoothOfRelativeDimension d sX] [AlgebraicGeometry.IsNoetherian X]
    (p : ℕ)
    (cyc : Scheme.ChowGroup X (p : ℕ∞) →+
      bettiQ (TopCat.of (SPoints sX)) (2 * p)) : Prop :=
  ∀ c : bettiQ (TopCat.of (SPoints sX)) (2 * p),
    IsHodgeClassAffineCertified sX d p c →
      ∃ (m : ℤ) (z : Scheme.ChowGroup X (p : ℕ∞)), m ≠ 0 ∧ m • c = cyc z

/-- The conjecture shape at the certified rung is the wave-11 conjecture
shape (definitionally, through the marriage
`isHodgeClassAffineCertified_iff_isHodgeClassAffine`): certifying the
analytic input does not move the shape — it upgrades what the shape's
antecedent is entitled to say about its own inputs. -/
theorem hodgeShapeAffineCertifiedOfInput_iff_hodgeShapeAffineOfInput
    [IsAffine X] [SmoothOfRelativeDimension d sX]
    [AlgebraicGeometry.IsNoetherian X] (p : ℕ)
    (cyc : Scheme.ChowGroup X (p : ℕ∞) →+
      bettiQ (TopCat.of (SPoints sX)) (2 * p)) :
    hodgeShapeAffineCertifiedOfInput sX d p cyc ↔
      hodgeShapeAffineOfInput sX d p cyc :=
  Iff.rfl

end CertifiedShape

/-! ## 5. The proper-`X` certified shapes (deliverable C4)

The shapes of `HodgePilot.HodgePredicate` §4 with the analytic side
instantiated at the constructed-and-certified data: `T := SPoints g`,
`π := sPointsToZariski g`, `K := analyticDeRhamComplexChartsZ`,
`e := augmentSingleCharts` — with `e` **certified**
(`ChartsResolution.quasiIso_augmentSingleCharts` needs only smoothness,
not affineness).  The forms input `u` remains a **hypothesis** at proper
scope: it is constructed only at affine scope
(`HodgeFlagAffine.formsInputCharts` consumes the section-ring
localization of a basic open of an affine scheme), and nothing here
asserts that such a `u` exists for any proper `X`.  Properness throughout
is `AlgebraicGeometry.IsProper`, the EGA-II weakening of the classical
statement's *projectivity* hypothesis (this pin has no scheme
projectivity predicate; the calibration lives in
`HodgePilot.HodgePredicate`). -/

section ProperCertified

variable {X : Scheme.{0}}

/-- **The Hodge-class predicate SHAPE for a smooth proper scheme over
`Spec ℂ`, with the analytic side constructed and certified** — the shape
of `HodgePredicate.IsHodgeClassOfInputsProper` with `T`, `π`, `K`, `e`
instantiated at the constructed data of this development
(`T := SPoints g` with `π := HodgeFlagAffine.sPointsToZariski g`,
`K := AnalyticFormsCharts.analyticDeRhamComplexChartsZ`,
`e := augmentSingleCharts`) and the membership spelled through the
**proven** additive equivalence
`ChartsResolution.analyticDeRhamChartsEquiv` (the certification needs
smoothness only, so it holds at proper scope; the identification with the
`uLegSpace`-spelled shape is
`isHodgeClassProperCertified_iff_isHodgeClassOfInputsProper`).  The
smoothness hypothesis is load-bearing (consumed by the certification); the
properness hypothesis is this pin's weakening of the classical statement's
*projectivity* hypothesis (the pin has no scheme projectivity predicate —
see the proper-vs-projective calibration in `HodgePilot.HodgePredicate`),
carried and used by nothing in the body.  **The forms input `u` remains a
hypothesis**: nothing asserts it exists for any proper `X`, and **no claim
is made that any map involved is an isomorphism** (P2 and the canonicity
of `u` are exactly what separates this shape from the classical
filtration-form condition; the `(p,p)`-decomposition reading additionally
costs P6 and P7).  Nothing here makes the Hodge conjecture statable.

**Legacy v1 (untwisted)** — per the 2026-07-15 Tate-twist rebase (outside
review #8), the official-convention twin is
`HodgePilot.TwistedPredicate.IsHodgeClassProperCertifiedTwisted`; this
untwisted spelling is kept verbatim as the historical variant. -/
def IsHodgeClassProperCertified (g : X ⟶ Spec (CommRingCat.of ℂ)) (d : ℕ)
    [SmoothOfRelativeDimension d g] [AlgebraicGeometry.IsProper g]
    (u : Hyper.reindexZ (DeRhamSheaf.deRhamSheafComplexSpaceN (cRingHom g)) ⟶
      ((pushforwardAb (sPointsToZariski g)).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj (analyticDeRhamComplexChartsZ g d))
    (p : ℕ) (c : bettiQ (TopCat.of (SPoints g)) (2 * p)) : Prop :=
  analyticDeRhamChartsEquiv g d (2 * p)
      (toComplexCoeffs (TopCat.of (SPoints g)) (2 * p) c) ∈
    (dRSpaceFiltrationC g (p : ℤ) ((2 * p : ℕ) : ℤ)).map
      (deRhamJunction (cRingHom g) (sPointsToZariski g)
        (analyticDeRhamComplexChartsZ g d) u ((2 * p : ℕ) : ℤ))

/-- The proper certified shape is `HodgePredicate.IsHodgeClassOfInputsProper`
at the constructed-and-certified analytic side (definitionally, along
`uLegSpace_augmentSingleCharts`).  The `AlgebraicGeometry.Smooth g`
hypothesis is derivable from the relative-dimension hypothesis
(`AlgebraicGeometry.SmoothOfRelativeDimension.smooth`); it is carried
explicitly so the statement elaborates at the binders of
`HodgePilot.HodgePredicate`. -/
theorem isHodgeClassProperCertified_iff_isHodgeClassOfInputsProper
    (g : X ⟶ Spec (CommRingCat.of ℂ)) (d : ℕ)
    [SmoothOfRelativeDimension d g] [AlgebraicGeometry.Smooth g]
    [AlgebraicGeometry.IsProper g]
    (u : Hyper.reindexZ (DeRhamSheaf.deRhamSheafComplexSpaceN (cRingHom g)) ⟶
      ((pushforwardAb (sPointsToZariski g)).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj (analyticDeRhamComplexChartsZ g d))
    (p : ℕ) (c : bettiQ (TopCat.of (SPoints g)) (2 * p)) :
    IsHodgeClassProperCertified g d u p c ↔
      IsHodgeClassOfInputsProper g (sPointsToZariski g)
        (analyticDeRhamComplexChartsZ g d) u (augmentSingleCharts g d) p c :=
  Iff.rfl

/-- **The conjecture SHAPE for a smooth proper scheme over `Spec ℂ`, at
the certified rung** — *parameterized over the cycle-class input `cyc` AND
over the hypothesized forms input `u`; it is NOT the Hodge conjecture, and
no instantiation of it is claimed to exist.*  Same quantifier discipline
as `hodgeShapeAffineCertifiedOfInput` (denominator-cleared ℚ-span; `cyc` a
free input, not `HodgePilot.Scheme.cycleClass`); the scheme is a variable,
so no quantification over all `X` is asserted.  Relative to
`HodgePredicate.hodgeShapeOfInputsProper`, the analytic side is
constructed and its augmentation certified; only `u` (and `cyc`) remain
hypothesized.  Nothing here makes the Hodge conjecture statable. -/
def hodgeShapeProperCertifiedOfInput [AlgebraicGeometry.IsNoetherian X]
    (g : X ⟶ Spec (CommRingCat.of ℂ)) (d : ℕ)
    [SmoothOfRelativeDimension d g] [AlgebraicGeometry.IsProper g]
    (u : Hyper.reindexZ (DeRhamSheaf.deRhamSheafComplexSpaceN (cRingHom g)) ⟶
      ((pushforwardAb (sPointsToZariski g)).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj (analyticDeRhamComplexChartsZ g d))
    (p : ℕ)
    (cyc : Scheme.ChowGroup X (p : ℕ∞) →+
      bettiQ (TopCat.of (SPoints g)) (2 * p)) : Prop :=
  ∀ c : bettiQ (TopCat.of (SPoints g)) (2 * p),
    IsHodgeClassProperCertified g d u p c →
      ∃ (m : ℤ) (z : Scheme.ChowGroup X (p : ℕ∞)), m ≠ 0 ∧ m • c = cyc z

end ProperCertified

end HodgePilot.HodgeFlagCertified

end
