import HodgePilot.HodgePredicate
import HodgePilot.ProjectivityWitness
import HodgePilot.ProjectiveLineSmooth

/-! # The projectivity-quantified statement variant (statement-scope module)

**What this file is.**  The projectivity-scoped siblings of the proper-`X`
statement shapes of `HodgePilot.HodgePredicate` (outside-review item,
2026-07-14 review #5): the same Hodge-class predicate SHAPE and the same
conjecture SHAPE, with the quantifier scope of the classical statement —
the Clay problem text quantifies over smooth **projective** complex
varieties (Clay Millennium problem text; Voisin, *Hodge Theory and
Complex Algebraic Geometry I*, Ch. 11) — rendered by this development's
own hypotheses: `AlgebraicGeometry.SmoothOfRelativeDimension d g` (the
pin's presentation-counting smoothness, the instance shape shipped for
the projective line in `HodgePilot.ProjectiveLineSmooth`) together with
the projectivity-witness predicate
`HodgePilot.ProjectivityWitness.IsProjectiveWitnessedOver g` (existence
of a structure-compatible closed immersion into a `ℙⁿ`-model; a named
predicate with **no** claimed equivalence to any classical or pin notion
— its ceilings apply here verbatim).

**Scope relation to the proper-scope siblings, in full.**  The
proper-scope shapes `HodgePredicate.IsHodgeClassOfInputsProper` /
`HodgePredicate.hodgeShapeOfInputsProper` remain on the books unchanged,
as the broader-stated variants (their properness hypothesis is this
pin's weakening of the classical projectivity hypothesis).  Classically,
projective over `ℂ` implies proper (EGA II, 5.5.3; Hartshorne,
*Algebraic Geometry*, Thm. II.4.9); **that implication is NOT formalized
in this development, is not claimed, and no theorem below derives the
proper-scope hypotheses from the projective-scope ones or conversely.**
In particular the two variants are NOT claimed to be equivalent
statements: their quantifier scopes are formally incomparable here.
What IS proved (the `_iff_proper` receipts below) is strictly less: on
any single scheme that happens to carry BOTH hypothesis sets, the two
membership conditions — and the two shapes — agree definitionally
(`Iff.rfl`), because the scope hypotheses are carried by the definitions
and used by nothing in their bodies.  That is a drift-guard pinning the
bodies together, not a scope theorem.  The receipts carry
`[AlgebraicGeometry.Smooth g]` explicitly so they elaborate at the
binders of `HodgePilot.HodgePredicate` (the pattern of
`HodgeFlagProper.isHodgeClassProper_iff_isHodgeClassOfInputsProper`);
that binder is derivable from the relative-dimension hypothesis by the
pin lemma `AlgebraicGeometry.SmoothOfRelativeDimension.smooth` (a lemma,
not an instance — it does not synthesize by `inferInstance`).

**The one instantiation receipt.**  The projective line satisfies the
new quantifier scope with instances and witnesses already on disk
(`projectiveScope_p1`: `SmoothOfRelativeDimension 1 structMor` by
`inferInstance` from `HodgePilot.ProjectiveLineSmooth`, the witness from
`ProjectivityWitness.isProjectiveWitnessedOver_structMor`), and the
proper-scope binders also synthesize on the projective line
(`properBinders_p1`) — a per-`X` receipt at `ℙ¹` only, NOT a general
scope implication.  The closing `example` is the elaboration receipt
that the projective-scope conjecture SHAPE accepts the projective line's
structure morphism at `d = 1` with no hypothesized binders beyond the
inputs themselves.

**What this file is not.**  Exactly as for the proper-scope siblings: no
definition below is the Hodge conjecture, and no definition below states
it.  The shapes are `Prop`-valued definitions *parameterized over inputs
whose existence is nowhere asserted* (`T`, `π`, `K`, `u`, `e`, `cyc` —
the input discipline of `HodgePilot.HodgePredicate` applies here
verbatim, including the quantifier discipline of the denominator-cleared
ℚ-span clause and the named `Prop`s P1–P7 governing the classical
reading).  No instantiation of either shape is claimed to exist.
Nothing here makes the Hodge conjecture statable.

## Main definitions

* `IsHodgeClassOfInputsProjective` — the Hodge-class predicate SHAPE at
  projective scope: body identical to
  `HodgePredicate.IsHodgeClassOfInputsProper`; quantifier scope
  `[SmoothOfRelativeDimension d g]` plus `IsProjectiveWitnessedOver g`
  (the witness hypothesis is carried and used by nothing in the body,
  exactly as the proper-scope instance hypotheses are).
* `hodgeShapeOfInputsProjective` — the conjecture SHAPE at projective
  scope; the span clause of `hodgeShapeOfInputsProper`, verbatim.
* `isHodgeClassOfInputsProjective_iff_proper` /
  `hodgeShapeOfInputsProjective_iff_proper` — the definitional-agreement
  drift-guards on schemes carrying both hypothesis sets (`Iff.rfl`; NOT
  a scope implication in either direction).
* `projectiveScope_p1` / `properBinders_p1` and the closing `example` —
  the `ℙ¹` receipts.

## Credits

The proper-scope shapes and every constituent of the membership are
`HodgePilot.HodgePredicate` (whose credits apply verbatim); the
projectivity witness is `HodgePilot.ProjectivityWitness`; the smoothness
instance on the projective line is `HodgePilot.ProjectiveLineSmooth`;
`SmoothOfRelativeDimension`, `Smooth`, `IsProper` and the
closed-immersion predicate are the Mathlib pin's (Andrew Yang, Christian
Merten, Jujian Zhang and the Mathlib community).
-/

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 1000000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry

noncomputable section

namespace HodgePilot.StatementScope

open HodgePilot HodgePilot.Hyper HodgePilot.Betti HodgePilot.Analytic
open HodgePilot.DeRhamPresheaf HodgePilot.Junction
open HodgePilot.HodgePredicate HodgePilot.ProjectivityWitness

/-! ## 1. The predicate and the conjecture shape at projective scope -/

variable {X : Scheme.{0}}

/-- **The Hodge-class predicate SHAPE at projective scope** — the
projectivity-quantified sibling of
`HodgePredicate.IsHodgeClassOfInputsProper`, with the identical body and
the quantifier scope of the classical statement: `g` smooth of relative
dimension `d` (`AlgebraicGeometry.SmoothOfRelativeDimension`, the pin's
presentation-counting notion) and projectivity-witnessed over `ℂ`
(`ProjectivityWitness.IsProjectiveWitnessedOver`, this development's
named witness predicate — no equivalence with any classical or pin
notion of projectivity is claimed for it).  This is the
classically-intended scope: the Clay text quantifies over smooth
projective complex varieties.  The scope hypotheses are carried by the
definition and used by nothing in its body, exactly as the smooth and
proper hypotheses of the proper-scope sibling are; the entire analytic
side (`T`, `π`, `K`, `u`, `e`) is hypothesized, exactly as there, and
nothing asserts any input exists for any `X`.

The proper-scope sibling remains the broader-stated variant; the
classical scope relation (projective over `ℂ` implies proper) is NOT
formalized and NOT claimed, and the only proved relation between the two
variants is the definitional-agreement drift-guard
`isHodgeClassOfInputsProjective_iff_proper` on schemes carrying both
hypothesis sets.  **No claim is made that any map involved is an
isomorphism**; this definition's relation to the classical Hodge
condition is governed by the named `Prop`s of
`HodgePilot.HodgePredicate`, exactly as for its siblings.  Nothing here
makes the Hodge conjecture statable.

**Legacy v1 (untwisted)** — per the 2026-07-15 Tate-twist rebase (outside
review #8), the official-convention twin is
`HodgePilot.TwistedPredicate.IsHodgeClassOfInputsProjectiveTwisted`; this
untwisted spelling is kept verbatim as the historical variant. -/
def IsHodgeClassOfInputsProjective (g : X ⟶ Spec (CommRingCat.of ℂ)) (d : ℕ)
    [SmoothOfRelativeDimension d g] (_hproj : IsProjectiveWitnessedOver g)
    {T : TopCat.{0}} (π : T ⟶ (X : TopCat))
    (K : CochainComplex (Sheaf (Opens.grothendieckTopology T)
      AddCommGrpCat.{0}) ℤ)
    (u : Hyper.reindexZ (DeRhamSheaf.deRhamSheafComplexSpaceN (cRingHom g)) ⟶
      ((pushforwardAb π).mapHomologicalComplex (ComplexShape.up ℤ)).obj K)
    (e : (CochainComplex.singleFunctor
        (Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{0}) 0).obj
          (bettiSheafC T) ⟶ K)
    (p : ℕ) (c : bettiQ T (2 * p)) : Prop :=
  uLegSpace T K e (2 * p) c ∈
    (dRSpaceFiltrationC g (p : ℤ) ((2 * p : ℕ) : ℤ)).map
      (deRhamJunction (cRingHom g) π K u ((2 * p : ℕ) : ℤ))

/-- **Definitional-agreement drift-guard, NOT a scope theorem**: on a
scheme carrying BOTH the projective-scope hypotheses
(`[SmoothOfRelativeDimension d g]`, `IsProjectiveWitnessedOver g`) and
the proper-scope hypotheses (`[Smooth g]`, `[IsProper g]`), the two
membership conditions agree definitionally (`Iff.rfl` — the scope
hypotheses are used by neither body).  The `[Smooth g]` binder is
carried explicitly so the statement elaborates at the binders of
`HodgePilot.HodgePredicate`; it is derivable from the relative-dimension
hypothesis by the pin lemma
`AlgebraicGeometry.SmoothOfRelativeDimension.smooth`.  The `[IsProper g]`
binder is NOT derivable from the projectivity witness in this
development: projective-implies-proper is a classical theorem (EGA II
5.5.3) that is not formalized here, and this receipt does not encode it
— it holds only on schemes already carrying both hypothesis sets. -/
theorem isHodgeClassOfInputsProjective_iff_proper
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
    IsHodgeClassOfInputsProjective g d hproj π K u e p c ↔
      IsHodgeClassOfInputsProper g π K u e p c :=
  Iff.rfl

/-- **The conjecture SHAPE at projective scope** — *parameterized over a
cycle-class input and over the entire hypothesized analytic side; it is
NOT the Hodge conjecture, and no instantiation of it is claimed to
exist.*  The projectivity-quantified sibling of
`HodgePredicate.hodgeShapeOfInputsProper`, with the identical span
clause and the classically-intended quantifier scope
(`[SmoothOfRelativeDimension d g]` plus `IsProjectiveWitnessedOver g` —
the Clay text quantifies over smooth projective varieties; the
proper-scope sibling remains the broader-stated variant, and the scope
relation between the two is NOT formalized).  Same quantifier
discipline as the siblings (denominator-cleared ℚ-span, `∃ m ≠ 0`; the
span clause must never be "simplified" to `∃ z, c = cyc z` — see
`HodgePilot.HodgePredicate`); `cyc` is a free input, not
`HodgePilot.Scheme.cycleClass`; the scheme is a variable, so no
quantification over all `X` is asserted.  Nothing here makes the Hodge
conjecture statable. -/
def hodgeShapeOfInputsProjective [AlgebraicGeometry.IsNoetherian X]
    (g : X ⟶ Spec (CommRingCat.of ℂ)) (d : ℕ)
    [SmoothOfRelativeDimension d g] (hproj : IsProjectiveWitnessedOver g)
    {T : TopCat.{0}} (π : T ⟶ (X : TopCat))
    (K : CochainComplex (Sheaf (Opens.grothendieckTopology T)
      AddCommGrpCat.{0}) ℤ)
    (u : Hyper.reindexZ (DeRhamSheaf.deRhamSheafComplexSpaceN (cRingHom g)) ⟶
      ((pushforwardAb π).mapHomologicalComplex (ComplexShape.up ℤ)).obj K)
    (e : (CochainComplex.singleFunctor
        (Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{0}) 0).obj
          (bettiSheafC T) ⟶ K)
    (p : ℕ)
    (cyc : Scheme.ChowGroup X (p : ℕ∞) →+ bettiQ T (2 * p)) : Prop :=
  ∀ c : bettiQ T (2 * p), IsHodgeClassOfInputsProjective g d hproj π K u e p c →
    ∃ (m : ℤ) (z : Scheme.ChowGroup X (p : ℕ∞)), m ≠ 0 ∧ m • c = cyc z

/-- Definitional-agreement drift-guard at shape level, with exactly the
calibration of `isHodgeClassOfInputsProjective_iff_proper`: `Iff.rfl` on
schemes carrying both hypothesis sets; NOT a scope implication in either
direction, and NOT a claim that the two variants are equivalent
statements. -/
theorem hodgeShapeOfInputsProjective_iff_proper
    [AlgebraicGeometry.IsNoetherian X]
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
    (p : ℕ)
    (cyc : Scheme.ChowGroup X (p : ℕ∞) →+ bettiQ T (2 * p)) :
    hodgeShapeOfInputsProjective g d hproj π K u e p cyc ↔
      hodgeShapeOfInputsProper g π K u e p cyc :=
  Iff.rfl

/-! ## 2. The `ℙ¹` receipts (the one entitled instantiation of the scope) -/

/-- **The projective line satisfies the projective-scope quantifier
hypotheses**, with both ingredients already on disk: the smoothness
instance `ProjectiveLineSmooth.instSmoothOfRelativeDimensionStructMor`
(by `inferInstance`) and the projectivity witness
`ProjectivityWitness.isProjectiveWitnessedOver_structMor` (the identity
closed immersion into `projModel 1`).  A per-`X` receipt at `ℙ¹` only;
no other scheme is claimed to satisfy the scope, and no scope relation
to properness is encoded. -/
theorem projectiveScope_p1 :
    SmoothOfRelativeDimension 1 ProjectiveLine.structMor ∧
      IsProjectiveWitnessedOver ProjectiveLine.structMor :=
  ⟨inferInstance, isProjectiveWitnessedOver_structMor⟩

/-- **The proper-scope binders also synthesize on the projective line**
(`ProjectiveLineSmooth.instSmoothStructMor` and the pin's properness
instance for `Proj`, both by `inferInstance`) — so on `ℙ¹` both statement
variants elaborate and, by the `_iff_proper` drift-guards, agree
definitionally.  A per-`X` receipt at `ℙ¹` only: this does NOT encode
projective-implies-proper, which remains unformalized. -/
theorem properBinders_p1 :
    AlgebraicGeometry.Smooth ProjectiveLine.structMor ∧
      AlgebraicGeometry.IsProper ProjectiveLine.structMor :=
  ⟨inferInstance, inferInstance⟩

/-- Elaboration receipt: the projective-scope conjecture SHAPE accepts
the projective line's structure morphism at `d = 1` with no hypothesized
binders beyond the inputs themselves (`IsNoetherian` is
`ProjectiveLine.instIsNoetherianP1`, the smoothness instance
synthesizes, the witness is the shipped theorem).  A `Prop` is produced;
nothing asserts it, and no instantiation of it is claimed to exist. -/
example {T : TopCat.{0}} (π : T ⟶ (ProjectiveLine.p1 : TopCat))
    (K : CochainComplex (Sheaf (Opens.grothendieckTopology T)
      AddCommGrpCat.{0}) ℤ)
    (u : Hyper.reindexZ (DeRhamSheaf.deRhamSheafComplexSpaceN
        (cRingHom ProjectiveLine.structMor)) ⟶
      ((pushforwardAb π).mapHomologicalComplex (ComplexShape.up ℤ)).obj K)
    (e : (CochainComplex.singleFunctor
        (Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{0}) 0).obj
          (bettiSheafC T) ⟶ K)
    (p : ℕ)
    (cyc : Scheme.ChowGroup ProjectiveLine.p1 (p : ℕ∞) →+ bettiQ T (2 * p)) :
    Prop :=
  hodgeShapeOfInputsProjective ProjectiveLine.structMor 1
    isProjectiveWitnessedOver_structMor π K u e p cyc

end HodgePilot.StatementScope

end
