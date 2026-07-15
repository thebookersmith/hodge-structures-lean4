import HodgePilot.Junction
import HodgePilot.RatEquiv
import Mathlib

/-! # The Hodge-class predicate and the conjecture shape (statement file, v1)

**What this file is.**  The v1 statement file of the statement-assembly plan
(stage SA.S0): the common-target Hodge-class predicate
`IsHodgeClassOfInputs` and the conjecture shape `hodgeShapeOfInputs` for
affine complex algebras, at the *inputs-as-hypotheses* rung, together with
their space-generic legs and their proper-`X` shapes.  What this file is
entitled to claim, in full: *a Hodge-class predicate SHAPE on fully
constructed carriers, with the two remaining analytic constructions as
named hypotheses, and a conjecture SHAPE parameterized over a cycle-class
input — types pinned, nothing asserted to exist.*

**What this file is not.**  No definition below is the Hodge conjecture,
and no definition below states it: `hodgeShapeOfInputs` and
`hodgeShapeOfInputsProper` are `Prop`-valued *definitions parameterized
over inputs whose existence is nowhere asserted*, and no instantiation of
either is claimed to exist.  Nothing here makes the Hodge conjecture
statable.  The relation of these definitions to the classical Hodge
condition **splits by classical formulation**, and the two halves cost
different named `Prop`s.  **(i) Filtration form.**  On algebraic de Rham
cohomology the classical Hodge filtration *is* the brutal-truncation
image — the abutment filtration of the Hodge–de Rham spectral sequence,
a definition, not a theorem (Grothendieck, Publ. Math. IHÉS 29 (1966);
Deligne, *Théorie de Hodge II*, §§1, 5.5, the filtration-bête
convention; Deligne, *Hodge cycles on abelian varieties*, LNM 900
(1982), §1, where the rational-`F^p` condition on weight-`2p` classes is
the operative definition of a Hodge class).  *Given* the several-variable
holomorphic Poincaré statement (P1, where the analytic input is
uncertified) and the analytic–algebraic comparison statement (P2), plus
the canonicity of the hypothesized inputs, the membership predicate below
reads as this classical filtration-form Hodge condition, and no stronger
claim is made.  P6 is not consumed by this reading.  **(ii) Decomposition
form.**  The Clay problem text's headline formulation (Hodge classes as
`H^{2p}(X,ℚ) ∩ H^{p,p}(X)`; Voisin I (2002), Ch. 11) is additionally
exactly as strong as P6 (the Hodge–de Rham package, both clauses) and P7
(the truncation-level comparison): with those, the filtration form and
the decomposition form agree on rational weight-`2p` classes — the
equality the Clay text displays; the proof is rationality plus
opposedness in weight `2p`, classical and nowhere assumed here — and,
at this rung, that reading additionally requires the hypothesized inputs
`u`, `e` to be the canonical comparison and augmentation data, which are
not constructed here.  Per-`Prop` status: P3 is now proved (in
`HodgePilot.DeRhamSpaceAgree.hyperHdRSpaceAgreement`) and still used
nowhere; P1, P2, P4 and P5 are open (P1's model-space case on `ℂⁿ` is
proved separately — see the P1 entry below — but P1 as a named per-space
`Prop` is undeclared); none of P1–P5 is assumed, and none is used in any
definition or proof.

## Main definitions

* `uLegSpace T K e n` — the Betti-side leg on any space `T`: sheaf-Betti
  cohomology `H^n(T, ℚ)` into the hypercohomology of a complex `K`, along
  the coefficient change `ℚ → ℂ`, the `Sheaf.H`-to-hypercohomology bridge,
  and the augmentation input `e` (a plain chain map; quasi-isomorphy is
  neither hypothesized nor asserted).
* `dRSpaceFiltrationC g p n` — the space-side naive (brutal-truncation)
  filtration `F^p ℍ^n_dR`-space of a scheme over `Spec ℂ`.
* `uLeg A K e n` / `dRSpaceFiltration A p n` — the affine instantiations.
* `IsHodgeClassOfInputs A K u e p c` — **the predicate** (affine core):
  the `uLeg`-image of `c` lies in the image of `F^p` under the de Rham
  junction (`HodgePilot.Junction.deRhamJunctionAn`, the `v`-leg).
* `hodgeShapeOfInputs A K u e p cyc` — **the conjecture shape** (affine
  core), parameterized over a cycle-class input `cyc`; denominator-cleared
  ℚ-span form.
* `IsHodgeClassOfInputsProper` / `hodgeShapeOfInputsProper` — the same
  shapes for a smooth proper `X` over `Spec ℂ`, with the analytic side
  (`T`, `π`) hypothesized as well; junction-template instantiations at
  scheme generality.  These are SHAPES with strictly more hypothesized
  inputs than the affine core.

## Inputs, not theorems (junction discipline)

The hypotheses `K`, `u`, `e` — and, in the proper shapes, `T` and `π` — of
the definitions below are *inputs*, exactly as in `HodgePilot.Junction`:
nothing in this file asserts their existence for any algebra or any
scheme; they name precisely what the chartwise-forms campaign (`u`), the
analytic-resolution campaign (`e`, the analytic Poincaré resolution input,
carried here as a plain chain map with **no** quasi-isomorphism
hypothesis), and the proper-charts campaign (`T`, `π`) must construct.  No
`Prop` in this file asserts the existence of any input: every definition
whose meaning depends on the inputs takes them as hypotheses (Fulton-1.4
standard — definitions genuinely constructed; named `Prop`s stated but
never used; vacuously-satisfiable existence-`Prop`s banned).  None of the
named `Prop`s below appears inside any definition.

## The cycle-class input

The parameter `cyc : Scheme.ChowGroup … →+ bettiQ …` of the conjecture
shapes is a *free input* standing in for the general-`p` cohomological
cycle class map, which this project does not possess; it is deliberately a
parameter and never an existence-`Prop`.  It is **not**
`HodgePilot.Scheme.cycleClass` (RatEquiv): that shipped map has source the
cycle group `cyclesOfCodim X p` (not the Chow group) and target the Chow
group (not cohomology); the two must not be conflated.  The only
cycle-class-kind map into a cohomology theory this project owns is the
`p = 1` anchor `HodgePilot.CycleClassOne.chernOneF :
H^1(X, O_X^*) →+ F^1 ℍ^2_dR(X)`, with its own calibration (source
`H^1(O^*)`, not `CH^1`).  The Chow carrier `Scheme.ChowGroup`
(ℤ-coefficients, `ℕ∞`-valued codimension, grading cut out by intersection)
carries its Fulton §1.3 agreement-on-varieties calibration in `RatEquiv`.

## Quantifier discipline (the integral trap)

The span clause of the conjecture shapes is the denominator-cleared form
`∃ m : ℤ, ∃ z, m ≠ 0 ∧ m • c = cyc z` — the ℚ-span reading on carriers
that, at this rung, have only additive structure.  It must never be
"simplified" to `∃ z, c = cyc z`: on these ℤ-coefficient carriers that
spelling would render the *integral* analogue of the classical statement,
which is classically FALSE (Atiyah–Hirzebruch, *Analytic cycles on complex
manifolds*, Topology 1 (1962); Kollár's counterexamples for the curve
case of degree obstructions).  On the classical carriers (torsion-free,
divisible) the `m`-form and ℚ-span membership agree; the ℚ-module
structure on the Betti carrier making the span form available verbatim is
shipped in `HodgePilot.BettiQModule.instModuleRatBettiQ`, and the
equivalence of the `m`-form with ℚ-span membership is proved there in
`hodgeShapeOfInputs_iff_span` and `hodgeShapeOfInputsProper_iff_span` (the
`m`-form is kept as the equivalent lemma).

## Two carriers named "Betti"

This project possesses two constructed carriers of Betti type: singular
cohomology (`HodgePilot.SingularCohomology`, the classical statement's
carrier) and sheaf cohomology of a constant sheaf (`HodgePilot.Betti`,
the carrier used here).  They agree classically for the spaces concerned;
at this Mathlib pin no comparison between them exists and none is implied
anywhere in this file.  The word *Betti* below is only a gloss for *sheaf
cohomology of a constant sheaf*, never a claim about singular cohomology;
their agreement is the planned `Prop` P4 below.

## Proper vs projective

This Mathlib pin has no projectivity predicate for schemes (receipt: zero
`IsProjective` declarations under `Mathlib/AlgebraicGeometry/`).  The
proper-`X` shapes below therefore hypothesize `[AlgebraicGeometry.Smooth g]`
and `[AlgebraicGeometry.IsProper g]`.  Calibration: every smooth projective
complex variety is smooth and proper, so the predicate's hypotheses cover
the objects of the classical statement (which is stated for projective
varieties); conversely, a statement quantified over all smooth proper `X`
would be a formally different — a priori stronger — statement.  Every
definition below takes its scheme as a variable, per-`X`, precisely so
that no quantification over all `X` is asserted anywhere in this file.

As of 2026-07-14 (outside review #5) the development also states the
projectivity-quantified sibling of the proper-`X` shapes, in
`HodgePilot.StatementScope` (`IsHodgeClassOfInputsProjective`,
`hodgeShapeOfInputsProjective`): the same SHAPES with the quantifier
scope `[AlgebraicGeometry.SmoothOfRelativeDimension d g]` plus the
in-house witness predicate
`HodgePilot.ProjectivityWitness.IsProjectiveWitnessedOver g` — the
classically-intended scope (the Clay text quantifies over smooth
projective varieties).  The shapes below are unchanged and remain the
broader-stated proper-scope variants; the classical scope relation
(projective over `ℂ` implies proper) is NOT formalized there, and no
implication or equivalence between the two variants' hypotheses is
claimed in either direction — the pin receipt above is unchanged (the
pin itself still has no projectivity predicate; the witness predicate
is this development's own).

## Site vs space

The site-level `DeRhamSheaf.hyperHdR` (whose sections carry the
sheaf-condition content) remains THE algebraic de Rham cohomology of this
development; the predicate below is stated on the space-side presentation
`DeRhamSheaf.hyperHdRSpace` because that is where the continuous map `π`
lives.  The group-level agreement of the two carriers is precisely P3 —
stated in `DeRhamSheaf`, proved in
`HodgePilot.DeRhamSpaceAgree.hyperHdRSpaceAgreement`, and still used
nowhere here: the predicate simply reads the space-side carrier.

## Normalization

No comparison map is *claimed to be an isomorphism* anywhere in this
development; the constructed realizations
(`HodgePilot.HodgeFlagAffine.formsInputCharts`,
`HodgePilot.HodgeFlagProper.formsInputProper`) embody the untwisted
convention, and no `(2πi)^p` twist convention is pinned by anything in
this file — the named `Prop`s are existence-form statements, so none of
them pins one either (for the classical twist conventions see Deligne,
*Hodge cycles on abelian varieties*, LNM 900 (1982), §1).  Membership in
`F^p` is invariant under rescaling the (classical) comparison by
`(2πi)^p`, since classically `F^p` is a ℂ-subspace, so no normalization
is effectively pinned.

## Scalar structures

The membership predicate is scalar-free by design: the Betti carrier is
used with its additive structure only, the filtration is an
`AddSubgroup`, and no ℚ- or ℂ-module structure is claimed for any carrier
in this file.

## The named `Prop`s (each cited; P3 proved; P1–P2, P4–P7 open; none used)

Seven classical statements govern the classical reading of these shapes.
Two are stated in this repository as named `Prop`s (in
`HodgePilot.DeRhamSheaf`) — of these, P3 now carries a proof term in
`HodgePilot.DeRhamSpaceAgree`; five are planned names, not yet declared
anywhere.  None is used in any definition or proof; the names below occur
in this file only inside documentation.

* **P1 — `HolomorphicPoincareResolution`** (planned; not yet declared):
  per space, the statement that the augmentation of the analytic de Rham
  complex is a quasi-isomorphism — the several-variable holomorphic
  Poincaré statement.  Classical: Griffiths–Harris, *Principles of
  Algebraic Geometry*, Ch. 0 §2; Voisin I, §2.3.  In this repository the
  one-variable case is a proven theorem
  (`HodgePilot.DiscResolution.analyticDeRhamEquiv`), and the model-space
  case on `ℂⁿ` for every `n` and every degree is proved in
  `HodgePilot.PolydiscResolution.quasiIso_resolutionMap`; nonetheless P1
  as a per-space named `Prop` remains undeclared and unused, and the input
  `e` below remains a plain chain map.
* **P2 — `DeRhamComparisonIso`** (planned; not yet declared): the
  statement that the junction composite is bijective — the
  analytic–algebraic comparison statement.  Classical: Grothendieck, *On
  the de Rham cohomology of algebraic varieties*, Publ. Math. IHÉS 29
  (1966); the proper case rests on Serre, *Géométrie algébrique et
  géométrie analytique* (GAGA), Ann. Inst. Fourier 6 (1956).  Nothing of
  it exists in this development beyond constructed maps whose bijectivity
  is nowhere claimed.
* **P3 — `HodgePilot.DeRhamSheaf.HyperHdRSpaceAgreement`** (stated there;
  proved in `HodgePilot.DeRhamSpaceAgree.hyperHdRSpaceAgreement`; still
  used nowhere): the site-level and space-level de Rham hypercohomologies
  agree.  Classical: cohomology along a dense-subsite equivalence (SGA 4
  III; Stacks Project, comparison-of-sites lemmas).
* **P4 — `SingularSheafComparison`** (planned; not yet declared): on the
  analytic point-space, sheaf cohomology of the constant sheaf `ℚ` agrees
  with singular cohomology.  Classical for locally contractible spaces:
  Bredon, *Sheaf Theory*, Ch. III; Godement, *Topologie algébrique et
  théorie des faisceaux*.
* **P5 — `HodgePilot.DeRhamSheaf.BettiDeRhamComparison`** (stated there;
  never proved, never used): the smooth-affine composite of P1 + P2 —
  classically Grothendieck's affine de Rham theorem (Grothendieck 1966).
  Kept as the composite commentary `Prop`.
* **P6 — `HodgeDeRhamPackage`** (planned; not yet declared): two clauses,
  per smooth proper complex variety.  **(a) Degeneration:** the
  Hodge–de Rham (Frölicher) spectral sequence degenerates at `E₁` —
  equivalently, every `ℍ^n(σ≥p K) → ℍ^n(K)` is injective.  Classical:
  Deligne, *Théorie de Hodge II*, Publ. Math. IHÉS 40 (1971), §5.5;
  algebraic proof in Deligne–Illusie, *Relèvements modulo `p²` et
  décomposition du complexe de de Rham*, Invent. Math. 89 (1987).
  **(b) Hodge structure:** the truncation filtration, with the rational
  structure transported along the comparison, defines a pure Hodge
  structure of weight `n` — the `(p,p)`-decomposition reading;
  equivalently the filtration and its conjugate are `n`-opposed.
  Transcendental; **not a consequence of (a)** (every compact complex
  surface has `E₁`-degenerate Frölicher sequence, yet a Hopf surface
  carries no weight-1 Hodge structure), and Deligne–Illusie proves only
  (a).  True for smooth proper varieties, false for general schemes;
  independent of P1 and P2.  Granting P1/P2 plus canonicity, the
  membership below **is** the classical filtration-form Hodge condition;
  what additionally requires P6 and P7 is its reading as the Clay-text
  `(p,p)`-decomposition condition — the classical equivalence of the two
  formulations is exactly that package, and is nowhere assumed or
  claimed in this development.
* **P7 — `FilteredDeRhamComparison`** (planned; not yet declared): the
  comparison statement at every truncation cut — the junction composite
  is bijective from `ℍ^n` of every brutal truncation `σ≥p` of the
  algebraic de Rham complex onto `ℍ^n` of the corresponding truncation
  of the analytic complex; equivalently (five lemma at `E₁`) degreewise
  coherent GAGA `H^q(X, Ω^p_alg) ≅ H^q(X_an, Ω^p_an)`.  Implies P2 (the
  cut `p ≤ 0`).  Classical: Serre, GAGA (1956); Grothendieck 1966's
  proper case proceeds through exactly this statement; SGA 1, Exp. XII
  for proper GAGA.  Bare P2 does **not** imply P7: a degree-by-degree
  bijection does not identify filtrations.  Needed, with P6, only by the
  decomposition-form reading.  (A constructive companion — the
  constructed junction maps each truncation piece into the corresponding
  analytic piece, chain-level `σ≥p`-functoriality — is provable in this
  development without P2 and is needed by neither reading.)

## What this file deliberately does not contain

No `HodgeStructCat` import; nothing about `H^1(O^*)` beyond the citation
above; no map claimed to be an isomorphism or quasi-isomorphism; no
comparison theorem stated, implied, or approached; no `Prop` asserting
the existence of any input; no scalar action; no degeneration statement
in Lean (P6 above is a planned name only, declared nowhere).

## Credits

Assembled entirely from shipped constructions: the junction and its
affine instantiations (`HodgePilot.Junction`), hypercohomology with its
naive filtration and the `Sheaf.H` bridge (`HodgePilot.Hyper`), the de
Rham sheaf complex and its space-side transport
(`HodgePilot.DeRhamSheaf`), sheaf-Betti carriers and coefficient change
(`HodgePilot.Betti`), the analytic point-space (`HodgePilot.Analytic`,
`HodgePilot.AnalyticGlue`), and Chow groups (`HodgePilot.RatEquiv`, on
Raphael Douglas Giles's order-of-vanishing and cycle infrastructure, with
Stefan Kebekus).  Sheaf cohomology is Joël Riou's `Sheaf.H`.
-/

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 1000000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry

noncomputable section

namespace HodgePilot.HodgePredicate

open HodgePilot HodgePilot.Hyper HodgePilot.Betti HodgePilot.Analytic
open HodgePilot.DeRhamPresheaf HodgePilot.Junction

/-! ## 1. The Betti-side leg (space-generic) -/

section SpaceLeg

variable (T : TopCat.{0})

/-- **The Betti-side leg of the common target**, on any topological space
`T`: for a complex `K` of abelian sheaves on `T` and a chain map
`e : ℂ_const[0] ⟶ K` (the *augmentation input* — a plain chain map:
quasi-isomorphy is neither hypothesized nor asserted, per the several-
variable calibration in the module docstring, P1), the composite additive
map from the rational sheaf-Betti carrier into the hypercohomology of `K`:
coefficient change `ℚ → ℂ` (`Betti.toComplexCoeffs`), then the
`Sheaf.H`-to-hypercohomology bridge (`Hyper.sheafHyperHSingleEquiv`), then
transport along `e` (`Hyper.sheafHyperHMap`).  This is the leg under which
a rational class is tested against the de Rham side.  A constructed
additive map; **no claim is made that it is an isomorphism**.  (*Betti*
is, as everywhere in this project, sheaf cohomology of a constant sheaf,
*not* singular cohomology.)

**Legacy v1 (untwisted)** — per the 2026-07-15 Tate-twist rebase (outside
review #8), the official-convention twin is
`HodgePilot.TwistedPredicate.uLegSpaceTwisted`; this untwisted spelling is
kept verbatim as the historical variant. -/
def uLegSpace
    (K : CochainComplex (Sheaf (Opens.grothendieckTopology T)
      AddCommGrpCat.{0}) ℤ)
    (e : (CochainComplex.singleFunctor
        (Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{0}) 0).obj
          (bettiSheafC T) ⟶ K)
    (n : ℕ) :
    bettiQ T n →+ spaceHyperH T (zConstSheaf _) K (n : ℤ) :=
  ((sheafHyperHMap (Opens.grothendieckTopology T) (zConstSheaf _) e
      (n : ℤ)).comp
    (sheafHyperHSingleEquiv (Opens.grothendieckTopology T)
      (bettiSheafC T) n).toAddMonoidHom).comp
  (toComplexCoeffs T n)

end SpaceLeg

/-! ## 2. The space-side Hodge filtration of a scheme over `Spec ℂ` -/

section Filtration

variable {X : Scheme.{0}} (g : X ⟶ Spec (CommRingCat.of ℂ))

/-- **The space-side naive (brutal-truncation) filtration**
`F^p ℍ^n_dR`-space`(X)` of the space-side algebraic de Rham
hypercohomology of a scheme over `Spec ℂ`: `Hyper.sheafHodgeFiltration` of
the ℤ-reindexed transported de Rham complex, with the site passed
explicitly as `Opens.grothendieckTopology (X : TopCat)` so that the result
unifies with the inferred site of `DeRhamSheaf.hyperHdRSpace` and
`AddSubgroup` mapping applies.  Site-vs-space policy (module docstring):
the site-level `DeRhamSheaf.hodgeFiltrationDR` remains the primary object;
the group-level agreement of the two presentations is the named `Prop` P3
(`DeRhamSheaf.HyperHdRSpaceAgreement`) — stated there, proved in
`HodgePilot.DeRhamSpaceAgree.hyperHdRSpaceAgreement`, and still **not used
here**.  This is the filtration underlying the classical Hodge
filtration; **no** degeneration or Hodge-theoretic statement is made or
implied. -/
def dRSpaceFiltrationC (p n : ℤ) :
    AddSubgroup (DeRhamSheaf.hyperHdRSpace (cRingHom g) n) :=
  sheafHodgeFiltration (Opens.grothendieckTopology (X : TopCat))
    (zConstSheaf _)
    (Hyper.reindexZ (DeRhamSheaf.deRhamSheafComplexSpaceN (cRingHom g))) p n

end Filtration

/-! ## 3. The affine core: the predicate and the conjecture shape -/

section AffineCore

variable (A : Type) [CommRing A] [Algebra ℂ A]

/-- The Betti-side leg at the affine instantiation: `uLegSpace` on the
analytic point-space `(Spec A)(ℂ)_an` of an affine complex algebra
(`Betti.anTop`).  The augmentation input `e` is a hypothesis,
junction-discipline-style; nothing asserts its existence for any `A`.  A
constructed additive map; **no claim is made that it is an
isomorphism**. -/
def uLeg
    (K : CochainComplex (Sheaf (Opens.grothendieckTopology (anTop A))
      AddCommGrpCat.{0}) ℤ)
    (e : (CochainComplex.singleFunctor
        (Sheaf (Opens.grothendieckTopology (anTop A)) AddCommGrpCat.{0}) 0).obj
          (bettiSheafC (anTop A)) ⟶ K)
    (n : ℕ) :
    bettiQ (anTop A) n →+ spaceHyperH (anTop A) (zConstSheaf _) K (n : ℤ) :=
  uLegSpace (anTop A) K e n

/-- The space-side naive filtration of the de Rham hypercohomology of
`Spec A`, for an affine complex algebra `A`: `dRSpaceFiltrationC` along
the structure morphism.  Same policy and disclaimers as
`dRSpaceFiltrationC`; P3 is not used here. -/
def dRSpaceFiltration (p n : ℤ) :
    AddSubgroup (DeRhamSheaf.hyperHdRSpace (cRingHom (structMor A)) n) :=
  dRSpaceFiltrationC (structMor A) p n

/-- **The Hodge-class predicate relative to inputs** (affine core, the
inputs-as-hypotheses rung): a rational class
`c : H^{2p}((Spec A)(ℂ)_an, ℚ)` (sheaf-Betti carrier) *is a Hodge class
relative to the inputs* `(K, u, e)` if its image under the Betti-side leg
`uLeg` lies in the image, under the de Rham junction
`Junction.deRhamJunctionAn` along the forms input `u`, of the space-side
naive filtration `F^p ℍ^{2p}_dR`-space`(Spec A)` (filtration cut at
`(p : ℤ)`, cohomological degree `((2 * p : ℕ) : ℤ)`).

Every constituent of this membership is a constructed object; the two
campaign inputs are named hypotheses — `u`, the algebraic-to-analytic
forms input, and `e`, the augmentation input (a plain chain map; no
quasi-isomorphism hypothesis) — and nothing asserts that any such
`K`, `u`, `e` exist for any `A`.  The membership is scalar-free.

This definition is **not** the classical Hodge condition as stated: its
relation to the classical rational-`F^p` condition on weight-`2p` classes
— the *filtration form*, which on algebraic de Rham cohomology is the
brutal-truncation image by definition (module docstring, (i)) — is
exactly as strong as P1 and P2 of the module docstring (P3 is proved in
`HodgePilot.DeRhamSpaceAgree.hyperHdRSpaceAgreement` and not used here)
plus the canonicity of the hypothesized inputs, and no stronger; its
further reading as the Clay-text `(p,p)`-*decomposition* condition is
additionally exactly as strong as P6 and P7, and no stronger.  No claim
is made that any of the maps involved is an isomorphism. -/
def IsHodgeClassOfInputs
    (K : CochainComplex (Sheaf (Opens.grothendieckTopology (anTop A))
      AddCommGrpCat.{0}) ℤ)
    (u : Hyper.reindexZ (DeRhamSheaf.deRhamSheafComplexSpaceN
        (cRingHom (structMor A))) ⟶
      ((pushforwardAb (analyticToZariskiHom A)).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj K)
    (e : (CochainComplex.singleFunctor
        (Sheaf (Opens.grothendieckTopology (anTop A)) AddCommGrpCat.{0}) 0).obj
          (bettiSheafC (anTop A)) ⟶ K)
    (p : ℕ) (c : bettiQ (anTop A) (2 * p)) : Prop :=
  uLeg A K e (2 * p) c ∈
    (dRSpaceFiltration A (p : ℤ) ((2 * p : ℕ) : ℤ)).map
      (deRhamJunctionAn A K u ((2 * p : ℕ) : ℤ))

/-- **The conjecture shape** (affine core) — *this definition is
parameterized over a cycle-class input and is NOT the Hodge conjecture;
no instantiation of it is claimed to exist.*

Given the analytic inputs `(K, u, e)` and a *cycle-class input*
`cyc : CH^p(Spec A) →+ H^{2p}((Spec A)(ℂ)_an, ℚ)` (see the module
docstring: `cyc` is a free parameter, deliberately never an
existence-`Prop`, and is **not** `HodgePilot.Scheme.cycleClass`), the
shape asserts that every class accepted by `IsHodgeClassOfInputs` is,
after clearing denominators, in the image of `cyc`: the
**denominator-cleared ℚ-span** form `∃ m ≠ 0, ∃ z, m • c = cyc z`.  The
span clause must never be "simplified" to `∃ z, c = cyc z` — on these
additive-only carriers that would render the *integral* analogue of the
classical statement, which is classically false (module docstring,
quantifier discipline).

`Spec` of an arbitrary ℂ-algebra need not be Noetherian, so the Chow
carrier's Noetherian hypothesis is carried explicitly.  Affine-space
aside: `Spec A` has no interesting Hodge classes classically; the affine
shape pins types and is not a mathematical flag. -/
def hodgeShapeOfInputs
    [AlgebraicGeometry.IsNoetherian (Spec (CommRingCat.of A))]
    (K : CochainComplex (Sheaf (Opens.grothendieckTopology (anTop A))
      AddCommGrpCat.{0}) ℤ)
    (u : Hyper.reindexZ (DeRhamSheaf.deRhamSheafComplexSpaceN
        (cRingHom (structMor A))) ⟶
      ((pushforwardAb (analyticToZariskiHom A)).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj K)
    (e : (CochainComplex.singleFunctor
        (Sheaf (Opens.grothendieckTopology (anTop A)) AddCommGrpCat.{0}) 0).obj
          (bettiSheafC (anTop A)) ⟶ K)
    (p : ℕ)
    (cyc : Scheme.ChowGroup (Spec (CommRingCat.of A)) (p : ℕ∞) →+
      bettiQ (anTop A) (2 * p)) : Prop :=
  ∀ c : bettiQ (anTop A) (2 * p), IsHodgeClassOfInputs A K u e p c →
    ∃ (m : ℤ) (z : Scheme.ChowGroup (Spec (CommRingCat.of A)) (p : ℕ∞)),
      m ≠ 0 ∧ m • c = cyc z

end AffineCore

/-! ## 4. The proper-`X` shapes

Junction-template instantiations at scheme generality
(`HodgePilot.Junction`, template section), with the smooth-proper
hypotheses of the classical statement.  These are SHAPES with strictly
more hypothesized inputs than the affine core: the analytic point-space
`T` of a proper `X` and its continuous comparison map `π` do not exist in
this development yet (they are the proper-charts campaign) and are taken
as inputs, exactly like `K`, `u`, `e`.  Nothing here asserts that any of
them exists for any `X`. -/

section ProperShape

variable {X : Scheme.{0}}

/-- **The Hodge-class predicate SHAPE for a smooth proper scheme over
`Spec ℂ`** — a junction-template instantiation at scheme generality, with
the entire analytic side hypothesized: a space `T`, a continuous map
`π : T ⟶ X` into the Zariski space, a complex `K` on `T`, the forms input
`u`, and the augmentation input `e` (a plain chain map).  The smooth and
proper hypotheses are the classical statement's hypotheses on `X`; they
are carried by the definition and used by nothing in its body.  The
affine core above is the rung at which `T` and `π` are constructed
(`Betti.anTop`, `Junction.analyticToZariskiHom`); here they are inputs.
Nothing asserts any input exists for any `X`; **no claim is made that any
map involved is an isomorphism**; and this definition's relation to the
classical Hodge condition is governed by the module docstring's named
`Prop`s, exactly as for the affine core.

**Legacy v1 (untwisted)** — per the 2026-07-15 Tate-twist rebase (outside
review #8), the official-convention twin is
`HodgePilot.TwistedPredicate.IsHodgeClassOfInputsProperTwisted`; this
untwisted spelling is kept verbatim as the historical variant. -/
def IsHodgeClassOfInputsProper (g : X ⟶ Spec (CommRingCat.of ℂ))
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
  uLegSpace T K e (2 * p) c ∈
    (dRSpaceFiltrationC g (p : ℤ) ((2 * p : ℕ) : ℤ)).map
      (deRhamJunction (cRingHom g) π K u ((2 * p : ℕ) : ℤ))

/-- **The conjecture SHAPE for a smooth proper scheme over `Spec ℂ`** —
*parameterized over a cycle-class input and over the entire hypothesized
analytic side; it is NOT the Hodge conjecture, and no instantiation of it
is claimed to exist.*  Same quantifier discipline as the affine
`hodgeShapeOfInputs` (denominator-cleared ℚ-span; `cyc` a free input, not
`HodgePilot.Scheme.cycleClass`); the scheme is a variable, so no
quantification over all `X` is asserted. -/
def hodgeShapeOfInputsProper [AlgebraicGeometry.IsNoetherian X]
    (g : X ⟶ Spec (CommRingCat.of ℂ))
    [AlgebraicGeometry.Smooth g] [AlgebraicGeometry.IsProper g]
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
  ∀ c : bettiQ T (2 * p), IsHodgeClassOfInputsProper g π K u e p c →
    ∃ (m : ℤ) (z : Scheme.ChowGroup X (p : ℕ∞)), m ≠ 0 ∧ m • c = cyc z

end ProperShape

/-! ## 5. Named-`Prop` receipts

The named `Prop`s of the module docstring are used **nowhere** in
this file: `DeRhamSheaf.HyperHdRSpaceAgreement` (P3, proved in
`HodgePilot.DeRhamSpaceAgree.hyperHdRSpaceAgreement`) and
`DeRhamSheaf.BettiDeRhamComparison` (P5, unproved) are stated in
`HodgePilot.DeRhamSheaf` and are referenced in this file only inside
documentation; `HolomorphicPoincareResolution` (P1), `DeRhamComparisonIso`
(P2) and `SingularSheafComparison` (P4) are planned names that are not yet
declared anywhere in this repository.  Grep receipt: each of the five
names occurs in this file only within comments and docstrings, and no
definition above mentions any of them. -/

end HodgePilot.HodgePredicate

end
