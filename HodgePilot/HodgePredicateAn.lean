import HodgePilot.HodgePredicate
import HodgePilot.JunctionForms
import HodgePilot.DiscResolution
import Mathlib

/-! # The Hodge-class predicate, fully instantiated on affine `N`-space
# (global-forms source)

**What this file is.**  Stage SA.S1 of the statement-assembly plan, at its
honest landing scope: **`IsHodgeClassAn`** — the common-target Hodge-class
predicate of `HodgePilot.HodgePredicate`, instantiated on affine `N`-space
over `ℂ` with **every constituent of the membership constructed and zero
hypothesized inputs**, the forms leg being taken at the *global-forms
source* that `HodgePilot.JunctionForms` ships.  Concretely, the three input
slots of the predicate shape are filled as follows:

* `K` (the analytic-side complex) `:=`
  `StalkDetect.holomorphicDeRhamComplexZ N` — the holomorphic de Rham
  complex of abelian sheaves on the model space `ℂᴺ`, ℤ-reindexed;
* `e` (the augmentation input) `:=` `augmentSingle N` (§1 below) — the
  augmentation `ℂ_const[0] ⟶ Ω^•_an` as a **constructed chain map**, built
  from `StalkDetect.augment` and `StalkDetect.augment_comp_d` by the
  degree-0 single-complex device of `HodgePilot.DiscResolution`.  A plain
  chain map: **no quasi-isomorphism is claimed, hypothesized, or used**
  (that statement is P1, below);
* `u` (the forms input) `:=` `JunctionForms.formsInput N` — the transported
  comparison chain map from the constant-sheaf complex at the *global*
  algebraic de Rham complex of `ℂ[x₁, …, x_N]`, on the Zariski space of
  `Spec ℂ[x₁, …, x_N]`, to the pushforward of the holomorphic de Rham
  complex along `JunctionForms.modelToZariski N`; it is consumed through
  the already-instantiated junction leg `JunctionForms.junctionForms`.

What this file is entitled to claim, in full: *the common-target
Hodge-class predicate fully instantiated on affine `N`-space over `ℂ` at
the global-forms source: every object and every map in the membership is
constructed, and the classical isomorphism statements that would certify a
classical reading are named `Prop`s (in `HodgePilot.HodgePredicate` and
`HodgePilot.DeRhamSheaf`) — P1, P2, P4, P5 open and P3 proved one module
over in `HodgePilot.DeRhamSpaceAgree` — used nowhere.*
Affine `N`-space has no interesting Hodge classes classically — its
positive-degree rational cohomology vanishes — so this rung is an
engineering receipt for the statement pipeline, **not a mathematical
flag**.  Nothing here makes the Hodge conjecture statable.

## The source-complex calibration (what "global-forms source" means)

The predicate `HodgePredicate.IsHodgeClassOfInputs` reads its forms input
`u` off the space-side algebraic de Rham *sheaf* complex
`DeRhamSheaf.deRhamSheafComplexSpaceN` — whose sections over a basic open
`D(f)` are the presented de Rham terms of the *localized* ring.  The
comparison chain map this project possesses
(`JunctionForms.formsInput`, on `HodgePilot.ComparisonAffine`'s
realization calculus) has a different, smaller source: the constant-sheaf
complex `JunctionForms.zarConstComplex N` at the **global** algebraic de
Rham complex `Ω^•_{ℂ[x₁,…,x_N]/ℂ}`.  Realizing *localized* algebraic forms
holomorphically on the analytic non-vanishing loci (analytic `1/f`, a
quotient-rule calculus, cover-dense naturality across the affine site) is
the priced localized-realization stage of the statement-assembly memo, and
is **not performed here**.  Accordingly:

* `IsHodgeClassAn` is **its own predicate**, stated verbatim in the shape
  of `IsHodgeClassOfInputs` but with the constant-sheaf-at-global-forms
  complex as the de Rham-side carrier — the source typed **exactly as
  `HodgePilot.JunctionForms` provides it**;
* **no identification** between `zarConstComplex N` and the de Rham sheaf
  complex is constructed, claimed, or implied anywhere in this file — no
  map between them appears here in either direction;
* consequently this file instantiates neither
  `IsHodgeClassOfInputs` nor `hodgeShapeOfInputs`; it does not discharge
  their input slots for any `A`, and nothing here asserts that it does.

Calibration of the source's meaning: classically, constant sheaves on the
irreducible space `|Spec A|` have no higher cohomology, so the global-forms
hypercohomology computes the cohomology of the global de Rham complex
itself; **no such statement is formalized, claimed, or used here** (it is
recorded, as in `HodgePilot.JunctionForms`, only to say what the source
means).

## Which comparison map, and why (type-match receipt)

`HodgePilot.ComparisonAffine` ships two chain-map spellings of the
comparison morphism and `HodgePilot.JunctionForms` a third; they have
**different sources and codomains**, and only one fits:

* `ComparisonAffine.comparisonChainMapN : algConstComplexN N ⟶
  holomorphicDeRhamComplexN N` — ℕ-indexed, both sides sheaves on the
  *analytic* space `ℂᴺ`; codomain the ℕ-indexed complex.  Not the junction
  shape (no pushforward, wrong index category).
* `ComparisonAffine.comparisonChainMap : algConstComplex N ⟶
  holomorphicDeRhamComplexZ N` — its ℤ-reindexing, still entirely on the
  analytic space.  Not the junction shape (no pushforward: its target is
  the complex itself, not `π_*` of it).
* `JunctionForms.formsInput N : zarConstComplex N ⟶
  (pushforwardAb (modelToZariski N) …).obj (holomorphicDeRhamComplexZ N)`
  — ℤ-indexed, source on the **Zariski** space, codomain the
  **pushforward** of the holomorphic de Rham complex.  This is exactly the
  `u`-slot shape of the junction template `Junction.junctionHyperH`
  (`M ⟶ π_*K` with `M` on the base), and it is the one used here, through
  `JunctionForms.junctionForms`.

## The space calibration

The analytic side of this file is the model space `ℂᴺ`
(`TopCat.of (Fin N → ℂ)`), where `StalkDetect`'s holomorphic de Rham
complex and `StalkDetect.augment` live — not the analytic point-space
`Betti.anTop (Poly N)` of the abstract affine predicate.  The two are
homeomorphic (`Analytic.mvPolynomialHomeomorph`), and the junction leg
used here crosses the water along
`JunctionForms.modelToZariski N = modelToAn N ≫ analyticToZariskiHom (Poly N)`
— the same continuous comparison map as the abstract predicate's,
precomposed with the model identification.  No transport of the predicate
from the model space to `anTop (Poly N)` is performed or claimed here; the
Betti carrier below is `bettiQ (TopCat.of (Fin N → ℂ))`.

## The augmentation input is now constructed — as a map

`augmentSingle N` (§1) fills, on the model space, the `e`-slot that
`HodgePredicate.uLegSpace` consumes: a chain map `ℂ_const[0] ⟶ Ω^•_an`.
The predicate consumes it as a **plain chain map** — quasi-isomorphy is
neither hypothesized nor asserted anywhere in this file.  Whether this map
is a quasi-isomorphism is precisely the several-variable holomorphic
Poincaré statement — P1 of the named-`Prop`s block of
`HodgePilot.HodgePredicate`.  P1 as a named per-space `Prop` is undeclared
and unused here; but on the model space `ℂᴺ` for every `N` this
quasi-isomorphism is a proved theorem
(`PolydiscResolution.quasiIso_resolutionMap`, upgrading the one-variable
`DiscResolution.quasiIso_resolutionMap`), and a certified twin of
`augmentSingle N` — of the *same type* — carrying that quasi-isomorphism
certificate is shipped as `PolydiscResolution.analyticResolutionInput`.
That certified twin is deliberately **not** consumed at this rung: the
predicate here takes `augmentSingle N` as a **plain chain map**, so no
quasi-isomorphism is claimed, hypothesized, or used in this file.

## Quantifier discipline (the `m`-form is the ℚ-span reading)

The span clause of `hodgeShapeAnOfInput` (§6) is the denominator-cleared
form `∃ m : ℤ, ∃ z, m ≠ 0 ∧ m • c = cyc z`.  On the constructed carriers —
which at this rung have only additive structure — this `m`-form **is the
intended ℚ-span reading** of "`c` is a rational multiple of an algebraic
class": it must never be "simplified" to `∃ z, c = cyc z`, which on these
ℤ-coefficient carriers would render the *integral* analogue of the
classical statement — classically FALSE (Atiyah–Hirzebruch, *Analytic
cycles on complex manifolds*, Topology 1 (1962); Kollár's degree
counterexamples).  On the classical carriers (torsion-free and divisible)
the `m`-form and ℚ-span membership agree; the ℚ-module structure on the
Betti carrier making the span form available verbatim is shipped in
`HodgePilot.BettiQModule.instModuleRatBettiQ`, and the equivalence of the
`m`-form with ℚ-span membership is proved there for the abstract and
proper shapes (`hodgeShapeOfInputs_iff_span`,
`hodgeShapeOfInputsProper_iff_span`).  No `iff_span` twin for the
`An`-shape `hodgeShapeAnOfInput` exists yet, so here the `m`-form remains
the ℚ-span reading directly.  The docstring of `hodgeShapeAnOfInput`
restates this discipline.

## The cycle-class input

The parameter `cyc` of `hodgeShapeAnOfInput` is a *free input* standing in
for the general-`p` cohomological cycle class map, which this project does
not possess; it is deliberately a parameter and never an existence-`Prop`.
It is **not** `HodgePilot.Scheme.cycleClass` (RatEquiv): that shipped map
has source the cycle group and target the Chow group, not cohomology.  See
the cycle-class block of `HodgePilot.HodgePredicate` for the full
calibration, including the `p = 1` anchor.  Unlike the abstract shape, the
Noetherian hypothesis on the scheme is *discharged* here: `Spec` of the
polynomial ring is Noetherian (§5), so `hodgeShapeAnOfInput` carries no
hypotheses at all beyond its `cyc` parameter.

## Two carriers named "Betti"

As everywhere in this project, *Betti* below is only a gloss for *sheaf
cohomology of a constant sheaf* (`HodgePilot.Betti`), never a claim about
singular cohomology (`HodgePilot.SingularCohomology`); no comparison
between the two carriers exists at this pin and none is implied here (P4
of `HodgePilot.HodgePredicate`).

## What this file does not contain

No map in this file is claimed to be an isomorphism or a
quasi-isomorphism; no comparison theorem is stated, implied, or
approached; no named `Prop` is proved, assumed, or used — the named
`Prop`s P1–P5 of `HodgePilot.HodgePredicate` occur in this file only
inside documentation; no `Prop` asserts the existence of any input; no
scalar action is claimed for any carrier; no identification of the
global-forms source with the de Rham sheaf complex is made; nothing is
asserted about `anTop (Poly N)`.

## Credits

Assembled entirely from shipped constructions: the predicate shape and its
Betti-side leg (`HodgePilot.HodgePredicate`), the transported comparison
chain map and junction leg on global forms (`HodgePilot.JunctionForms`, on
`HodgePilot.ComparisonAffine`'s realization calculus and
`HodgePilot.Junction`'s template), the holomorphic de Rham complex and its
augmentation (`HodgePilot.StalkDetect`), the degree-0 single-complex
device (`HodgePilot.DiscResolution`), hypercohomology with its naive
filtration (`HodgePilot.Hyper`), sheaf-Betti carriers (`HodgePilot.Betti`),
and Chow groups (`HodgePilot.RatEquiv`, on Raphael Douglas Giles's
order-of-vanishing and cycle infrastructure, with Stefan Kebekus).  Sheaf
cohomology is Joël Riou's `Sheaf.H`; the Noetherianity of the polynomial
ring is Mathlib's Hilbert basis theorem.
-/

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 1000000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry

noncomputable section

namespace HodgePilot.HodgePredicateAn

open HodgePilot HodgePilot.Hyper HodgePilot.Betti HodgePilot.StalkDetect
open HodgePilot.ComparisonAffine HodgePilot.Junction HodgePilot.JunctionForms
open HodgePilot.HodgePredicate

variable (N : ℕ)

/-! ## 1. The augmentation input, constructed

`StalkDetect.augment N : ℂ_const ⟶ Ω⁰_an` is a morphism of sheaves killed
by the differential (`StalkDetect.augment_comp_d`); the degree-0
single-complex device `DiscResolution.singleZeroToReindexZ` assembles it
into the chain map `ℂ_const[0] ⟶ Ω^•_an` that the Betti-side leg
consumes.  This fills, on the model space, the `e`-slot that
`HodgePilot.HodgePredicate` and `HodgePilot.Junction` carry as a named
hypothesis — with a *constructed* map. -/

/-- **The augmentation chain map on `ℂᴺ`**: from the single complex of the
constant sheaf `ℂ` in degree `0` to the (ℤ-reindexed) holomorphic de Rham
complex, with degree-0 component `StalkDetect.augment N` (through the
single/reindexing identifications; receipt: `augmentSingle_f_zero`).  A
constructed chain map, consumed below as a **plain chain map**: **no claim
is made that it is a quasi-isomorphism** — that statement is the
several-variable holomorphic Poincaré statement, P1 of
`HodgePilot.HodgePredicate`'s named-`Prop`s block, undeclared as a named
per-space `Prop` and used nowhere in this file.  On the model space `ℂᴺ`
that quasi-isomorphism is nonetheless a proved theorem for every `N`
(`HodgePilot.PolydiscResolution.quasiIso_resolutionMap`, upgrading the
one-variable `HodgePilot.DiscResolution.quasiIso_resolutionMap`), and a
certified twin of this map of the same type — carrying that
quasi-isomorphism certificate — is shipped as
`HodgePilot.PolydiscResolution.analyticResolutionInput`; it is
deliberately not consumed here. -/
def augmentSingle :
    (CochainComplex.singleFunctor
        (Sheaf (Opens.grothendieckTopology (TopCat.of (Fin N → ℂ)))
          AddCommGrpCat.{0}) 0).obj
        (bettiSheafC (TopCat.of (Fin N → ℂ))) ⟶
      holomorphicDeRhamComplexZ N :=
  DiscResolution.singleZeroToReindexZ (augment N) (augment_comp_d N)

/-- Canonicity receipt for `augmentSingle`: its degree-0 component is
`StalkDetect.augment N`, conjugated by the canonical single-complex and
reindexing identifications.  (The characterizing identity of `augment N`
itself is `StalkDetect.augment_homEquiv`.) -/
theorem augmentSingle_f_zero :
    (augmentSingle N).f 0 =
      (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0
          (bettiSheafC (TopCat.of (Fin N → ℂ)))).hom ≫
        augment N ≫ (Hyper.reindexZXIso (holomorphicDeRhamComplexN N) 0).inv :=
  DiscResolution.singleZeroToReindexZ_f_zero _ _

/-! ## 2. The Betti-side leg, fully instantiated -/

/-- **The Betti-side leg on affine `N`-space, fully instantiated**:
`HodgePredicate.uLegSpace` on the model space `ℂᴺ`, at the holomorphic de
Rham complex and the constructed augmentation input `augmentSingle N` —
coefficient change `ℚ → ℂ`, the `Sheaf.H`-to-hypercohomology bridge, then
transport along the augmentation.  Every constituent is constructed; there
is no hypothesized input.  A constructed additive map; **no claim is made
that it is an isomorphism**.  (*Betti* is, as everywhere in this project,
sheaf cohomology of a constant sheaf, *not* singular cohomology.) -/
def uLegAn (n : ℕ) :
    bettiQ (TopCat.of (Fin N → ℂ)) n →+
      spaceHyperH (TopCat.of (Fin N → ℂ)) (zConstSheaf _)
        (holomorphicDeRhamComplexZ N) (n : ℤ) :=
  uLegSpace (TopCat.of (Fin N → ℂ)) (holomorphicDeRhamComplexZ N)
    (augmentSingle N) n

/-! ## 3. The naive filtration on the global-forms source -/

/-- **The naive (brutal-truncation) filtration of the global-forms
hypercohomology**: `Hyper.sheafHodgeFiltration` of the constant-sheaf
complex at the global algebraic de Rham complex of `ℂ[x₁, …, x_N]`, on the
Zariski space of `Spec ℂ[x₁, …, x_N]` — the de Rham-side filtration of
this file's predicate, in the sense of the source-complex calibration of
the module docstring (the global-forms source, **not** the space-side de
Rham sheaf complex; no identification between the two is made anywhere in
this file).  This is the naive filtration only; **no** degeneration or
Hodge-theoretic statement is made or implied. -/
def globalFormsFiltration (p n : ℤ) :
    AddSubgroup (spaceHyperH (zarTop N) (zConstSheaf _) (zarConstComplex N) n) :=
  sheafHodgeFiltration (zarSite N) (zConstSheaf _) (zarConstComplex N) p n

/-! ## 4. The predicate -/

/-- **The Hodge-class predicate on affine `N`-space, fully instantiated at
the global-forms source** — the first instantiation of the F3 predicate
shape in this repository with *every* constituent constructed and *zero*
hypothesized inputs: a rational class `c : H^{2p}(ℂᴺ, ℚ)` (sheaf-Betti
carrier on the model space) satisfies `IsHodgeClassAn N p c` iff its image
under the fully-instantiated Betti-side leg `uLegAn` lies in the image,
under the junction leg on global forms `JunctionForms.junctionForms` (the
junction template at the transported comparison chain map
`JunctionForms.formsInput N`), of the naive filtration
`globalFormsFiltration` cut at `(p : ℤ)`, in cohomological degree
`((2 * p : ℕ) : ℤ)`.

This is the shape of `HodgePredicate.IsHodgeClassOfInputs` with the
global-forms source in place of the space-side de Rham sheaf complex
(module docstring, source-complex calibration): it is **its own
predicate**, and no instantiation of `IsHodgeClassOfInputs` is performed
or claimed by this file.  Affine `N`-space has no interesting Hodge
classes classically; this definition is an engineering receipt for the
statement pipeline, not a mathematical flag.

This definition is **not** the classical Hodge condition as stated: its
relation to the classical rational-`F^p` condition on weight-`2p`
classes — the *filtration form* of the Hodge-class condition, which on
algebraic de Rham cohomology is the brutal-truncation image by
definition (see `HodgePilot.HodgePredicate`, module docstring (i)) — is
exactly as strong as P1 and P2 of `HodgePilot.HodgePredicate` (P3 is
proved in `HodgePilot.DeRhamSpaceAgree.hyperHdRSpaceAgreement` and not
used here), *plus* the global-forms-vs-localized-forms calibration of
the module docstring, and no stronger; its further reading as the
Clay-text `(p,p)`-*decomposition* condition is additionally exactly as
strong as P6 and P7, and no stronger.  No claim is made that any of the maps
involved is an isomorphism. -/
def IsHodgeClassAn (p : ℕ) (c : bettiQ (TopCat.of (Fin N → ℂ)) (2 * p)) : Prop :=
  uLegAn N (2 * p) c ∈
    (globalFormsFiltration N (p : ℤ) ((2 * p : ℕ) : ℤ)).map
      (junctionForms N ((2 * p : ℕ) : ℤ))

/-- Definitional receipt: `IsHodgeClassAn` is literally the stated
membership — the `uLegAn`-image of `c` lies in the image of the naive
filtration under the junction leg on global forms. -/
theorem isHodgeClassAn_def (p : ℕ) (c : bettiQ (TopCat.of (Fin N → ℂ)) (2 * p)) :
    IsHodgeClassAn N p c ↔
      uLegAn N (2 * p) c ∈
        (globalFormsFiltration N (p : ℤ) ((2 * p : ℕ) : ℤ)).map
          (junctionForms N ((2 * p : ℕ) : ℤ)) :=
  Iff.rfl

/-! ## 5. Noetherianity of affine `N`-space (hypothesis discharged) -/

/-- The carrier of `CommRingCat.of (Poly N)` is a Noetherian ring — the
Hilbert basis theorem, re-registered at the bundled carrier so that
`AlgebraicGeometry.IsNoetherian (Spec (CommRingCat.of (Poly N)))` is found
by instance search (the pin's instance for `Spec` of a Noetherian ring
then fires; the abstract conjecture shape of `HodgePilot.HodgePredicate`
must *hypothesize* Noetherianity for a general algebra, and this
instantiation discharges it). -/
instance instIsNoetherianRingPolyCarrier :
    IsNoetherianRing ↥(CommRingCat.of (Poly N)) :=
  inferInstanceAs (IsNoetherianRing (MvPolynomial (Fin N) ℂ))

/-! ## 6. The conjecture shape over a cycle-class input -/

/-- **The conjecture shape on affine `N`-space, over a cycle-class input**
— *this definition is parameterized over the cycle-class input `cyc` and
is NOT the Hodge conjecture; no instantiation of it is claimed to exist.*

Given a *cycle-class input*
`cyc : CH^p(Spec ℂ[x₁, …, x_N]) →+ H^{2p}(ℂᴺ, ℚ)` (a free parameter,
deliberately never an existence-`Prop`, and **not**
`HodgePilot.Scheme.cycleClass` — module docstring), the shape asserts that
every class accepted by `IsHodgeClassAn` is, after clearing denominators,
in the image of `cyc`: the **denominator-cleared ℚ-span** form
`∃ m ≠ 0, ∃ z, m • c = cyc z`.  On these additive-only carriers the
`m`-form is the intended ℚ-span reading; it must never be "simplified" to
`∃ z, c = cyc z`, which would render the *integral* analogue of the
classical statement — classically false (module docstring, quantifier
discipline).  Every non-`cyc` constituent is constructed, and the
Noetherian hypothesis of the Chow carrier is discharged by §5; `cyc` is
the one remaining input, named by the definition's name.  Affine-space
aside: `𝔸ᴺ` has no interesting Hodge classes classically; this shape pins
types and is not a mathematical flag. -/
def hodgeShapeAnOfInput (p : ℕ)
    (cyc : Scheme.ChowGroup (Spec (CommRingCat.of (Poly N))) (p : ℕ∞) →+
      bettiQ (TopCat.of (Fin N → ℂ)) (2 * p)) : Prop :=
  ∀ c : bettiQ (TopCat.of (Fin N → ℂ)) (2 * p), IsHodgeClassAn N p c →
    ∃ (m : ℤ) (z : Scheme.ChowGroup (Spec (CommRingCat.of (Poly N))) (p : ℕ∞)),
      m ≠ 0 ∧ m • c = cyc z

end HodgePilot.HodgePredicateAn

end
