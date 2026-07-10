# Design memo — THE STATEMENT ASSEMBLY PLAN: the F3 Hodge-conjecture statement file, definition by definition

*2026-07-09 (evening). Recon agent (memo-only; no module shipped). Pin: hodge_pilot
Mathlib (manifest fabf563a, Lean v4.31.0), HEAD `c044eab` (2,263 kernel-audited).
Every load-bearing repo/pin claim below is grep-verified; the decisive assembly
uncertainty is ELABORATION-VERIFIED by scratch compiles under `lake env lean`
(§8 — the F3 predicate SHAPE, the conjecture SHAPE over a cycle-class input, and
the ℚ-action on the Betti carrier: ALL GREEN tonight, zero errors, zero warnings).
This memo designs the statement file the gaga memo's F3 route points at; whether
the assembled result ever earns any stronger description than the one licensed by
its claims ladder is the fresh-eyes audit's call (§6), and this memo says exactly
that.*

---

## 0. Executive summary and verdict

**THE VERDICT SENTENCE.** The F3 statement file is **assembly-grade TODAY at the
inputs-as-hypotheses rung** — its core predicate `IsHodgeClassOfInputs` and the
conjecture SHAPE parameterized over a cycle-class input both **compiled tonight
on the shipped modules** (§8, probe 1–2) — and it upgrades in priced stages:
~1 unit ships the v1 file, ~2–4 units instantiate the predicate honestly on
affine `N`-space (every input constructed), ~8–13 reach honest smooth-affine
scope, ~11–17 the proper-X scope of the gaga memo; the file carries **four named
unproved Props (each with a classical citation, used nowhere) plus one
deliberately-parameterized input (the general-p cycle class map, which must NOT
become an existence-Prop)**, and the hostile-review attack surface (§5) is
enumerable and either defensible-by-docstring or priced-as-work — with the single
largest referee risk being claim drift in the file's own name, which is why the
file should ship as `HodgePilot/HodgePredicate.lean`, not `HodgeConjectureF3.lean`.
"The Hodge conjecture is now statable" remains FORBIDDEN at every rung of this
plan, including after the audit passes: what the audit can award is recorded in
§6/§9, and it is not that sentence.

Headline findings beyond the gaga memo:

1. **The predicate shape is already type-correct on today's HEAD.** Probe 1
   assembles, for affine `A`: u-leg = `toComplexCoeffs` ∘ `sheafHyperHSingleEquiv`
   ∘ `hyperHMap e` (NO quasi-iso hypothesis — F3 uses the augmentation as a plain
   map), v-leg = `deRhamJunctionAn` (Junction.lean), membership of the u-image in
   the v-image of the space-side naive filtration. Compiles with the two campaign
   inputs (`u`, `e`) as hypotheses, junction-discipline-style.
2. **The integral-Hodge trap is real and defused.** A naive "∃ z, cyc z = c"
   conjecture-shape would state the INTEGRAL Hodge conjecture — which is FALSE
   (Atiyah–Hirzebruch; Kollár) — because the constructed carriers have only
   additive structure, where image = ℤ-span ≠ ℚ-span. The denominator-cleared
   spelling `∃ m ≠ 0, ∃ z, m • c = cyc z` is the correct ℚ-span rendering and is
   probe-compiled (probe 2). The ℚ-module hardening that retires even this
   subtlety is probe-priced (probe 3, green): `q • —` via `Sheaf.H.map` of
   multiplication on the constant sheaf.
3. **Two audit-hardening finds in the pin**: `exteriorPower.presentation`
   (Module.Presentation of `⋀[R]^n M`, `LinearAlgebra/ExteriorPower/Basic.lean:197`)
   gives a pin-native route to the "is your presented `DR` really `Ω^p`" bridge
   (attack A4); and the pin has **no projectivity predicate for schemes** (grep:
   zero `IsProjective` in AlgebraicGeometry) — so the proper-vs-projective
   calibration against the Clay-official statement (attack A8) is docstring-only
   at this pin, and must be written.
4. **The conjecture's hypotheses cost zero** (probe 0): `[AlgebraicGeometry.Smooth g]`
   `[IsProper g]` for `g : X ⟶ Spec ℂ` elaborate directly (pin classes at
   `Morphisms/Smooth.lean:62`, `Morphisms/Proper.lean:42`).

---

## 1. Mission questions and the standard applied

Standard: Fulton-1.4 (comparison memo §1) — every DEFINITION in the statement
genuinely constructed; named Prop-valued theorems may be stated unproved but may
not appear inside definitions; vacuously-satisfiable existence-Props are banned
(comparison memo §1(ii)); the gaga memo's F3 common-target formulation (its §3.3)
is the adopted route, with its §6 ladder governing every claim. The five mission
questions are answered in §3 (file contents), §4 (named Props), §5 (attack
surface), §6 (audit protocol), §7 (staging/costs).

---

## 2. Ingredient inventory (all shipped at `c044eab`; source module per item)

| Ingredient | Formal object | Source module |
|---|---|---|
| Hypotheses `X` smooth proper over ℂ | `[AlgebraicGeometry.Smooth g] [IsProper g]`, `g : X ⟶ Spec (CommRingCat.of ℂ)` | pin (probe 0) |
| Analytic point-space | `SPoints`/`toSpace` (any scheme); `anTop A`/`CPoints A` (affine) | AnalyticGlue, Analytic, Betti |
| Betti carrier + coefficient change | `bettiQ`/`bettiC`, `toComplexCoeffs` | Betti |
| π and its cohomology pullback | `analyticToZariskiHom`, `spaceHyperHPullback`, exactness pack | Junction, PullbackCohomology, PullbackExact, HyperPullback |
| ℍ_dR + F^p (site level, THE object) | `hyperHdR`, `hodgeFiltrationDR` (sheaf condition, no sheafification) | DeRhamSheaf (on DeRhamPresheaf/DeRhamLocalize/Hyper) |
| ℍ_dR space-side presentation | `hyperHdRSpace`, `deRhamSheafComplexSpaceN` | DeRhamSheaf |
| Hypercohomology + naive filtration, generic | `sheafHyperH`, `sheafHodgeFiltration`, `sheafHyperHSingleEquiv`, `reindexZ` | Hyper |
| The junction (v-leg template) | `junctionHyperH`, `deRhamJunctionAn`, `junctionToBettiOfInputs` | Junction |
| Quasi-iso invariance (F2 upgrade only) | `sheafHyperHEquivOfQuasiIso` | StalkDetect |
| Model-space analytic de Rham complex + augmentation | `holomorphicDeRhamComplexZ N`, `augment` | StalkDetect (on HolomorphicSheaf) |
| Model-space comparison morphism (u-input germ) | `drRealize`, `comparisonChainMapN`, `comparisonHyperH` | ComparisonAffine |
| n=1 resolution theorem | `analyticDeRhamEquiv` | DiscResolution |
| Manifold structure (chart inputs for future K) | `isManifold_cpoints` etc. | ChartsStandardSmooth, ChartsSmoothAffine, SliceChart, JacobianBridge |
| Chow group + cycle classes-of-cycles | `Scheme.ChowGroup X (p : ℕ∞)`, `cycleClass` (ℤ-coefficients) | RatEquiv (on Cycle/Div) |
| p = 1 cohomological anchor | `chernOneF : H^1(X,O^*) →+ F^1ℍ^2_dR` | CycleClassOne (on DLog) |
| Singular carrier (for the A2 Prop's type) | `singularCohomologyFunctor` | SingularCohomology |
| Hodge-structure side (NOT consumed by the file) | `HodgeStructCat`, polarization semisimplicity, proposed `NeutralTannakianCategory` | SemisimplePack, Tannakian |

Note on the last row: the statement file does NOT import the Hodge-structure
category — the F3 predicate never mentions `HodgeStructCat`. The connection
(the rational Hodge structure ON the constructed cohomology) is a separate,
post-comparison chapter; the file must not imply otherwise.

---

## 3. The file, definition by definition (mission question 1)

**Name decision**: ship as `HodgePilot/HodgePredicate.lean` (the gaga memo's
GG.S4 name). A file named `HodgeConjectureF3.lean` is itself claim drift
(attack A1): the filename appears in module listings, audit logs, and papers
with no room for the rung-3 qualifier sentence. RECOMMENDED: `HodgePredicate.lean`
with a docstring section "The conjecture shape" inside. (If Booker overrides,
the contents below are name-independent.)

Contents, in order, with the source of every ingredient named:

1. **Scope variables.** `variable (A : Type) [CommRing A] [Algebra ℂ A]` for the
   affine core; a second section `variable {X : Scheme.{0}} (g : X ⟶ Spec …ℂ)
   [Smooth g] [IsProper g]` for the proper-X shape (probe 0). Until SA.S3–S5
   land, the proper-X section contains only the junction-template
   instantiations that exist at scheme generality (Junction §4) — clearly
   marked as shapes.
2. **`uLeg A K e n : bettiQ (anTop A) n →+ spaceHyperH (anTop A) … K n`**
   (probe 1, compiled): coefficient change `toComplexCoeffs` (Betti) ∘ the
   `Sheaf.H`-to-hypercohomology bridge `sheafHyperHSingleEquiv` (Hyper) ∘
   `sheafHyperHMap e` along the augmentation input
   `e : ℂ_const[0] ⟶ K` — a plain chain map, NO `QuasiIso` hypothesis. This is
   the gaga memo's `u` (augmentation leg), constructed.
3. **`dRSpaceFiltration A p n : AddSubgroup (hyperHdRSpace …)`** (probe 1,
   compiled): `Hyper.sheafHodgeFiltration` of the ℤ-reindexed space-side de
   Rham complex (DeRhamSheaf) — `F^p ℍ^n_dR`-space-side, the junction's source
   filtration. Site-vs-space policy: the site-level `hyperHdR` (which owns the
   sheaf-condition content) remains THE de Rham cohomology; the predicate is
   stated on the space side because that is where π lives; the agreement is the
   named Prop `HyperHdRSpaceAgreement` (already shipped in DeRhamSheaf), to be
   RETIRED by SA.S2 (§7) — at which point the predicate transports to the
   site-level carrier and this paragraph shortens.
4. **The v-leg**: `deRhamJunctionAn A K u n` (Junction, shipped) — π-pullback
   with the exactness pack + counit, precomposed with `sheafHyperHMap u` along
   the forms input `u : Ω^•-space ⟶ π_*K`. Constructed; input `u` hypothesized
   until SA.S1/S4.
5. **THE PREDICATE** (probe 1, compiled):
   `IsHodgeClassOfInputs A K u e p (c : bettiQ (anTop A) (2*p)) : Prop :=`
   `uLeg A K e (2*p) c ∈ (dRSpaceFiltration A p (2*p)).map (deRhamJunctionAn A K u (2*p))`.
   Every constituent constructed; the two inputs hypothesized and NAMED as the
   chartwise-forms and augmentation inputs (junction discipline). After SA.S1
   the file additionally contains **`IsHodgeClassAn N p c`** — the same
   definition with `K := holomorphicDeRhamComplexZ N` (StalkDetect),
   `e := augment N` (StalkDetect), `u :=` the SA.S1 hookup of
   `comparisonChainMap` (ComparisonAffine) — the first FULLY-instantiated F3
   predicate, on affine `N`-space.
6. **The cycle side.** `Scheme.ChowGroup X (p : ℕ∞)` (RatEquiv) is imported;
   the cohomological cycle class map for general `p` is a PARAMETER
   `cyc : ChowGroup … p →+ bettiQ … (2*p)`, never an existence-Prop
   (comparison memo §1(ii): a bare `∃ map` Prop is vacuously satisfiable and
   silently changes content). The p = 1 constructed anchor `chernOneF`
   (CycleClassOne) is cited in the docstring as the only cycle-class-kind map
   the project owns — with its own calibrations (source `H^1(O^*)`, not `CH^1`).
7. **THE CONJECTURE SHAPE** (probe 2, compiled):
   `hodgeShapeOfInputs … cyc : Prop := ∀ c, IsHodgeClassOfInputs … c →`
   `∃ (m : ℤ) (z : ChowGroup …), m ≠ 0 ∧ m • c = cyc z`.
   Denominator-cleared ℚ-span (finding 2, §0). The docstring states in so many
   words: *this definition is parameterized over a cycle-class input and is NOT
   the Hodge conjecture; no instantiation of it is claimed to exist.* After the
   SA.H1 hardening (ℚ-module structure on `bettiQ`, probe 3) the span clause is
   restated as `∃ q : ℚ, q ≠ 0 ∧ q • c = cyc z`-free form
   (`c ∈ Submodule.span ℚ (Set.range cyc)`), and the `m`-form is kept as a
   proven-equivalent lemma.
8. **The named-Props block** (§4): restated or re-exported in one place with
   their classical citations, plus grep-receipt comments that none is used.
9. **The claim-discipline docstring**: the gaga §6 rung-3 qualifier sentence
   VERBATIM, adapted per shipped scope; the two-carriers rule (sheaf-Betti vs
   singular); the proper-vs-projective calibration (§5 A8); the statement that
   the file's relation to the classical Hodge condition is exactly as strong as
   the named Props and no stronger.

What the file does NOT contain, by design: no `HodgeStructCat` import; no
`Pic`; no `comp` map in either direction; no quasi-iso claims; no isomorphism
claims of any kind; no Prop inside any definition.

---

## 4. The named unproved Props (mission question 2), each with its citation

| # | Prop (type shipped/planned) | Content | Classical citation | Retirement price |
|---|---|---|---|---|
| P1 | `HolomorphicPoincareResolution` (planned, per-space: the augmentation `e` is a quasi-iso) | ℂ_const → Ω^•_an is a resolution | holomorphic Poincaré lemma: Griffiths–Harris, *Principles*, Ch. 0 §2; Voisin I, §2.3 | SCV campaign 5–9 (wall1_poincare W4); n=1 PROVEN (`DiscResolution.analyticDeRhamEquiv`); stage 1 shipped (PolydiscCauchy), stage 2 = sibling in flight |
| P2 | `DeRhamComparisonIso` (planned: the constructed v-composite is bijective) | the analytic-algebraic comparison isomorphism | Grothendieck, *On the de Rham cohomology of algebraic varieties*, Publ. Math. IHÉS 29 (1966); proper case via Serre, GAGA, Ann. Inst. Fourier 6 (1956) | year-plus, grant-scale (gaga §2.3 absence receipts); NEVER on the critical path |
| P3 | `HyperHdRSpaceAgreement` (SHIPPED, DeRhamSheaf) | site-level = space-level ℍ_dR | cohomology along a dense-subsite equivalence (SGA 4 III; Stacks Project, comparison-of-sites lemmas) | ~1–1.5 units (SA.S2): `mapExtAddHom`/derived transport along `sheafEquiv.functor` — equivalences are exact |
| P4 | `SingularSheafComparison` (planned; types exist: SingularCohomology vs Betti) | sheaf cohomology of ℚ_const ≅ singular H^n(−, ℚ) on the analytic point-space | classical for locally contractible spaces: Bredon, *Sheaf Theory*, Ch. III; Godement | "just hard, not blocked" (comparison memo §9); needs own recon post-manifold-flag; guess 6–12 |
| P5 | `BettiDeRhamComparison` (SHIPPED, DeRhamSheaf; composite of P1+P2, smooth affine) | Grothendieck's affine de Rham theorem | Grothendieck 1966 | subsumed by P1+P2; KEEP as commentary Prop, mark as the composite |

Deliberately NOT a Prop: the **general-p cycle class map** (parameterized input,
§3.6 — chern memo prices its construction at 25–40 units, months-scale, its own
campaign) and **projectivity of `X`** (no pin predicate; docstring calibration
only, §5 A8). Adjacent but not carried by this file: `ProperPushforwardDiv`
(RatEquiv; Fulton, *Intersection Theory*, Prop. 1.4 / Stacks 02RS) — it belongs
to the Chow layer and is already stated there.

Prop-statement discipline (audit-enforced): every Prop is a normalization-free
EXISTENCE statement (`Nonempty (… ≃+ …)` or `Function.Bijective` of a
constructed map) — never "∃ an iso with property φ" for any φ that would smuggle
in a period normalization (Tate-twist safety, §5 A7); each is stated, never
proved, never assumed, never used, with a grep receipt in the audit log.

---

## 5. The hostile-review attack surface (mission question 3)

Enumerated as a Buzzard-grade skeptic would fire them; verdict per item:
**defensible** (docstring/receipt suffices) or **needs-work-X** (priced).

- **A1 "You called a file/def 'Hodge conjecture'; it isn't."** DEFENSIBLE only
  via naming discipline: file `HodgePredicate.lean`; `hodgeShapeOfInputs` (not
  `HodgeConjecture…`); rung-3 qualifier verbatim in every docstring/README/post.
  This is the single highest-probability referee hit; it costs zero to defuse
  and is fatal if ignored.
- **A2 "Your 'Betti' is sheaf cohomology; the Clay statement uses singular."**
  needs-work-P4: carried as the named Prop today (types on both sides shipped);
  retirement path = local contractibility of the (chart-equipped) point-space +
  Čech/MV. Docstring: two-carriers rule (comparison memo §9) verbatim.
- **A3 "Inputs-as-hypotheses = HodgeData in disguise / vacuous."** DEFENSIBLE at
  the v1 rung ONLY because (i) the inputs are hypotheses of *definitions*, never
  fields of a stated theorem, (ii) no Prop asserts their existence, (iii) the
  ladder (§9) forbids presenting rung 0 as a statement of anything. RETIRED in
  stages: on 𝔸ⁿ all inputs are constructed after SA.S1 (K and e exist TODAY in
  StalkDetect; u is the hookup); smooth-affine and proper scopes per §7.
- **A4 "Your `DR` is a hand-rolled presentation — prove it's `Ω^p` or the whole
  de Rham side is bespoke."** needs-work-SA.H2 (2–4): bridge `DR ℂ A 1 ≅
  Ω[A⁄ℂ]` (Mathlib `KaehlerDifferential`) and general `p` against the pin's
  `exteriorPower.presentation` applied to the Kähler module (NEW pin find, §0.3).
  Until then: docstring cites the standard presentation (it is the textbook
  generators-and-relations of `Λ^p Ω`, cf. Hartshorne II.8 / Matsumura) and the
  audit checks the four relation families (§6.2).
- **A5 "No scalar structures: `bettiQ` isn't a ℚ-vector space, `ℍ_dR` isn't a
  ℂ-module, your F^p is an AddSubgroup."** Partially DEFENSIBLE: the F3
  membership predicate is scalar-free, and classically the tested subSET equals
  the classical subspace. needs-work-SA.H1 (0.5–1.5, probe 3 green) for the
  ℚ-action on `bettiQ` (needed for the clean ℚ-span, A6); the ℂ-structure on
  `ℍ_dR` is a genuine future item (module-valued hypercohomology) needed by
  NOTHING in the predicate — record as deliberate scope.
- **A6 "Your conjecture-shape secretly states integral Hodge (false: Atiyah–
  Hirzebruch, Kollár)."** DEFUSED: denominator-cleared spelling, probe 2. Audit
  item §6.7 verifies the exact quantifier structure. Note for the audit: on the
  FORMAL carrier (a bare `AddCommGroup`) the `m • c` form and "c ∈ ℚ-span"
  agree classically (the classical carrier is torsion-free divisible); after
  SA.H1 they agree formally — the v1 docstring must state the m-form is the
  intended ℚ-span reading.
- **A7 "Tate twists: Hodge classes live in `H^{2p}(X, ℚ(p))`; your comparison
  normalization is off by `(2πi)^p`."** DEFENSIBLE: no comparison map is
  constructed, so no normalization is chosen; `F^p`-membership is invariant
  under scaling the (classical) comparison by `(2πi)^p` since `F^p` is a
  ℂ-subspace; the named Props are existence-form (§4 discipline) so no twist is
  pinned. Audit cites Deligne, LNM 900, §1 for the twist conventions.
- **A8 "Clay's statement is for PROJECTIVE varieties; yours quantifies proper."**
  DEFENSIBLE-with-docstring, and the docstring is mandatory: the pin has no
  scheme projectivity predicate (grep receipt, §0.3). Calibration to write:
  every projective smooth variety is smooth proper, so the PREDICATE covers the
  Clay objects; the conjecture-SHAPE quantified over all smooth proper X is a
  formally different (a priori stronger) universally-quantified statement than
  the Clay one, and the file must quantify per-X (definitions take X as a
  variable) precisely so that no such global quantification is ever asserted.
  Smooth-proper pure Hodge theory is classical (Deligne, Hodge II/III via
  Chow's lemma), so the predicate is classically meaningful at proper scope.
- **A9 "Site-level vs space-level ℍ_dR differ by an unproven Prop that IS used
  — your predicate reads the space-side object."** needs-work-SA.S2 (1–1.5):
  retire P3 by transport along the `sheafEquiv` equivalence. Until then the
  docstring states the policy of §3.3 explicitly (site-level owns the content;
  space-level is a constructed transport of the same sheaf complex; the Prop
  names the group-level agreement). Note P3 is NOT used inside any definition —
  the predicate is simply STATED on the space-side carrier — so the Fulton-1.4
  bar is not crossed; the attack is about which carrier deserves the name, and
  retirement ends the argument.
- **A10 "Your u, v, e could be arbitrary maps; canonicity is the whole game."**
  DEFENSIBLE via characterizing identities (gaga R6): `drRealize_gen`
  (ComparisonAffine) for the forms germ; adjunction unit/counit provenance for
  the junction legs (Junction §2–3); the augmentation is the unit of the
  degree-0 inclusion (StalkDetect `augment_homEquiv`). Audit item §6.5 checks
  each construction carries its identity as a lemma.
- **A11 "Instance tricks / ULift games / universe games could hide content."**
  DEFENSIBLE: kernel witness (standard three axioms), ULift documented (Betti),
  one `HasDerivedCategory` instantiation point (Hyper G4 discipline).
- **A12 "Index bookkeeping: 2p, ℕ→ℤ casts, reindexZ placement, σ≥p off-by-one."**
  DEFENSIBLE but audit-checked (§6.1): `reindexZ` places `Ω^p` in degree `p`
  (`reindexZXIso`), `ιBrutalTruncGE … p` at the cast `(p : ℤ)`, degree `((2*p : ℕ) : ℤ)`.
- **A13 "Your `ChowGroup` (ℕ∞-codim, grading cut by intersection, no catenary
  hypotheses) isn't Fulton's `CH^p`."** DEFENSIBLE: RatEquiv docstring already
  records the Fulton §1.3 agreement-on-varieties calibration; audit re-checks.
- **A14 "Your predicate's direction (dR → analytic common target) isn't the
  textbook `comp(c⊗1) ∈ F^p`."** DEFENSIBLE: this is exactly the gaga memo's
  F3 route-decision (§3.3 there): with target `Ω^•_an` the equivalence with the
  classical Hodge condition is a classical THEOREM (the textbook presentation
  of the Hodge filtration under the comparison), resting on precisely P1+P2 —
  named, cited, used nowhere. The audit checks this against Deligne, Hodge II,
  §8 / Voisin I, §8.3 (see §6.1).

---

## 6. The definitional-audit protocol for the F3 predicate (mission question 4)

An Opus fresh-eyes audit, run AFTER the target scope's assembly stage and BEFORE
any public claim at that rung. The auditor gets: the file, this memo, the gaga
memo, and NO build-report prose. Checklist, chapter and verse:

1. **The Hodge condition.** Verify against: Voisin, *Hodge Theory and Complex
   Algebraic Geometry I* (2002), Ch. 11 (Hodge classes:
   `Hdg^{2p}(X) = H^{2p}(X, ℚ) ∩ F^p H^{2p}(X, ℂ)`) and Deligne, *Hodge cycles
   on abelian varieties* (LNM 900, 1982), §1 (twist conventions; rational-(p,p)
   ⟺ F^p-membership for weight-2p classes). Check the formal chain: `c` in
   `bettiQ … (2*p)` → `toComplexCoeffs` (= "c ⊗ 1") → membership in the v-image
   of `F^p`. Verify the common-target reading against the classical
   presentation of the filtration under the comparison: Deligne, *Théorie de
   Hodge II* (Publ. Math. IHÉS 40, 1971), §8, and Voisin I, §8.3 (the Hodge
   filtration as the image of `ℍ(σ≥p Ω^•) → ℍ(Ω^•)`); Grothendieck, IHÉS 29
   (1966) for the algebraic-de-Rham side. The auditor must reconstruct, on
   paper, the classical proof that F3-membership ⟺ classical Hodge condition
   GIVEN P1+P2, and confirm the file's docstring claims exactly that and no more.
2. **The de Rham carrier.** The presented `DR ℂ A p` (DeRham.lean): check the
   four relation families (slot additivity, Leibniz, base-constants,
   alternation) present exactly `Λ^p Ω_{A/ℂ}` (Hartshorne II.8; Matsumura,
   *Commutative Ring Theory*, §25–26; cross-check against the pin's
   `exteriorPower.presentation` shape). Check `d` on generators is the exterior
   differential and `d ∘ d = 0` is proved, not imposed.
3. **The sheaf.** `deRhamSheaf`: sections over affines are `DR(Γ(U))` with NO
   sheafification (the sheaf condition proved from the localization theorem —
   Hartshorne II.1.22 / Stacks 01AC pattern); the complex on the site and its
   space-side transport; indexing per A12 (`reindexZ`, `ιBrutalTruncGE`,
   degree casts).
4. **The Betti carrier.** `Sheaf.H` = Ext from `ℤ_const` (Riou) — standard
   sheaf cohomology; the constant sheaf at `ULift ℚ`; the analytic topology
   on points: audit `SPoints`/`CPoints` against the classical analytification's
   point-space and topology (Serre, GAGA, §1–2; SGA 1, XII), incl.
   `affineSPointsHomeomorph` (`𝔸ⁿ(ℂ) ≅ ℂⁿ` euclidean) and functoriality.
5. **Canonicity of the three maps** (A10): each of `u`-input germ
   (`drRealize_gen`), augmentation (`augment_homEquiv`), junction legs
   (adjunction counit, `pullbackConstantSheafIso` by adjoint uniqueness)
   carries its characterizing identity as a compiled lemma.
6. **Hypotheses semantics.** Pin's `Smooth` (smooth of some relative dimension?
   check the class's definition against EGA IV 17) and `IsProper` (separated +
   universally closed + locally of finite type — the pin class; extensionally
   equivalent to EGA II 5.4's finite-type condition since the pin proves
   universally closed ⟹ quasi-compact); the proper-vs-projective
   docstring (A8) present and accurate.
7. **The conjecture shape.** Quantifier audit (A6): the denominator-cleared
   ℚ-span form; `m ≠ 0`; parameterization over `cyc` with the NOT-the-conjecture
   docstring; ℤ-coefficient `ChowGroup` with the ℕ∞-codim calibration (A13,
   Fulton §1.3); Deligne's Clay text (*The Hodge Conjecture*, Clay problem
   description) as the wording reference.
8. **Named-Props hygiene.** Each Prop: existence-form, normalization-free (A7),
   never used — grep receipts (`grep -rn <PropName>` shows only the definition
   and docstrings, zero use sites in terms/proofs).
9. **Claim-discipline sweep.** Grep the file for every forbidden token:
   "statable", "GAGA", comparison-theorem phrasings, "singular" applied to
   sheaf carriers, "Tannakian" (unqualified), "Mumford–Tate", "Hodge
   decomposition", Krull "dim X", "coherent", "Stein", "period", "Picard"/"Pic",
   and — new for this file — any unqualified "the Hodge conjecture" in a
   position describing a shipped object.
10. **Kernel audit.** `#print axioms` for every public declaration: exactly
    `[propext, Classical.choice, Quot.sound]` or fewer; zero warnings on
    `lake build`.

The audit's POSSIBLE awards, stated here so the ladder can cite them: (i)
"definitionally faithful at scope S, modulo the named Props, per the protocol"
— the maximum; (ii) a defect list. What the audit can NEVER award is the
forbidden sentence; the ladder (§9) caps every rung regardless of audit outcome.

---

## 7. Staging and unit costs from HEAD `c044eab` (mission question 5)

Units are Fable builder runs; the two shipped-tonight probes de-risk SA.S0.

- **SA.S0 — `HodgePilot/HodgePredicate.lean` v1** (0.5–1, LOW variance).
  Probe files 1–2 verbatim, namespaced and docstringed per §3: `uLeg`,
  `dRSpaceFiltration`, `IsHodgeClassOfInputs`, `hodgeShapeOfInputs`, the
  named-Props block (§4), rung-0 claim discipline. Compiled shapes exist;
  this is packaging. NOT the flag; it pins the types every later stage must hit.
- **SA.S1 — the 𝔸ⁿ instantiation** (1.5–3, MEDIUM-HIGH; the "ComparisonAffine →
  Junction hookup" from the wave-6 queue). Construct `u` for `A = Poly N`:
  adjunct chain map `Ω^•-space(Spec (Poly N)) ⟶ π_* holomorphicDeRhamComplexZ N`.
  The genuinely new content: realizing LOCALIZED forms (`DR(B_f)` sections over
  `D(f)`) as holomorphic forms on the non-vanishing locus (needs `1/f`
  analyticity — `analyticAt_inv` + the shipped `drRealize` calculus; this is
  the one mathematical joint, probe it in-run first). `e := augment N`,
  `K := holomorphicDeRhamComplexZ N` (both shipped). Deliverable:
  `IsHodgeClassAn N p c` — the first fully-instantiated F3 predicate.
  FALLBACK (cuts the localized realization): instantiate with source =
  ComparisonAffine's constant-at-global-forms complex and `comparisonHyperH` —
  a "global algebraic forms" F3 instance on 𝔸ⁿ, honest but weaker; ~0.5–1.
- **SA.S2 — retire P3** (1–1.5, LOW-MEDIUM). Hypercohomology transport along
  `sheafEquiv.functor` (exact, additive — instance shipped in DeRhamSheaf;
  generic `HyperPullback`-style module). Retires `HyperHdRSpaceAgreement` from
  Prop to theorem; predicate restated on the site-level carrier.
- **SA.S3 — chartwise analytic de Rham complex on `X_an`** (3–5, gated on the
  resolution-assembly recon extension; = gaga GG.S2 general case). Produces
  real `K` + `e` for smooth affine X.
- **SA.S4 — the scheme-level comparison morphism `u`** (2–4; = gaga GG.S3;
  affine slice un-gated before the proper case).
- **SA.S5 — proper charts** (2–3; = W1.S5). Only the proper flag needs it.
- **SA.S6 — scope assembly** (1–1.5 per scope; = gaga GG.S4): instantiate the
  predicate at smooth-affine, then proper scope. THE FLAG at each scope.
- **SA.H1 — ℚ-module hardening** (0.5–1.5, LOW; probe 3 green): `Module ℚ
  (bettiQ X n)` via `Sheaf.H.map` functoriality (comp/add laws), clean-span
  restatement of the shape, equivalence lemma with the m-form.
- **SA.H2 — `DR` ≅ exterior-power-of-Kähler bridge** (2–4, MEDIUM; pin's
  `exteriorPower.presentation` + `KaehlerDifferential`; degree 1 first). Retires A4.
- **SA.H3 — SingularSheafComparison recon** (1, memo-only) → campaign (unpriced;
  guess 6–12). Retires A2/P4. Not gating anything.
- **SA.A — the Opus fresh-eyes audit** (1 Opus run + 0.5–1 fixes) per §6, run
  at each scope rung before any public claim.

**Cut order (cut from the bottom): SA.H3 → SA.H2 → SA.S5+proper-S6 (fallback:
smooth-affine flag) → SA.S1's localized-realization stretch (fallback: the
global-forms 𝔸ⁿ instance) → SA.H1. SA.S0 and SA.A are not cuttable — the file
and its audit ARE the deliverable.** SA.S2 should not be cut once any public
rung-1+ claim is planned (it closes A9 cheaply).

**Totals from tonight**: v1 file 0.5–1; + 𝔸ⁿ-instantiated ≈ 2–4; + smooth-affine
honest F3 ≈ 8–13; + proper X ≈ 11–17 (consistent with the gaga memo's 8–14,
which excluded W1.S5 and the hardening stages); audited, per scope: +1–2.

---

## 8. Probe receipts (all GREEN, `lake env lean` at the pin, 2026-07-09 evening)

Scratch files (shared scratchpad, `sa_` prefix):

| Probe | File | Contents | Result |
|---|---|---|---|
| **0 — hypotheses** | `sa_probe_predicate.lean` §Hypotheses | `variable (f : X ⟶ Spec …ℂ) [AlgebraicGeometry.Smooth f] [IsProper f]` elaborates | **GREEN** |
| **1 — the F3 predicate shape** | `sa_probe_predicate.lean` §Affine | `uLeg` (coefficient change ∘ `sheafHyperHSingleEquiv` ∘ `sheafHyperHMap e`, NO QuasiIso), `dRSpaceFiltration` (site-explicit `sheafHodgeFiltration` unifies with `hyperHdRSpace`), `IsHodgeClassOfInputs` (membership of the u-image in the `AddSubgroup.map` of F^p along `deRhamJunctionAn`) | **GREEN** (2nd try; see SA-G1) |
| **2 — the conjecture shape** | same file | `hodgeShapeOfInputs` over `cyc : Scheme.ChowGroup (Spec A) (p : ℕ∞) →+ bettiQ …`, denominator-cleared ℚ-span (`∃ m ≠ 0 …, m • c = cyc z`), `[IsNoetherian (Spec …)]` | **GREEN** |
| **3 — ℚ-action on the Betti carrier** | `sa_probe_qsmul.lean` | `qSmul q n : bettiQ X n →+ bettiQ X n` := `Sheaf.H.map` of `mulLeft q` on `ULift ℚ` (prices SA.H1; module axioms deliberately not probed — they are the stage) | **GREEN, first try** |

Deliberately NOT probed: the SA.S1 localized realization (its joint is named in
§7 and gets an in-run probe per its brief); the `sheafEquiv` hypercohomology
transport (assembly on verified parts, gaga GG-G2 pattern).

---

## 9. Entitled-claims ladder (verbatim calibration per rung)

0. **After SA.S0 (v1 file)**: "a Hodge-class predicate SHAPE on fully
   constructed carriers, with the two remaining analytic constructions as named
   hypotheses, and a conjecture SHAPE parameterized over a cycle-class input —
   types pinned, nothing asserted to exist." (NEVER drop "shape"; NEVER present
   this rung as a statement of anything; the words "Hodge conjecture" may
   appear ONLY inside "is not the Hodge conjecture"-form qualifiers.)
1. **After SA.S1 (𝔸ⁿ)**: "the common-target Hodge-class predicate fully
   instantiated on affine N-space over ℂ: every object and every map
   constructed; the two classical isomorphism statements that certify its
   classical reading are named unproved Props, used nowhere." (𝔸ⁿ has no
   interesting Hodge classes — say so; this rung is an engineering receipt,
   not a mathematical flag.)
2. **After SA.S3/S4/S6 at smooth-affine scope**: the gaga memo §6 rung-3
   sentence, affine-scoped, verbatim — including its mandatory final qualifier.
3. **After SA.S5/S6 at proper scope (THE FLAG)**: the gaga memo §6 rung-3
   sentence verbatim.
4. **After SA.A at any scope**: append ONLY what the audit's award letter says
   (§6), e.g. "…and a fresh-eyes definitional audit checked the predicate
   against the classical definitions (protocol in the statement-assembly memo)."

FORBIDDEN at every rung, forever within this plan: "the Hodge conjecture is now
statable" (and every synonym); unqualified "we state/formalize the Hodge
conjecture"; any comparison theorem as possessed; "GAGA" except as the name of
P2's fog; Hodge decomposition; "singular" for sheaf-Betti carriers; unqualified
"Tannakian"; reconstruction; category-level semisimplicity; "Mumford–Tate"
beyond Track-B licenses; Krull "dim X"; Fulton 1.4 proven; "Picard group" for
`H^1(O^*)`; presenting `hodgeShapeOfInputs`-style definitions as the conjecture.
This memo itself claims only: the FILE is designed and its shape compiles;
whether the assembled artifact earns any stronger description is the audit's
call, and the audit cannot award the forbidden sentence either.

---

## 10. Risk register and new gotchas

Risks: **R1** claim drift via the file name and the word "conjecture" (fatal,
free to avoid — §3 naming, §9 ladder); **R2** the SA.S1 localized-realization
joint (probe in-run; fallback priced); **R3** the integral-Hodge misspelling if
anyone "simplifies" the span clause (audit §6.7 guards it); **R4** site/space
carrier squabbles in reviews (SA.S2 retires); **R5** sibling collision — this
plan touches none of PolydiscCauchy2/p1s2 files; SA stages consume Junction and
ComparisonAffine read-only until SA.S1's owner is briefed.

New gotchas for the ledger:

- **SA-G1 (`cRingHom` namespace + autoImplicit masking)**: `cRingHom` lives in
  `HodgePilot.DeRhamPresheaf` (NOT exported by opening `HodgePilot.Junction`);
  a missing `open` produced "function expected at `cRingHom` … `?m.3`"
  autoImplicit noise PLUS a spurious downstream `whnf` heartbeat timeout —
  fix the open, and set `maxHeartbeats`/`synthInstance.maxHeartbeats 1000000`
  for statement-assembly files (site-explicit `sheafHodgeFiltration` spellings
  grind at default).
- **SA-G2 (site-explicit filtration unifies with the abbrev)**: to put
  `sheafHodgeFiltration` on the space-side de Rham complex, pass the site
  explicitly as `Opens.grothendieckTopology ((Spec (CommRingCat.of A) :
  Scheme.{0}) : TopCat)` — it then unifies with `hyperHdRSpace`'s inferred
  site, and `AddSubgroup` dot-notation `S.map f` works on the result.
- **SA-G3 (ℚ-action pattern)**: scalar actions on `Sheaf.H`-carriers come from
  `Sheaf.H.map` of coefficient endomorphisms (`AddMonoidHom.mulLeft q` through
  the `AddEquiv.ulift` sandwich — Betti G1 idiom); the Module axioms are
  functoriality laws, not new mathematics.
- **SA-G4 (survey)**: the pin HAS `exteriorPower.presentation`
  (`LinearAlgebra/ExteriorPower/Basic.lean:197`, with `Module.Presentation`
  machinery) — the `DR`-vs-`Λ^p Ω` bridge (attack A4) is
  presentation-to-presentation, not from scratch; the pin has NO scheme
  projectivity predicate (`IsProjective`: zero hits in AlgebraicGeometry) —
  proper-vs-projective calibration is docstring-only.

---

## 11. Decision

**Adopt the §3 file design under the name `HodgePilot/HodgePredicate.lean`.
Launch order: SA.S0 (0.5–1, launchable now — probes are the starter code) →
SA.S1 with its in-run localization probe (1.5–3) → SA.S2 (1–1.5) → SA.H1
(0.5–1.5) → [SA.S3 after the resolution-assembly recon extension] → SA.S4 →
scope assembly SA.S6 → SA.A audit at each scope rung; SA.S5 + proper scope when
W1.S5 is scheduled; SA.H2 when a referee-facing artifact is near; SA.H3 recon
whenever a unit is spare.** The honest verdict is §0's: the statement file is a
designed, probe-compiled, priced object whose every remaining fog bank now has
a name, a citation, a retirement price, and a rung on a ladder that never
reaches — and is never allowed to claim — the forbidden sentence; what the
finished artifact may be CALLED is decided by the §6 audit, not by this memo
and not by any build report.
