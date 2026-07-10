# Design memo — The MINIMAL GAGA requirement: what a statement-grade proper-X Betti–de Rham comparison actually needs (the last uninspected folklore price)

*2026-07-08 (night). Recon agent (memo-only; no module shipped). Pin: hodge_pilot Mathlib
(manifest fabf563a, Lean v4.31.0). Every load-bearing pin claim below is grep-verified in
`.lake/packages/mathlib`; the three decisive uncertainties are ELABORATION-VERIFIED via
scratch compiles under `lake env lean` (§4 — ALL THREE GREEN, zero errors, zero warnings).
This memo prices the last object on the unified wall map carrying an uninspected folklore
price ("GAGA: year-plus, grant-scale"): NOT formalizing Serre's GAGA, but the minimal
analytic-algebraic comparison content that a statement-grade PROPER-X Betti–de Rham
comparison needs.*

---

## 0. Executive summary and verdict

**THE VERDICT SENTENCE.** The minimal statement-grade GAGA content is **not a theorem at
all — it is one constructed morphism of complexes of sheaves,
`c : π⁻¹Ω^•_alg ⟶ Ω^•_an` on `X(ℂ)_an` (the Serre–Grothendieck comparison *morphism*),
plus the derived-transport plumbing to carry `ℍ_dR` across `π`** — and every ingredient
of that plumbing is either already shipped, probe-compiled tonight, or priced-and-bounded:
the folklore "year-plus, grant-scale" price attaches ONLY to proving the map is an
*isomorphism* (Oka coherence + Cartan–Serre finiteness + Stein/dévissage, §2.3 — all
genuinely absent, correctly folklore-priced), and **no statement-grade formulation needs
that isomorphism inside any definition**. Concretely, at this pin:

1. **The map-not-iso boundary is exactly where the cost cliff sits.** Grothendieck's
   proper-X comparison decomposes into four steps (§3.1); the two steps that produce
   MAPS (analytification + the Kähler-universal-property morphism into holomorphic
   forms) cost ≈ 8–14 Fable units on top of the already-mapped Wall-1 campaign; the two
   steps that produce ISO-ness (holomorphic Poincaré resolution; GAGA) cost respectively
   5–9 units (priced, wall1_poincare memo W4) and year-plus (GAGA, unpriced, and after
   this memo *safely deferrable forever* for statement purposes).

2. **Three probe receipts reprice the crossing (§4, all GREEN tonight):**
   (A) the degree-1 comparison morphism exists by `Derivation.liftKaehlerDifferential`
   into analytic 1-forms — compiled on `𝔸ⁿ`, with analyticity of the image;
   (B) inversion of hypercohomology along a quasi-iso is FREE
   (`isIso_Q_map_iff_quasiIso` + postcompose-with-inverse, on our shipped `hyperH`);
   (C) **the wave-2 "confirmed-absent" R2 verdict is REVERSED**: `TopCat.Sheaf.pullback`
   IS exact at the pin (PreservesFiniteLimits + FiniteColimits + Additive all compile;
   they are synthesis-opaque, not absent — recipe in §4). With (C), the pin-native
   `Functor.mapDerivedCategory` (Riou 2024, §2.2 — a survey find all previous memos
   missed) transports `ℍ` along `π⁻¹` with essentially no new mathematics.

3. **The formulation decision (§3.3): the honest statement-grade target is the
   common-target Hodge predicate** `u(c ⊗ 1) ∈ v(F^p ℍ^{2p}_dR)` inside
   `ℍ^{2p}(X_an, Ω^•_an)`, where `u` (augmentation) and `v` (π-transport ∘ c) are both
   constructed and NO iso is used in any definition. Unlike the comparison memo's
   rejected route (e) (target `π⁻¹Ω^•_alg`), this predicate is **classically provably
   equivalent to the Hodge condition** — the two classical isos that certify the
   equivalence (holomorphic Poincaré resolution; the Serre–Grothendieck comparison
   isomorphism) appear as exactly two named unproved Props, used nowhere. This clears
   the Fulton-1.4 definition bar that route (e) failed; it does NOT clear — and nothing
   short of proving the Props ever clears — the standing ban on "the Hodge conjecture is
   now statable" (§6 calibrates what MAY be said).

4. **Cost from tonight's position** (beyond water's edge S4(iii), the W1 charts campaign
   through S5, and the already-queued resolution-assembly recon): **≈ 8–14 units for the
   full proper-X common-target package (F3)**; +5–9 (the priced SCV campaign) upgrades
   it to ONE constructed comparison map in the de Rham→Betti direction (F2) with GAGA
   surviving only as a single named bijectivity Prop of a constructed map. The
   classical-direction map (F1) alone still needs GAGA-the-theorem: year-plus,
   grant-scale, and needed by NOTHING on the statement side.

**Scotty split, headline form**: the π-crossing machinery is *exists-but-unindexed*
(probe C + `mapDerivedCategory` — estimates compress hard); the analytic sheaf layer is
*genuinely absent but priced elsewhere* (Wall 1 memos); GAGA-the-theorem's ingredients
(Oka, Cartan–Serre, Stein theory, ℙⁿ dévissage on either shore) are *genuinely absent*
with zero adjacent infrastructure, and the folklore price for THEM is correct — but they
have now been evicted from the statement-grade critical path. **"Summit 1 as dreamed"
(a fully-constructed proper-X statement) is a quarter-scale question, not a year-scale
one; only the comparison-ISOMORPHISM (and general-p cycle classes, unchanged) remain
year-scale.**

---

## 1. What was actually asked, and the standard applied

The Hodge-class definition for smooth proper `X/ℂ`, `p : ℕ`:

> `Hdg^p(X) = { c ∈ H^{2p}_B(X(ℂ); ℚ) | comp(c ⊗ 1) ∈ F^p ℍ^{2p}_dR(X/ℂ) }`.

Fulton-1.4 standard (comparison memo §1): every DEFINITION in the statement must be
genuinely constructed; a named Prop-valued theorem may be stated unproved but may not
appear inside a definition. The comparison memo (§3.2) proved the boundary theorem:
the one unavoidable ingredient is *a constructed canonical arrow between the ℚ-Betti
world and the filtered algebraic de Rham world*. This memo answers the follow-up it
priced as fog: **how much of GAGA does that arrow force, for proper X?** The answer
requires separating three jobs iso-ness could be doing:

- (i) *defining* `comp` in the classical direction (`H_B ⊗ ℂ → ℍ_dR`) — needs inverting
  the analytic-to-algebraic leg: THIS is where GAGA sits, and only here;
- (ii) *defining* `Hdg^p` — does NOT need `comp` as a function at all: membership
  `comp(c⊗1) ∈ F^p` is classically equivalent to `u(c⊗1) ∈ v(F^p)` in the common
  target (§3.3), which needs only the two forward maps;
- (iii) certifying that the constructed predicate IS the classical Hodge condition —
  a paper-level faithfulness argument resting on the two classical isos, formalizable
  as two named Props and not otherwise entering the artifact.

---

## 2. Survey (all paths relative to `.lake/packages/mathlib/Mathlib/`)

### 2.1 What the project already has (repo, shipped as of `b0ac30a`)

- `AnalyticGlue.lean`: `SPoints sX` — the analytic topology on the ℂ-points of ANY
  ℂ-scheme (cover-free final topology), `affineSPointsHomeomorph`, functoriality, and —
  load-bearing here — **`toSpace : SPoints sX → X` with `continuous_toSpace`**: the
  comparison map `π : X_an → X_Zar` for proper `X` is SHIPPED.
- `Betti.lean`: sheaf-Betti `H^n(X, ℚ)` for arbitrary `X : TopCat` (hence for
  `SPoints sX`) + `toComplexCoeffs` (the `c ⊗ 1` leg). Functoriality was CUT with an
  absence receipt — reversed by probe C, §4.
- `Hyper.lean`: `hyperH`/`hyperHMap`/`hodgeFiltration` at abelian generality +
  `hyperHSingleEquiv` (bridge to `Sheaf.H`) + space-level instantiations — the
  hypercohomology carrier for BOTH shores and for the common target.
- `DeRhamPresheaf/DeRhamLocalize.lean` + S4(iii) in flight: `ℍ^n_dR(X)` + `F^p`.
- `HolomorphicSheaf.lean` (W1 stage, landed tonight per wall map): `O_an` at ω.

### 2.2 Pin finds that reprice the crossing (missed by ALL prior memos)

- **`Algebra/Homology/DerivedCategory/ExactFunctor.lean` (Riou 2024)**:
  `F.mapDerivedCategory : DerivedCategory C₁ ⥤ DerivedCategory C₂` for exact additive
  `F`, WITH `mapDerivedCategoryFactors` (compatibility with `Q`), a `CommShift ℤ`
  instance, `IsTriangulated`, and **`mapDerivedCategorySingleFunctor`**
  (compatibility with `singleFunctor` — exactly the source-object bookkeeping
  `hyperH`-transport needs). Derived functoriality of exact functors is PIN-NATIVE;
  nothing needs hand-rolling. (`Ext/Map.lean`'s `mapExtAddHom`, already in the
  comparison memo, is the `Ext` shadow of this.)
- **`CategoryTheory/Sites/Pullback.lean:120` + `Topology/Sheaves/SheafCondition/
  Sites.lean:179`**: `instance [RepresentablyFlat G] : PreservesFiniteLimits
  (G.sheafPullback A J K)` AND `instance : RepresentablyFlat (Opens.map f)`. The parts
  for exactness of `π⁻¹` are all present; they fail to SYNTHESIZE (def-opaque head +
  a deep `lan` instance that times out) — which is precisely how wave-2's Betti agent
  got a false "confirmed absent". Probe C (§4) compiles the instances in ~10 lines.
- `Topology/Sheaves/Stalks.lean:233–330`: `stalkPullbackHom/Inv/Iso` — presheaf-level
  stalk-of-pullback iso (back-up route; not needed after probe C).
- `RingTheory/Kaehler/Basic.lean:257`: `Derivation.liftKaehlerDifferential` +
  `liftKaehlerDifferential_comp` — the universal property that constructs the
  comparison morphism (probe A).
- `Analysis/Analytic/Polynomial.lean:90`: `AnalyticOnNhd.eval_mvPolynomial` — polynomial
  evaluation is analytic, directly in `eval` form (probe A bonus).
- `Algebra/Homology/DerivedCategory/Basic.lean:296`: `isIso_Q_map_iff_quasiIso` —
  quasi-iso inverts in `D(C)` for free (probe B).

### 2.3 The GAGA-theorem ingredient list — all genuinely absent (receipts)

For the record, what proving iso-ness for proper `X` classically needs, and its pin
status. Greps run over the whole pin unless noted; false-positive hits inspected.

| Ingredient | Grep(s) | Pin status |
|---|---|---|
| GAGA itself, any analytification | `grep -ril "gaga"`, `"analytification"` | **0 hits. Genuinely absent.** |
| Coherent (analytic OR algebraic) sheaf/module theory | `IsCoherent\|CoherentSheaf\|coherent sheaf\|coherent ring`; `ls RingTheory | grep -i coher` | Only the *coherent Grothendieck topology* (condensed-math sense) and `Topology/Coherent.lean` (unrelated). **Genuinely absent — no coherent-module theory even in commutative algebra.** |
| Oka coherence of `O_an` | `grep -rnw "Oka"` | Only `RingTheory/Ideal/Oka.lean` (Oka *predicates* on ideals — unrelated). **Genuinely absent.** |
| Weierstrass preparation/division (convergent) | `grep -rli "weierstrass" RingTheory Analysis` | `RingTheory/PowerSeries/WeierstrassPreparation.lean` (Jz Pan 2025) — **formal, adic-complete-ring version only**. An algebraic skeleton a future convergent version could imitate, NOT usable for Oka directly. Exists-but-different-object. |
| Stein theory / Cartan A/B | `"Stein"` (minus Banach-Steinhaus etc.), `"Cartan's theorem"` (minus Lie) | **0 relevant hits. Genuinely absent.** |
| Cartan–Serre finiteness apparatus | `"Montel"`, Fréchet/distributions | `Analysis/LocallyConvex/Montel.lean` EXISTS (Montel spaces, Heine–Borel); Fréchet-space vocabulary exists (distributions, 2025). The *Schwartz compact-perturbation lemma* and any application to section spaces: **absent**. Vocabulary-only. |
| Dolbeault / ∂̄ | `grep -ril "dolbeault"` | **0 hits** (re-confirms poincare memo). |
| Leray / Čech-computes-derived | `grep -rin "leray"`; read `Sites/SheafCohomology/Cech.lean` | Leray: 0. Riou's 2026 Čech file defines `cechComplexFunctor` ONLY — **no Čech↔derived comparison, no acyclicity notion, no cover-refinement**. Packaging exists; the theorem content is absent. |
| Algebraic-side dévissage inputs: `H^q(ℙⁿ, O(d))`, Serre affine vanishing | `grep -rln "cohomology" AlgebraicGeometry` (case-ins.), `"serre"` in AG | Only `Sites/BigZariski.lean`, `Sites/ElladicCohomology.lean`. **No scheme-cohomology computations of any kind: both the affine vanishing and the ℙⁿ computation are absent.** |
| Properness ⇒ `X(ℂ)_an` compact | (would need proper ⇒ universally closed ⇒ analytic-topology argument) | Absent; also **not needed for any statement-grade item** (it is a GAGA-proof input only). |

**Conclusion of 2.3**: iso-grade content is uniformly genuinely-absent with no adjacent
work streams (matching summit map block 2's "no names identified"). The folklore
year-plus price for the ISO is *confirmed*, not compressed. Everything below is about
how completely the statement side escapes it.

---

## 3. The analysis

### 3.1 Grothendieck 1966 decomposed into its (would-be) GAGA-using steps

Classical proof shape for `H^n(X_an; ℂ) ≅ ℍ^n_dR(X)`, proper smooth `X`:

| Step | Classical content | Needed for STATEMENT? | Needed only for ISO? | Pin/project status |
|---|---|---|---|---|
| **G1** | `X_an` as complex manifold + `π : X_an → X_Zar` | YES (both shores + crossing) | — | `SPoints`/`toSpace` SHIPPED; charts = W1 campaign (S5 proper case +2–3, un-gated by AnalyticGlue) |
| **G2** | `π⁻¹O_X → O_an`, `π⁻¹Ω^p_alg → Ω^p_an` as sheaf MAPS | YES (this IS the minimal GAGA content) | — | Universal property of Kähler differentials: probe A compiled; sheaf-level assembly priced §5 |
| **G3** | Holomorphic Poincaré: `ℂ → Ω^•_an` is a resolution ⇒ `u` iso | NO (u as a MAP is the augmentation, free) | YES (for the one-map F2 form) | n=1 + degree-0 compiled (poincare memo); n≥2 = SCV, 5–9 units, gated |
| **G4** | GAGA: `H^q(X, Ω^p) ≅ H^q(X_an, Ω^p_an)` termwise + spectral/filtration compatibility ⇒ `v` iso | **NO — nothing in any definition** | YES (only for the classical-direction map F1) | Genuinely absent (§2.3); year-plus; **evicted from the critical path by this memo** |

Sub-decomposition of G4 (for the record, so the wall stays precisely named): (a) Oka
coherence of `O_an` (needs convergent Weierstrass division); (b) Cartan–Serre
finiteness of `H^q(compact, coherent)` (Montel + Schwartz perturbation on Čech
cochains); (c) either Cartan B on Stein covers or Serre's ℙⁿ dévissage — noting the
pin has NEITHER shore of the dévissage (no `H^q(ℙⁿ, O(d))` algebraically either);
(d) passage from termwise iso to filtered-`ℍ` iso (triangulated machinery — the one
G4 piece the pin could do today). None of (a)–(d) touches any definition.

### 3.2 Does Čech-on-finite-affine-covers dodge anything? (mission question 2)

**For the MAP: it dodges nothing because nothing needs dodging** — the map is already
cheap via `π⁻¹` + universal property (G2), and the pin's Čech layer (§2.3) has no
comparison theorem to offer anyway.

**For the ISO: no — it renames GAGA, it does not avoid it.** On the common affine
cover `{U_i}`: (i) the algebraic Čech complex computes `ℍ_dR` only given Čech↔derived
+ quasi-coherent affine vanishing — both absent (though same-kind, buildable
machinery); (ii) the analytic pieces `U_i,an` are Stein-like and NOT compact, and
Čech-computes-`H` there is exactly Cartan B — the full Stein wall; (iii) decisively,
**the cochain-level comparison map is nowhere near an iso**
(`Γ(U_an, Ω^p_an) ⊋ Γ(U, Ω^p_alg)`: holomorphic functions vastly outnumber regular
ones), so no termwise argument can conclude — the proper-case iso is irreducibly
global (that globality is what GAGA's finiteness inputs pay for). Even the smooth
AFFINE comparison iso (`ℍ_dR(A) ≅ H^n(Sp(A)^an; ℂ)`) is a deep theorem of the same
paper, needing the Stein layer. **Verdict: the Čech route is not a statement-grade
tool at all, and as an iso-grade tool it is the same wall with different bricks.
Rejected.**

### 3.3 The formulation ladder and the route decision (mission question 1)

Write `u : H^{2p}(X_an, ℂ) → ℍ^{2p}(X_an, Ω^•_an)` for the map induced by the
augmentation `ℂ_const → Ω^•_an` (`hyperHMap` of a cochain map from a single complex —
free given the analytic complex), and
`v : ℍ^{2p}_dR(X) → ℍ^{2p}(X_an, Ω^•_an)` for the composite
(π⁻¹-transport via `mapDerivedCategory`) ∘ (`hyperHMap` of `c : π⁻¹Ω^•_alg ⟶ Ω^•_an`).
Classically `u` is iso (Poincaré resolution) and `v` is iso (the comparison
isomorphism, i.e. what GAGA buys); classically `comp = v⁻¹ ∘ u` and
`comp(c⊗1) ∈ F^p ⟺ u(c⊗1) ∈ v''(F^p)` — an equivalence needing only that `v⁻¹`
exists classically, i.e. a literature citation, never a formal object.

- **F3 — common-target predicate (RECOMMENDED statement-grade target).**
  `IsHodgeClass p c := u (toComplexCoeffs c) ∈ (hodgeFiltration … p (2p)).map v`-shape.
  Every definition constructed; ZERO isos used; the two classical isos appear as two
  named documentation Props (`HolomorphicPoincareResolution`,
  `DeRhamComparisonIso`), cited never as content. **Why this survives the §3.3
  route-(e) execution**: route (e) was rejected because with target `π⁻¹Ω^•_alg` the
  predicate's agreement with the classical Hodge condition is an OPEN mathematical
  question (α has an unassessed kernel; possibly strictly stronger predicate). With
  target `Ω^•_an` the agreement is a CLASSICAL THEOREM (it is literally the textbook
  presentation: Deligne's `F^p H^n(X,ℂ)` is the image of `ℍ^n(σ≥p)` under the
  comparison). The definitional bar (Fulton-1.4) is cleared; the *faithfulness*
  certificate moves from "unknown" (route e — fatal) to "classical, named, unproved
  in Lean" (acceptable in exactly the way the memo's §3.4 documentation-Prop policy
  contemplates, but now load-bearing for the artifact's INTERPRETATION, which the
  claims ladder must and does surface, §6).
- **F2 — one constructed map, de Rham→Betti direction** (`m := u⁻¹ ∘ v`,
  the inverse of the classical comparison). Definable the moment the Poincaré
  resolution quasi-iso is PROVEN: probe B shows the inversion itself is free.
  Needs: SCV campaign (priced 5–9, wall1_poincare W4) + stalk-exactness⇒quasi-iso
  packaging (the queued resolution-assembly recon's core question). **No GAGA.**
  After F2, GAGA's entire residue in the formalization is ONE Prop:
  `Function.Bijective m`. This is the strongest proper-X position reachable without
  new-mathematics-beyond-SCV.
- **F1 — the classical-direction map `comp = v⁻¹ ∘ u` as a function.** The only
  formulation whose DEFINITION needs GAGA (inverting `v`). Year-plus. Needed by
  nothing above; its absence is invisible to F3 and costs F2 only the direction
  convention. **Deferred indefinitely; the folklore price stands, attached here
  alone.**

**Honesty calculus change (the mission's central question)**: yes — the
constructed-map-with-stated-iso formulation changes the calculus, in one precise way:
the project can move from "both shores built, strait named" (water's edge) to "a
fully-constructed conjecture-statement PREDICATE, classically equivalent to the Hodge
condition, with the equivalence resting on exactly two named classical theorems stated
as open Props and used nowhere" (F3), and later to "…exactly one named Prop —
bijectivity of a constructed canonical map" (F2). What does NOT change: "the Hodge
conjecture is now statable" remains FORBIDDEN at every rung — the identification of
the formal predicate with the classical one is exactly as strong as the named Props,
and the paper must say so in those words. The e-trick lesson is honored, not
overturned: what was fatal there was a *possibly-inequivalent* predicate; what is
licensed here is a *classically-provably-equivalent* one with the equivalence's
dependencies surfaced as named Props.

### 3.4 Correction to the comparison memo (recorded for the ledger)

Comparison memo §3.3 described route (e)'s `α : ℍ(X_Zar, Ω_alg) → ℍ(X_an, π⁻¹Ω_alg)`
as "CONSTRUCTED" on the strength of probe B3 (existence of `π⁻¹`). Constructing α on
hypercohomology additionally needs `π⁻¹` EXACT plus derived transport — the very
package wave-2's Betti build then reported absent ("R2 retired as confirmed-absent").
Probe C reverses that retirement: the package exists and compiles; α (and our `v`) are
constructible; Betti functoriality (S1's cut stretch) is un-gated as a bonus. Net: the
memo's claim becomes true a posteriori, and the R2 retirement should be re-annotated
"exists-but-synthesis-opaque; recipe in gaga memo §4".

---

## 4. Probe receipts (all GREEN, `lake env lean` at the pin, 2026-07-08 night)

Scratch files (shared scratchpad, `gg_` prefix):

| Probe | File | Contents | Result |
|---|---|---|---|
| **C — π⁻¹ exactness package** (the crossing's only missing instance, and the R2 reversal) | `gg_probe_pullback.lean` | For `f : X ⟶ Y` in `TopCat`: `RepresentablyFlat (Opens.map f)` (pin instance, fires); **`PreservesFiniteLimits (TopCat.Sheaf.pullback AddCommGrpCat f)`** via `show`-unfold to the `Functor.sheafPullback` head + `haveI reflectsLimits_of_reflectsIsomorphisms` + `haveI := lan_preservesFiniteLimits_of_flat (E := AddCommGrpCat) (Opens.map f)` + `Functor.sheafPullbackConstruction.preservesFiniteLimits` (raised `maxHeartbeats`; bare `inferInstance` head-fails/times out — the Betti agent's false negative); `PreservesFiniteColimits` by `inferInstance`; `Additive` via `additive_of_preservesBinaryBiproducts` + local `preservesBinaryBiproducts_of_preservesBinaryCoproducts` | **GREEN** (7 iterations, all plumbing: name drift `AddCommGrp`→`AddCommGrpCat`, head-unfolding, heartbeats) |
| **B — quasi-iso inversion is free** | `gg_probe_quasiiso.lean` | imports `HodgePilot.Hyper`; `hyperHMap_bijective_of_quasiIso` (for `[QuasiIso f]`, `hyperHMap Z f n` is bijective — `isIso_Q_map_iff_quasiIso` + postcompose `inv`) and `hyperHEquivOfQuasiIso : hyperH Z K n ≃+ hyperH Z L n` | **GREEN** (2nd try; note `C` is an EXPLICIT arg of `isIso_Q_map_iff_quasiIso`) |
| **A — the comparison morphism's germ** | `gg_probe_kaehler.lean` | On `A = MvPolynomial ι ℂ`: analytic-1-form functions `FormFun` made an `A`-module via `RingHom.pi (eval ·)` + `Module.compHom` (+ `IsScalarTower ℂ A`); `dEvalDerivation : Derivation ℂ A (FormFun ι)` (gradient; Leibniz from `pderiv`); **`kaehlerToForms : Ω[A⁄ℂ] →ₗ[A] FormFun ι := liftKaehlerDifferential`** with `kaehlerToForms_D : D p ↦ dEval p` (canonicity witness) and `analyticOnNhd_dEval` (image is analytic, any n) | **GREEN** (several iterations — ALL on smul/`map_add` instance-keying, gotchas §7) |

What deliberately was NOT probed: the `hyperH`-along-`mapDerivedCategory` composite
(all named parts verified present §2.2 — `CommShift`, `Factors`, `SingleFunctor`
compatibilities; it is assembly volume, GG.S1's job, no single lemma load-bearing);
the manifold-forms carrier (GG.S2 gate — belongs to the resolution-assembly recon).

---

## 5. Route decision and staging

**CHOSEN ROUTE: F3 now (common-target predicate; no isos anywhere), architected so F2
is a pure upgrade when/if the SCV campaign lands (probe B makes the upgrade free), F1
never.** Rationale: F3 is the maximal honest statement-grade object; F2's extra cost is
exactly the already-priced W4; F1 buys no statement-grade claim for a year-plus price.

Stages (cut order at the end). Units are Fable builder runs from the post-wave-3
position (assumes: S4(iii) landed; W1.S1–S4 landed or in flight; W1.S5 proper charts
+2–3 when Analytic-Stage-3-dependent work is scheduled; resolution-assembly recon run).

- **GG.S0 — `HodgePilot/PullbackExact.lean`** (0.5–1, LOW variance). Probe C verbatim,
  packaged: the three instances for `TopCat.Sheaf.pullback AddCommGrpCat f` as
  `instance`s (scoped if synthesis-cost demands), + `pullback (constantSheaf) ≅
  constantSheaf` by adjoint uniqueness (`constantSheafAdj`, Sites/ConstantSheaf.lean:70).
  BONUS deliverable (cuttable): restore Betti.lean's cut functoriality stretch
  (`bettiMap f n` via `mapExtAddHom`) — un-gated by this module; separate flag.
- **GG.S1 — `HodgePilot/HyperPullback.lean`** (1–1.5, MEDIUM). Generic transport:
  for exact additive `F : C ⥤ D`, `hyperHMapOf F : hyperH Z K n →+ hyperH (F.obj Z)
  ((F.mapHomologicalComplex _).obj K) n` from `F.mapDerivedCategory` +
  `mapDerivedCategorySingleFunctor` + `CommShift`; naturality in `K`
  (compatibility with `hyperHMap`) and compatibility with `hodgeFiltration` (π⁻¹ of a
  brutal truncation is the brutal truncation of π⁻¹ — termwise, near-rfl). Instantiate
  `F := TopCat.Sheaf.pullback AddCommGrpCat π` (GG.S0). Keep generic: the SAME module
  serves the comparison memo's R4 (`sheafEquiv` transport) for free. `HasDerivedCategory`
  instance discipline per ledger G4 (one instantiation point).
- **GG.S2 — manifold-level `Ω^•_an` on `X_an`** (GATED on the resolution-assembly
  recon, which this memo now tasks with a second question: carrier design for
  chartwise analytic p-forms on a `ChartedSpace`, restriction maps, and d — est. 3–5
  units to build once reconned; the pin's `DifferentialForm` TODO says manifold forms
  are "not defined yet", so this is genuinely absent, bounded, packaging-flavored).
  Deliverable: `CochainComplex (TopCat.Sheaf AddCommGrpCat X_an) ℤ` + augmentation
  from `ℂ_const` (W1 item 3 shape).
- **GG.S3 — `HodgePilot/ComparisonMorphism.lean`** (2–4, MEDIUM-HIGH; run the R2 probe
  of §5a first). The morphism `c : π⁻¹Ω^•_alg ⟶ Ω^•_an`: adjunct form
  `Ω^•_alg ⟶ π_*Ω^•_an` built affine-locally on `AffineZariskiSite` (sections of
  `Ω^p_alg` over `U` ↦ holomorphic p-form on `U_an` via probe A's
  `liftKaehlerDifferential` mechanism in each chart + exterior powers), then adjunction
  (`pullbackPushforwardAdjunction`, in the pin) to get `c`; d-compatibility from
  `kaehlerToForms_D`-style identities (d is determined on generators). The affine-X
  slice of this stage is un-gated EARLIER than the proper case (needs only W1.S4).
- **GG.S4 — `HodgePilot/HodgePredicate.lean`** (1–1.5, LOW-MEDIUM). Assembly:
  `u := hyperHMap` of the augmentation ∘ `hyperHSingleEquiv` from `Betti`'s
  `toComplexCoeffs`; `v := hyperHMapOf π⁻¹ ∘ hyperHMap c` (GG.S1 + GG.S3);
  `IsHodgeClass p c`; the TWO named Props (`HolomorphicPoincareResolution X`,
  `DeRhamComparisonIso X` — Prop-valued, documented as the precise fog, cited
  nowhere); docstring calibration per §6 rung 3. **THE FLAG.**
- **GG.S5 (NOT commissioned; = wall1_poincare W4 + resolution packaging)**: prove the
  n≥2 Poincaré resolution ⇒ `QuasiIso` of the augmentation ⇒ `hyperHEquivOfQuasiIso`
  (probe B) ⇒ define `m := u⁻¹ ∘ v` — the F2 one-map form; retire
  `HolomorphicPoincareResolution` from Prop to theorem.

**Cut order (cut from the bottom): GG.S5 (gated anyway) → S4's proper-X instantiation
(fallback: ship the SMOOTH-AFFINE predicate first — every stage above except W1.S5's
charts works on affine X today, and an affine `IsHodgeClass` is already a first) →
S3 general-chart assembly (fallback: `𝔸ⁿ`/standard-smooth-global patches only, probe-A
verbatim scope) → S0's Betti-functoriality bonus. S0 core, S1 core are not cuttable —
they are also infrastructure for the rest of the wall map (sheafEquiv transport, Betti
functoriality, any future site change).**

**Total (F3, proper X): ≈ 8–14 units** = S0 (0.5–1) + S1 (1–1.5) + S2 (3–5, after its
recon) + S3 (2–4) + S4 (1–1.5) + integration slack; on top of already-mapped W1.S5
(+2–3) and the resolution-assembly recon (1) from the wall map's wave-3 plan. **F2
upgrade: +5–9 (priced elsewhere, gated on the W4 pre-probe). F1: year-plus, untouched,
now needed by nothing.**

### 5a. Pre-briefs for the two probe-able gates

- **R2-probe for GG.S3 (0.5–1 unit, BEFORE briefing S3)**: the quotient-algebra case of
  probe A — for `S = ℂ[x,y]/(xy−1)` (𝔾ₘ, one relation, unit Jacobian), build the
  derivation `S → (analytic 1-forms on CPoints S read through the slice chart)` and
  check `liftKaehlerDifferential` descends (the relation's differential must map to 0
  in chart coordinates — true because the chart parametrizes the zero locus; this is
  the one place the algebra and the IFT interact). GREEN ⇒ S3's mechanism is safe at
  standard-smooth generality. This is **the first probe-able rung of the whole memo**
  and the recommended next scratch compile.
- **Resolution-assembly recon extension (already-queued wave-3 memo)**: add the two
  questions this memo needs answered: (i) carrier for chartwise p-forms on a charted
  space (subtype-of-functions vs ω-sheaf-at-target-`W_p` — the poincare memo's §4.2
  logic extended off model space); (ii) stalk-exactness ⇒ `QuasiIso` packaging for
  complexes of sheaves (homology sheaves via sheafified cokernels; needed only for F2).

---

## 6. Entitled-claims ladder (verbatim calibration; each rung = what may be said)

1. **After GG.S0/S1**: "pullback of abelian sheaves along continuous maps is exact at
   this pin, and (hyper)cohomology is functorial along it — cohomology pullback for
   sheaf-Betti and hypercohomology classes." (NEVER "comparison"; NEVER "GAGA";
   this rung also licenses restoring Betti functoriality.)
2. **After GG.S3 (+W1 charts, affine or proper per scope shipped)**: "the canonical
   morphism from pulled-back algebraic differential forms to holomorphic forms on the
   analytic space — the comparison MORPHISM of the Betti–de Rham theory, as a
   constructed map of complexes of sheaves; we know of no prior such object in a proof
   assistant." (ALWAYS "morphism"; NEVER "comparison theorem/isomorphism"; NEVER
   "analytification of coherent sheaves" — only these specific complexes.)
3. **After GG.S4 (THE FLAG)**: "every object and both canonical maps of the
   Betti–de Rham comparison for smooth proper complex varieties are constructed, and
   the Hodge-class predicate is defined from them; what is not proved — and is stated
   as exactly two named open Props, used nowhere in any definition or proof — is that
   the two canonical maps are isomorphisms (the holomorphic Poincaré resolution in
   several variables, and the coherent analytic-algebraic comparison isomorphism).
   The predicate is classically equivalent to the classical Hodge condition given
   those two classical theorems." (MUST include the last sentence's qualifier
   whenever equivalence is mentioned. NEVER "the Hodge conjecture is now statable";
   NEVER "we state the Hodge conjecture" unqualified — the licensed phrase is
   "a fully-constructed statement classically equivalent to it, equivalence resting
   on two named unproved Props".)
4. **After GG.S5 (if the SCV campaign ever lands)**: "…one of the two Props is now a
   theorem; the comparison is a single constructed map `ℍ^{2p}_dR(X) → H^{2p}(X_an;ℂ)`,
   and the only remaining unproved statement in the package is the bijectivity of one
   constructed canonical map." (STILL not "statable"; STILL no "GAGA" as achievement —
   GAGA is precisely the un-proved bijectivity and must be named as such.)

FORBIDDEN at every rung (standing allowlists + this campaign): **GAGA** (except as the
name of the open Prop); **any comparison theorem** (incl. "de Rham's theorem",
"Grothendieck's theorem", "the comparison isomorphism" as possessed objects);
"analytification of a scheme" outside the AnalyticGlue-calibrated sense; "coherent";
"Stein"; "period" (as a computed pairing); Hodge decomposition; "statable";
"Tannakian" without "ingredients of"; reconstruction; Fulton 1.4 proven;
"Mumford–Tate"; "singular cohomology" for sheaf-Betti carriers (two-carriers
discipline, comparison memo §9, applies verbatim to `u`'s source).

---

## 7. Risk register (with probes)

- **R1 — GG.S3 quotient descent** (the campaign's one genuinely mathematical joint):
  the Kähler lift must descend from the ambient polynomial ring to standard-smooth
  quotients with the target read through slice charts. Probe §5a (𝔾ₘ) kills or
  confirms for 0.5–1 unit BEFORE any S3 brief. Fallback: ship S3 at
  global-standard-smooth scope (probe-A pattern per patch) and record cross-patch
  gluing as the deferred lemma — the affine flag survives.
- **R2 — synthesis cost of the S0 instances** (probe C needed raised heartbeats).
  Mitigation: provide them as defs + scoped instances with the `haveI` recipe inlined;
  never rely on bare `inferInstance` at use sites (gotcha GG-G1).
- **R3 — universe/instance discipline across TWO sheaf categories** (`X_Zar`, `X_an`)
  each with `HasDerivedCategory`: fix ONE instantiation point per module (ledger G4);
  GG.S1 must take the instances as hypotheses, not choose them.
- **R4 — manifold-forms carrier design lock-in** (GG.S2): choosing a carrier that
  orphans `extDeriv_pullback` would poison chart transitions (poincare memo §4.2
  logic). Gate: the extended resolution-assembly recon; do NOT brief S2 before it.
- **R5 — claim drift is the referee-grade risk of this whole campaign**: the F3
  predicate invites "we stated the Hodge conjecture" headlines. The §6 rung-3
  qualifier sentence is MANDATORY in every docstring, README line, and Zulip post that
  mentions the predicate. The named Props exist precisely to make the fog citable.
- **R6 — canonicity documentation**: the faithfulness argument rests on `u`, `v`, `c`
  being THE canonical maps (adjunction units + universal properties), not just some
  maps. Each construction must carry its characterizing identity as a lemma
  (probe A's `kaehlerToForms_D` is the shape); a `v` built from arbitrary choices
  would silently void the classical-equivalence claim.
- **R7 — sibling coordination**: GG.S0/S1 are infrastructure siblings will want
  (sheafEquiv transport, Betti functoriality); ONE owner per module; scratch stays
  `gg_`-prefixed. S2 belongs to the resolution-assembly recon's owner; this memo only
  extends its brief.

---

## 8. Scotty ledger: exists-but-unindexed vs genuinely absent, per ingredient

| Ingredient | Case | Consequence |
|---|---|---|
| `π : X_an → X_Zar`, proper X | SHIPPED (`toSpace`) | zero |
| Exactness of `π⁻¹` + Additive | **exists-but-unindexed** (probe C; synthesis-opaque) | estimates compress: crossing ≈ free; R2 retirement reversed |
| Derived transport of exact functors (incl. single-functor + shift compat) | **exists-but-unindexed** (`mapDerivedCategory`, missed by all memos) | GG.S1 is assembly, not mathematics |
| Quasi-iso ⇒ `ℍ`-equiv | **exists-but-unindexed** (probe B) | F2 upgrade = SCV only |
| Kähler → analytic-forms universal-property map | **exists-but-unindexed** (probe A: `liftKaehlerDifferential` + analytic-polynomial calculus) | comparison MORPHISM is priced, 2–4 units + gates |
| Manifold-level `Ω^•_an` | genuinely absent, bounded (pin TODO) | 3–5 units after its recon |
| n≥2 holomorphic Poincaré | genuinely absent, PRICED elsewhere (5–9) | F2 gate only |
| Oka coherence, Cartan–Serre, Stein/Cartan B, ℙⁿ dévissage (either shore), Čech↔derived, Leray, proper⇒compact | **genuinely absent**, no adjacent streams (receipts §2.3) | folklore year-plus price CONFIRMED — but attached ONLY to F1/iso-grade, which nothing statement-grade needs |

---

## 9. New gotchas for the ledger

- **GG-G1 (pullback exactness is synthesis-opaque, NOT absent — reverses Betti-build
  R2)**: `PreservesFiniteLimits (TopCat.Sheaf.pullback A f)` never fires by
  `inferInstance` (def-opaque head + `lan` instance search that exceeds default
  heartbeats). Recipe: `show` at the `Functor.sheafPullback` head, `haveI
  reflectsLimits_of_reflectsIsomorphisms`, `haveI := lan_preservesFiniteLimits_of_flat
  (E := A) (Opens.map f)`, then `Functor.sheafPullbackConstruction.
  preservesFiniteLimits`; `RepresentablyFlat (Opens.map f)` is a pin instance
  (`SheafCondition/Sites.lean:179`). `PreservesFiniteColimits` DOES fire. `Additive`
  via `additive_of_preservesBinaryBiproducts` + local
  `preservesBinaryBiproducts_of_preservesBinaryCoproducts`. General lesson: before
  declaring an instance "confirmed absent", `show`-unfold the head def and feed the
  chain's noncomputable links by `haveI`.
- **GG-G2 (derived functoriality is pin-native)**: exact additive functors lift to
  derived categories with `CommShift`, triangulated-ness, `Q`-factorization AND
  `singleFunctor` compatibility (`DerivedCategory/ExactFunctor.lean`) — never
  hand-roll; `Ext/Map.lean` is its `Ext` shadow.
- **GG-G3 (smul-lemma instance keying on CLM-valued expressions)**: `rw`/`simp` with
  `add_smul`/`mul_smul`/`smul_smul`/`zero_smul`, and `exact` with underscores, get
  STUCK (`Module ?m ?m`) when the target's `•` lives on `E →L[𝕜] F` — apply them
  FULLY EXPLICIT with the CLM type-ascribed (`add_smul a b (proj i : (ι → ℂ) →L[ℂ]
  ℂ)`). Extends charts-memo G1/G3 from proofs-by-simp to term applications.
- **GG-G4 (generic `map_add`/`map_smul` vs Derivations)**: in `rw`, bare `map_add`
  resolves against FunLike metavars and sticks; use `map_add (pderiv i) p q` (f
  explicit) or the `show … from (pderiv i).map_smul c p` idiom.
- **GG-G5 (`Finset.analyticOnNhd_sum` concludes about `∑ f`, the FUNCTION sum)**: the
  lambda form `fun z => ∑ i, f i z` is the `to_fun` twin
  `Finset.analyticOnNhd_fun_sum`.
- **GG-G6 (module-over-function-ring pattern)**: `Module A ((ι → ℂ) → M)` via
  `RingHom.pi (eval ·)` + `Module.compHom` (note `Pi.ringHom` is deprecated →
  `RingHom.pi`); `poly_smul_apply` is `rfl`; `IsScalarTower ℂ A` by `smul_eq_C_mul +
  eval_C`. Reusable for every "algebraic object acts on analytic sections" carrier in
  GG.S3.
- **GG-G7 (survey)**: Weierstrass preparation EXISTS at the pin but only for
  adic-complete rings (`RingTheory/PowerSeries/WeierstrassPreparation.lean`, Jz Pan
  2025) — a skeleton for a future convergent version, unusable for Oka today; Montel
  spaces exist (`Analysis/LocallyConvex/Montel.lean`) — Cartan–Serre's functional-
  analytic vocabulary is no longer zero, its theorems still are; Riou's 2026 Čech file
  is complex-construction only (no comparison, no acyclicity); `isIso_Q_map_iff_
  quasiIso` takes `C` EXPLICIT.

---

## 10. Decision

**Adopt F3 as the statement-grade proper-X target. Launch order: GG.S0 (probe-C
packaging, 0.5–1, launchable tonight) → the §5a 𝔾ₘ descent probe (0.5–1, the first
probe-able rung) → GG.S1 (1–1.5) → [resolution-assembly recon, extended brief] →
GG.S2 → GG.S3 → GG.S4 (THE FLAG). Do not commission GG.S5 (F2) until wall1_poincare's
W4 pre-probe gate opens; never commission F1.** The honest verdict is §0's: the
folklore "year-plus, grant-scale" price for GAGA is real and confirmed by absence
receipts — and after tonight it prices an OPTIONAL theorem (the iso), not the
statement. The minimal GAGA requirement of a statement-grade proper-X Betti–de Rham
comparison is one constructed morphism of complexes plus named honesty Props, at
quarter-scale cost on machinery that is largely already in the pin or in the repo.
The last uninspected fog bank on the unified wall map now has a name, a split price,
compiled receipts on all three of its cheaply-testable joints, and a first rung.
