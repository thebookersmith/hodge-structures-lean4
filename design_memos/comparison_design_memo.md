# Design memo — The comparison bridge: pricing a fully-stated Hodge conjecture (summit-1 block A5)

*2026-07-08. Recon agent (memo-only; no module shipped). Pin: hodge_pilot Mathlib
(manifest fabf563a, Lean v4.31.0). Every load-bearing pin claim below is grep-verified in
`.lake/packages/mathlib`; the three decisive uncertainties are ELABORATION-VERIFIED via
scratch compiles under `lake env lean` (§4 — ALL THREE GREEN, first-or-second try, zero
sorries). This memo prices summit 1's fog bank: the definitional distance from what we
have to a Hodge-conjecture statement in which every DEFINITION is genuinely constructed.*

---

## 0. Executive summary and verdict

**The verdict sentence (asked for; delivered up front).** A fully-definition-constructed
statement of the Hodge conjecture is NOT reachable at this pin in weeks, and not in months
of the current factory either; it requires upstream infrastructure that does not exist in
Lean anywhere — precisely: (1) a holomorphic structure sheaf and coherent analytic
`Ω^p_an` on `X(ℂ)_an` (Mathlib's `smoothSheaf` is ∞-hardcoded, and the manifold structure
on the ℂ-points of a smooth variety is itself unbuilt), (2) a holomorphic Poincaré lemma,
(3) GAGA-grade coherent comparison to match the filtrations, and (4) a cohomological cycle
class map `CH^p(X) → H^{2p}` for general `p` (Chern-class calculus; the `p = 1` dlog case
is reachable). Items (1)–(3) are what "the comparison isomorphism" costs; item (4) is a
separate, same-size wall the statement also cannot avoid. **However — and this is the
actionable finding — every OTHER definition in the statement is reachable at this pin in
≈ 8–11 Fable units:** the Betti side `H^n(X(ℂ)_an; ℚ)` is definable TODAY (probe-compiled
tonight, §4), and the algebraic side — scheme-level de Rham hypercohomology `ℍ^n_dR(X)`
with its Hodge filtration `F^p` by brutal truncation — is a staged build on machinery the
pin already has (`AffineZariskiSite` + `sheafEquiv`, derived-category `Ext`, our
`DeRham.lean`). The recommended play is to build BOTH SIDES to the water's edge, so that
the remaining fog is exactly two named canonical maps and nothing else.

**Three probe receipts that reprice the block (all compiled, §4):**
1. Sheaf-theoretic Betti cohomology `H^n(X, ℚ)` (Ext from the constant sheaf, Riou's
   `Sheaf.H`) instantiates at this pin for an arbitrary topological space — instances fire
   automatically for small sites — including `X = CPoints A` and the Zariski space of any
   scheme, with the coefficient map `H^n(X,ℚ) → H^n(X,ℂ)` constructed.
2. Hypercohomology of a cochain complex of sheaves is a ~10-line DEFINITION at this pin
   (morphisms in the derived category from the shifted single object), with functoriality
   along chain maps, and it provably recovers `Sheaf.H` on single complexes via
   `Ext.homEquiv`. "No hypercohomology in Mathlib" is now a packaging statement, not an
   infrastructure gap.
3. The sheaf pullback `π⁻¹` along our comparison map `toZariski : CPoints A →
   PrimeSpectrum A` exists at the pin (`TopCat.Sheaf.pullback`).

---

## 1. The honesty boundary: where the comparison sits

Standard (Fulton-1.4 precedent): a named Prop-valued theorem may be stated unproved;
every DEFINITION appearing in the conjecture's statement must be genuinely constructed.
This is exactly the line lean-dojo's `HodgeData` crosses (axiomatized `cycleClass` and
comparison fields) and the line we must not cross.

The classical statement. For `X` smooth proper over ℂ and `p : ℕ`:

> Hdg^p(X) := { c ∈ H^{2p}_B(X(ℂ); ℚ) | comp(c ⊗ 1) ∈ F^p ℍ^{2p}_dR(X/ℂ) };
> every c ∈ Hdg^p(X) is a ℚ-linear combination of cycle classes of algebraic cycles.

Definition-load-bearing objects, one by one:

| Object | Status at pin | Verdict |
|---|---|---|
| `X` smooth proper over ℂ | `AlgebraicGeometry.Smooth` (Morphisms/Smooth.lean:62), `IsProper` (Morphisms/Proper.lean:42), `IsProper (Proj.toSpecZero 𝒜)` proven (ProjectiveSpectrum/Proper.lean:368) | **IN THE PIN** — the hypotheses of the conjecture cost zero |
| `H^{2p}_B(X(ℂ); ℚ)` | sheaf-Betti definable today (probe B1); singular functor lands with today's sibling; both need `X(ℂ)_an` for proper `X` = Analytic Stage 3 (~2 runs, already briefed in analytification memo §5) | **REACHABLE** |
| `ℍ^{2p}_dR(X/ℂ)` + `F^p` | hypercohomology packaging probe-compiled (B2); scheme-level `Ω^•` sheaf = staged build on `AffineZariskiSite` + `DeRham.lean` (§5 route C) | **REACHABLE** (3–4.5 units, one real math risk) |
| `comp` | the fog bank. Analysis in §3. If `Hdg^p` is defined via comp, comp must be CONSTRUCTED — a stated Prop cannot appear in a definition | **NOT REACHABLE at this pin** (upstream infrastructure named in §3.4) |
| `CH^p(X)` | RatEquiv.lean (shipped) | **DONE** |
| cycle class `CH^p → H^{2p}` | absent in any proof assistant (block 10); `p = 1` dlog route reachable (§7.3); general `p` needs Chern calculus | **NOT REACHABLE for general p without its own campaign** |

**The boundary theorem of this memo** (route-(b) answer): *the one unavoidable ingredient
for "rational (p,p)" is a constructed canonical map between the ℚ-Betti world and the
filtered algebraic de Rham world.* Every formulation that avoids constructing it either
(i) parameterizes the statement over comparison data — HodgeData in disguise, fails the
standard; (ii) quantifies over isos with a definable characterizing property — no
pin-definable property is known to characterize the comparison (the only classical
characterizations go through integration or the analytic resolution, i.e., the same
missing infrastructure), and a vacuously-satisfiable property silently changes the
mathematical content; or (iii) defines a DIFFERENT (constructed) Hodge predicate whose
agreement with the classical one is itself an unproven Prop — see §3.3 for the one
genuinely new such trick this pin enables, and why it is rejected as a headline.

---

## 2. Survey: what the pin has (verification + extensions of the known inventory)

All paths relative to `.lake/packages/mathlib/Mathlib/`.

**Verified as briefed** (spot-checked again this run):
- Singular homology + homotopy invariance + `HomologyPretheory`:
  `AlgebraicTopology/SingularHomology/{Basic,HomologyZero,HomotopyInvariance,HomotopyInvarianceTopCat}.lean`, `AlgebraicTopology/EilenbergSteenrod.lean`.
- `opFunctor`/`homologyOp`/`linearYoneda` ingredients (sibling's singular-cochain kit).
- `CategoryTheory/Sites/SheafCohomology/{Basic,Cech,MayerVietoris}.lean` — and
  MayerVietoris is a full LONG EXACT SEQUENCE for `Sheaf.H'` over any
  `MayerVietorisSquare` (read this run; better than "exists").
- Coends present; **de Rham absent** (ours is first); **hypercohomology: zero hits
  pin-wide** for `hypercohomology` (re-verified) — but see probe B2;
  **comparison theorems of any kind: none** (no `GAGA`, no analytification, no
  de Rham–singular anything).

**NEW finds this run (the summit map and both sibling memos missed all of these):**
1. **`AlgebraicGeometry/Sites/SmallAffineZariski.lean`** — `X.AffineZariskiSite` (objects:
   affine opens; arrows: basic-open inclusions `D(f) ⟶ U`), its Grothendieck topology
   (covers = `Ideal.span s = ⊤`, i.e., the algebraic cover condition), and
   **`sheafEquiv : Sheaf (grothendieckTopology X) A ≌ TopCat.Sheaf A X`** (line 204) — a
   dense-subsite equivalence with the honest Zariski site. This is the single biggest
   repricing: a sheaf on a scheme can be BUILT affine-locally with purely ring-theoretic
   restriction maps (localizations) and transported. The scheme-level de Rham complex
   becomes "our `DeRham.map` along localization maps + a localization theorem", not a
   gluing nightmare.
2. **`AlgebraicGeometry/Modules/Tilde.lean`** — `tilde M : (Spec R).Modules` with
   `IsLocalizedModule.Away f` on basic-open sections (line 175) and stalk theory: the
   affine sheaf-condition engine, already done for arbitrary modules.
3. **`Algebra/Homology/DerivedCategory/Ext/Map.lean` (Guan/Wang 2025)** —
   `Functor.mapExtAddHom : Ext M N k →+ Ext F(M) F(N) k` for an exact functor `F`.
   Combined with `TopCat.Sheaf.pullback` (`Topology/Sheaves/Functors.lean:91`, with
   pullback-pushforward adjunction at line 103), this is the pin-native route to
   **cohomology pullback along continuous maps**: `H^n(Y,F) → H^n(X,f⁻¹F)` = `mapExtAddHom
   (pullback f)` composed with the iso `f⁻¹ℤ_const ≅ ℤ_const` (uniqueness of left
   adjoints). Betti functoriality — needed for functoriality of the statement in `X`, and
   someday for the comparison's naturality — is buildable, not fantasy.
4. **`IsProper (Proj.toSpecZero 𝒜)`** (`ProjectiveSpectrum/Proper.lean:368`, needs only
   `Algebra.FiniteType (𝒜 0) A`) plus the `Smooth` class — the conjecture's hypotheses
   are free, and ℙⁿ is a certified proper example.
5. **`Topology/Homotopy/LocallyContractible.lean`** — `LocallyContractibleSpace` (new).
   First stone of the eventual singular ≅ sheaf-Betti comparison (that theorem needs `X_an`
   locally contractible; for smooth `X` this classically comes from the manifold
   structure — same upstream wall, but the target-side vocabulary now exists).
6. **`Analysis/Complex/CauchyIntegral.lean`** — `circleIntegral.integral_sub_inv_of_mem_ball`
   (`∮ (z-w)⁻¹ = 2πi`): ONE honest period of an algebraic variety (`dX/X` on 𝔾ₘ) is
   computable at this pin (§7.4).
7. `IsGrothendieckAbelian.hasExt` (`CategoryTheory/Abelian/GrothendieckCategory/HasExt.lean:36`)
   + the small-site instance (`GrothendieckAxioms/Sheaf.lean:72`): for `Opens X` sites the
   entire `HasSheafify`/`HasExt` chain synthesizes AUTOMATICALLY (probe B1 receipt) — the
   EllAdicCohomology file's manual instance is only needed for non-small sites.

---

## 3. The routes, evaluated

### 3.1 Route (a): full comparison `H_sing ⊗ ℂ ≅ ℍ_dR` — REJECTED at this pin

Grothendieck's theorem is analytic. Its proof-shape (and there is no known algebraic
shape) is: ℂ_const → Ω^•_an is a resolution on `X_an` (holomorphic Poincaré lemma), so
`H^n(X_an, ℂ) ≅ ℍ^n(X_an, Ω^•_an)`; then GAGA gives `ℍ^n(X_an, Ω^•_an) ≅ ℍ^n(X_Zar,
Ω^•_alg)` for proper `X` (for smooth affine, a separate argument). Every stage needs the
holomorphic sheaf world on `X(ℂ)_an`:
- **`O_an` itself**: Mathlib's manifold structure sheaf hardcodes smoothness `∞`
  (`Geometry/Manifold/Sheaf/Smooth.lean:95` — analytification memo G7); the ω-refactor is
  a real upstream item, AND before it applies at all, `X(ℂ)_an` must be a complex
  manifold — i.e., the smooth-locus chart theorem (implicit function theorem for
  ℂ-points of a smooth variety). Nobody has this; it is the true GAGA-lite start line.
- **Poincaré lemma**: absent even in the smooth-real world (Kudriashov's 2023 roadmap,
  stalled; summit map block 6).
- **GAGA**: no trace anywhere (block 2).

**Smooth affine first?** Yes in principle (no GAGA needed for the affine statement,
`H^n_dR(B) ≅ H^n(Sp(B)^an, ℂ)`), but the map still needs either the analytic resolution
or integration over smooth chains — the same missing layer. **Honest reachable fragments
at this pin**: (i) the 𝔾ₘ period computation (§7.4) — a number, not a map; (ii) the
`evAlgHom` germ (Analytic.lean, shipped) — regular functions are continuous, the degree-0
shadow of `π⁻¹O_alg → O_an`. Nothing map-of-cohomologies-shaped is reachable. Timescale
for (a) proper: infrastructure Mathlib itself does not have on any visible roadmap —
year-plus, co-developed upstream, not a factory campaign.

### 3.2 Route (b): filtration-only formulations — the unavoidable ingredient isolated

Could `Hdg^p` live entirely inside one world? Inside de Rham: needs the rational
structure — but "the ℚ-span of periods-normalized classes" has no algebraic definition
(that transcendence is the POINT of periods); the only sources of a ℚ-structure on
`ℍ_dR` are comp itself or integration. Inside Betti: needs `F^p` on `H^{2p}_B ⊗ ℂ` — the
only sources are comp (pulling the algebraic filtration) or the analytic/harmonic
theory (blocks 6/7 — dead/stalled). **Conclusion: the unavoidable ingredient for
"rational (p,p)" is one constructed canonical arrow between the two worlds**, in either
direction, at the level of `H^{2p}` for proper smooth `X`. Everything else in the
statement is decoration around that arrow. This is the sharpest form of "A5 is the last
unknown" — with the one caveat that the cycle class map (block 10) is a SECOND
unavoidable constructed object the summit framing tends to fold into A5; it is priced
separately (§7.3).

### 3.3 Route (e-trick): the common-target formulation via `π⁻¹Ω^•_alg` — NEW, explored, REJECTED as headline

This pin (probe B3 + `TopCat.Sheaf.pullback`) enables a formulation nobody has priced:
on `X_an` there is a genuine map of complexes `ℂ_const → π⁻¹Ω^•_alg` (the algebra unit
into degree 0; `d ∘ unit = 0` since `d` kills constants), giving a CONSTRUCTED
`β : H^{2p}(X_an, ℂ) → ℍ^{2p}(X_an, π⁻¹Ω^•_alg)`; and the site-comparison map gives a
CONSTRUCTED `α : ℍ^{2p}(X_Zar, Ω^•_alg) → ℍ^{2p}(X_an, π⁻¹Ω^•_alg)`. Define:
`c` is Hodge iff `β(coeff(c)) ∈ α(F^p ℍ^{2p}_dR)`. Every definition constructed; no
comparison theorem used. **Why rejected**: chasing the classical diagram (through
`π⁻¹Ω_alg → Ω_an`, which exists only on paper) shows this predicate IMPLIES the classical
Hodge condition but is only equivalent if the paper-map's `ℍ`-level kernel misses the
relevant classes — an un-assessed, non-standard mathematical question (`π⁻¹` of coherent
sheaves on the analytic topology is a wild object; `α` is certainly not iso for constant
sheaves and there is no literature for this hybrid). A possibly-strictly-smaller Hodge
set makes the stated conjecture possibly WEAKER than the Hodge conjecture; labeling that
"the Hodge conjecture" fails our own standard. Verdict: record as a curiosity; it may
have a future as a technical lemma inside a real comparison proof; do not build a
statement on it. (Cost if ever wanted: ~2 units on top of S1–S4.)

### 3.4 Route (d): the period-pairing dodge — boundary analysis

"Integration of algebraic forms over singular cycles as a STATED pairing Prop": a stated
Prop cannot appear in a definition, so this buys definitional ground ONLY if the pairing
appears purely on the theorem side — and it cannot, because `Hdg^p` needs it (§3.2). A
CONSTRUCTED period pairing is exactly as expensive as route (a)'s integration leg (smooth
chains, Stokes, smooth approximation of continuous simplices — none in the pin, and the
`extDeriv` normed-space forms are the only neighbor). **Where (d) legitimately lives**:
Fulton-1.4-style documentation Props — e.g., a named
`BettiDeRhamComparison : Prop` (∃ a natural ℂ-linear iso for smooth proper X compatible
with coefficient change) recorded next to the two constructed sides, cited never as
content, only as the precise name of the fog. Cheap (0.2 units inside S4), honest,
useful for the paper's "what remains" section. Approved in that role only.

### 3.5 Route (c): hypercohomology / two-sided water's edge — **RECOMMENDED**

Build every constructible ingredient, so the statement's missing pieces are exactly the
two canonical arrows. Staging in §5. What makes it newly cheap: probes B1/B2/B3 +
`AffineZariskiSite`/`sheafEquiv` + `Ext/Map` (§2). What it buys: §8's claims ladder,
culminating in the strongest sentence this program can honestly say short of the
statement itself — *both sides of the Hodge-conjecture comparison fully constructed,
first in any proof assistant, with the remaining gap reduced to two named maps.*

---

## 4. Probe receipts (all GREEN, `lake env lean` at the pin, 2026-07-08)

Scratch files (shared scratchpad, `a5_` prefix per gotcha G6):

| Probe | File | Contents | Result |
|---|---|---|---|
| **B1** | `a5_probe_betti.lean` | `qConst X`/`cConst X` (constant abelian sheaves via `constantSheaf` on `Opens.grothendieckTopology X`, `X : TopCat.{u}`); `bettiQ X n := (qConst X).H n : Type u` with `AddCommGroup` by `inferInstance` (the `IsGrothendieckAbelian`/`HasExt` chain fires automatically); coefficient map `toComplexCoeffs : bettiQ X n →+ (cConst X).H n` via `Sheaf.H.map` of `(constantSheaf _ _).map` of `AddEquiv.ulift`-transported `Rat.castHom ℂ`; instantiation `bettiQ (TopCat.of S) n` for `S : Scheme.{u}` | **GREEN** (one iteration: hand-rolled `ULift` hom fails defeq — gotcha G1) |
| **B2** | `a5_probe_hyper.lean` | `hyperH Z K n := ShiftedHom ((DerivedCategory.singleFunctor C 0).obj Z) (DerivedCategory.Q.obj K) n` for any abelian `C` `[HasDerivedCategory]`; `AddCommGroup (hyperH Z K n)` (unfold + infer); `hyperHMap` (functoriality along chain maps `K ⟶ L` — the shape that will eat the truncation inclusion `σ≥p Ω^• ⟶ Ω^•`); **`Abelian.Ext Z F n ≃ hyperH Z (single F) n := Ext.homEquiv`** — hypercohomology provably extends `Sheaf.H`; instantiation on `Sheaf (Opens.grothendieckTopology X) AddCommGrpCat` via `letI := HasDerivedCategory.standard` | **GREEN, first try** |
| **B3** | `a5_probe_an.lean` | imports `HodgePilot.Analytic`; `analyticBettiQ A n` := sheaf-Betti `H^n` of `TopCat.of (CPoints A)` — **`H^n(X(ℂ)_an, ℚ)` of an affine complex variety is definable TODAY**; `piMor : TopCat.of (CPoints A) ⟶ TopCat.of (PrimeSpectrum A)` from `toZariski`/`continuous_toZariski`; `pullbackAlong := TopCat.Sheaf.pullback AddCommGrpCat (piMor A)` — π⁻¹ exists | **GREEN, first try** |

---

## 5. Staging (recommended route C; S2 is the analytification memo's Stage 3, unchanged)

- **S1 — `HodgePilot/Betti.lean`** (ONE run; brief §6.1). Sheaf-theoretic Betti
  cohomology of a topological space with ℚ (and ℂ) coefficients; coefficient change;
  the analytic junction `H^n(X(ℂ)_an, ℚ)` for affine `X`; stretch: cohomology pullback
  along continuous maps via `mapExtAddHom` + `TopCat.Sheaf.pullback`. Starter: probes
  B1 + B3 verbatim. Independent of the sibling's singular module; the two carriers
  coexist (claim discipline §9).
- **S2 — Analytic Stage 3** (~2 runs + 1 probe; brief exists in analytification memo §5).
  `X(ℂ)_an` for quasi-projective/proper `X`. After S2, S1's junction upgrades to proper
  `X` — the Betti side of the conjecture is then DONE.
- **S3 — `HodgePilot/Hyper.lean`** (1–1.5 runs; brief §6.2). Hypercohomology `ℍ^n(Z, K)`
  at abelian-category generality + truncation filtration `F^p ℍ^n := AddMonoidHom.range
  (hyperHMap ι_p)` with `ι_p : stupidTrunc ⟶ K` hand-rolled (de Rham memo R3 recipe,
  ℤ-indexed via `embeddingUpIntGE`). Starter: probe B2.
- **S4 — `HodgePilot/DeRhamSheaf.lean` campaign** (3–4.5 runs; NEEDS the R1 probe first).
  (i) the de Rham presheaf on `X.AffineZariskiSite`: `U ↦ DR (Γ(X,U)) p`, restriction =
  `DeRham.map` along the (localization) algebra maps of arrows — pure DeRham.lean
  functoriality (1 run); (ii) **the localization theorem `DR(B_f) ≃ (DR B)_f`** — the one
  real math risk of the whole route (R1, probe below); degree ≤ 1 is Mathlib's
  `isLocalizedModule_of_isLocalizedModule`; general degree via the presented model
  (localization of a presented module = presented module over `B_f` with the same
  generators/relations — Finsupp-level, killer-trick style) (1–2 runs); (iii) sheaf
  condition on the span-⊤ topology from (ii) (Tilde.lean is the pattern), transport along
  `sheafEquiv`, forget to `AddCommGrpCat`, assemble `deRhamSheafComplex X :
  CochainComplex (Sheaf …) ℤ`, define `ℍ^n_dR(X) := hyperH (const ℤ) (deRhamSheafComplex X) n`
  and `F^p` via S3 (1–1.5 runs). Also here: the named documentation Props (§3.4) —
  `BettiDeRhamComparison`, and the honest degeneracy remark (affine degeneracy is a
  THEOREM in DeRham.lean's Stage-2 scope; scheme-level nondegeneracy is claimed NOWHERE).
- **S5 (optional, separate campaign, own memo)** — `p = 1` de Rham cycle class (block-10
  first flag): `dlog : O_X^* → Ω^1` chain map into `σ≥1Ω^•[1]`, `Pic(X) = H^1(X, O^*)`
  (Picard-group-as-cohomology needs its own recon — not surveyed this run), composite
  `CH^1 → Pic → ℍ^2(σ≥1) → F^1ℍ^2_dR`. 2–3 units, real risk, spectacular flag ("first
  cycle class map into a cohomology theory in a proof assistant"). NOT load-bearing for
  S1–S4.

Cut order across the route: S5 first, then S4(iii) transport polish (ship
AffineZariskiSite-level ℍ if `sheafEquiv` transport fights), then S1's functoriality
stretch. S1/S3 cores and S4(i) are not cuttable — they ARE the deliverable.

## 6. First two builder briefs

### 6.1 S1 brief — `HodgePilot/Betti.lean`

Write ONLY `HodgePilot/Betti.lean`. Build `lake build HodgePilot.Betti`; grep the WHOLE
log for `error` and `warning`; scratch axiom-audit every public declaration (expect the
standard three; `Ext`/`Sheaf.H` machinery is `Classical.choice`-heavy — fine). Starter
code: `a5_probe_betti.lean` + `a5_probe_an.lean` VERBATIM (compiled tonight), namespace
`HodgePilot.Betti`. Deliverables in cut order (cut from the bottom):
1. `bettiSheaf X R`-style constant-sheaf packaging (ℚ and ℂ; keep the `ULift` +
   `AddEquiv.ulift` idiom, gotcha G1) + `bettiQ X n` + `AddCommGroup` instances.
2. Coefficient change `toComplexCoeffs` (B1 pattern) + additivity lemmas.
3. Analytic junction: `analyticBettiQ A n` for `[CommRing A] [Algebra ℂ A]` (B3).
4. `H^0` sanity: for `X` with a terminal-object opens situation use `Sheaf.H.equiv₀`
   (SheafCohomology/Basic.lean:105) to compute `bettiQ X 0` = global sections of the
   constant sheaf (do NOT claim = ℚ; that needs connectedness analysis — a lemma for
   connected `X` may be attempted as a stretch, cut on friction).
5. STRETCH — functoriality: for `f : X ⟶ Y` in `TopCat`, `bettiMap f n : bettiQ Y n →+
   bettiQ X n` via `Functor.mapExtAddHom (TopCat.Sheaf.pullback _ f)` — requires
   `[PreservesFiniteLimits]`/`[PreservesFiniteColimits]` on the pullback (colimits free
   from the adjunction `Topology/Sheaves/Functors.lean:103`; finite limits: probe
   in-run for ≤1h, it is classically true and may be an instance already; CUT whole item
   if absent) + `pullback (constantSheaf ℚ) ≅ constantSheaf ℚ` by uniqueness of left
   adjoints (`constantSheafAdj`, Sites/ConstantSheaf.lean:70).
Claim discipline: the module documents that this is SHEAF cohomology of the constant
sheaf, calls it "Betti", and NEVER asserts agreement with singular cohomology (§9).

### 6.2 S3 brief — `HodgePilot/Hyper.lean`

Write ONLY `HodgePilot/Hyper.lean`. Starter: `a5_probe_hyper.lean` VERBATIM. Deliverables:
1. `hyperH`/`hyperHMap` + `AddCommGroup` + `hyperHMap` additive, `map_id`, `map_comp`.
2. The `Ext.homEquiv` bridge as a named iso (`hyperHSingleEquiv`) + naturality in `F`
   (via `Ext` postcomposition API, `Ext/Basic.lean`).
3. ℤ-reindexing helpers for ℕ-indexed complexes (`embeddingUpIntGE` extension of our
   CochainComplex-of-ModuleCat shapes — needed so S4 can feed `deRhamComplex`-style
   objects in; keep generic over the abelian category).
4. `ι_p : K.stupidTrunc e ⟶ K` hand-roll for `IsTruncGE` embeddings (pin TODO; recipe =
   de Rham memo §3.6/R3: `stupidTruncXIso` in range, `isZero_stupidTrunc_X.eq_of_src`
   off) + `hodgeFiltration p n := AddMonoidHom.range (hyperHMap ι_p n)`.
5. STRETCH: LES in `n` from a termwise-SES of complexes via the pin's
   `HomologySequence`/triangle API — statement-shape only, cut freely.
Gotchas: fix ONE `HasDerivedCategory` instance per file (G4); degree bookkeeping on
`ShiftedHom.comp` uses `b + a = c` order (read `Shift/ShiftedHom.lean:39` before writing).

---

## 7. Risk register (with probes)

- **R1 — DR localization at general degree (S4ii; the route's crown risk).** Needed
  shape: `IsLocalizedModule (.powers f) (DeRham.map (algebraMap-to-B_f) n)` or directly
  `DR A (B_f) n ≃ₗ (localized module of DR A B n)`. Degree ≤1 is in the pin
  (`Kaehler/TensorProduct.lean` `isLocalizedModule_of_isLocalizedModule`). PROBE (before
  any S4 brief, ~0.5 unit): in scratch, prove the n = 2 case by the presented-module
  route — localization commutes with Finsupp-quotients (both are colimits; concretely:
  map surjective + kernel = localized relations via the killer trick over `B_f`). If it
  fights: fallback carrier = define the de Rham presheaf directly by `DR (Γ(U,O)) p`
  WITHOUT proving sheafyness, sheafify formally (`presheafToSheaf`), and record
  "sections over affines = DR" as the deferred theorem — the hypercohomology definition
  survives, the affine-sections computation becomes a stated TODO. (Honest but weaker;
  the localization theorem is what makes the object THE de Rham complex.)
- **R2 — exactness of `TopCat.Sheaf.pullback`** (S1 stretch, and any future use of
  `mapExtAddHom` along π⁻¹). Classically true (stalks); pin status unverified. PROBE:
  one-line instance checks `PreservesFiniteLimits/Colimits (TopCat.Sheaf.pullback A f)`;
  if missing, check `Sites/Pullback.lean` hypotheses; if genuinely absent, S1 item 5 is
  cut and Betti functoriality waits (nothing else depends on it).
- **R3 — universe bloat via `HasDerivedCategory.standard`** (S3/S4). `hyperH` lands in a
  larger universe than `Sheaf.H`'s `Type u`. Mitigation: statement-level work tolerates
  it; the small-universe route (`IsGrothendieckAbelian` HasExt has small
  `SmallShiftedHom` — same mechanism could shrink `hyperH`) is a polish item, not a
  blocker. PROBE only if a size error actually bites.
- **R4 — `sheafEquiv` cohomology transport** (S4iii). Equivalences of abelian categories
  are exact, so `mapExtAddHom` applies (Ext/Map.lean), but the constant sheaf must map to
  the constant sheaf (adjoint-uniqueness again, on the dense-subsite inclusion). PROBE:
  scratch-compile `Functor.mapExtAddHom` along `sheafEquiv.functor` before the S4iii
  brief. Fallback: define `ℍ_dR` on the AffineZariskiSite side and state the space-side
  agreement as the deferred iso.
- **R5 — sibling coordination.** S1 deliberately duplicates nothing from
  `SingularCochain.lean` (different mathematics: site vs simplices). The junction module
  that would compare them is FUTURE work gated on local contractibility — do not let any
  brief promise it.
- **R6 — claim drift between the two Betti carriers** — see §9; this is a documentation
  risk with a one-sentence fix, but it is the kind referees catch.

## 8. Entitled-claims ladder (each rung = what may be said, verbatim calibration)

1. After S1: "sheaf cohomology of constant coefficients on arbitrary topological spaces,
   instantiated on the analytic space of ℂ-points of an affine complex variety — the
   Betti side of a future comparison, with ℚ→ℂ coefficient change." (NEVER "singular".)
2. After S2 (+S1): "…for the analytic space of ℂ-points of any quasi-projective complex
   variety." (Still no "singular", no "manifold".)
3. After S3: "hypercohomology of complexes of abelian sheaves, extending Mathlib's
   sheaf cohomology (provably, via `Ext.homEquiv`), with the filtration by brutal
   truncation — first hypercohomology packaging in Lean."
4. After S4: "the algebraic de Rham cohomology of a scheme over a commutative ring, as
   hypercohomology of the sheaf-level de Rham complex, with its Hodge filtration by
   brutal truncation — first in any proof assistant" + the summit sentence: "both sides
   of the Betti–de Rham comparison for the Hodge conjecture are now constructed objects;
   what is not constructed — and is stated as named open Props, never used — is the
   comparison map itself and the cohomological cycle class map."
5. After S5 (if run): "a cycle class map from divisors into de Rham cohomology" —
   first block-10 flag. NEVER "the cycle class map of the Hodge conjecture" (that is
   general p).
FORBIDDEN at every rung (standing allowlists + this campaign): "Tannakian category"
without "ingredients of"; reconstruction/duality; category-level semisimplicity; Fulton
1.4 proven; **GAGA**; **"analytification of a scheme"** (until Analytic Stage 3 ships,
and then only in that memo's calibrated sense); Hodge decomposition; **any comparison
theorem**; "Mumford–Tate"; "singular cohomology" for the sheaf-Betti objects; "the Hodge
conjecture is now statable" (it is NOT, and this memo is the receipt for why).

## 9. Claims discipline special case: two Betti carriers

The program will possess TWO constructed "Betti" objects: singular (sibling, classical
statement's carrier, Clay-official) and sheaf-Betti (this route, machinery's carrier).
They agree classically for these spaces; at this pin no comparison exists and none may
be implied. Standing rule for all docstrings/papers: name them "singular cohomology" and
"sheaf cohomology of the constant sheaf" respectively; the word "Betti" alone may only
appear with an explicit gloss of which is meant; the agreement is a named future theorem
(`SingularSheafComparison`, plausibly PROVABLE post-Analytic-Stage-3 via Čech/MV +
`LocallyContractibleSpace` — unlike the de Rham comparison it is not infrastructure-
blocked, "just" hard). The eventual conjecture statement will use whichever carrier the
eventual comparison map reaches; that decision belongs to the (future) comparison
campaign, not to S1–S4.

## 10. Cost summary

| Stage | Units (Fable builder runs) | Variance |
|---|---|---|
| S1 Betti.lean | 1 | low (core is compiled probes) |
| S2 Analytic Stage 3 | 2 + 1 probe | medium (memo'd elsewhere) |
| S3 Hyper.lean | 1–1.5 | low-medium (ι_p is the only uncompiled part) |
| S4 DeRhamSheaf campaign | 3–4.5 + R1 probe | HIGH on (ii), low elsewhere |
| **Water's edge total** | **≈ 8–11** | |
| S5 dlog cycle class (optional) | 2–3 + own memo | high |
| Comparison map (route a) | NOT unit-costable | needs upstream: holomorphic `O_an`/`Ω_an` on `X(ℂ)_an` (smoothSheaf ω-refactor + smooth-locus charts), holomorphic Poincaré lemma, coherent GAGA |
| General-p cycle class | NOT unit-costable at this pin | needs: Chern classes in `ℍ_dR` (projective bundle formula + Whitney) or local-cohomology purity — its own multi-month campaign, but SAME-KIND algebra (factory-compatible), unlike the comparison |

## 11. Decision

**Recommended route: (c) two-sided water's edge — launch S1 immediately (brief §6.1,
starter compiled), S3 next (brief §6.2, starter compiled); run the R1 localization probe
before committing to S4; S2 per the analytification memo when quota allows.** Routes (a)
and (d) rejected at this pin as routes to the statement (a: missing analytic layer,
named; d: cannot cross the definition boundary); (e-trick) rejected as headline, recorded
(§3.3). The honest verdict is §0's: **months of factory work buys every definition except
two; those two — the canonical comparison map and the general-p cycle class map — need
upstream infrastructure that does not exist in Lean, precisely named above, and no
formulation dodge gets around them without becoming HodgeData.** The strategic upside:
after S1–S4 this project owns both shores and the precise naming of the strait; that is
a publishable, defensible summit-1 position, and it is the maximal honest one.

## 12. New gotchas for the ledger

- **G1 (`ULift` coefficient homs)**: hand-rolling `ULift ℚ →+ ULift ℂ` via
  `toFun`/`map_add'` dies on defeq (`(a+b).down` vs component-wise); compose
  `AddEquiv.ulift` (both directions) with `Rat.castHom ℂ` instead. General rule: never
  prove `ULift` algebra by `ext`+`push_cast`; transport along `AddEquiv.ulift`.
- **G2 (`Sheaf.H` instance chain is automatic on small sites)**: for `Opens (X : TopCat)`
  (hence `CPoints A`, scheme spaces), `HasSheafify` + `IsGrothendieckAbelian` + `HasExt`
  all synthesize with NO manual instances (`GrothendieckAxioms/Sheaf.lean:72` +
  `GrothendieckCategory/HasExt.lean:36`); EllAdicCohomology's explicit instance is a
  large-site workaround — don't cargo-cult it.
- **G3 (hypercohomology spelling)**: use `(DerivedCategory.singleFunctor C 0).obj Z` (not
  `Q.obj ((CochainComplex.singleFunctor C 0).obj Z)`) as the source; then
  `Abelian.Ext.homEquiv` closes the `Sheaf.H`-bridge by `exact` (defeq composition).
- **G4 (`HasDerivedCategory` instance discipline)**: `letI := HasDerivedCategory.standard`
  inside defs works, but two different instance choices in one development make types
  unrelatable — designate ONE instantiation point per module.
- **G5 (`Scheme` coerces to `Type`)**: `TopCat.of S` for `S : Scheme` works directly
  (`CoeSort` at Scheme.lean:51); no `.carrier` plumbing needed.
- **G6 (check `AffineZariskiSite` before hand-rolling gluing)**: the pin has a dense
  small affine Zariski subsite with `sheafEquiv` to the space's sheaves
  (`Sites/SmallAffineZariski.lean:204`) — affine-local constructions with localization
  restrictions are FIRST-CLASS; also `Modules/Tilde.lean` for the affine sheaf-condition
  engine. Grep these before designing any scheme-level sheaf.
- **G7 (`Ext` maps along exact functors exist)**: `Functor.mapExtAddHom`
  (`DerivedCategory/Ext/Map.lean`, 2025) — cohomology pullback along continuous maps /
  sheaf-category equivalences should route through it, not through hand-rolled
  δ-functor arguments.
- **G8 (survey)**: `Sheaf.H` Mayer–Vietoris is a full LES in the pin;
  `LocallyContractibleSpace` is new in the pin; `IsProper (Proj.toSpecZero 𝒜)` is proven
  in the pin — three more places the July summit map is stale.
