# Design memo — WALL-1: the holomorphic Poincaré lemma and the analytic sheaf layer (comparison-map rung 2)

*2026-07-08 (evening). Recon agent (memo-only; no module shipped). Pin: hodge_pilot Mathlib
(manifest fabf563a, Lean v4.31.0). Every load-bearing pin claim below is grep-verified in
`.lake/packages/mathlib`; the three decisive uncertainties are ELABORATION-VERIFIED via
scratch compiles under `lake env lean` (§3 — ALL THREE GREEN, zero sorries, zero warnings).
This memo prices rung 2 of the comparison-map wall (comparison memo §3.1/§10): the sheaf
`O_an` of holomorphic functions, the sheaves `Ω^p_an` of holomorphic p-forms, and the
holomorphic Poincaré lemma.*

---

## 0. Executive summary and verdict

**Rung 2 is not a monolith. It splits into a cheap 60% and a named 40%, and the split
line is exactly "one complex variable vs. several".**

1. **`O_an` is essentially FREE at this pin — probe-compiled tonight as a one-liner.**
   The comparison memo's premise ("Mathlib's `smoothSheaf` hardcodes ∞; the ω-refactor
   is a named upstream item" — analytification memo G7) is TRUE of the definition but
   FALSE of the machinery: `contDiffWithinAt_localInvariantProp` is generic in
   `n : ℕ∞ω` (`Geometry/Manifold/ContMDiff/Defs.lean:143`), `ContMDiffMap.commRing` is
   n-generic (`Geometry/Manifold/Algebra/SmoothFunctions.lean:185`), and
   `instFieldContMDiffRing : ContMDiffRing 𝓘(𝕜) n 𝕜` covers `n = ω`
   (`Geometry/Manifold/Algebra/Structures.lean:53`). Hence
   `(contDiffWithinAt_localInvariantProp (I := 𝓘(ℂ, Fin n → ℂ)) (I' := 𝓘(ℂ)) ω).sheaf
   (Fin n → ℂ) ℂ` **compiles as-is** (probe W1-A), with sections definitionally the
   `C^ω` maps, the CommRing instance firing, and the `C^ω ↔ AnalyticOnNhd` dictionary on
   the model space one rewrite long. No upstream work; the same one-liner works on any
   charted space (the future `X(ℂ)_an`).

2. **`Ω^p_an` has a ready-made carrier**: the pin's normed-space differential-forms layer
   (`Analysis/Calculus/DifferentialForm/`, Kudryashov–Lindauer 2025) is 𝕜-generic —
   over `𝕜 = ℂ` its `extDeriv` IS the holomorphic exterior derivative on
   `E → E [⋀^Fin p]→L[ℂ] ℂ`. Probe W1-C compiled: **d of an analytic form is analytic
   (any dimension, any degree) and d∘d = 0 on analytic forms.** No bespoke
   alternating-with-analytic-coefficients carrier is needed. Sheaf packaging is plumbing.

3. **The Poincaré lemma in ONE variable is reachable NOW.** The pin contains
   `Complex.HasPrimitives` (Jauslin–Kontorovich–Nash 2024):
   `DifferentiableOn.isExactOn_ball` — Morera-based primitives on a full disc, valued in
   any complete normed ℂ-space. Probe W1-B compiled tonight (~50 lines): **every analytic
   1-form on a disc in ℂ is the exterior derivative of a holomorphic 0-form, in the
   pin's own `extDeriv` language.** Degree 0 (`ker d = locally constant`) is
   `IsOpen.is_const_of_fderiv_eq_zero` (𝕜-generic, `MeanValue.lean:618`) in ALL
   dimensions.

4. **The wall, precisely named: Mathlib has NO several-complex-variables theory.**
   For `n ≥ 2` the pin has ZERO of: a polydisc/multivariable Cauchy integral formula;
   Osgood/Hartogs (separately-holomorphic ⇒ jointly analytic); "ℂ-differentiable ⇒
   analytic" beyond one variable; uncurrying of power series with radius control;
   term-by-term partial primitives of a multivariable series; any
   `MvPowerSeries`↔analysis bridge; "continuous partials ⇒ jointly differentiable".
   (`polydisk` occurs pin-wide exactly once — as a docstring in
   `Analysis/Analytic/ConvergenceRadius.lean:37` saying the notion is *not* developed.)
   Every route to the `n ≥ 2` Poincaré lemma crosses one of these; so rung 2's core is
   **the first SCV development in Lean**. Unlike GAGA (rung 3) it IS unit-costable:
   5–9 units of genuinely new formalization mathematics, two viable routes (§4.4), with
   the integration skeleton already pre-paid (`MeasureTheory/Integral/TorusIntegral.lean`
   has torus integrals with dimension recurrences, but no Cauchy formula on them).

**Verdict sentence.** At this pin, `O_an`, `Ω^p_an`, the full one-variable holomorphic
Poincaré lemma, and degree-0 exactness in all dimensions cost ≈ 3.5–4.5 Fable units on
compiled starters (stages W1–W3, §5); exactness in degrees ≥ 1 for `n ≥ 2` variables is
a bounded, well-understood, but genuinely NEW-mathematics campaign of 5–9 further units
(stage W4) gated on building several-complex-variables theory — the first rung of the
comparison wall where the factory must produce new mathematics rather than new
packaging, and the cheapest such rung on the whole wall. Recommended: ship W1–W3 now;
gate W4 behind a 0.5-unit two-variable Cauchy-formula pre-probe.

**Repricing of the comparison memo §10 table**: the row "Comparison map (route a) …
needs holomorphic `O_an`/`Ω_an` (smoothSheaf ω-refactor + …), holomorphic Poincaré
lemma, coherent GAGA" should be split — the `O_an`/`Ω_an`/1-variable-Poincaré part is
now unit-costed (this memo); the ω-refactor sub-item is RETIRED; the n≥2 Poincaré lemma
is unit-costed at 5–9; GAGA and the smooth-locus chart theorem remain not unit-costable.

---

## 1. What rung 2 must deliver, and a load-bearing repricing

Route (a) of the comparison memo needs: `ℂ_const → Ω^•_an` a **resolution** on `X_an`.
"Resolution" is a stalk-level statement: the complex of sheaves must be exact on stalks
in positive degrees, with `H^0 = ℂ`. Therefore:

- **Only LOCAL exactness is load-bearing**: every closed holomorphic p-form is exact on
  *some smaller ball* around each point. Radius shrinkage is harmless.
- "Exact on the full polydisc/ball" (the textbook statement) is a LUXURY needed later
  only for Čech/Leray-style computations. It is strictly more expensive (needs
  full-polydisc power series, i.e. the multivariable Cauchy formula — in one variable
  the pin already has full-disc primitives, which is why n=1 is done at disc level).
- In one variable the complex STOPS at `Ω¹` (Λ²ℂ* = 0), so W1–W3 alone yield a complete
  exact holomorphic de Rham complex over ℂ — a genuine self-contained headline.

A second repricing: sheaf-level "exactness" packaging. The pin has stalk functors and
**iso-detection on stalks** (`Topology/Sheaves/Stalks.lean:658,675`) but NO "complex of
sheaves is exact iff exact on stalks" infrastructure. The honest carrier for the
Poincaré statement is therefore the concrete local one (∀ point, ∀ closed germ, exact on
a smaller ball), stated without derived machinery; categorical packaging is a separate,
deferrable item (feeds the comparison memo's S3 `hyperH` later via its own bridge).

---

## 2. Survey: the pin's inventory (all paths relative to `.lake/packages/mathlib/Mathlib/`)

**Several-complex-variables calculus (the `AnalyticOnNhd` layer) — COMPLETE as calculus:**
- `AnalyticAt/AnalyticOnNhd` closure under: `add`/`smul`/`mul` (`Analysis/Analytic/Constructions.lean:106,613,639`),
  `inv`/division (`:897,909`), `comp`/`comp₂` (`Analysis/Analytic/Composition.lean:859`, `Constructions.lean:358`),
  `compContinuousLinearMap` (`:1208`), finite products (`:1081`), CLMs analytic
  (`Analysis/Analytic/Linear.lean:61`).
- **Curry direction exists** (`AnalyticAt.curry_left/curry_right`, `Constructions.lean:395,406`);
  the UNCURRY direction (partials ⇒ joint) is precisely Osgood/Hartogs — ABSENT.
- `fderiv` of analytic is analytic: `AnalyticAt.fderiv`, `AnalyticOnNhd.fderiv_of_isOpen`
  (`Analysis/Calculus/FDeriv/Analytic.lean:253,391`); `HasFPowerSeriesOnBall.fderiv`
  keeps the SAME ball (`:211`). `ContDiff ω ↔ analytic`:
  `contDiffWithinAt_omega_iff_analyticWithinAt` (`ContDiff/Defs.lean:157`),
  `contDiff_omega_iff_analyticOnNhd` (`:1189`).

**Power-series API (`FormalMultilinearSeries`):**
- Radius toolkit: `le_radius_of_bound`, `le_radius_of_summable`, growth lemmas
  (`Analysis/Analytic/ConvergenceRadius.lean:97–268`).
- `shift`/`unshift` with **radius preservation** (`radius_shift:402`, `radius_unshift:438`)
  and `HasFPowerSeriesOnBall.unshift` (`Constructions.lean:1143`) — the term-by-term
  1-variable antiderivative SHAPE exists (used implicitly by W3's route; in one variable
  the Morera primitive made it unnecessary).
- `derivSeries` / `changeOrigin` (`Analysis/Analytic/ChangeOrigin.lean`) — the pin's own
  radius-controlled series-rearrangement theorem; difficulty calibration for route P2.
- 1-variable coefficient series `ofScalars` + ratio-test radius (`Analysis/Analytic/OfScalars.lean`).
- **Uniqueness of coefficients is ONE-variable only** (`HasFPowerSeriesAt.eq_formalMultilinearSeries`,
  `Analysis/Analytic/Uniqueness.lean:113`, domain `FMS 𝕜 𝕜 E`); the multivariable
  identity theorem exists at function level (`eqOn_of_preconnected_of_eventuallyEq:223`).
- NO multiplication/ring structure on convergent series; NO `MvPowerSeries` bridge
  (zero hits in `Analysis/`).

**One complex variable — COMPLETE for our purposes:**
- Full-disc power series: `DifferentiableOn.hasFPowerSeriesOnBall` (radius = whole disc,
  `Analysis/Complex/CauchyIntegral.lean:618`), plus the whole Cauchy-Goursat/circleIntegral
  apparatus.
- **`Analysis/Complex/HasPrimitives.lean` (2024): `DifferentiableOn.isExactOn_ball`** —
  a holomorphic `f : ℂ → E` (E any complete normed ℂ-space!) on a disc has a primitive
  (`IsExactOn f (ball c r) := ∃ g, ∀ z ∈ ball, HasDerivAt g (f z) z`); Morera's theorem;
  explicit `wedgeIntegral` construction. File TODO: simply connected domains.
  The E-valued generality matters: it already gives partial primitives along one
  variable with the other variables as a Banach parameter (route P1/P3 input).

**Differential forms (`Analysis/Calculus/DifferentialForm/{Basic,VectorField}.lean`, 2025):**
- Unbundled p-forms `ω : E → E [⋀^Fin p]→L[𝕜] F`, `extDeriv`/`extDerivWithin` over ANY
  `NontriviallyNormedField 𝕜` — over ℂ this IS the holomorphic exterior derivative
  (`fderiv ℂ` alternatized).
- `extDeriv_apply`, linearity, **locality** (`Filter.EventuallyEq.extDeriv_eq:189` —
  exactly the tool for sheaf-restriction compatibility), `extDeriv_extDeriv_apply`
  (d∘d = 0 for `ContDiffAt 𝕜 r`, `minSmoothness 𝕜 2 ≤ r` — satisfied by analytic via
  `AnalyticAt.contDiffAt` at `r = ⊤ = ω`), `extDeriv_pullback:260` (form pullback along
  `C^r` maps — the future chart-compatibility tool).
- Support layer: `alternatizeUncurryFinCLM` is a CLM with rfl-apply
  (`Analysis/Normed/Module/Alternating/Uncurry/Fin.lean:97,129`) ⇒ d preserves
  analyticity by CLM-composition (probe W1-C); the `…continuousAlternatingMap_apply`
  derivative family (`Analysis/Calculus/FDeriv/ContinuousAlternatingMap.lean:187–259`)
  gives coefficient-extraction differentiability.
- File TODO (verbatim): manifold version "not defined yet"; no bundled forms. Any
  `Ω^p_an` on charted spaces beyond opens of ℂⁿ must hand-roll d chartwise.

**Sheaf plumbing:**
- `TopCat.Sheaf`; `LocalPredicate`/`subsheafToTypes`/`sheafToTop` with the
  continuous-functions worked example (`Topology/Sheaves/LocalPredicate.lean:64–372`);
  `AlgebraicGeometry/StructureSheaf.lean` is the worked CommRingCat
  subsheaf-of-functions pattern (self-contained fallback route).
- **The generic structure-sheaf machinery is smoothness-generic** (§0.1 receipts);
  `smoothSheaf` itself hardcodes ∞ only at its instantiation
  (`Geometry/Manifold/Sheaf/Smooth.lean:95`); `smoothSheafCommRing` (`:293`) is the
  30-line pattern to re-instantiate at ω.
- Stalks: full germ/stalk API; iso-detection on stalks for sheaves
  (`Topology/Sheaves/Stalks.lean:640–678`). NO exactness-on-stalks detection for
  complexes — see §1.
- Parametric integrals are 𝕜-generic (ℂ works): `Analysis/Calculus/ParametricIntegral.lean:78,165`,
  `ParametricIntervalIntegral.lean:34,56`.

**Multivariable integration skeleton:** `MeasureTheory/Integral/TorusIntegral.lean`
(Kökmen–Kudryashov): `torusMap`, `TorusIntegrable`, `torusIntegral` with
`torusIntegral_dim0/dim1/succ/succAbove` recurrences and norm bounds. The Fubini-style
splitting a polydisc Cauchy formula needs is PRE-PAID; the Cauchy formula itself, and
everything after it, does not exist.

**Absence receipts (greps over the whole pin):** `hartogs|osgood` — 0 hits;
`polydis[ck]` — 1 hit (the "not developed" docstring); `MvPowerSeries` in `Analysis/` —
0 hits; no `Analysis/Calculus/**/*Partial*` file (continuous-partials ⇒ C¹ absent);
`primitive` in `Analysis/` — only `HasPrimitives.lean` (1-variable) and unrelated hits.

---

## 3. Probe receipts (all GREEN, `lake env lean` at the pin, 2026-07-08 evening)

Scratch files (shared scratchpad, `w1_` prefix per ledger G6):

| Probe | File | Contents | Result |
|---|---|---|---|
| **W1-A** | `w1_probe_osheaf.lean` | `holomorphicSheaf n : TopCat.Sheaf Type (TopCat.of (Fin n → ℂ))` := the `LocalInvariantProp` sheaf at ω — ONE LINE; sections over `U` DEFINITIONALLY `ContMDiffMap 𝓘(ℂ,ℂⁿ) 𝓘(ℂ) U ℂ ω` (`rfl`); `CommRing` on sections by `inferInstanceAs` (no new instances); global dictionary `ContMDiff … ω f ↔ AnalyticOnNhd ℂ f univ` by two rewrites; the same construction on an arbitrary charted space | **GREEN, first compile** (ℂ-instances import added preemptively after W1-C, gotcha W1-G1) |
| **W1-B** | `w1_probe_dim1.lean` | **`exists_primitive_form`: every analytic 1-form on `ball c r ⊆ ℂ` is `extDeriv` of a 0-form** — coefficient extraction via `DifferentiableOn.continuousAlternatingMap_apply`, primitive via `isExactOn_ball`, reconstruction via `extDeriv_constOfIsEmpty` + `map_smul_univ` dictionary (`alt_fin1_eq`) | **GREEN, second try** (iterations: vector-field-family argument shape W1-G4; `ext` behavior W1-G5) |
| **W1-C** | `w1_probe_dext.lean` | `AnalyticOnNhd.extDeriv_analytic` (d of an analytic p-form on an open in ℂⁿ is analytic — ANY n, p) via `fderiv_of_isOpen` + `alternatizeUncurryFinCLM.analyticAt`; `extDeriv_extDeriv_of_analytic` (d∘d = 0 pointwise) via `AnalyticAt.contDiffAt` + `le_top` | **GREEN, third try** (iterations: import W1-G1; CLM-coercion elaboration W1-G3) |

Together: **the entire non-exactness part of rung 2 and the full n=1 exactness core are
compiled receipts, not estimates.**

---

## 4. Routes, evaluated

### 4.1 `O_an`: ω-instantiation (R-ω) vs self-contained `LocalPredicate` (R-SC) — **R-ω wins**

R-ω (probe W1-A) is a one-liner, inherits the whole `TopCat.Sheaf` stalk/germ API, gets
ring structure for free, and transfers verbatim to any charted space — i.e. it will meet
Analytic Stage 3 (`X(ℂ)_an`) without rework. Its one honesty cost: sections are "C^ω in
charts" by definition; the `AnalyticOnNhd` dictionary must be PROVED (global model-space
version compiled in the probe; the `Opens`-subtype version is W1's only real work, via
the extend-by-junk idiom, risk R1). R-SC (StructureSheaf-pattern germ predicate on
functions `U → ℂ`) is the fallback: fully self-contained, no manifold imports, ~1.5–2
units, and its sections dictionary is trivial — adopt ONLY if R-ω's subtype encoding
poisons the forms layer (it does not appear to: the forms all live on the model space,
see 4.3).

### 4.2 `Ω^p_an` carrier: the pin's unbundled forms — no bespoke carrier

Sections over `U ⊆ ℂⁿ` open: analytic maps `U → (Fin n → ℂ) [⋀^Fin p]→L[ℂ] ℂ`.
This matches `extDeriv` exactly, the target is a Banach space (so all `AnalyticOnNhd`
calculus applies verbatim), and probe W1-C certifies d. A bespoke
"alternating-multilinear-with-analytic-coefficients" carrier is REJECTED: it would
re-implement the 2025 layer and orphan us from `extDeriv_pullback` (needed at Stage-3
time for chart transitions). Answer to the brief's direct question: **the `extDeriv`
normed-space layer CAN express `Ω^p_an`; nothing bespoke is needed on opens of ℂⁿ.**

### 4.3 The differential as a sheaf map: the local-extension idiom

For a section `g : ↥U → W_p`, define `d g x := extDeriv ĝ x` where
`ĝ := fun y => if h : y ∈ U then g ⟨y,h⟩ else 0`. `extDeriv` only sees germs
(`EventuallyEq.extDeriv_eq`), so the value is independent of the junk extension and
restriction-compatibility is a filter argument, not an analysis argument. d lands in
analytic sections by W1-C; d∘d = 0 by W1-C. The complex is assembled as AddCommGrp-valued
sheaf morphisms (forget the ring structure; the `O_an`-module structure is a stretch
goal, NOT load-bearing for the resolution statement).

### 4.4 Exactness for `n ≥ 2`: the two viable routes and one dead end

- **P1 — polydisc Cauchy formula first (RECOMMENDED if/when commissioned).**
  Iterate the pin's 1-variable Cauchy formula through `torusIntegral_succAbove` to get
  `f(z) = (2πi)^{-n} ∯_{T(c,R)} f(w) ∏(w_i − z_i)^{-1} dw` for f holomorphic-on-a-
  neighborhood-of-a-closed-polydisc; expand the kernel (multivariable geometric series,
  the 1D file's own proof pattern) to get **full-polydisc joint power series**, and with
  it: Osgood, separate⇒joint, differentiable⇒analytic, Cauchy inequalities. Then the
  classical Poincaré induction runs on the pin: partial primitive in `z_n` by
  `isExactOn_ball` (E-valued!), joint analyticity of the primitive now PROVABLE from its
  polydisc series. Cost: 6–9 units (2–3 for the formula, 2–3 for the series expansion,
  2–3 for the induction + form bookkeeping). Payoff beyond rung 2: first SCV theory in
  any proof assistant; upstream-grade (Kudryashov co-authored both TorusIntegral and the
  forms layer — natural upstream ally, cf. de Rham memo §9).
- **P2 — pure series homotopy (no integration).** Split a joint series along
  `E' × ℂ` by `z_n`-multidegree (finite multilinearity sums; norm loss ≤ 2^m ⇒ radius
  halves — harmless for stalks), build the weighted partial-primitive series, prove
  `∂/∂z_n ∘ k = id` termwise, run the induction at germ level. No measure theory, but
  the constructed-series-vs-`derivSeries` identification is `changeOrigin`-grade
  combinatorics — the single riskiest step on this whole memo. 5–8 units, HIGHER
  variance. Choose P2 only if a P1 pre-probe hits unexpected measure-theory friction.
- **P3 — parametric-integral induction WITHOUT SCV: DEAD END at this pin.** Parametric
  integrals give ℂ-differentiability of the partial primitive in the parameter block,
  and `isExactOn_ball` in the last variable; but concluding JOINT analyticity needs
  several-variable "differentiable ⇒ analytic" (absent) or continuous-partials⇒C¹
  (absent) AND C¹⇒analytic (absent). Named and closed.

Degree-0 exactness (`ℂ_const → O_an` has locally-constant kernel) needs none of this in
any dimension: `IsOpen.is_const_of_fderiv_eq_zero` on balls.

---

## 5. Staging and builder briefs

### W1 — `HodgePilot/HolomorphicSheaf.lean` (1 unit, LOW variance)

Write ONLY this file. Starter: `w1_probe_osheaf.lean` VERBATIM (compiled tonight),
namespace `HodgePilot`. Build `lake build HodgePilot.HolomorphicSheaf`; grep the WHOLE
log for `error` and `warning`; scratch axiom-audit every public declaration.
Deliverables in cut order (cut from the bottom):
1. `holomorphicSheaf n` (Type-valued, probe verbatim) + `holomorphicSheafOfChartedSpace`
   + defeq-sections lemma + `CommRing` instance on sections.
2. The `AnalyticOnNhd` dictionary on opens: for `U : Opens (Fin n → ℂ)` and a section
   `f`, `∀ x : U, AnalyticAt ℂ f̂ x` for the extend-by-junk `f̂` (and conversely,
   restriction of an `AnalyticOnNhd` function is a section). Recipe: unfold the
   `liftProp`/`ContDiffWithinAtProp` through the trivial chart (`chartAt` on a model
   space is `refl`), then `contDiffWithinAt_omega_iff_analyticWithinAt` +
   `analyticWithinAt_iff_analyticAt`-style upgrade on open sets (grep exact name;
   `AnalyticWithinAt` → `AnalyticAt` on neighborhoods exists in `Analytic/Within.lean`).
3. Constant-sheaf morphism: the ℂ-constants map into `O_an` (algebra map on sections;
   this is the augmentation of the future complex).
4. `holomorphicSheafCommRing` : CommRingCat-valued version — copy
   `smoothSheafCommRing` (`Sheaf/Smooth.lean:267–302`) at ω, ~30 lines.
5. STRETCH: stalk evaluation `evalHom` at ω (copy `smoothSheaf.eval`, `:110–149`).
Claim discipline: §8 rung 1.

### W2 — `HodgePilot/HolomorphicForm.lean` (1.5–2 units, MEDIUM variance)

Starter: `w1_probe_dext.lean` VERBATIM. Deliverables in cut order:
1. `HolForm n p U` — analytic p-form sections over `U : Opens (Fin n → ℂ)` (either the
   ω-sheaf at target `W_p := (Fin n → ℂ) [⋀^Fin p]→L[ℂ] ℂ` — same one-liner as W1 — or
   the subtype `{g : ↥U → W_p // …}`; prefer the former for uniformity), with
   `AddCommGroup` on sections.
2. `d` on sections via the local-extension idiom (§4.3), with
   `EventuallyEq.extDeriv_eq` well-definedness and probe W1-C analyticity; `d ∘ d = 0`.
3. `d` as a morphism of AddCommGrp-valued presheaves (restriction-compat via the same
   EventuallyEq lemma); sheafify/transport to `TopCat.Sheaf AddCommGrp`.
4. `holomorphicDeRhamComplex n : CochainComplex (TopCat.Sheaf AddCommGrp _) ℕ` with the
   ℂ-augmentation from W1 item 3 (`d ∘ unit = 0`: derivative of constants).
5. STRETCH: `O_an`-module structure on `Ω^p` sections (Leibniz NOT needed — cut freely).
Gotchas W1-G1/G3/G4 apply. If item 3's sheaf-morphism plumbing fights, SHIP items 1–2
at section level and record the morphism packaging as the cut — the mathematics is 1–2.

### W3 — `HodgePilot/PoincareOneVar.lean` (1–1.5 units, LOW-MEDIUM variance)

Starter: `w1_probe_dim1.lean` VERBATIM (compiled tonight). Deliverables in cut order:
1. `exists_primitive_form` (probe theorem): analytic 1-forms on discs in ℂ are exact.
2. Degree 0: on a preconnected open `U ⊆ ℂ` (and in fact ℂⁿ), sections killed by d are
   locally constant (`IsOpen.is_const_of_fderiv_eq_zero` + the 0-form dictionary
   `extDeriv_constOfIsEmpty`).
3. Local/stalk exactness on ANY open `U ⊆ ℂ`: for `x ∈ U`, pick `ball x ε ⊆ U`, apply 1.
   State concretely (∀ point ∃ ball, quantifier form) — NO derived-category packaging.
4. Assembly statement: "the augmented complex `0 → ℂ → O_an → Ω¹_an → 0` on any open
   subset of ℂ is exact at germs" (degree-2-and-up targets are zero: `Λ²ℂ* = 0` —
   include the `Subsingleton (ℂ [⋀^Fin 2]→L[ℂ] ℂ)` lemma; grep
   `AlternatingMap` subsingleton lemmas first).
5. STRETCH: `IsExactOn`-style statement on arbitrary discs for p-forms pulled back from
   ℂ (cut freely).

### W4 — the SCV campaign (NOT commissioned by this memo)

Gate: a 0.5-unit pre-probe — the TWO-variable Cauchy formula on a closed bidisc from
`torusIntegral_succ` + `circleIntegral_sub_inv…`/`DifferentiableOn.hasFPowerSeriesOnBall`,
compiled in scratch. If GREEN, write the W4 design memo (route P1, staged: formula →
series expansion → Osgood + differentiable⇒analytic → Poincaré induction), 6–9 units.
If the pre-probe fights measure-theoretically for more than a day, re-price against P2
before committing anything.

Cut order across the campaign: W2 item 5 → W3 item 5 → W1 item 5 → W2 items 3–4
(section-level fallback) → W1 item 4. The probe-compiled cores (W1 items 1, W2 items
1–2, W3 items 1–2) are not cuttable — they are the deliverable.

---

## 6. Risk register (with probes)

- **R1 — the `Opens`-subtype `AnalyticOnNhd` dictionary (W1 item 2; the campaign's only
  real plumbing risk).** The `liftProp` unfolding on a model space should be nearly-rfl
  (`chartAt` is `refl`), but `ContDiffWithinAtProp` inserts `range I` intersections.
  PROBE (inside the W1 run, ≤1h): state the one-point version and chase; if it fights,
  FALLBACK: keep the dictionary at the `ContMDiff`/`ContDiff` level (already compiled
  globally) and record the `AnalyticOnNhd` phrasing as a deferred lemma — every W2/W3
  use-site can consume `ContDiff ω` directly via `contDiff_omega_iff_analyticOnNhd`.
- **R2 — sheaf-morphism packaging of d (W2 item 3).** The ω-sheaf's sections are
  bundled `ContMDiffMap`s; d produces a new bundled section whose property proof is the
  W1-C composite. If the bundling fights, ship section-level d (fallback in brief).
  Nothing downstream of THIS memo needs the categorical morphism; the comparison memo's
  S3 eventually will — flag, don't block.
- **R3 — universes.** Everything here is `Type 0` (`ℂⁿ`, `ℂ`, `W_p`); `smoothSheaf`'s
  same-universe restriction (file header note, `Sheaf/Smooth.lean:56`) is harmless now
  and for `X(ℂ)_an` (also Type 0). No action.
- **R4 — W4 variance.** Both P1 and P2 contain a step with genuine research-level
  formalization risk (kernel expansion / derivSeries identification). The pre-probe
  gate (§5 W4) is mandatory; do NOT let any W1–W3 brief promise n≥2 exactness.
- **R5 — claim drift ("resolution").** Until W4 lands, the complex is exact ONLY over
  opens of ℂ (n=1) and in degree 0 generally. No docstring may call `ℂ → Ω^•_an` a
  resolution for n ≥ 2, and no claim may use "the holomorphic Poincaré lemma"
  unqualified — always "in one variable". This is the referee-catchable risk.
- **R6 — sibling coordination.** W1–W3 create only the three named new files; no edits
  to `Analytic.lean` or any existing module; scratch files stay `w1_`-prefixed. The
  ω-instantiation duplicates nothing any sibling is building (grep of design_memos and
  worktree confirms no analytic-sheaf module in flight).

---

## 7. Unit-cost summary

| Stage | Units (Fable builder runs) | Variance |
|---|---|---|
| W1 `HolomorphicSheaf.lean` | 1 | LOW (core is a compiled probe) |
| W2 `HolomorphicForm.lean` | 1.5–2 | MEDIUM (plumbing only) |
| W3 `PoincareOneVar.lean` | 1–1.5 | LOW-MEDIUM (core is a compiled probe) |
| **Rung-2-lite total (O_an + Ω^p_an + full n=1 Poincaré)** | **≈ 3.5–4.5** | |
| W4 pre-probe (2-variable Cauchy) | 0.5 | gate |
| W4 SCV campaign (route P1) | 6–9 | HIGH (new mathematics) |
| W4 alternative (route P2) | 5–8 | HIGHER |
| **Full rung 2 (stalk resolution, all n)** | **≈ 10–14 all-in** | |

For comparison-wall bookkeeping: rung 2 was previously "NOT unit-costable" in the
comparison memo §10; it is now split into a costed 3.5–4.5 (constructions) + costed
5–9 (new mathematics, gated). Rungs 1 (smooth-locus charts / `X(ℂ)_an` manifold
structure) and 3 (GAGA) remain not unit-costable; nothing in this memo changes that.

---

## 8. Entitled-claims ladder (verbatim calibration; each rung = what may be said)

1. **After W1**: "the sheaf of holomorphic functions on ℂⁿ — and on any space with
   ℂ-analytic charts — as a sheaf of commutative rings, obtained by instantiating
   Mathlib's smoothness-generic structure-sheaf machinery at analyticity ω; we know of
   no prior sheaf of holomorphic functions in a proof assistant." NEVER: "the analytic
   structure sheaf of `X(ℂ)`" (needs Stage-3 charts), never "coherent", never
   "ringed space of a complex manifold".
2. **After W2**: "sheaves of holomorphic p-forms on open subsets of ℂⁿ, with the
   holomorphic exterior derivative and d∘d = 0 — the holomorphic de Rham complex of
   opens of ℂⁿ as a complex of sheaves." NEVER "resolution" (see R5), never "Dolbeault",
   never "∂̄".
3. **After W3**: "the holomorphic Poincaré lemma in one complex variable: on any disc in
   ℂ every holomorphic 1-form has a holomorphic primitive, and the augmented complex
   `0 → ℂ → O → Ω¹ → 0` is exact at germs over every open subset of ℂ; we know of no
   prior holomorphic Poincaré lemma in a proof assistant." ALWAYS qualified "one
   variable"; NEVER imply n ≥ 2; never "simply connected" (the pin's own TODO).
4. **After W4 (if ever)**: "…on polydiscs in every dimension" + "the first
   several-complex-variables theory in a proof assistant (Cauchy integral formula on
   polydiscs, Osgood's lemma, joint analyticity)". Until then these words appear only
   as named open items.

FORBIDDEN at every rung (standing allowlists, re-affirmed): "Tannakian category"
without "ingredients of"; reconstruction/duality; category-level semisimplicity;
Fulton 1.4 proven; **GAGA**; **"analytification of a scheme"** (outside the calibrated
Stage-3 sense); Hodge decomposition; **any comparison theorem** (including "de Rham's
theorem" and "`ℂ` is quasi-isomorphic to `Ω^•_an`" for n ≥ 2); "Mumford–Tate";
"singular" as a name for sheaf-cohomology objects; "the Hodge conjecture is now
statable".

---

## 9. New gotchas for the ledger

- **W1-G1 (module-system import surprise)**: 𝕜-generic analysis files at this pin
  (`DifferentialForm/Basic`, `FDeriv/Analytic`, `Sheaf/Smooth`) do NOT transitively
  provide ℂ's instances (`Semiring ℂ` fails!) — always add
  `import Mathlib.Analysis.Complex.Basic` to any file mixing generic analysis with ℂ.
- **W1-G2 (smoothSheaf's ∞ is an instantiation, not a limitation — retires/refines
  analytification-memo G7)**: `contDiffWithinAt_localInvariantProp (n : ℕ∞ω)`,
  `ContMDiffMap.commRing`, and `instFieldContMDiffRing` are all smoothness-generic;
  `(contDiffWithinAt_localInvariantProp (I := 𝓘(ℂ, E)) (I' := 𝓘(ℂ)) ω).sheaf M ℂ`
  compiles as-is. The "ω-refactor" is a LOCAL one-liner, not an upstream item. (The
  ∞-hardcoded parts that remain upstream-only: `smoothSheaf`'s own defs/lemma names.)
- **W1-G3 (CLM-coercion elaboration in `AnalyticAt` goals)**: stating
  `AnalyticAt ℂ (fun L => alternatizeUncurryFin L) p` and proving by
  `(alternatizeUncurryFinCLM …).analyticAt` fails as a `have` (coercion vs lambda,
  though `alternatizeUncurryFinCLM_apply` is `rfl`); skip the `have` and let a bare
  `exact ((…CLM).analyticAt _).comp h` close the composite goal by defeq.
- **W1-G4 (`…continuousAlternatingMap_apply` argument shape)**: the whole family
  (`FDeriv/ContinuousAlternatingMap.lean`) differentiates `fun x ↦ f x (g · x)` for a
  FAMILY of vector fields `g : ι → E → F`; for a constant vector pass
  `fun _ => differentiableOn_const v` (a bare `(fun _ => v)` elaborates as a proof term
  and dies with "numerals are data").
- **W1-G5 (`ext` on `Fin 1`-alternating equalities)**: `ext` on
  `φ = ψ : ℂ [⋀^Fin 1]→L[ℂ] ℂ` does NOT produce a `∀ v` goal; it reduces directly to
  evaluation at the constant-1 vector. Prove the general-v dictionary separately via
  `map_smul_univ` (`alt_fin1_eq` pattern) when needed.
- **W1-G6 (d∘d = 0 at analyticity)**: `extDeriv_extDeriv_apply hω.contDiffAt le_top`
  — let the smoothness unify with `⊤ (= ω)`; do NOT write `(r := ω)` when a form
  variable named `ω` is in scope (shadowing gives a bewildering type error).
- **W1-G7 (survey)**: `TorusIntegral.lean` exists with dimension recurrences — the
  integration skeleton for a future polydisc Cauchy formula is pre-paid;
  `FormalMultilinearSeries.unshift` preserves radius (`radius_unshift`) — 1-variable
  term-by-term antiderivatives are a solved shape; series-coefficient uniqueness is
  ONE-variable only at this pin.

---

## 10. Decision

**Commission W1 → W2 → W3 (in that order; W3 may run before W2 if quota fragments —
its core is independent), total ≈ 3.5–4.5 units on tonight's three compiled starters.
Do NOT commission W4 from this memo: gate it behind the 0.5-unit two-variable
Cauchy-formula pre-probe, then a dedicated design memo choosing P1 vs P2 on that
receipt.** Route decisions: R-ω over R-SC for `O_an` (§4.1); the pin's `extDeriv` layer
over any bespoke carrier for `Ω^p_an` (§4.2); concrete germ-level exactness statements
over derived-category packaging (§1). The honest verdict stands as §0: rung 2's
constructions are cheap and largely compiled already; its mathematics — exactness in
two or more variables — is the first true new-mathematics item on the comparison wall,
bounded at 5–9 units, and is precisely the absence of several-complex-variables theory
in Lean. A negative this sharp is the success condition of this recon: the wall now has
a name, a price, two routes, and a gate.
