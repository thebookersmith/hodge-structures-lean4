# Design memo — WALL-1, rung 1: holomorphic charts on the ℂ-points of a smooth variety

*2026-07-08. Recon agent (memo-only; no module shipped). Pin: hodge_pilot Mathlib
(manifest fabf563a, Lean v4.31.0), HEAD fd49d9f. Every load-bearing pin claim below is
grep-verified in `.lake/packages/mathlib`; the two decisive uncertainties are
ELABORATION-VERIFIED via scratch compiles under `lake env lean` (§4 — BOTH GREEN, zero
sorries, zero warnings). This memo prices rung 1 of the comparison-map wall named in
`comparison_design_memo.md` §3.1/§10: "before the ω-refactor applies at all, `X(ℂ)_an`
must be a complex manifold — i.e., the smooth-locus chart theorem... Nobody has this; it
is the true GAGA-lite start line."*

---

## 0. Executive summary and verdict

**The wall is dramatically cheaper than the comparison memo's framing suggested — the
verdict is BUILDABLE, ≈ 5.5–7.5 Fable units for the full smooth-affine statement, with a
1-unit first flag.** Two facts reprice it:

1. **The algebraic-smoothness-to-Jacobian bridge is ENTIRELY in the pin** (Merten/
   Cheng/Yang, AIM June 2024 workshop stream): `AlgebraicGeometry.Smooth f` is *proven
   equivalent* to "locally standard smooth"
   (`Smooth.iff_forall_exists_isStandardSmooth`, `Morphisms/Smooth.lean:84`), and a
   standard smooth algebra carries a `SubmersivePresentation` — a finite polynomial
   presentation with FEWER relations than variables and an explicit
   **`jacobian`** (determinant of the `MvPolynomial.pderiv` minor,
   `Extension/Presentation/Submersive.lean:119`) that is a UNIT in the coordinate ring.
   A unit in `S` is nonzero at *every* ℂ-point (`IsUnit.map φ`), so every affine
   standard-smooth patch comes with a single choice of `d` chart coordinates valid at
   ALL of its ℂ-points simultaneously. The feared "does ANY Jacobian-rank statement
   exist?" has answer: **yes, and it is the definition Mathlib uses for smoothness.**

2. **The multidimensional ℂ-analytic inverse function theorem is in the pin**:
   `HasStrictFDerivAt.toOpenPartialHomeomorph` (IFT, any complete normed space,
   `InverseFunctionTheorem/FDeriv.lean:115`) + `OpenPartialHomeomorph.analyticAt_symm'`
   / `hasFPowerSeriesAt_symm` (analyticity of the local inverse, any nontrivially
   normed field, `FDeriv/Analytic.lean:404`, `Analytic/Inverse.lean:656`, Loeffler
   2025). The ω-smoothness bridge `ContDiffOn 𝕜 ω ↔ AnalyticOn` is complete
   (`ContDiff/Defs.lean:766`), `IsManifold I ω M` is field-generic, and the pin already
   contains a ℂ-analytic manifold instance (`IsManifold 𝓘(ℂ) ω ℍ`,
   `UpperHalfPlane/Manifold.lean:41`) and an ω-instance built by hand from charts (the
   sphere, `Instances/Sphere.lean` — our pattern file).

**The sharpest missing lemma was found and KILLED TONIGHT**: nothing in the pin connects
`MvPolynomial.pderiv` to Fréchet calculus (`pderiv` has zero hits in all of
`Mathlib/Analysis/Calculus`). Probe P1 (§4) proves
`HasFDerivAt (fun w : ι → ℂ => eval w p) (pderiv-gradient) v` and its strict form in 100
lines, compiled clean. Probe P2 confirms the IFT chain composes over `ι → ℂ` with zero
instance friction. After the probes, **no genuinely new mathematics remains in the
affine story — every stage is assembly of pin lemmas**; the costliest remaining item is
point-set plumbing (slice-chart `OpenPartialHomeomorph` assembly), not mathematics.

**Calibration of "dimension = dim X"**: the reachable statement is "complex manifold of
dimension `d` = the relative dimension of the smooth structure morphism (=
`Presentation.dimension` of every patch presentation = rank of the Kähler module Ω¹,
`SubmersivePresentation.rank_kaehlerDifferential`)". The identification with KRULL
dimension is NOT in the pin for quotients (only `MvPolynomial.ringKrullDim_of_
isNoetherianRing` for the polynomial ring itself) and is scoped OUT (§7 R5) — record it
as a named documentation Prop if wanted; do not claim it.

**The general (non-affine) case** is gated on Analytic Stage 3 (the topology on `X(ℂ)`
for quasi-projective `X`, briefed in the analytification memo §5) and costs +2–3 units
after it; the affine case never waits for it.

---

## 1. The wall, restated as a Lean deliverable

Target theorem-shape (affine case, end of stage W1.S4):

> For `S` a commutative ℂ-algebra whose `Spec` is covered by basic opens `D(r)` with
> `S_r` standard smooth of relative dimension `d` over ℂ (in particular: for any smooth
> affine ℂ-scheme of pure relative dimension `d`, by
> `Smooth.iff_forall_exists_isStandardSmooth` + localization stability), the space
> `CPoints S` of `HodgePilot/Analytic.lean` carries a `ChartedSpace (Fin d → ℂ)`
> structure whose charts are evaluation-slices, and
> `IsManifold 𝓘(ℂ, Fin d → ℂ) ω (CPoints S)` holds.

with the standard-smooth global case (one presentation, no localization — 𝔸ⁿ, 𝔾ₘ,
smooth complete-intersection patches) landing first as W1.S3.

What this buys downstream (comparison memo §10): the prerequisite for the ω-refactor of
`smoothSheaf` to even apply to `X(ℂ)_an`; `LocallyContractibleSpace X(ℂ)_an` (charts +
convexity — the singular ≅ sheaf-Betti comparison's hypothesis); dimension-graded
vocabulary for periods. It does NOT by itself give `O_an`, Poincaré, or any comparison
— rungs 2+ of the wall are unaffected in price.

## 2. Survey (all paths relative to `.lake/packages/mathlib/Mathlib/`)

### 2a. ℂ-analytic manifolds / `IsManifold` at ω
- `IsManifold I n M` (`Geometry/Manifold/IsManifold/Basic.lean:785`) = `HasGroupoid M
  (contDiffGroupoid n I)` (:681), generic over any `NontriviallyNormedField` and
  `n : ℕ∞ω` including `ω`. There is no separate "analytic manifold" object at this pin;
  ω-manifolds ARE the analytic manifolds (`ContDiffOn 𝕜 ω ↔ AnalyticOn`,
  `Analysis/Calculus/ContDiff/Defs.lean:766`; pointwise forms :971, :979).
- Constructor to pattern on: **`isManifold_of_contDiffOn`** (Basic.lean:799) — provide
  `ChartedSpace`, prove every transition `ContDiffOn 𝕜 n`. Worked ω-example: the sphere
  (`Instances/Sphere.lean:352` ChartedSpace by hand, :387 `EuclideanSpace.
  instIsManifoldSphere` at ω over ℝ). ℂ-instances in pin: `IsManifold 𝓘(ℂ) ω ℍ`
  (`Analysis/Complex/UpperHalfPlane/Manifold.lean:41`), `Units` of a normed algebra.
- `ChartedSpace H M` (ChartedSpace.lean:139) is an atlas of `OpenPartialHomeomorph M H`
  + preferred chart at each point — 4 fields, cheap given the charts.
- Consumers waiting: `Geometry/Manifold/Complex.lean` (maximum modulus, Liouville,
  MDifferentiable germ theory on complex manifolds) applies verbatim once the instance
  exists.
- `Immersion.lean`/`Submersion.lean` (Rothgang): definitions BETWEEN manifolds only. **No
  regular-value / submanifold-structure constructor exists** — the slice-chart route is
  not competing with anything.

### 2b. Inverse/implicit function theorems
- IFT: `HasStrictFDerivAt.toOpenPartialHomeomorph f : OpenPartialHomeomorph E F`
  (`Analysis/Calculus/InverseFunctionTheorem/FDeriv.lean:115`; needs `f' : E ≃L[𝕜] F`,
  `[CompleteSpace E]`), with `mem_toOpenPartialHomeomorph_source` (:131),
  `toOpenPartialHomeomorph_coe` (:127, an `rfl`), `localInverse` API (:147ff).
- **Analytic inverse, multidimensional**: `OpenPartialHomeomorph.hasFPowerSeriesAt_symm`
  (`Analysis/Analytic/Inverse.lean:656`) and packaging
  `OpenPartialHomeomorph.analyticAt_symm'` (`Analysis/Calculus/FDeriv/Analytic.lean:404`)
  — both for arbitrary normed spaces over any nontrivially normed field; 1-D convenience
  form `AnalyticAt.analyticAt_localInverse`
  (`InverseFunctionTheorem/Analytic.lean:26`, Loeffler 2025). **The ℂⁿ analytic IFT is
  in the pin**; probe P2 exercises the full chain (§4).
- Implicit FT: `ImplicitFunctionData` (`Implicit.lean`), `ImplicitContDiff.lean`, NEW
  `ImplicitFunction/{ProdDomain,Bivariate}.lean` (A Tucker 2025) — strict-fderiv germ
  statements (`f v = f u ↔ ψ v.1 = v.2` eventually); **no analytic version, no chart
  packaging**. Not needed: the slice-chart construction routes through the IFT applied
  to `F := (relations, complementary-coordinate projection)`, which subsumes the
  implicit function theorem and directly outputs the `OpenPartialHomeomorph` a chart
  needs.
- `AnalyticAt.hasStrictFDerivAt` (`FDeriv/Analytic.lean:141`) — analytic ⟹ strict
  differentiability: the hinge between 2b and 2c.

### 2c. Analytic maps ℂⁿ → ℂᵐ, polynomials
- Compositional calculus complete (`Analysis/Analytic/Constructions.lean`):
  `AnalyticAt.comp`, `.pi` (:560), `analyticAt_pi_iff` (:565), `.mul`, `.inv` (:897,
  needs only `f x ≠ 0`), prod versions. `CompleteSpace (ι → ℂ)` fires automatically
  (P2 receipt).
- **Polynomial evaluation is analytic**: `AnalyticAt.aeval_mvPolynomial`,
  `AnalyticOnNhd.eval_mvPolynomial` (`Analysis/Analytic/Polynomial.lean:62, 90`).
- **GAP (the sharpest missing lemma, now probed)**: `pderiv` has ZERO hits in
  `Analysis/Calculus/**` — Mathlib can differentiate polynomial functions abstractly
  but has no identification of the Fréchet derivative with the `MvPolynomial.pderiv`
  gradient, which is exactly what the algebraic Jacobian criterion outputs. Probe P1
  (§4) closes it.

### 2d. Algebraic smoothness → Jacobian (the bridge IS the pin's definition)
- `AlgebraicGeometry.Smooth` (`Morphisms/Smooth.lean:62`, affine-locally
  `RingHom.Smooth` = formally smooth + finite presentation);
  **`Smooth.iff_forall_exists_isStandardSmooth` (:84)** and
  `Smooth.exists_isStandardSmooth` (:99): every point has affine `V ∋ x` with
  `Γ(X, V)` standard smooth. `SmoothOfRelativeDimension n` (:135) with
  `HasRingHomProperty ... (Locally (IsStandardSmoothOfRelativeDimension n))` (:154).
- `Algebra.PreSubmersivePresentation` (`Extension/Presentation/Submersive.lean:68`):
  a `Presentation R S ι σ` + injective `map : σ → ι`; `differential` (:102),
  `aevalDifferential` (:107), **`jacobian : S` (:119)** = det of the σ×σ matrix
  `pderiv (P.map i) (P.relation j)` pushed to `S`; `jacobiMatrix` (:132) with
  `jacobian_eq_jacobiMatrix_det` (:135), `jacobiMatrix_apply` (:138);
  `isUnit_jacobian_iff_aevalDifferential_bijective` (:161).
  `SubmersivePresentation` (:499) = pre + **`jacobian_isUnit`**.
- `IsStandardSmooth` (`Smooth/StandardSmooth.lean:62`, ∃ finite submersive
  presentation), `IsStandardSmoothOfRelativeDimension n` (:88);
  `Presentation.dimension` = #vars − #relations (`Presentation/Basic.lean:107`).
- Localization stability (needed for the covering argument):
  `isStandardSmooth_stableUnderCompositionWithLocalizationAway`,
  `RingHom.smooth_iff_locally_isStandardSmooth` (`RingHom/LocallyStandardSmooth.lean`),
  `IsAffineOpen.isLocalization_basicOpen` (used at `Morphisms/Smooth.lean:223`).
- Dimension vocabulary: `SubmersivePresentation.rank_kaehlerDifferential`
  (`Smooth/StandardSmoothCotangent.lean:246`) — Ω¹ free of rank = `P.dimension`.
  **Krull-dimension link ABSENT** (grep: no `ringKrullDim` in `Smooth/**`;
  `KrullDimension/Polynomial.lean` covers only the polynomial ring).
- Kernel bookkeeping: `Presentation.span_range_relation_eq_ker`
  (`Presentation/Core.lean:160`), `Generators.algebraMap_surjective`
  (`Extension/Generators.lean:119`) — gives `Algebra.adjoin ℂ (range P.val) = ⊤`, i.e.
  our `isEmbedding_evalGen` applies to presentation generators directly.

### 2e. Linear-algebra and topology plumbing (all present)
`Matrix.det_fromBlocks_zero₂₁` (`LinearAlgebra/Matrix/Determinant/Basic.lean:673`);
`RingHom.map_det`; `LinearEquiv.toContinuousLinearEquiv`
(`Topology/Algebra/Module/FiniteDimension.lean:370`) and
`ContinuousLinearMap.toContinuousLinearEquivOfDetNeZero` (:479);
`LinearEquiv.sumArrowLequivProdArrow` (`LinearAlgebra/Pi.lean:562`) and
`Equiv.sumPiEquivProdPi` (`Logic/Equiv/Prod.lean:352`) for the σ ⊕ κ coordinate split;
`IsLocalization.Away.lift` (`Localization/Away/Basic.lean`, used by `awayLift`);
`HodgePilot/Analytic.lean` supplies the carrier: `CPoints`, `isEmbedding_evalGen`,
`isClosedEmbedding_comap`, `isOpen_setOf_ne_zero`, `mvPolynomialHomeomorph`, T2/locally
compact/second countable.

## 3. Route decision

**CHOSEN — Route (a): slice charts from submersive presentations via the analytic IFT,
built directly on `CPoints`, staged global-standard-smooth first, localization-glued
smooth-affine second, general schemes last (gated).**

The construction, concretely. Let `P` be a submersive presentation of `S` over ℂ with
finite vars `ι`, relations `σ`, injection `P.map : σ → ι`, `d := P.dimension`, and let
`κ := {i // i ∉ Set.range P.map}` (so `ι ≃ σ ⊕ κ`, `#κ = d`). Embed
`e : CPoints S ↪ (ι → ℂ)`, `e φ i = φ (P.val i)` (`isEmbedding_evalGen` +
`algebraMap_surjective`; closed, with range = zero locus of the relations by
`isClosedEmbedding_comap` + `span_range_relation_eq_ker`). Define
`F : (ι → ℂ) → (σ → ℂ) × (κ → ℂ)`, `F z = (fun j => eval z (P.relation j), fun k => z k)`.
Then:
1. `F` is analytic everywhere (`aeval_mvPolynomial` + `.pi` + prod).
2. At `z = e φ`, `dF` is block-triangular `[[J, *], [0, I]]` with
   `det J = φ P.jacobian ≠ 0` (`jacobiMatrix_apply` + pderiv→fderiv bridge (P1) +
   `RingHom.map_det` + `IsUnit.map` + `det_fromBlocks_zero₂₁`): `dF` is a
   `ContinuousLinearEquiv` (finite dimension).
3. IFT: `R := hasStrictFDerivAt.toOpenPartialHomeomorph F` is a local homeomorphism at
   `e φ` with `AnalyticAt ℂ R.symm (F (e φ))` (P2 receipt chain).
4. The chart at `φ`: `CPoints S ⊇ e⁻¹(R.source) → (κ → ℂ)`, `φ' ↦ (e φ' ∘ κ-incl)`,
   inverse `y ↦ e⁻¹ (R.symm (0, y))` — lands in the zero locus automatically since
   `F (R.symm (0, y)) = (0, y)` forces the relations to vanish. Point-set assembly of
   an `OpenPartialHomeomorph (CPoints S) (κ → ℂ)`.
5. Transitions: `chart' ∘ chart⁻¹ = pr_κ' ∘ (analytic reparametrization) ∘ R.symm ∘ (0, ·)`
   — a composite of pin-analytic pieces; cross-patch reparametrizations (different
   localizations) are componentwise `polynomial × (polynomial)⁻¹` (`AnalyticAt.inv` on
   the non-vanishing denominator). `isManifold_of_contDiffOn` closes.

**Alternatives rejected:**
- *(b) Build `IsImmersion`/submanifold theory first, then specialize*: the pin's
  immersion files define properties of maps between existing manifolds; the
  submanifold-structure constructor does not exist and building it in generality is
  upstream-Mathlib work (Rothgang's active stream) that we would then still have to
  instantiate. Slice charts ARE the special case, at a fraction of the cost.
- *(c) Holomorphic structure sheaf / LocallyRingedSpace route* (make `CPoints` a locally
  ringed space first): `smoothSheaf` hardcodes `∞` (`Geometry/Manifold/Sheaf/
  Smooth.lean:94`, analytification memo G7), the ω-refactor is upstream work, and a
  structure sheaf presupposes charts anyway. Rejected as rung-2 material.
- *(d) 1-dimensional-first (curves via `analyticAt_localInverse`)*: no cost advantage —
  the multidimensional IFT is already in the pin, and the 1-D file is just its shadow.
- *(e) Model on `EuclideanSpace ℂ (Fin d)`*: cosmetic variant of (a); our charts land
  naturally in the pi type `Fin d → ℂ` (finite products of ℂ carry the analytic
  calculus verbatim), while `EuclideanSpace` inserts `PiLp` plumbing into every
  transition proof. Ship on `𝓘(ℂ, Fin d → ℂ)`; add an `EuclideanSpace`-model transport
  as polish ONLY if a downstream consumer demands it (record as a cut-line item).

## 4. Probe receipts (BOTH GREEN, `lake env lean` at the pin, 2026-07-08, zero errors,
zero warnings)

Scratch files (shared scratchpad, `w1_` prefix per ledger G6):

| Probe | File | Contents | Result |
|---|---|---|---|
| **P1 — the pderiv→fderiv bridge** (the sharpest missing lemma) | `w1_probe_fderiv.lean` (~100 lines) | `polyGrad p v := ∑ i, eval v (pderiv i p) • ContinuousLinearMap.proj i : (ι → ℂ) →L[ℂ] ℂ`; `polyGrad_C/add/mul_X`; **`hasFDerivAt_eval : HasFDerivAt (fun w => eval w p) (polyGrad p v) v`** by `MvPolynomial.induction_on` (product rule `HasFDerivAt.mul`, projection derivative); **`hasStrictFDerivAt_eval`** via `AnalyticOnNhd.eval_mvPolynomial` + `AnalyticAt.hasStrictFDerivAt` + `HasFDerivAt.fderiv` | **GREEN** (3 iterations: simp-normal-form fights, see gotchas G1–G3) |
| **P2 — IFT chain wiring over `ι → ℂ`** | `w1_probe_ift.lean` (~40 lines) | for analytic `f` with strict derivative a `ContinuousLinearEquiv` at `a`: `a ∈ (toOpenPartialHomeomorph f).source ∧ AnalyticAt ℂ (…).symm (f a)` — i.e. `HasStrictFDerivAt.toOpenPartialHomeomorph` + `OpenPartialHomeomorph.analyticAt_symm'` compose on pi-ℂ with `CompleteSpace` firing automatically | **GREEN** (2 iterations: `▸`-motive failure → `rw`, G4) |

What deliberately was NOT probed: the slice-chart point-set assembly (W1.S2's job — no
single lemma is load-bearing, it is volume); the localization homeomorphism (already
priced as the analytification memo's R2 probe — unchanged).

## 5. Staging (cut order at the end)

- **W1.S1 — `HodgePilot/JacobianBridge.lean`** (1 run; brief §6.1). The calculus of
  polynomial maps `ℂ^ι → ℂ^σ`: P1 verbatim + vector-valued version + the
  submersive-presentation derivative package: at every ℂ-point, the extended map `F`
  has invertible strict derivative. Pure analysis/linear algebra; no manifolds.
- **W1.S2 — `HodgePilot/SliceChart.lean`** (1.5–2 runs; brief seed §6.2). The chart
  engine: from a submersive presentation and a ℂ-point, the
  `OpenPartialHomeomorph (CPoints S) (κ → ℂ)` slice chart through `F` and
  `toOpenPartialHomeomorph`; source/target/coe lemmas; analyticity of
  `chart.symm` read in ambient coordinates (`y ↦ R.symm (0, y)`), and "evaluation of
  any `s : S` through `chart.symm` is analytic" — the ONE lemma from which all
  transition analyticity follows (§3 step 5).
- **W1.S3 — `HodgePilot/ChartsStandardSmooth.lean`** (1–1.5 runs). For `S` with a
  global submersive presentation of dimension `d` (reindexed to `Fin`):
  `ChartedSpace (Fin d → ℂ) (CPoints S)` (atlas = slice charts at all points,
  composed with `κ ≃ Fin d`) and **`IsManifold 𝓘(ℂ, Fin d → ℂ) ω (CPoints S)`** via
  `isManifold_of_contDiffOn` (sphere pattern; transitions = W1.S2 lemma composed with
  `contDiffOn_omega_iff_analyticOn`). Examples: `𝔸ⁿ` (σ empty), `𝔾ₘ = ℂ[x,y]/(xy−1)`.
  **First public flag.**
- **W1.S4 — `HodgePilot/ChartsSmoothAffine.lean`** (2–2.5 runs + the 0.5-unit
  localization probe FIRST). (i) `CPoints (Localization.Away r) ≃ₜ {φ // φ r ≠ 0}`
  open embedding (`IsLocalization.Away.lift`; = analytification memo Stage-3 Step 1 —
  coordinate with any sibling shipping Analytic Stage 3: same lemma, ONE owner).
  (ii) cover extraction: `Smooth`/`SmoothOfRelativeDimension d` on `Spec S → Spec ℂ` ⟹
  basic opens `D(r_α)` with `S_{r_α}` standard smooth of dimension `d` covering `Spec S`
  (`exists_isStandardSmooth` + basic-open shrinking + localization stability), and the
  ℂ-points are covered (`∑ aᵢrᵢ = 1` ⟹ some `φ rᵢ ≠ 0`). (iii) transport of W1.S2
  charts along (i) + cross-patch transition analyticity (denominator-inversion
  argument, `AnalyticAt.inv`) ⟹ **the mission statement for smooth affine `X`**.
- **W1.S5 — general quasi-projective/proper `X`** (+2–3 runs; GATED on Analytic
  Stage 3, ~2 runs, briefed in the analytification memo §5). The atlas is local, so
  W1.S2/S4 machinery transports along the affine-open cover of `X(ℂ)`; new content is
  only the final-topology bookkeeping. Do NOT brief until Analytic Stage 3 ships.
- **W1.S6 (optional polish, 0.5)**: `EuclideanSpace ℂ (Fin d)` model transport;
  `LocallyContractibleSpace (CPoints S)` from charts (consumer: the future
  singular ≅ sheaf-Betti comparison) — cheap and strategically valuable, do it if S4
  lands early.

**Cut order (cut from the bottom):** S6 → S5 (gated anyway) → S4(iii) full glued
instance (fallback: ship S4(i)+(ii) + per-patch manifold instances + the statement
"CPoints S is covered by opens homeomorphic to ω-manifolds", recording cross-patch
compatibility as the deferred lemma — still a first, honestly labeled) → S3 examples →
S2 "evaluation through chart is analytic" stretch forms. S1, S2 core, S3 core are the
deliverable and are not cuttable.

## 6. Builder briefs

### 6.1 W1.S1 brief — `HodgePilot/JacobianBridge.lean` (ready to launch)

Write ONLY `HodgePilot/JacobianBridge.lean`. Build `lake build
HodgePilot.JacobianBridge` (no `-j`); grep the WHOLE log for `error` and `warning`
(zero-warnings discipline); scratch axiom-audit EVERY public declaration outside the
repo tree (expect exactly `[propext, Classical.choice, Quot.sound]`). Starter code:
`w1_probe_fderiv.lean` VERBATIM (compiled tonight), namespace `HodgePilot.JacobianBridge`
(keep `polyGrad` name). Read PROJECT_NOTES §8 + this memo's §10 first. Deliverables in
priority order:
1. P1 content: `polyGrad`, `polyGrad_apply/C/add/mul_X`, `hasFDerivAt_eval`,
   `hasStrictFDerivAt_eval`. (Compiled.)
2. Vector version: for `p : σ → MvPolynomial ι ℂ` (`Fintype σ`),
   `hasStrictFDerivAt_eval_pi : HasStrictFDerivAt (fun w j => eval w (p j)) (ContinuousLinearMap.pi fun j => polyGrad (p j) v) v`
   — `hasStrictFDerivAt_pi''`/`.pi` glue (grep exact name in
   `Analysis/Calculus/FDeriv/Pi.lean` and `FDeriv/Prod.lean` first); prod with a
   continuous linear projection via `HasStrictFDerivAt.prodMk` +
   `ContinuousLinearMap.hasStrictFDerivAt`.
3. The presentation package. For `P : Algebra.PreSubmersivePresentation ℂ S ι σ`
   (`Fintype ι`, `Fintype σ`, `DecidableEq ι`) define
   `ambient φ : ι → ℂ := fun i => φ (P.val i)` and
   `extendedMap : (ι → ℂ) → (σ → ℂ) × ({i // i ∉ Set.range P.map} → ℂ)`
   (relations, complement projection). Prove: `AnalyticAt ℂ extendedMap z` for all `z`;
   `HasStrictFDerivAt` with explicit derivative; and THE KEY LEMMA
   `isUnit_jacobian → IsUnit (φ P.jacobian) → derivative at (ambient φ) is a ContinuousLinearEquiv`:
   route = reindex `ι ≃ σ ⊕ κ` (`Equiv.sumCompl`-style from `P.map_inj`; grep
   `Function.Embedding`/`Equiv.ofInjective` + complement — or take
   `Fintype.sumCompl`), conjugate by `LinearEquiv.sumArrowLequivProdArrow` ∘
   `Equiv.piCongrLeft`, compute det via `Matrix.det_fromBlocks_zero₂₁`, connect to
   `P.jacobian` via `jacobiMatrix_apply` + `jacobian_eq_jacobiMatrix_det` +
   `RingHom.map_det` + `φ.comp (aeval P.val) = aeval (ambient φ)`-shape
   (`MvPolynomial.comp_aeval`, the Analytic.lean idiom), then
   `toContinuousLinearEquivOfDetNeZero` (or `LinearEquiv.toContinuousLinearEquiv` of
   `Module.End.isUnit_iff`). This item is the run's real work; if the reindexing
   fights, FALLBACK: state invertibility as `Function.Bijective` of the derivative
   (enough for `toContinuousLinearEquiv` via `LinearMap.equivOfBijective`-style) and
   skip determinants — `isUnit_jacobian_iff_aevalDifferential_bijective`
   (`Submersive.lean:161`) plus a base-change-to-ℂ argument is an alternative spine.
4. STRETCH: `evalGen`-compatibility restated for presentations:
   `isEmbedding_ambient : IsEmbedding (ambient)` (one-liner from `isEmbedding_evalGen`
   + `Generators.algebraMap_surjective` + `MvPolynomial.aeval_range`), and
   `range_ambient = common zero locus of relations` (from `isClosedEmbedding_comap`'s
   range computation + `span_range_relation_eq_ker` + zero-locus-of-span lemma). These
   seed W1.S2; cut if item 3 eats the run.
Claim discipline: this module claims ONLY multivariate-polynomial calculus and a
Jacobian invertibility transfer; no "manifold", no "chart", no "smooth variety".

### 6.2 W1.S2 brief seed — `HodgePilot/SliceChart.lean` (finalize after S1 lands)

Inputs: S1 items 3–4. Deliverables: `sliceChart P φ₀ : OpenPartialHomeomorph (CPoints S)
({i // i ∉ Set.range P.map} → ℂ)` with `φ₀ ∈ source`; `sliceChart_apply` (= complement
coordinates of `ambient`); the symm-analyticity lemma and the "evaluation through
`symm` is analytic" lemma (§3 step 5's engine): for every `s : S`,
`AnalyticAt ℂ (fun y => (sliceChart P φ₀).symm y |> (· s)-read-through-ambient)` — state
it as analyticity of `y ↦ eval (R.symm (0, y)) q` for every polynomial `q`, which is
just composition; the `S`-level statement follows by choosing a preimage of `s` under
`aeval P.val` (surjectivity; statement quantifies over the polynomial, NOT over a
choice function). Target space stays the subtype-complement pi; the `Fin d` reindex
belongs to S3. Fiddly parts to budget: (i) `e⁻¹(R.source)` as the chart source —
open-ness via the embedding; (ii) continuity of the inverse into the subspace — use
`IsEmbedding.continuous_iff` (via `isEmbedding_ambient`); (iii) `map_source/map_target`
bookkeeping — keep every PartialEquiv field a named small lemma (RatEquiv R3
doctrine: generic rfl + opaque instantiation; never `show`-unfold at composite types).

## 7. Risk register (with probes)

- **R1 — S1 item 3 reindex/determinant plumbing** (medium probability, low damage).
  Matrix-of-linear-map conjugation at pi types is Mathlib-idiomatic but fussy.
  Mitigations in-brief (bijectivity fallback avoiding determinants entirely). No
  pre-probe needed — two independent spines exist.
- **R2 — slice-chart assembly volume** (the real cost driver; W1.S2 may spill 0.5–1
  run). Mitigation: the chart's `PartialEquiv` fields are independent lemmas; a partial
  ship (chart data + source membership + continuity, homeomorph property deferred) still
  unblocks S3 drafting. No single mathematical uncertainty — no probe possible; volume
  risk only.
- **R3 — localization homeomorphism** (S4(i); shared with Analytic Stage 3). PROBE
  (0.5 unit, BEFORE briefing S4): compile `CPoints (Localization.Away r) ≃ {φ // φ r ≠ 0}`
  via `IsLocalization.Away.lift` + both-ways continuity. Failure mode: universe/instance
  friction in `Localization.Away` as a ℂ-algebra — fallback carrier
  `{φ : CPoints S // φ r ≠ 0}` with charts built directly there (skip the abstract
  localization ring; the presentation of `S_r` can be hand-rolled as
  `S[t]/(t·r − 1)`-style vars-extension of a presentation of `S`, which also gives the
  submersive presentation for free — record: this fallback REMOVES the dependence on
  `RingHom` localization API but adds one vars-extension lemma).
- **R4 — atlas coherence across presentations** (S4(iii)). Two charts at the same point
  from different presentations/patches must be ω-compatible; the §3 step-5 argument
  covers it (evaluation-through-chart analyticity is presentation-free), but the
  formal statement quantifies over pairs of presentations — combinatorial surface area.
  Mitigation: prove ONE lemma "any two slice charts are ω-compatible" parametrized
  over two presentation packages; the atlas is then `iUnion`-indexed. If it fights,
  the S4 fallback of §5's cut order applies.
- **R5 — "dimension = dim X" overclaim** (documentation risk, referee-grade). The pin
  CANNOT currently prove Krull dim = relative dimension for standard smooth quotients.
  Standing rule for all docstrings: "complex manifold of dimension d, where d is the
  relative dimension of the smooth structure (equivalently the rank of Ω¹_{S/ℂ})";
  Krull equality may appear ONLY as a named unproven documentation Prop
  (`KrullDimensionCompatibility`), cited never as content. (Optional true add-on the
  pin DOES support: `MvPolynomial.ringKrullDim_of_isNoetherianRing` certifies it for
  `𝔸ⁿ`.)
- **R6 — sibling collisions.** This campaign touches `HodgePilot/Analytic.lean`
  consumers and the localization lemma also wanted by Analytic Stage 3. ONE owner per
  lemma; S4's brief must name whether Stage 3 shipped and import accordingly. Scratch
  files: `w1_` prefix (shared case-insensitive scratchpad, ledger G6).
- **R7 — Mathlib bump volatility.** The standard-smooth API (2024–2026, actively
  refactored: `Extension/Presentation/*` moved recently; deprecations dated 2026-02 in
  `Morphisms/Smooth.lean`) and `OpenPartialHomeomorph` (recent rename from
  `PartialHomeomorph`) are drift-prone. Add to the bump-test checklist: grep
  `SubmersivePresentation`, `toOpenPartialHomeomorph`, `analyticAt_symm'` on every bump.

## 8. Unit-cost estimate

| Stage | Units (Fable builder runs) | Variance |
|---|---|---|
| W1.S1 JacobianBridge | 1 | low (60% compiled tonight) |
| W1.S2 SliceChart | 1.5–2 | medium-high (volume, not math) |
| W1.S3 ChartsStandardSmooth (**first flag**) | 1–1.5 | low-medium (sphere pattern) |
| R3 localization probe | 0.5 | low |
| W1.S4 smooth affine (mission statement) | 2–2.5 | medium |
| **Smooth affine total** | **≈ 5.5–7.5** | |
| W1.S5 general X | +2–3 | gated on Analytic Stage 3 (~2 runs, separate memo) |
| W1.S6 polish (LocallyContractible, Euclidean model) | 0.5 | low |

For comparison-wall bookkeeping (comparison memo §10): rung 1 of the `O_an` column
moves from "not unit-costable" to ≈ 6–10 units total including the general case. Rungs
2+ (ω-`smoothSheaf` refactor, holomorphic Poincaré, GAGA) are NOT repriced by this memo.

## 9. Entitled-claims ladder (verbatim calibration per rung)

1. After W1.S1: "the Fréchet calculus of multivariate polynomial maps over ℂ,
   identifying the analytic derivative with the algebraic Jacobian of a submersive
   presentation at every ℂ-point." (No "manifold", no "chart", no "smooth variety".)
2. After W1.S2: "…and holomorphic slice charts at every ℂ-point of a standard smooth
   affine ℂ-algebra, via the analytic inverse function theorem." (No `IsManifold`
   claim yet; "holomorphic" here = ℂ-analytic, licensed by the ω-machinery used.)
3. After W1.S3: "the space of ℂ-points of a standard smooth affine ℂ-algebra of
   relative dimension d is a ℂ-analytic (holomorphic) manifold modeled on ℂᵈ — an
   `IsManifold 𝓘(ℂ, ℂᵈ) ω` instance, the first complex-manifold structure on the
   points of an algebraic variety in a proof assistant (to the best of our knowledge,
   here and below); examples: 𝔸ⁿ, 𝔾ₘ."
4. After W1.S4: "for any smooth affine scheme of pure relative dimension d over ℂ, the
   analytic space of its ℂ-points is a d-dimensional complex manifold, with charts
   produced by the implicit-function-theorem mechanism from the algebraic Jacobian
   criterion." (Say "relative dimension"/"rank of Ω¹"; NEVER bare "dim X" — R5.)
5. After W1.S5: the same "for any smooth quasi-projective/proper variety" — wording
   fixed by whatever Analytic Stage 3 earned; only then may "the analytic space
   X(ℂ)_an of a smooth complex variety is a complex manifold" be said unqualified.
FORBIDDEN at every rung (standing allowlists + this campaign): "GAGA"; "analytification
of a scheme" (until Analytic Stage 3, then only in its calibrated sense); "holomorphic
structure sheaf" / `O_an` (rung 2, unbuilt); Hodge decomposition / any comparison
theorem; "Kähler"; "the smooth locus is a manifold" (we only ever treat globally smooth
`X` — the smooth-locus refinement is unclaimed); "singular" for sheaf-cohomology
objects; "Tannakian" outside "ingredients of"; "the Hodge conjecture is now statable";
Krull-dimension equality (R5).

## 10. New gotchas for the ledger (from tonight's compiles)

- **G1 (simp-normal forms in `Finset.sum` + CLM goals)**: proving equalities of
  `∑ i, c i • ContinuousLinearMap.proj i` by `ext w; simp only [...]; congr 1` is
  brittle — simp reorders the two sums after `Finset.sum_add_distrib` and `congr`
  pairs them wrongly. Robust pattern (P1): prove a POINTWISE `hterm : ∀ i, term₁ i =
  ite (i = j) … + …` by `rcases eq_or_ne i j` + `ring`, then
  `rw [Finset.sum_congr rfl fun i _ => hterm i, Finset.sum_add_distrib,
  Finset.sum_ite_eq' …]`.
- **G2 (`eval_one` does not exist)**: for `MvPolynomial`, use `map_one` (and note
  simp often needs neither — after `pderiv_X_self` the `mul_one` fires first). The
  reported-unused-simp-arg linter is the fastest oracle for these.
- **G3 (CLM projection vs lambda, higher-order unification)**:
  `(ContinuousLinearMap.proj j).hasFDerivAt` fails against the goal
  `HasFDerivAt (fun w => w j) _ v` when proj's implicits are open — the unifier meets
  `⇑?m =?= fun w => w j` and gives up. Fix: ascribe the map INSIDE the term:
  `(ContinuousLinearMap.proj j : (ι → ℂ) →L[ℂ] ℂ).hasFDerivAt`. Root-namespace
  `add_apply`/`smul_apply` are the non-deprecated CLM application lemmas.
- **G4 (`▸` dies on `OpenPartialHomeomorph` coercion rewrites)**: rewriting along
  `toOpenPartialHomeomorph_coe : ⇑(hf.toOpenPartialHomeomorph f) = f` with `▸` fails
  to compute a motive (coercion under `AnalyticAt`/`fderiv`). Use tactic `rw [hcoe]`
  in a `have` with an explicit goal; `congrFun hcoe a` for the point-level rewrite.
  (`toOpenPartialHomeomorph_coe` IS a definitional `rfl`, but `exact`-by-defeq at
  these types is exactly the RatEquiv-R3 kernel-timeout shape — prefer the rewrite.)
- **G5 (survey corrections for the summit map)**: smoothness of scheme morphisms is
  DEFINED-equivalent to locally-standard-smooth with explicit unit Jacobians in the
  pin (`Morphisms/Smooth.lean:84` + `Extension/Presentation/Submersive.lean`) — the
  "algebraic smoothness ↔ Jacobian bridge" is NOT missing; the multidimensional
  analytic inverse function theorem is IN the pin (`Analytic/Inverse.lean:656`,
  `FDeriv/Analytic.lean:404`); `IsManifold` at `ω` over ℂ has a live instance
  (`UpperHalfPlane/Manifold.lean:41`). The comparison memo's §3.1 sentence "Nobody has
  this" survives only in the narrow form "nobody has assembled them"; the parts list
  is complete except for the (now probe-compiled) pderiv→fderiv bridge.

## 11. Decision

**Launch W1.S1 immediately** (brief §6.1, starter compiled tonight); S2 after it; S3 =
first public flag; run the R3 localization probe before briefing S4; S5 waits for
Analytic Stage 3. An honest wall-naming for the record: after this campaign the
comparison wall's remaining rungs are exactly (i) the ω-refactor of `smoothSheaf` (or a
bespoke `O_an` on charts), (ii) the holomorphic Poincaré lemma, (iii) coherent
comparison/GAGA — rung 1 is no longer fog, it is a costed build.
