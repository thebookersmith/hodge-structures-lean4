# Design memo — THE P4 RECON: the campaign to retire `SingularSheafComparison`

**Recon SA.H3 of the statement-assembly plan (§7 there); attack A2 / Prop P4 (§5, §4 there).
Memo only: nothing in this memo is proven, and no comparison of any kind is claimed —
this document DESIGNS a route and prices it. Pin: Lean 4 v4.31.0, Mathlib manifest
`fabf563a`, HEAD `21f176d` (manifold flag `HodgePilot.ChartsGlue.isManifold_sPointsSmooth`
included). Probes compiled 2026-07-10, `lake env lean` at the pin.**

---

## 0. Executive summary and verdict

**Verdict: P4 (`SingularSheafComparison`) has exactly one structurally viable route on
this pin — the singular-cochain-sheaf resolution route (Godement/Warner style), which
consumes the manifold flag through the pin's own `StronglyLocallyContractibleSpace` —
and it prices at 21–40 units for full retirement at paracompact scope, not the
statement memo's 6–12 guess; the honest near-term purchases are the SLC flag (1–2
units, seed probe-proven tonight), the degree-0 comparison (4–7), and the
"resolution computes the sheaf side" milestone (10–19), while the two remaining walls
(Γ-acyclicity of the sheafified singular cochain sheaves, and the presheaf-vs-sheaf
global-sections step — jointly 9–18, HIGH variance) are precisely the classical
paracompactness content and cannot be dodged on this pin.**

Three findings that moved the price (both directions):

1. **The pin is far richer than the P4 row assumed.** It HAS: the class
   `StronglyLocallyContractibleSpace` with an `of_bases` constructor and
   open-embedding transport; stalkwise exactness detection for complexes of
   abelian sheaves on a space; the stalk-of-sheafification isomorphism at the
   site-level `toSheafify`; flasque sheaves with the two classical stepping-stone
   lemmas; a Mayer–Vietoris long exact sequence for `Sheaf.H` that instantiates at
   the house carrier first try (probe 3); and the full contractible-space singular
   homology toolkit in pieces (`alternatingConst` API + totally-disconnected chain
   iso + homotopy invariance + `hequiv_unit`). §3 has the receipts.
2. **The pin is missing exactly the classical hard part.** No excision, no
   Mayer–Vietoris, no universal coefficients for singular homology; no Čech
   cohomology wired to `Sheaf.H` (the 2026 `Cech.lean` is the complex only); no
   flasque-implies-acyclic, no injective-implies-flasque, no soft/fine sheaves, no
   Godement resolution, no hypercohomology spectral sequence. Every absence receipt
   is in §3.
3. **The route is forced.** Čech/good-cover routes die on absent Čech-vs-`Sheaf.H`
   wiring and absent good covers; Mayer–Vietoris induction dies on the singular side
   (no singular MV); a soft-sheaf route via partitions of unity dies on absent soft
   sheaves and buys nothing the fine-via-set-partitions argument doesn't buy cheaper.
   What remains is the textbook resolution route, and the pin has quietly assembled
   most of its lower floors.

The retirement target stays the named Prop in its existence form; the campaign would
prove a stronger constructed-bijection form that implies it. Until every stage lands,
the two-carriers rule (comparison memo §9) governs every docstring verbatim: the two
objects are "singular cohomology" and "sheaf cohomology of the constant sheaf", they
are identified NOWHERE in shipped code, and nothing in this memo changes that.

---

## 1. The honesty boundary and mission scope

This memo preserves the comparison memo §9 rule unmodified: the program owns TWO
constructed carriers — the genuine singular-cochain objects
(`HodgePilot.SingularCohomology`: the ℚ-dual of the pin's singular chain complex, with
homotopy invariance) and the sheaf cohomology of the constant sheaf
(`HodgePilot.Betti`: Riou's `Sheaf.H`, an `Ext` group). They coincide classically for
the spaces of interest (Bredon, *Sheaf Theory*, Ch. III; Godement; Warner,
*Foundations of Differentiable Manifolds and Lie Groups*, Ch. 5); at this pin no
identification exists in any degree, and none may be implied. The word "Betti"
appears below only as the house module name. Every stage of §6 states exactly what
it would entitle; the ladder in §8 is the ceiling.

Scope of the target statement: the analytic point-spaces of the program — `CPoints A`
(affine, `HodgePilot.Analytic`) and `SPoints sX` (scheme-level, `AnalyticGlue`) — via
the class of spaces they now provably-in-principle belong to (strongly locally
contractible, plus paracompact at the scope where acyclicity is discharged). The
comparison is designed space-generically; the point-spaces are instantiations.

---

## 2. The statement to target (mission question 1)

**Probe 1 (GREEN, `p4recon_probe1_shape.lean`): all candidate shapes elaborate.**

- **Shape A (the named Prop, per-degree, per-space existence form):**
  `Nonempty ((singularCohomologyFunctor n).obj (op X) ≃+ bettiQ X n)` for
  `X : TopCat.{0}`, `n : ℕ`. This is the §4-discipline spelling from the statement
  memo (normalization-free existence; no period, no scaling pinned).
- **Shape B (the affine instantiation):**
  `Nonempty (analyticCohomology A n ≃+ analyticBettiQ A n)` — and
  `analyticSpace A = anTop A` is `rfl`, so the two shipped carriers already sit on
  the same `TopCat.of (CPoints A)` object. No space-identification glue is needed.
- **Shape C (the retirement form):** given a constructed family
  `u : ∀ n, (singularCohomologyFunctor n).obj (op X) →+ bettiQ X n`, the Prop
  `∀ n, Function.Bijective (u n)`.
- **Shape D (naturality, separate lemma family):** compatibility of a chosen pair of
  families with `singularCohomologyMap` and `bettiMap` (PullbackCohomology).

**Decisions.**

1. **The Prop carried by the F3 file stays Shape A** (existence form, per-degree,
   per-space, universe 0 — the singular side forces universe 0, and the F3 predicate
   already lives there). Retirement proves Shape C for a constructed `u`, which
   yields Shape A.
2. **Direction constructed first: singular → sheaf.** The route's zigzag is
   `H^n(S^•(X)) ⟶ H^n(Γ(𝒮^•)) ⟶ Sheaf.H(ℚ_const) n` where `𝒮^•` is the termwise
   sheafification of the singular cochain presheaf complex: the first map is `H^n` of
   the `toSheafify` unit at the top open (constructed, any space); the second is the
   underived-to-derived edge map into `Ext`, an isomorphism exactly when the `𝒮^k`
   are Γ-acyclic (stage S4/S5), composed with the inverse of the equivalence induced
   by the resolution quasi-isomorphism `ℚ_const[0] ⟶ 𝒮^•` (stage S3). Both
   constituents carry provenance identities (gaga R6 discipline): the unit is a
   natural transformation, the edge map is degreewise `Ext.mk₀`-composition.
3. **Naturality in the space is a lemma family (Shape D), not baked into the Prop.**
   The identity/composition laws for `bettiMap` are themselves unproven at this pin
   (PullbackCohomology docstring), so a naturality-in-`X` package would overreach;
   state the square per map, as data permits.
4. **Coefficients:** ℚ only. The `bettiC`/ℂ-coefficient analogue is a mechanical
   rerun (the route never uses anything ℚ-specific except injectivity of the
   coefficient module over itself, which ℂ also satisfies); not priced, not needed
   by F3's A2.

---

## 3. Pin inventory (grep receipts; paths relative to `Mathlib/`)

### 3.1 Present — the load-bearing surprises

| Item | Receipt |
|---|---|
| `StronglyLocallyContractibleSpace` (class: contractible neighborhood basis), `LocallyContractibleSpace` (classical, def) | `Topology/Homotopy/LocallyContractible.lean:98, :83` |
| `.of_bases`, `contractible_subset_basis`, `IsOpenEmbedding.stronglyLocallyContractibleSpace`, `IsOpen.stronglyLocallyContractibleSpace`, products, SLC ⇒ `LocPathConnectedSpace` (priority-100 instance), SLC ⇒ classical LC | same file `:107, :120, :134, :142, :151, :125, :173` |
| `ContractibleSpace` + `Homeomorph.contractibleSpace(_iff)` + `hequiv_unit` | `Topology/Homotopy/Contractible.lean:49, :87, :91, :52` |
| `Convex.contractibleSpace`, `StarConvex.contractibleSpace` | `Analysis/Convex/Contractible.lean:34, :25` |
| `contractibleSpace_ball` (balls in real normed spaces) | `Analysis/Normed/Module/Connected.lean:139` |
| `TopCat.Sheaf.exact_iff_stalkFunctor_map_exact` (exactness of sheaf short complexes detected on stalks; concrete abelian value cat) | `Topology/Sheaves/Abelian.lean:102` (2026, Nugent) |
| `TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso` (stalk of the site-level `toSheafify` unit is an iso, any C-valued presheaf on `Opens X`) | `Topology/Sheaves/Sheafify.lean:137` |
| `TopCat.Presheaf.IsFlasque` + `epi_of_shortExact` (flasque kernel ⇒ sections surject in a SES) + `of_shortExact_of_isFlasque₁₂` (2-out-of-3) + flasque skyscrapers | `Topology/Sheaves/Flasque.lean:48, :112, :180, :195, :215` (2026, Nugent) |
| MV long exact sequence for `Sheaf.H` over any `MayerVietorisSquare` (`toBiprod`/`fromBiprod`/`δ`/`sequence_exact`) | `CategoryTheory/Sites/SheafCohomology/MayerVietoris.lean:43–150` |
| `Opens.mayerVietorisSquare U V` (the two-opens square on `Opens.grothendieckTopology`) | `Topology/Sheaves/MayerVietoris.lean:59` |
| `Sheaf.H`, `Sheaf.H'`, `cohomologyPresheaf` (per-object cohomology), `functorH`, `equiv₀`, `Subsingleton (H F (n+1))` for injective `F` | `CategoryTheory/Sites/SheafCohomology/Basic.lean:59, :87, :81, :155, :105, :97` |
| Ext LES, both variances, with exactness (`covariantSequence_exact`, `contravariantSequence_exact`) | `Algebra/Homology/DerivedCategory/Ext/ExactSequences.lean:134, :266` |
| `TopCat.Sheaf` is DEFINITIONALLY `Sheaf (Opens.grothendieckTopology X) C`; `TopCat.Presheaf` is `(Opens X)ᵒᵖ ⥤ C` | `Topology/Sheaves/Sheaf.lean:108`, `Presheaf.lean:45` — all `Topology/Sheaves` tools compose with the house site-spelling carriers with zero glue (probe 3) |
| Singular H₀: `singularHomology₀Iso` (H₀ ≅ coproduct over `ZerothHomotopy`, i.e. path components), `singularHomology₀ε` | `AlgebraicTopology/SingularHomology/HomologyZero.lean:36, :42` |
| Totally-disconnected chain iso + `alternatingConst` full API (incl. `alternatingConst_exactAt`, `alternatingConstHomologyZero`) | `AlgebraicTopology/SingularHomology/Basic.lean:109–142`, `Algebra/Homology/AlternatingConst.lean` |
| `ChartedSpace.locPathConnectedSpace`, `ChartedSpace.locallyConnectedSpace` | `Geometry/Manifold/ChartedSpace.lean:268, :255` |
| Paracompact: pseudo-e-metric ⇒ paracompact; σ-compact + locally compact + T2 ⇒ paracompact; `Manifold.metrizableSpace` (ℝ-model, `[SigmaCompactSpace M] [T2Space M]`) | `Topology/EMetricSpace/Paracompact.lean:42`, `Topology/Compactness/Paracompact.lean:287`, `Geometry/Manifold/Metrizable.lean:27` |
| `ShortComplex.ab_exact_iff` (+ `_ker_le_range`, `_range_eq_ker`) — elementwise exactness in Ab | `Algebra/Homology/ShortComplex/Ab.lean:109, :134, :136` |
| `LocallyConnectedSpace` + `isOpen_connectedComponent` | `Topology/Connected/LocallyConnected.lean:35, :77` |

### 3.2 Absent — the walls, with patterns tried

| Item | Receipt of absence |
|---|---|
| Excision for singular homology | patterns `excision\|Excision` — zero hits tree-wide; `barycentric` hits are affine-geometry only; `smallSimplices\|small simplices` — zero hits |
| Mayer–Vietoris for singular homology | `Mayer\|mayer` hits are sheaf-side only (receipts above); zero hits in `AlgebraicTopology/SingularHomology/` |
| Universal coefficients | `universalCoefficient\|UniversalCoefficient\|\buct\b` — zero hits |
| Čech cohomology wired to `Sheaf.H` | `Sites/SheafCohomology/Cech.lean` (2026, Riou) defines `cechComplexFunctor` ONLY; no lemma takes its cohomology or compares to `Sheaf.H` (`cech.*H\|H.*cech` inside the directory — no matches beyond the file itself) |
| Flasque ⇒ acyclic; injective ⇒ flasque; Godement resolution | `IsFlasque` referenced in exactly one file (its own — grep `IsFlasque`, 1 file); `Godement\|godement` — zero hits |
| Soft / fine sheaves | `soft` (case-insensitive) under `Topology/**` and `CategoryTheory/**` — zero hits; `Flabby\|flabby` — zero hits |
| Sections of the constant sheaf on `Opens X` as locally constant functions | `LocallyConstant` under `Topology/Sheaves/**` and `CategoryTheory/Sites/**` — zero hits (the condensed-math identification in `Condensed/Discrete/LocallyConstant.lean` is `CompHausLike`-specific, unusable here) |
| Grothendieck / hypercohomology spectral sequence | `Grothendieck` inside `Algebra/Homology/SpectralSequence/` and `SpectralObject/` — zero hits (abstract page machinery exists, nothing specialized) |
| Good covers / nerve theorem | `good cover\|GoodCover\|nerve theorem` — zero hits; `nerve` under `Topology/**` — zero hits |
| Sheaf-vs-singular content anywhere | `singular` under `Topology/**`, `CategoryTheory/**` — false positives only (nonsingular matrices, "singular simplicial set" naming) |
| SLC instances for normed spaces / manifolds | the LocallyContractible file's own TODO (`:40`: "Add examples: convex sets, real vector spaces, star-shaped sets"); no `StronglyLocallyContractibleSpace` instance outside the file |
| T2 for charted spaces from structure | every `Geometry/Manifold` consumer ASSUMES `[T2Space M]`; correctly so — non-separated schemes give non-Hausdorff point-spaces, so any T2/paracompactness input for `SPoints` is a genuine hypothesis at scheme scope |

### 3.3 Reading of the inventory

The pin's 2024–2026 layers (Riou's `Sheaf.H` + Ext LES + MV; Nugent's flasque and
stalk-exactness files; the `LocallyContractibleSpace` file) look like the early
floors of an upstream sheaf-cohomology program converging on exactly this theorem.
Two consequences: (i) the route below deliberately builds ONLY things that are
plausibly upstreamable (SLC instances, injective-implies-flasque, acyclic-resolution
descent) or house-specific (the point-space instantiations); (ii) any Mathlib bump
should trigger a cheap re-run of §3's greps — the walls may fall upstream (§9 K5).

---

## 4. Routes evaluated (mission question 2)

**(a) Soft/fine sheaves via partitions of unity — REJECTED as stated, absorbed in
refined form.** Soft-sheaf theory does not exist at the pin, and genuine partitions
of unity (continuous, subordinate) are not what the singular cochain sheaves need:
the classical fineness of singular cochains uses SET-indicator partitions (no
continuity — a cochain is an arbitrary function on simplices, so multiplying by
"first vertex lies in `A`" is a presheaf endomorphism; Warner Ch. 5). What survives
of route (a) is exactly this set-partition fineness argument, as stage S5 of the
recommended route. The smooth partitions of unity in the pin (`[T2Space M]`
`[SigmaCompactSpace M]`, ℝ-models, `C^∞`) are irrelevant here — and would be
unusable anyway on our `ω`-manifolds.

**(b) Čech-derived comparison on a good cover — REJECTED.** Three independent
deaths: no Čech-vs-`Sheaf.H` comparison (only the bare complex functor); no good
covers (and producing them on our charts means geodesic convexity or triangulation
— months); and the singular side of a cover-induction needs singular MV/excision,
absent. Price to build all three: strictly dominates every alternative.

**(c) Singular-cochains-as-sheaf-resolution (Godement/Warner) — RECOMMENDED.**
Sheafify the singular cochain presheaf complex; local contractibility (from the
manifold flag, via SLC) makes the augmentation from the constant sheaf a stalkwise
resolution; Γ-acyclicity of the sheafified cochain sheaves (fineness via
set-partitions, on paracompact spaces) plus an abstract "acyclic resolution computes
`Sheaf.H`" descent finishes. Every lower floor is present at the pin (§3.1); the two
upper floors (acyclicity, presheaf-vs-sheaf global sections) are the classical
content and are priced in §6. This is the only route all of whose missing pieces
are build-sized rather than research-sized.

**(d) Pin-native shortcut — NONE EXISTS.** §3.2 last rows: there is no
sheaf-vs-singular content of any kind in the pin to shortcut through. The MV tool
gives the sheaf side a computation ladder (degree-by-degree on specific spaces) but
with no singular MV there is nothing to compare the ladder against, degree by
degree, beyond 0.

**Sub-route decision inside (c) — how acyclicity is proven.** Two candidates:
flasque theory (injective ⇒ flasque ⇒ acyclic — the natural continuation of the
pin's own Flasque.lean) versus fineness. The sheafified singular cochain sheaves are
NOT flasque in general, so flasque theory alone cannot close S5; but the
injective-implies-flasque + flasque-acyclicity package (S4-adjacent) is still the
cheapest engine for the descent stage's induction anchor and is independently
valuable (de Rham side, future). The memo prices fineness as the S5 mechanism and
flags the flasque package as an S4 implementation option (§6, brief S4).

---

## 5. What the manifold flag buys formally (mission question 3)

The flag (`isManifold_sPointsSmooth`) provides, for smooth `sX` of relative
dimension `d`: a charted-space structure (as data, not an instance) whose charts are
`OpenPartialHomeomorph (SPoints sX) (Fin d → ℂ)`, every point in some chart source.
The comparison route consumes ONLY the charted-space layer, not the `ω`-atlas: what
it needs is a contractible neighborhood basis, i.e. `StronglyLocallyContractibleSpace`.

The chain, each link on the pin (receipts §3.1):

1. `Fin d → ℂ` is a real normed space; balls are convex, hence contractible
   (`contractibleSpace_ball`); `nhds_basis_ball` + `of_bases` give SLC for the model.
   **Probe 2 PROVED this seed** (two lines; `slcOfNormed` below, GREEN) — the pin's
   own TODO note (§3.2 last-but-one row) says this instance is wanted upstream.
2. Chart transport: through a chart, ball preimages form a neighborhood basis of
   contractible sets (`Homeomorph.contractibleSpace` along the chart's
   source-target homeomorphism; `contractible_subset_basis` organizes the shrink).
   This is the same proof shape as the pin's `IsOpenEmbedding.stronglyLocallyContractibleSpace`
   and Mathlib's `ChartedSpace.locPathConnectedSpace`; it is glue, not mathematics.
3. Conclusion shape (elaborates, probe 2): `StronglyLocallyContractibleSpace (SPoints sX)`,
   and via `affineSPointsHomeomorph`, the same for `CPoints A` of a smooth affine `A`.
   SLC then gives `LocPathConnectedSpace` free (priority-100 instance) — which the
   degree-0 rung needs — and the classical `LocallyContractibleSpace` free.

What the flag does NOT buy: Hausdorffness (a non-separated `X` has a non-Hausdorff
point-space; §3.2), hence not paracompactness. At affine finite-type scope,
paracompactness is instead discharged by metrizability (evaluation at generators
embeds `CPoints A` into `ℂ^N`; stage S7), which needs no separatedness input. At
scheme scope, `[T2Space]`/`[ParacompactSpace]` remain hypotheses until a
separatedness-implies-T2 lemma for `SPoints` is built (out of scope here; noted in
the risk register).

---

## 6. Staging, unit costs, builder briefs (mission questions 2, 4, 5)

Units are Fable builder runs. Stages S1–S2 and D0 are independently launchable;
S3→S4→S5→S6→S7 is the critical chain. **Nothing below is started by this memo.**

| Stage | Content | Units | Variance |
|---|---|---|---|
| **P4.S1** | The SLC flag: `slcOfNormed` (probe-proven) + chart transport ⇒ `StronglyLocallyContractibleSpace (SPoints sX)` (smooth `sX`), corollary for `CPoints A` smooth affine, `LocPathConnectedSpace` corollaries | 1–2 | LOW-MED |
| **P4.S2** | Contractible-space singular cohomology pack: `H^n(S^•(U)) = 0` for `n > 0`, `≅ ℚ` at `0`, `U` contractible — via `hequiv_unit` + chain homotopy invariance + `dualFunctor.mapHomotopy` (the house `SingularCohomology` idiom) + dual of `alternatingConst` computed directly. No universal coefficients needed. | 2–4 | MED |
| **P4.D0** | Degree-0 comparison (independent branch): `Γ(⊤, ℚ_const-sheaf) ≅ LocallyConstant X ℚ` (in-house; via stalk tools or `LocalPredicate`) + `LocallyConstant X ℚ ≃ (ZerothHomotopy X → ℚ)` for locally path-connected `X` + dual of `singularHomology₀Iso` + `H^0(dual) ≅ dual(H_0)` (left-exactness, degreewise) ⇒ the degree-0 case of Shape A as a THEOREM for `LocPathConnectedSpace` spaces, instantiated on the point-spaces after S1 | 4–7 | MED |
| **P4.S3** | The resolution: singular cochain presheaf complex on `Opens X` (restrict the house `singularCochainFunctor` along subspace inclusions), termwise `presheafToSheaf`, augmentation `ℚ_const → 𝒮^0` (ULift sandwich to match `bettiSheafQ`'s coefficients); stalkwise exactness of the augmented complex via `stalkFunctor_map_unit_toSheafify_isIso` + `exact_iff_stalkFunctor_map_exact` + `ab_exact_iff` germ-elementwise, killing cocycles inside interiors of SLC-basis neighborhoods (S1) with S2's vanishing | 3–6 | MED-HIGH |
| **P4.S4** | Acyclic-resolution descent (generic, reusable): for a bounded-below complex `K` of Γ-acyclic abelian sheaves with stalk-exact augmentation `F[0] → K`, a constructed edge `H^n(Γ(K)) →+ Sheaf.H F n`, bijective. Ext LES + `Subsingleton (H F (n+1))` for injectives as anchor + truncation induction (Hyper's `ιBrutalTruncGE` idioms as starter); optionally build injective-implies-flasque + flasque-acyclicity here as the induction engine (Flasque.lean supplies both stepping stones) | 4–7 | HIGH |
| **P4.S5** | Γ-acyclicity of the `𝒮^k` at paracompact scope: fineness via set-indicator partitions (first-vertex trick — presheaf endomorphisms, no continuity), locally finite refinements from `[ParacompactSpace]`, finite-sum-per-cover-element organization, fine ⇒ acyclic | 6–12 | HIGH |
| **P4.S6** | Presheaf-vs-sheaf global sections: `H^n(S^•(X)) ≅ H^n(Γ(𝒮^•))` on paracompact `X` (the locally-zero-cochains subcomplex is cohomologically trivial — Warner Ch. 5 lemma cluster) | 3–6 | HIGH |
| **P4.S7** | Assembly + scope discharge: metrizability of `CPoints A` for finitely generated `A` (generator-evaluation embedding into `ℂ^N`; `EMetric.instParacompactSpace` + T2 free) ⇒ the full comparison proven at smooth-affine-finite-type scope; scheme scope shipped with `[T2Space] [ParacompactSpace]` hypotheses; Shape C proven, Shape A retired | 2–3 | MED |

**Totals: critical chain S1+S2+S3+S4+S5+S6+S7 ≈ 21–40. With D0: 25–47. Honest
milestones: S1 alone (1–2); S1+S2+D0 = degree-0 comparison proven (7–13); S1–S4 =
"the sheaf side is computed by the sheafified singular complex" (10–19); full
retirement 21–40.** The statement memo's P4 row should be re-priced accordingly
(6–12 → 21–40 full, with the fundable sub-rungs named).

**Cut order (cut from the bottom): S6 → S5 (fall back to the S4-level milestone
claim) → S7's scheme scope (fall back to affine-only) → D0 → S4 → S3 → S2. S1 is
cut last: cheapest, feeds everything, independently valuable.**

### Builder brief skeletons (for the eventual campaign; one paragraph each)

- **S1 brief.** New file `HodgePilot/LocallyContractibleFlag.lean` (do NOT extend
  ChartsGlue in place). Starter: probe 2 verbatim (`slcOfNormed`). Joint: the chart
  transport — mimic `IsOpenEmbedding.stronglyLocallyContractibleSpace`'s proof with
  `glueChart`/`probeOPH` (ChartsGlue) supplying the open embedding
  `probe` (its `isOpenEmbedding_probeChart`) and the affine stage's chart
  homeomorphism; alternative: prove the generic
  `ChartedSpace.stronglyLocallyContractibleSpace [SLC H]` against the pin's
  `ChartedSpace` API (upstreamable; mimic `ChartedSpace.locPathConnectedSpace`,
  `Geometry/Manifold/ChartedSpace.lean:268`). Receipts required: instance/theorem for
  `SPoints sX` (smooth, rel dim `d`) and `CPoints A`; NO claim beyond topology
  ("strongly locally contractible", "locally path-connected"); import
  `Mathlib.Topology.Homotopy.LocallyContractible` explicitly (gotcha P4-G1).
- **S2 brief.** Target `H^n` of the house `singularCochainFunctor` on a
  `ContractibleSpace`: transport along `hequiv_unit` using
  `H.singularChainComplexFunctorObjMap` + `dualFunctor.mapHomotopy` (both already
  used in the house module), then compute the dual of
  `singularChainComplexFunctorIsoOfTotallyDisconnectedSpace`'s alternating-const
  complex directly. Joint: homotopy-equivalence-to-quasi-iso bookkeeping in
  `CochainComplex (ModuleCat ℚ) ℕ`.
- **S3–S6 briefs** are written AFTER S1–S2 land (their exact shapes depend on S1/S2
  APIs); the joints named per stage above are the in-run probe targets. S4's brief
  must include the kill criterion K1 verbatim (§9).

---

## 7. Probe receipts (all `lake env lean` at the pin, 2026-07-10, scratchpad prefix `p4recon_`)

| Probe | File | Contents | Result |
|---|---|---|---|
| **1 — statement shapes** | `p4recon_probe1_shape.lean` | Shapes A–D elaborate; `analyticSpace A = anTop A` by `rfl` | **GREEN** (first try) |
| **2 — the SLC seed** | `p4recon_probe2_slc.lean` | `slcOfNormed : StronglyLocallyContractibleSpace E` PROVEN for any real normed space (2 lines: `of_bases` + `nhds_basis_ball` + `contractibleSpace_ball`); instantiated at `Fin d → ℂ`; `StronglyLocallyContractibleSpace (SPoints sX)` elaborates as a Prop against ChartsGlue | **GREEN** (2nd try: needed explicit `import Mathlib.Topology.Homotopy.LocallyContractible` — gotcha P4-G1; one unused-binder lint) |
| **3 — pin tool instantiation** | `p4recon_probe3_tools.lean` | MV LES `sequence_exact` at `bettiSheafQ X` over `Opens.mayerVietorisSquare U V`; `stalkFunctor_map_unit_toSheafify_isIso` at an `AddCommGrpCat.{0}`-valued presheaf on `Opens X`; `exact_iff_stalkFunctor_map_exact` at a short complex of `TopCat.Sheaf AddCommGrpCat.{0}` | **GREEN** (first try; all instances synthesized) |

Deliberately NOT probed: the S4 edge-map construction (its derived-category joint is
the stage's own in-run probe, kill criterion K1); the S5 partition endomorphisms
(shape depends on S3's presheaf spelling).

---

## 8. Entitled-claims ladder (verbatim ceilings per rung)

0. **After this memo:** "the retirement campaign for the named Prop
   `SingularSheafComparison` is designed and priced; nothing is proven; the two
   carriers remain unidentified in every degree." (This memo's own ceiling.)
1. **After S1:** "the analytic point-space of a smooth ℂ-scheme of relative
   dimension d is strongly locally contractible, hence locally path-connected."
   (A topological statement about the point-space; NO mention of cohomology of any
   kind in the same breath; the two-carriers rule untouched.)
2. **After S2:** "the singular cohomology of a contractible space, with rational
   coefficients, is computed (ℚ in degree 0, zero above)." (Genuine singular
   objects only; no sheaf wording.)
3. **After D0 (+S1):** "in degree 0, the sheaf cohomology of the constant ℚ-sheaf
   and the singular cohomology of the point-space are identified by a constructed
   equivalence." (Degree 0 ONLY, stated with the degree in the same sentence,
   always; the named Prop P4 remains open in all degrees ≥ 1 and its docstring
   wording changes only per §10.)
4. **After S3+S4:** "the sheaf cohomology of the constant ℚ-sheaf on [scope] is
   computed by the global sections of the sheafified singular cochain complex."
   (NO identification with singular cohomology may be stated or implied at this
   rung — the sheafified complex's global sections are not singular cochains; this
   is the rung most exposed to accidental overclaim, flag it in every artifact.)
5. **After S5+S6+S7 (full retirement, affine finite-type smooth scope):** "the
   named Prop `SingularSheafComparison` is a theorem at [scope]: the constructed
   map from singular cohomology to the sheaf cohomology of the constant sheaf is
   bijective in every degree." (Scheme scope only with its `[T2Space]`
   `[ParacompactSpace]` hypotheses named in the same sentence.)

FORBIDDEN at every rung: presenting any rung below 5 as a comparison; the word
"Betti" without its gloss; "singular" for the sheaf-side carrier or for the
sheafified cochain sheaves' cohomology; any de Rham wording (this campaign touches
P4 only — P1/P2/P5 are untouched by everything here).

---

## 9. Risk register, kill criteria, cut order

- **R1 (S4 derived-category friction) — kill criterion K1:** if the edge map
  `H^n(Γ(K)) → Ext^n` and its bijectivity-for-acyclic-`K` cannot be assembled from
  the pin's Ext API within ~3 units of in-run probing, HALT S4 and re-price; check
  upstream first (K5). This is the single highest-leverage unknown: everything
  after S3 routes through it.
- **R2 (S5 locally-finite sums) — kill criterion K2:** infinite sums of sheaf
  endomorphisms do not exist as such; the fineness argument must be organized as
  finite-sum identities per element of a locally-finite-refined cover, glued by
  sheaf-hom locality. If that reorganization fails structurally (not just slowly),
  fall back to the rung-4 milestone and stop the campaign there.
- **R3 (paracompactness discharge):** if the generator-evaluation embedding of
  `CPoints A` hits an induced-topology mismatch, ship S7 with `[MetrizableSpace]`
  hypotheses and hand the discharge to the wall-1 owners as a separate item.
- **R4 (claim drift at rung 4):** the "computed by the sheafified complex"
  milestone will be TEMPTING to describe as the comparison; the ladder sentence is
  mandatory verbatim in every docstring/report at that rung.
- **R5 (sibling collisions):** this campaign touches none of the in-flight files
  (CartierClass, HodgePredicate, PolydiscPoincare); S1 creates a NEW file rather
  than extending ChartsGlue; S3+ consume Betti/SingularCohomology/Hyper read-only.
- **K5 (upstream watch):** `Sites/SheafCohomology/Cech.lean`, `Flasque.lean`,
  `Abelian.lean`, and `LocallyContractible.lean` are all dated 2024–2026 and look
  like an upstream program converging on this exact theorem. At every Mathlib bump,
  re-run §3.2's greps BEFORE launching S4/S5/S6; any of the three walls falling
  upstream re-prices the campaign dramatically downward. Conversely, S1's
  `slcOfNormed` and a generic `ChartedSpace` SLC transport are candidates to
  upstream from the house.

---

## 10. Retirement feedback into F3 (mission question 6)

Per the statement memo §3 (file contents) and §5 A2:

- **§3 item 9 (the claim-discipline docstring, two-carriers paragraph):** after full
  retirement (rung 5) the sentence "they coincide only classically, and the
  statement identifying them (`SingularSheafComparison`) is a future, currently
  unproven theorem" shortens to "identified by theorem [name] at [scope]"; the
  two-carriers naming rule itself STAYS (the two objects remain distinct
  constructions; only their relation changes status).
- **§3 item 8 / §4 table:** P4 moves out of the named-unproved-Props block; keep a
  commentary re-export marked proven-at-scope (P5-style), with the scheme-scope
  hypotheses named if only affine scope lands.
- **§5 A2:** the attack becomes DEFENSIBLE-by-theorem at the proven scope. At
  degree-0-only (rung 3), A2's response gains one sentence citing the proven
  degree-0 case as evidence of the identification being mechanically on rails — and
  nothing else changes; the Prop stays, the docstring's "future unproven theorem"
  stays.
- **Post-retirement option (belongs to the F3 owner, NOT this campaign):** restate
  the F3 predicate on the genuine singular carrier by transporting along the proven
  equivalence. That is a deliberate, separate decision — the comparison memo §9
  explicitly reserved carrier choice to the comparison campaign, and this memo's
  recommendation is to ship the equivalence and leave the F3 carrier untouched
  until the audit (statement memo §6) weighs in.
- **Betti.lean / SingularCohomology.lean docstrings:** each carries a
  "no agreement is asserted" paragraph; at rung 5 both gain the theorem citation;
  at rungs below 5 they change NOT AT ALL.

---

## 11. New gotchas for the ledger

- **P4-G1 (SLC import):** `StronglyLocallyContractibleSpace` lives in
  `Mathlib.Topology.Homotopy.LocallyContractible`, which is NOT in the import
  closure of ChartsGlue (nor of `import Mathlib` files' transitive re-users —
  scratch files importing only HodgePilot modules must add it explicitly). Probe 2
  failed once on exactly this.
- **P4-G2 (the pin has no SLC instances):** the class ships bare (its own TODO
  admits it); `slcOfNormed` (probe 2) is the two-line fix and an upstream candidate.
- **P4-G3 (spelling bridge is free):** `TopCat.Sheaf C X` is definitionally
  `Sheaf (Opens.grothendieckTopology X) C` (`Topology/Sheaves/Sheaf.lean:108`), so
  Nugent's flasque/stalk-exactness tools and Riou's MV tools all take the house
  carriers directly — probe 3 confirms with zero glue lemmas.
- **P4-G4 (one-sided MV):** the pin's MV LES is a sheaf-side-only tool; with
  singular MV absent, any degree-induction comparison plan silently becomes
  one-legged — reject such plans on sight.
- **P4-G5 (Čech is a decoy at this pin):** `Sites/SheafCohomology/Cech.lean` is the
  complex functor only; citing it as "Čech cohomology exists" would be wrong in
  both directions (no cohomology taken, no comparison stated).
- **P4-G6 (universe pin):** the comparison lives at universe 0 (forced by the
  singular side's `ModuleCat.{0} ℚ` coefficients); `bettiQ` specializes cleanly
  (probe 1), but any future carrier at `u > 0` needs a ULift story first.

---

## 12. Decision

**Adopt route (c). Do not launch the critical chain now. Launchable when units are
spare, in order of value density: P4.S1 (1–2 units, starter = probe 2 verbatim),
then P4.S2 (2–4), then P4.D0 (4–7) for the first proven degree of the comparison.
Gate S3+ on an explicit re-run of §3.2's absence greps at the then-current pin
(K5) and on the S4 in-run probe (K1). Re-price the statement memo's P4 row from
"guess 6–12" to "21–40 full retirement; 1–2 / 7–13 / 10–19 fundable sub-rungs."**
The honest verdict is §0's: the pin has quietly built most of the lower floors of
this comparison, the manifold flag supplies exactly the local input the classical
theorem consumes, and what remains is the classical paracompactness content at a
build-sized but not small price — and until every stage of §6 lands, no sentence
anywhere in the program says the two carriers agree.
