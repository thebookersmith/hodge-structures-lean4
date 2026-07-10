# Design memo — RESOLUTION ASSEMBLY: from the Poincaré lemma to `H^n(X_an, ℂ) ≅ ℍ^n(X_an, Ω^•_an)` (wall-map objective 4, last unpriced piece)

*2026-07-08 (night). Recon agent (memo-only; no module shipped, no repo files touched).
Pin: hodge_pilot Mathlib (manifest fabf563a, Lean v4.31.0). Every load-bearing pin claim
below is grep-verified in `.lake/packages/mathlib`; the three decisive uncertainties are
ELABORATION-VERIFIED via scratch compiles under `lake env lean` (§4 — ALL THREE GREEN,
zero sorries, zero warnings, zero errors). This memo prices the resolution-assembly step
of the smooth-affine Betti–de Rham comparison (unified_wall_map.md objective 4): given
`O_an`/`Ω^p_an` (stage 1, landed tonight as `HodgePilot/HolomorphicSheaf.lean`) and the
holomorphic Poincaré lemma (n = 1 landed; SCV campaign priced 6–9 in
wall1_poincare_design_memo.md), what does it cost to conclude that the constant sheaf is
resolved by the analytic de Rham complex and hence
`H^n(X_an, ℂ) ≅ ℍ^n(X_an, Ω^•_an)`?*

---

## 0. Executive verdict (with unit costs)

**The resolution-assembly step is CHEAP: ≈ 2.5–4 Fable units from tonight's position to
the complete one-variable flag** — for every open `U ⊆ ℂ`, sheaf cohomology
`H^n(U, ℂ)` (our `bettiC`) is computed by the holomorphic de Rham complex,
`H^n(U, ℂ) ≃+ ℍ^n(U, Ω^•_an)`, compatibly with the whole `Hyper.lean` API (filtration,
functoriality). The machinery is space-generic and transfers verbatim to `X_an` when the
charts and SCV campaigns land. Three findings drive the price:

1. **The derived-category-native route ELIMINATES soft/fine/acyclic resolutions
   entirely.** In our Ext-based setting (`Sheaf.H` = Ext from the constant sheaf;
   `hyperH` = shifted Homs in the derived category), a quasi-isomorphism
   `ℂ_const[0] ⟶ Ω^•_an` *directly* induces `H^n(X_an, ℂ) ≃+ ℍ^n(X_an, Ω^•_an)`:
   `DerivedCategory.Q` inverts quasi-isos *as an instance* at this pin, and
   **quasi-iso invariance of `hyperH` is a compiled 20-line receipt tonight
   (probe RA-1)** with forward map literally `hyperHMap`. The classical Čech/soft-sheaf
   staging of "a resolution computes cohomology" is confirmed a red herring for this
   step (§3.1); soft/fine/Godement machinery is genuinely absent at the pin (§2
   absence receipts) *and not needed*.

2. **The dominant expected cost — "stalk-exactness ⟹ quasi-iso" — collapses, because
   the pin contains Riou's 2025–2026 points-of-sites machinery, previously unindexed
   by every memo of this program.** `Mathlib/CategoryTheory/Sites/Point/` +
   `Mathlib/Topology/Sheaves/Points.lean` provide: stalk functors on sheaf categories
   as exact left adjoints (finite limits AND finite colimits preserved — instances),
   sheafification-preserves-stalks, and a *conservative family of points* for the site
   of any topological space (`HasEnoughPoints` instance). On these,
   **"a morphism of complexes of abelian sheaves that is a stalkwise quasi-iso is a
   quasi-iso" is a compiled ~30-line receipt tonight (probe RA-2)**. This is the
   sharpest possible Scotty-rule outcome: the ingredient existed but was unindexed,
   and the project's estimate compresses accordingly.

3. **Bonus reversal: comparison-memo R2 / Betti gotcha G11 ("`TopCat.Sheaf.pullback`
   lacks PreservesFiniteLimits AND Additive at pin — confirmed absent") is WRONG at
   the pin and is hereby retired in the opposite direction.** Probe RA-3 compiles
   `PreservesFiniteLimits`, `PreservesColimits`, and `Additive` for
   `TopCat.Sheaf.pullback AddCommGrpCat f` from existing pin instances (the earlier
   probe evidently died on an instance-synthesis HEARTBEAT TIMEOUT, which `inferInstance`
   still hits; the explicit `apply` route compiles fast — gotcha G-RA3). Consequence:
   Betti functoriality (S1 stretch) is un-blocked, and the affine-side junction map is
   constructible (§3.3).

**Cost table (units are Fable builder runs):**

| Step | Units | Variance | Gated on |
|---|---|---|---|
| RA1 stalk-detection module | 1–1.5 | LOW (core compiled) | nothing |
| RA2 sheaf-complex packaging on opens of ℂⁿ (= Poincaré memo W2 items 3–4 if not already landed) | 1–1.5 | MEDIUM | HolomorphicSheaf.lean (landed) |
| RA3 n=1 stalkwise resolution (consume W3) | 1–1.5 | LOW-MEDIUM | W3 core (landed) |
| RA4 assembly: `H^n(U,ℂ) ≃+ ℍ^n(U,Ω^•_an)`, opens of ℂ | 0.5–1 | LOW (two compiled probes + Hyper.lean) | RA1–RA3 |
| **n=1 flag total from tonight** | **≈ 2.5–4** (RA2 may already be paid inside W2's 1.5–2) | | |
| `X_an` upgrade of RA3–RA4 | ≈ 1 (machinery is space-generic) | LOW | charts (5.5–7.5), SCV (6–9), **and the NEW gap below** |
| **NEW NAMED GAP: `Ω^p_an` as a sheaf complex ON `X_an`** (chartwise forms; the pin's 2025 forms layer is model-space-only and the charts memo does not price forms) | est. 2–3, own mini-recon at charts-S2 time | MEDIUM-HIGH | charts S1–S2 |
| RA5 (optional) affine junction: constructed map `ℍ^n_dR(X) → H^n(X_an, ℂ)` | 3.5–5 | HIGH on the forms leg | S4(iii) ℍ_dR (in flight) + RA4 + wedge hand-roll |

**Honesty boundary, stated precisely.** RA4 delivers a genuine THEOREM-level
isomorphism (`H^n(U,ℂ) ≅ ℍ^n(U, Ω^•_an)`), not a comparison dodge — but it is the
*resolution* step only. The distance from RA4+RA5 to the affine comparison THEOREM
`H^n_dR(B) ≅ H^n(X_an, ℂ)` is: (i) iso-ness of the junction map — classically Cartan B
on Stein spaces plus Grothendieck's 1963 argument — which is **Cartan-B-grade SCV, NOT
unit-costable at this pin and NOT covered by the 6–9-unit SCV campaign** (that campaign
buys the Poincaré lemma only); and (ii) `ℍ^n_dR(Spec B) ≅ H^n_dR(B)` on the algebraic
side — Serre vanishing on affines, genuinely absent at the pin (§2). Both walls are
named here so the wall map can carry them explicitly: **objective 4's "~20–30 units"
buys both sides constructed + the resolution isomorphism + the constructed comparison
map with the iso-ness as a named open Prop — it does NOT buy the comparison theorem.**
That is still a spectacular, publishable, maximal-honest position (a constructed
canonical comparison map is precisely what comparison memo §3.2 isolated as the
unavoidable ingredient); but no sentence of any brief may blur the line.

---

## 1. What the step must deliver

Route (a) of the comparison memo, affine slice, decomposes as:

```
H^n(X_an, ℂ)  ≅  ℍ^n(X_an, Ω^•_an)  ←  ℍ^n_dR(X)     [and separately: iso-ness of ←]
   (A: resolution step, THIS MEMO)      (B: junction map, §3.3, priced here)
```

Step A splits into exactly two mechanisms, both now compiled:

- **A-i (formal): quasi-iso ⟹ `ℍ`-iso.** `hyperH Z K n = ShiftedHom (Z[0]) (Q.obj K) n`;
  `Q` inverts quasi-isos (pin instance); postcomposition by the resulting iso is an
  `≃+` whose forward map is `hyperHMap`. Probe RA-1. Combined with the shipped
  `hyperHSingleEquiv` (`Hyper.lean`), `Sheaf.H (ℂ_const) n ≃+ ℍ^n(single ℂ_const) ≃+
  ℍ^n(Ω^•_an)`. No resolution machinery of any kind: `Sheaf.H` is already Ext, i.e.
  already derived — the classical soft/fine apparatus exists to compute derived
  functors from non-derived data, and we have no non-derived data to start from.

- **A-ii (mathematical): the Poincaré lemma ⟹ quasi-iso.** `QuasiIso` in the sheaf
  category is detected on stalks (probe RA-2, via the conservative family of points),
  and at each stalk the required exactness IS the germ-level Poincaré lemma that the
  Poincaré campaign ships (plus locally-constant-kernel in degree 0, plus
  `stalk(ℂ_const) ≅ ℂ`). The stalk complexes are concrete filtered colimits in
  `AddCommGrpCat` with a ready-made germ calculus (`toPresheafFiber_jointly_surjective`,
  `toPresheafFiber_eq_iff'` — §2), so the consumption is an element chase, not category
  theory.

Scope note (load-bearing): tonight's `Ω^p_an` lives on opens of `ℂⁿ` (model space).
So RA1–RA4 are stated for opens of `ℂ` (n = 1 complete: the complex stops at `Ω¹`,
wall1_poincare memo §1) and the machinery is kept generic in the space. The `X_an`
instantiation waits on charts + SCV **+ the chartwise-forms gap named in §0** — that
gap fell between the two existing memos' scopes and is this recon's one new negative.

---

## 2. Survey (receipts; paths relative to `.lake/packages/mathlib/Mathlib/`)

**The points-of-sites layer (Riou, 2025–2026) — the big unindexed find:**
- `CategoryTheory/Sites/Point/Basic.lean` — `GrothendieckTopology.Point` (SGA 4 IV 6.3
  fiber functors), `presheafFiber : (Cᵒᵖ ⥤ A) ⥤ A` (filtered colimit over
  `fiber.Elementsᵒᵖ`), `sheafFiber : Sheaf J A ⥤ A` (`:277`);
  `PreservesFiniteLimits (sheafFiber)` instance under
  `[LocallySmall.{w} C] [HasFiniteLimits A] [AB5OfSize.{w,w} A]` (`:289`);
  germ calculus: `toPresheafFiber_jointly_surjective` (`:208`),
  `toPresheafFiber_eq_iff'` (`:224`) — elements of a fiber are germs with the standard
  filtered-colimit equality test, for any concrete `A` with filtered-colimit-preserving
  forgetful functor.
- `CategoryTheory/Sites/Point/Skyscraper.lean` — `sheafFiber` is a LEFT ADJOINT
  (skyscraper sheaf right adjoint, `:229`), hence preserves all colimits;
  `PreservesFiniteColimits (sheafFiber)` instance (`:288`);
  **`presheafToSheafCompSheafFiberIso : presheafToSheaf J A ⋙ Φ.sheafFiber ≅
  Φ.presheafFiber` (`:274`) — sheafification preserves stalks, at site generality.**
- `CategoryTheory/Sites/Point/Conservative.lean` —
  `IsConservativeFamilyOfPoints` (jointly reflect isos on `Sheaf J (Type w)`), upgraded
  to any concrete `A` (`jointlyReflectIsomorphisms`, needs `[(forget A).ReflectsIsomorphisms]`
  `[PreservesFilteredColimitsOfSize (forget A)]` `[J.HasSheafCompose (forget A)]` — all
  instances for `AddCommGrpCat`), plus joint mono/epi reflection, `W_iff`, and the
  SGA 4 IV 6.5(a) constructor `mk'`; `HasEnoughPoints` class.
- **`Topology/Sheaves/Points.lean` — the TopCat instantiation IS IN THE PIN:**
  `Opens.pointGrothendieckTopology x` (`:37`), the family
  `Opens.pointsGrothendieckTopology X` (`:56`),
  `isConservativeFamilyOfPoints_pointsGrothendieckTopology` (`:61`),
  `instance : HasEnoughPoints (Opens.grothendieckTopology X)` (`:67`). File TODO notes
  classical stalks are *not yet* redefined via `presheafFiber` — two stalk dialects
  coexist (gotcha G-RA7).
- `CategoryTheory/Sites/Point/OfIsCofiltered.lean` — constructor for points from a
  cofiltered `p : N ⥤ C` + the fiber-as-colimit-over-`N` description
  (`isColimitPresheafFiberOfIsCofilteredCocone`, `:185`) — the bridge shape if a
  use-site ever needs `presheafFiber ≅ colim over OpenNhds x` explicitly.
- `CategoryTheory/Sites/Point/Comap.lean` — `Point.comap` along representably-flat
  cover-preserving continuous functors + `sheafFiberComapIso :
  (Φ.comap F hF).sheafFiber ≅ F.sheafPullback A J K ⋙ Φ.sheafFiber` (`:70`) —
  "stalk of pullback = stalk at the image point", at site generality (future tool for
  junction naturality; not needed for RA1–RA4).

**Homological algebra transfer (all in the pin):**
- `Algebra/Homology/DerivedCategory/Basic.lean` — `Q.IsLocalization (quasiIso …)`
  (`:98`); **`instance {f} [QuasiIso f] : IsIso (Q.map f)` (`:103`)**;
  `isIso_Q_map_iff_quasiIso` (`:296`).
- `Algebra/Homology/QuasiIso.lean` — `quasiIso_iff` (`:142`), `quasiIsoAt_iff` (`:67`
  region), `quasiIsoAt_iff_isIso_homologyMap`; functor-transfer section (`:245–287`):
  `quasiIso_map_of_preservesHomology` (instance) and
  `quasiIso_map_iff_of_preservesHomology` (needs per-functor `ReflectsIsomorphisms` —
  our joint version is assembled instead via the `LeftHomologyMapData … := default`
  conjugation trick of `ShortComplex/PreservesHomology.lean:822`, see probe RA-2).
- `Algebra/Homology/ShortComplex/PreservesHomology.lean` —
  **`instance preservesHomologyOfExact [PreservesFiniteLimits F]
  [PreservesFiniteColimits F] : F.PreservesHomology` (`:60`)**; `homologyFunctorIso`
  (`:777`); the `LeftHomologyMapData` maps + `quasiIso_iff` lemmas (`:793–830`).
- `Algebra/Homology/Functor.lean` — `quasiIso_iff_evaluation` (`:110`): quasi-iso of
  complexes of PRESHEAVES is objectwise. **Trap, not tool** (gotcha G-RA8): the
  resolution is NOT an objectwise quasi-iso (an annulus has closed non-exact 1-forms);
  only the sheaf-level statement, detected on stalks, is true.
- `Algebra/Homology/Single.lean` — `mkHomFromSingle` (`:167`, any complex shape,
  including ℤ — builds the augmentation `ℂ_const[0] ⟶ K` from a map into `K.X 0`
  killed by `d`); `CochainComplex.fromSingle₀Equiv` (`:294`, ℕ-indexed);
  `SingleHomology.lean` — `singleObjHomologySelfIso` etc.
- `Algebra/Homology/Embedding/ExtendHomology.lean` — homology of extended complexes
  (`homologyData`, `:268`) — the reindex-to-ℤ step (`Hyper.reindexZ`) does not lose
  homology control.
- `Algebra/Homology/DerivedCategory/Ext/Map.lean` — `Functor.mapExtAddHom` under
  `[F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]` (`:52`) —
  fires against BOTH `sheafFiber` and (now) `TopCat.Sheaf.pullback`.

**Sheaf pullback (the R2 reversal):**
- `Topology/Sheaves/Functors.lean` — `TopCat.Sheaf.pullback A f :=
  (Opens.map f).sheafPullback _ _ _` (`:91`), `pullbackPushforwardAdjunction` (`:103`),
  `instance (pullback A f).IsLeftAdjoint` (`:107`).
- `Topology/Sheaves/SheafCondition/Sites.lean` — `instance : RepresentablyFlat
  (Opens.map f)` (`:179`), `instance : (Opens.map f).IsContinuous …` (`:202`).
- `CategoryTheory/Sites/Pullback.lean` — SmallCategories section:
  `instance [RepresentablyFlat G] : PreservesFiniteLimits (G.sheafPullback A J K)`
  (`:120`), with concrete-category hypotheses all satisfied by `AddCommGrpCat`.
  Synthesis is heartbeat-catastrophic via `inferInstance` (this is what killed the
  Betti agent's probe) but compiles instantly via
  `apply Functor.sheafPullbackConstruction.preservesFiniteLimits` — probe RA-3.
- `Algebra/Category/Grp/AB.lean` — `instance : AB5 (AddCommGrpCat.{u})` (`:61`).
- `CategoryTheory/Adjunction/Additive.lean` — `left_adjoint_additive` (`:42`);
  `CategoryTheory/Preadditive/AdditiveFunctor.lean` —
  `additive_of_preserves_binary_products` (`:228`);
  `Limits/Preserves/Shapes/Zero.lean` — `preservesZeroMorphisms_of_isLeftAdjoint`
  (instance, `:73`).

**Absence receipts (searches run over the whole pin, `.lake/packages/mathlib`):**
- Soft/fine/Godement resolutions: `grep -rl "flasque|Flasque|Godement|soft sheaf|fine
  sheaf"` → exactly ONE file, `Topology/Sheaves/Flasque.lean` (definition `IsFlasque`,
  pushforward stability, SES section-surjectivity `epi_of_shortExact`; `grep
  "acyclic|Sheaf.H"` in that file → 0 hits — **no flasque-acyclicity, no link to
  cohomology**). `grep -rn "acyclic" CategoryTheory/Sites/SheafCohomology/` → 0 hits.
  VERDICT: genuinely absent — AND NOT NEEDED for this step (§3.1).
- Wedge product in the 2025 forms layer: `grep -n "wedge|Wedge"
  Analysis/Calculus/DifferentialForm/*.lean` → 0 hits. Needed only for the junction's
  algebraic→analytic forms map (§3.3); bounded hand-roll.
- Affine/Serre vanishing: `grep -rl "vanishing|Vanishing" AlgebraicGeometry/` → only
  unrelated hits (AffineTransitionLimit, FunctionField, IdealSheaf/*, Properties,
  ProjectiveSpectrum/Topology, StructureSheaf); no `AlgebraicGeometry/Cohomology/`
  directory; `ls AlgebraicGeometry | grep -i "cohom|cech"` → nothing. VERDICT:
  `ℍ^n_dR(Spec B) ≅ H^n_dR(B)` (degeneration on affines) is genuinely absent-gated;
  named, out of scope here.

**Repo-side inputs (verified on disk tonight):**
- `HodgePilot/HolomorphicSheaf.lean` (landed, sibling): `holomorphicSheaf n`,
  `holomorphicSheafOfChartedSpace`, `CommRing` sections, `AnalyticOnNhd` dictionary
  both directions, `constRingHom` (the augmentation!), `holomorphicSheafCommRing`,
  `holomorphicSheafEval`, `AnalyticOnNhd.extDeriv_analytic`,
  `extDeriv_extDeriv_of_analytic`, `exists_primitive_form` — i.e. W1 + W2 layers 1–2 +
  W3 core. **The sheaf-morphism packaging of `d` and the `holomorphicDeRhamComplex`
  (W2 items 3–4) are NOT in the file** — RA2 below covers them.
- `HodgePilot/Hyper.lean`: `hyperH`, `hyperHMap`, `hyperHSingleEquiv` (+ naturality),
  `reindexZ`/`reindexZXIso`/`reindexZ_d_eq`, `brutalTruncGE`/`ιBrutalTruncGE`,
  `hodgeFiltration`, `hyperH_exact₂`, `sheafHyperH*`/`spaceHyperH` (one
  `HasDerivedCategory.standard` instantiation point).
- `HodgePilot/Betti.lean`: `bettiSheafQ/C`, `bettiQ/C`, `toComplexCoeffs`,
  `analyticBettiQ`, `globalSectionsEquiv`.

---

## 3. Routes, evaluated

### 3.1 Derived-category-native (RECOMMENDED) vs classical soft/fine — the collapse

The classical textbook staging ("choose a soft/fine/flasque resolution, prove
acyclicity, compare via Cartan–Eilenberg") answers a question we do not have: how to
compute a derived functor from underived data. Our `Sheaf.H` is *defined* as
`Ext^n(ℤ_const, −)` (Riou) and our `ℍ^n` as `Hom_{D}(ℤ_const[0], K[n])` (Hyper.lean);
both already live in the derived category, where quasi-isomorphic complexes are
isomorphic *by construction of the localization*. So the entire classical apparatus is
replaced by two pin facts: `IsIso (Q.map f)` for `[QuasiIso f]` (instance) and
`Ext.homAddEquiv` (already shipped as `hyperHSingleEquiv`). Probe RA-1 turns this into
an `≃+` whose forward map is `hyperHMap` — so the brutal-truncation filtration and all
functoriality transport with zero further work. **Decision: derived-native. The
soft/fine route is not merely more expensive — it has no role at all in this step.**
(Where the classical machinery WILL someday matter: computing `ℍ^n(X_an, Ω^•_an)` by
GLOBAL sections — Cartan B / Stein theory — which is part of the junction's iso-ness
wall, not of this step. Recorded so nobody re-derives the wrong lesson.)

### 3.2 Stalk detection: conservative points (RECOMMENDED) vs hand-rolled homology-stalk commutation

Pre-survey, the expected cost center was: "sheaf-level homology commutes with stalks"
(needs sheafification-preserves-stalks — feared absent) + "isos detected on stalks"
(pin had it only for single sheaf maps). The points machinery supplies both halves at
instance level, and the `LeftHomologyMapData := default` conjugation trick (lifted from
Mathlib's own `quasiIso_map_iff_of_preservesLeftHomology` proof) avoids even stating a
homology-commutation natural iso: transporting `IsIso` of the homology map across each
exact `sheafFiber` is definitional once the homology data is chosen compatibly. Probe
RA-2 compiles the full statement:

```
theorem quasiIso_of_stalkwise_quasiIso
    {K L : CochainComplex (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) ℤ}
    (f : K ⟶ L)
    (h : ∀ x : ↑X, QuasiIso
      ((((Opens.pointGrothendieckTopology x).sheafFiber).mapHomologicalComplex
        (ComplexShape.up ℤ)).map f)) :
    QuasiIso f
```

The rejected alternative (hand-roll: presheaf homology + sheafify + classical
`TopCat.Presheaf.stalkFunctor` + `isIso_of_stalkFunctor_map_iso` + a bespoke
sheafify-stalk iso) is 3–5 units of colimit plumbing and produces a worse interface.
Named and closed.

### 3.3 The affine-side junction (route-(e) pieces, recomposed)

Comparison memo §3.3 built `α : ℍ^{n}(X_Zar, Ω^•_alg) → ℍ^{n}(X_an, π⁻¹Ω^•_alg)` and
`β` from the constant sheaf, and stalled on `π⁻¹Ω_alg → Ω_an` ("exists only on paper")
plus pullback exactness (then believed absent). Both blockers move tonight:

- **Pullback exactness: retired by probe RA-3** (`PreservesFiniteLimits` +
  `PreservesColimits` + `Additive` for `TopCat.Sheaf.pullback AddCommGrpCat f`, all
  compiled). So `Functor.mapExtAddHom` fires along `π⁻¹`, and with
  `π⁻¹ℤ_const ≅ ℤ_const` (uniqueness of left adjoints: `constantSheafAdj` +
  `pullbackPushforwardAdjunction`, both in pin) the leg
  `ℍ^n(X_Zar, M) → ℍ^n(X_an, π⁻¹M)` is constructible for any complex `M` — this also
  un-blocks the Betti functoriality stretch (S1 item 5) as a free side effect.
- **The forms leg becomes real once `Ω^p_an` exists**: the map is best built
  pushforward-style — a chain map `Ω^•_alg ⟶ π_* Ω^•_an` on `X_Zar`, i.e. for each
  Zariski open, algebraic p-forms to analytic p-forms on its analytic preimage — from
  (i) regular functions are analytic (charts memo: the fderiv-of-polynomial probe was
  probe-killed; `evAlgHom` is the degree-0 germ), (ii) the universal property of our
  *presented* `DR` (generators = tuples, relations = Kähler + alternation — a lift
  through a Finsupp quotient, killer-trick style), and (iii) a hand-rolled
  **wedge of 1-forms** `(ω₁, …, ω_p) ↦ det(ωᵢ(vⱼ))` into
  `E [⋀^Fin p]→L[ℂ] ℂ` (wedge is ABSENT from the pin's forms layer — receipt §2).
  Then the junction composite is
  `ℍ^n_dR(X) → ℍ^n(X_Zar, π_*Ω^•_an) → ℍ^n(X_an, π⁻¹π_*Ω^•_an) → ℍ^n(X_an, Ω^•_an)`
  (hyperHMap ∘ mapExtAddHom-leg ∘ hyperHMap-of-counit), and with RA4's iso inverted:
  **`comp : ℍ^n_dR(X) → H^n(X_an, ℂ)` — the comparison map of the Hodge program,
  CONSTRUCTED** (for smooth affine `X`, on the analytic side of the water). Its
  iso-ness is NOT provable at any priced horizon (Cartan-B wall, §0) and must be
  recorded as the named open Prop that upgrades comparison memo §3.4's
  `BettiDeRhamComparison` from "∃ iso" to "this map is an iso" — a strictly sharper
  honest position. Price: j1 forms chain map 2–3 (HIGH variance: wedge + presented-DR
  lift), j2 pullback-leg packaging 0.5, j3 composite 1–1.5. **Total RA5 ≈ 3.5–5.**
  Gate RA5 on S4(iii) landing and on a mini-probe of the wedge hand-roll.

### 3.4 Scotty-rule ledger (exists-but-unindexed vs genuinely absent)

| Ingredient | Case | Receipt |
|---|---|---|
| `Q` inverts quasi-isos | in pin, instance | DerivedCategory/Basic.lean:103 |
| `hyperH` quasi-iso invariance | now compiled | probe RA-1 |
| stalkwise-detection of quasi-isos | **existed unindexed → now compiled** | Sites/Point/* + Points.lean + probe RA-2 |
| sheafification preserves stalks | in pin (unindexed by all memos) | Skyscraper.lean:274 |
| conservative points for spaces | in pin (2026) | Points.lean:61,67 |
| pullback exactness/additivity | **in pin; prior "confirmed-absent" verdict reversed** | probe RA-3 |
| soft/fine/acyclic machinery | genuinely absent — NOT NEEDED | §2 absence receipts |
| wedge of analytic forms | genuinely absent — bounded hand-roll (junction only) | §2 |
| `Ω^p_an` on charted `X_an` | genuinely absent + previously unpriced | forms file TODO; charts memo prices no forms |
| affine degeneration `ℍ_dR ≅ H_dR(B)` | genuinely absent (Serre vanishing) | §2 |
| Cartan B / Stein vanishing | genuinely absent; NOT unit-costable | (the junction-iso wall) |

---

## 4. Probe receipts (all GREEN, `lake env lean` at the pin, 2026-07-08 night)

Scratch files (shared scratchpad, `ra_` prefix):

| Probe | File | Contents | Result |
|---|---|---|---|
| **RA-1** | `ra_probe_hyperquiso.lean` | `hyperHEquivOfQuasiIso (Z) (f) [QuasiIso f] (n) : hyperH Z K n ≃+ hyperH Z L n` with `toFun = hyperHMap Z f n` (rfl lemma included); the `IsIso (Q.map f)` instance receipt | **GREEN** (2 iterations: beta-reduction `dsimp only`; `CategoryTheory.Functor.map_id` qualification — gotcha G-RA4) |
| **RA-2** | `ra_probe_stalkdetect.lean` | `stalkAt x := (Opens.pointGrothendieckTopology x).sheafFiber`; instance receipts `PreservesFiniteLimits`/`PreservesFiniteColimits`/`PreservesHomology` (all `inferInstance`); `stalkAtAdditive` (one line); **`quasiIso_of_stalkwise_quasiIso`** (statement in §3.2) via conservative family + `LeftHomologyMapData := default` conjugation | **GREEN** (2 iterations: rewrite order of `quasiIso_iff` vs `γ.quasiIso_iff`) |
| **RA-3** | `ra_probe_pullback.lean` | `RepresentablyFlat (Opens.map f)` + `IsContinuous` receipts; `PreservesFiniteLimits (TopCat.Sheaf.pullback AddCommGrpCat f)` via `show`+`apply sheafPullbackConstruction.preservesFiniteLimits`; `PreservesColimits` via the adjunction; `Additive` via `additive_of_preserves_binary_products` | **GREEN** (3 iterations: `open TopologicalSpace`; `inferInstance` heartbeat timeout at 20K AND 1.6M → explicit `apply` route, gotcha G-RA3) |

---

## 5. Staging and builder briefs

All stages: write ONLY the named file; build `lake build HodgePilot.<Name>`; grep the
WHOLE log for `error` and `warning`; scratch axiom-audit every public declaration
(expect the standard three; the derived-category/points machinery is
`Classical.choice`-heavy — fine). Never `rw` with unqualified `Functor.map_id`
(G-RA4); one `HasDerivedCategory.standard` instantiation point per file (Hyper G4);
bump `synthInstance.maxHeartbeats` before fighting any instance failure (G-RA3).

### RA1 — `HodgePilot/StalkDetect.lean` (1–1.5 units, LOW variance)

Starter: `ra_probe_stalkdetect.lean` VERBATIM (compiled tonight), namespace
`HodgePilot.StalkDetect`. Deliverables in cut order (cut from the bottom):
1. `stalkAt x` + exactness/additivity/`PreservesHomology` instance packaging +
   `quasiIso_of_stalkwise_quasiIso` (probe verbatim).
2. Germ-calculus wrappers for `AddCommGrpCat`-valued sheaves on a space: elements of
   `(stalkAt x).obj F` are germs (`toPresheafFiber_jointly_surjective` re-export),
   equality test (`toPresheafFiber_eq_iff'`), naturality of germs along sheaf maps
   (`toPresheafFiber_naturality`).
3. `stalkConstIso : (stalkAt x).obj ((constantSheaf _ _).obj M) ≅ M` — via
   `presheafToSheafCompSheafFiberIso` (constantSheaf = const ⋙ presheafToSheaf) + the
   colimit of a constant diagram over the (connected, filtered) category
   `fiber.Elementsᵒᵖ` (`Limits/Connected.lean` has the constant-cocone tools). This is
   the file's only genuinely new construction; if the connected-colimit plumbing
   fights, FALLBACK: prove only the bijectivity of the canonical map concretely via
   items 2 (germs of constants) — same mathematical content, uglier statement.
4. STRETCH: `quasiIsoAt`-granular version (per-degree stalk detection); the converse
   direction (quasi-iso ⟹ stalkwise, from `quasiIso_map_of_preservesHomology` —
   instance, nearly free); cut freely.

### RA2 — `HodgePilot/AnalyticDeRhamSheaf.lean` (1–1.5 units, MEDIUM variance; = Poincaré memo W2 items 3–4, re-briefed)

The landed `HolomorphicSheaf.lean` stops at section-level `d`. Deliverables:
1. `Ω^p_an` as `TopCat.Sheaf AddCommGrpCat (TopCat.of (Fin n → ℂ))` (ω-sheaf at target
   `W_p`, same one-liner as `holomorphicSheaf`; forget to AddCommGrp).
2. `d` as a presheaf/sheaf morphism via the local-extension idiom
   (`EventuallyEq.extDeriv_eq`; Poincaré memo §4.3), `d ≫ d = 0`.
3. `holomorphicDeRhamComplex n : CochainComplex (Sheaf _ AddCommGrpCat) ℕ` + the
   ℂ-augmentation `augment : (constantSheaf _ _).obj (AddCommGrpCat.of ℂ) ⟶ (… ).X 0`
   built from `constRingHom` (landed) with `augment ≫ d = 0` (derivative of constants).
   Keep everything `Sheaf (Opens.grothendieckTopology _) AddCommGrpCat`-typed so
   `Hyper.lean` and RA1 consume it without transport (Betti G10: `TopCat.Sheaf` is
   defeq to the site sheaf).
Cut order: ship 1–2 section-level with the morphism packaging recorded as the cut
(Poincaré memo R2 fallback) — but note RA3/RA4 are GATED on item 3, so a cut here stalls
the campaign; this is the step to spend patience on.

### RA3 — `HodgePilot/PoincareResolution.lean` (1–1.5 units, LOW-MEDIUM variance)

Gated on RA1 + RA2 (+ W3 core, landed). Deliverables, for `U ⊆ ℂ` open — the space is
`TopCat.of ℂ` restricted opens or directly the space `(Fin 1 → ℂ)`; keep the space a
variable where possible:
1. The augmented map as a chain map over ℤ: `resolutionMap : (single ℤ 0).obj ℂ_const ⟶
   reindexZ (holomorphicDeRhamComplex 1)` via `HomologicalComplex.mkHomFromSingle`
   (+ `reindexZXIso`/`reindexZ_d_eq` from Hyper.lean for the degree-0 leg and the
   `d`-condition).
2. Stalkwise quasi-iso of `resolutionMap`, by `quasiIso_of_stalkwise_quasiIso` +
   concrete homology computations in `AddCommGrpCat` (`ShortComplex.ab_exact_iff`
   family + RA1 germ calculus): degree < 0 both zero; degree 0: kernel of `d` at germs
   = locally constant = image of `stalkConstIso` (via
   `IsOpen.is_const_of_fderiv_eq_zero` + the 0-form dictionary); degree 1: every closed
   germ is exact on a smaller disc = `exists_primitive_form` (landed); degrees ≥ 2:
   targets zero (`Subsingleton (ℂ [⋀^Fin 2]→L[ℂ] ℂ)`, Poincaré memo W3 item 4).
3. `QuasiIso resolutionMap` — the resolution statement, n = 1.
Cut order: 3 is the deliverable; if the degree-0 identification fights, ship degree ≥ 1
exactness + the degree-0 statement at germ-element level and flag.

### RA4 — `HodgePilot/AnalyticDeRhamTheorem.lean` (0.5–1 unit, LOW variance)

Gated on RA3. Deliverables:
1. `hyperHEquivOfQuasiIso` (probe RA-1 VERBATIM, generic section) — candidate for
   merging INTO `Hyper.lean` instead; builder's choice, coordinate imports.
2. The composite: for `U` (the space of RA3),
   `analyticDeRhamEquiv n : bettiC U n ≃+ ℍ^n(U, Ω^•_an)` :=
   `hyperHSingleEquiv` (Hyper.lean) ≪≫ `hyperHEquivOfQuasiIso resolutionMap` —
   modulo the ℤ-coefficient unit object (`zConstSheaf` vs `bettiSheafC`'s Ext source —
   they are literally the same `Sheaf.H`, check spelling; Betti.lean's `bettiC` is
   `Sheaf.H (bettiSheafC X) n`, and `sheafHyperHSingleEquiv` is stated for exactly
   that shape).
3. Docstring + the claims of §7 rung 2, verbatim.
STRETCH: compatibility of `hodgeFiltration` with the equivalence (image of `F^p` under
a quasi-iso — `hyperHMap`-naturality with `ιBrutalTruncGE`, shipped API); cut freely.

### RA5 — junction module (3.5–5 units, HIGH variance; NOT commissioned by this memo)

Gate: S4(iii) lands green AND a 0.5-unit wedge-of-1-forms pre-probe (the
`det(ωᵢ(vⱼ))` continuous alternating map with analyticity) compiles. Then its own
1-unit design memo (the presented-DR lift deserves staged treatment). Contents sketch
in §3.3. Do not let any RA1–RA4 brief promise it.

**Cut order across the campaign**: RA4 stretch → RA1 item 4 → RA3 degree-0 polish →
RA1 item 3 fallback form. RA1 items 1–2, RA2 item 3, RA3 items 1–2 are not cuttable —
they are the deliverable.

---

## 6. Risk register (with probes)

- **R1 — RA2's sheaf-morphism packaging of `d`** (inherited from Poincaré memo R2, now
  load-bearing since RA3–RA4 gate on it). PROBE (inside RA2, ≤1h): `d` on the FULL
  space (`U = ⊤`) as an `AddCommGrpCat`-hom first; if the ω-sheaf's bundled sections
  fight the CLM-valued target, fall back to the `LocalPredicate` subsheaf carrier for
  forms only (StructureSheaf pattern; O_an stays as landed).
- **R2 — `stalkConstIso` plumbing** (RA1 item 3). The constant-diagram colimit over
  `Elements(fiber)ᵒᵖ` needs a connectedness instance (filtered ⟹ connected; both in
  pin). PROBE: one-point space first. Fallback in brief.
- **R3 — instance-synthesis heartbeats.** RA-3 documented: `inferInstance` on the
  pullback dies even at 1.6M heartbeats; the Points instances in RA-2 all fired at
  default budget, but complexes-of-sheaves goals can be whnf-heavy. Discipline:
  `set_option synthInstance.maxHeartbeats` bumps are acceptable in probes but must be
  REMOVED or minimized in shipped modules by routing through explicit `apply`/named
  instances (as RA-3 does).
- **R4 — two stalk dialects** (G-RA7). `HolomorphicSheaf.lean`'s `holomorphicSheafEval`
  uses classical `TopCat.Presheaf.stalk`; RA1–RA3 use `Point.presheafFiber`. They must
  NOT be mixed in one proof. RA3 needs only the Points dialect (the Poincaré inputs are
  ball-quantified statements, not classical-stalk statements). The bridge iso
  (`OfIsCofiltered` colimit description vs `stalkFunctor`'s colimit) is a deferred
  0.5-unit item if some future use-site demands it — flag, don't build.
- **R5 — universe hygiene.** Everything here is `Type 0`/`Type u` uniform
  (`AddCommGrpCat.{u}`, `X : TopCat.{u}`, points at `.{u}`); `hyperH`'s larger universe
  via `HasDerivedCategory.standard` is already absorbed by Hyper.lean's design. No
  action; watch only if RA4's composite crosses a `ULift` (Betti's coefficients are
  `ULift ℂ` — the RA2 augmentation must target `AddCommGrpCat.of (ULift.{u} ℂ)` to
  match `bettiSheafC`; G1 idiom).
- **R6 — claim drift.** The words "de Rham theorem", "Betti", "comparison" are all
  radioactive here; §7 is the only permitted phrasing. In particular RA4's iso is
  between SHEAF cohomology of `ℂ_const` and `ℍ` of the analytic complex — no singular
  cohomology, no algebraic side, is involved or may be implied.
- **R7 — sibling coordination.** RA1/RA4 touch nothing existing; RA2 extends the
  analytic layer in a NEW file (no edits to `HolomorphicSheaf.lean`); scratch stays
  `ra_`-prefixed. `hyperHEquivOfQuasiIso` merging into `Hyper.lean` is the one
  possible collision point — coordinate at integration time.

---

## 7. Entitled-claims ladder (verbatim calibration)

1. **After RA1**: "quasi-isomorphisms of complexes of abelian sheaves on a topological
   space are detected on stalks — packaged from Mathlib's 2026 points-of-sites
   machinery; we know of no prior stalkwise quasi-isomorphism detection in a proof
   assistant." (Credit Riou's machinery explicitly; ours is the packaging + the
   complex-level statement.)
2. **After RA4**: "the constant sheaf `ℂ` on any open subset of `ℂ` is resolved by the
   holomorphic de Rham complex (via the one-variable holomorphic Poincaré lemma), and
   therefore sheaf cohomology `H^n(U, ℂ)` is computed by the hypercohomology of the
   holomorphic de Rham complex — the resolution step of a future Betti–de Rham
   comparison, in one complex variable." ALWAYS "one variable"; ALWAYS "sheaf
   cohomology of the constant sheaf" (never "Betti" bare, never "singular"); NEVER
   "the de Rham theorem", NEVER "comparison theorem".
3. **After the X_an upgrade** (charts + SCV + chartwise forms + RA re-instantiation):
   same sentence with "on the analytic space of ℂ-points of a smooth affine complex
   variety" — and only then.
4. **After RA5 (if ever)**: "a constructed canonical map from the algebraic de Rham
   hypercohomology of a smooth affine complex variety to the sheaf cohomology of `ℂ`
   on its analytic points — the comparison map of the Betti–de Rham comparison, as a
   map; that it is an isomorphism is stated as a named open Prop and used nowhere."
FORBIDDEN at every rung (standing allowlists + this campaign): "de Rham's theorem",
"Grothendieck's theorem", **any comparison theorem**, "the affine comparison is
proved/provable", "Stein", "Cartan B" as achievements; GAGA; Hodge decomposition;
unqualified "Tannakian"; reconstruction; Fulton 1.4 proven; Mumford–Tate; "singular
cohomology" for sheaf-Betti objects; "the Hodge conjecture is now statable".

---

## 8. New gotchas for the ledger

- **G-RA1 (points of sites are IN THE PIN — check before any stalk argument)**:
  `CategoryTheory/Sites/Point/{Basic,Skyscraper,Conservative,Comap,OfIsCofiltered}` +
  `Topology/Sheaves/Points.lean` (Riou 2025–26): stalk functors as exact left adjoints
  with germ calculus, sheafification-preserves-stalks
  (`presheafToSheafCompSheafFiberIso`), conservative family + `HasEnoughPoints` for
  every topological space. Every memo before tonight missed this directory.
- **G-RA2 (`LeftHomologyMapData … := default` conjugation)**: to transport
  `IsIso (homologyMap φ)` across a homology-preserving functor — or to a jointly-
  reflecting family — pick `γ : LeftHomologyMapData φ h₁ h₂ := default` and rewrite
  with `γ.quasiIso_iff` / `(γ.map F).quasiIso_iff` / `LeftHomologyMapData.map_φH`; no
  homology-commutation natural iso is ever needed (pattern from Mathlib's own
  `quasiIso_map_iff_of_preservesLeftHomology`).
- **G-RA3 (pullback exactness: present but heartbeat-locked — REVERSES Betti G11)**:
  `PreservesFiniteLimits (TopCat.Sheaf.pullback A f)` exists at the pin
  (Sites/Pullback.lean:120 + `RepresentablyFlat (Opens.map f)`), but `inferInstance`
  times out even at 1.6M heartbeats; spell it
  `show PreservesFiniteLimits ((Opens.map f).sheafPullback …)` then
  `apply Functor.sheafPullbackConstruction.preservesFiniteLimits` (compiles at default
  budget). Additivity: `Functor.additive_of_preserves_binary_products _` (zero
  morphisms free from the `IsLeftAdjoint` instance). General lesson: "instance absent"
  verdicts from `inferInstance` probes are unreliable — check the source before
  retiring a route.
- **G-RA4 (`Functor.map_id` ambiguity in `rw`)**: inside `AddEquiv`/structure fields,
  `rw [Functor.map_id]` resolves to the `id <$> x` monad lemma; qualify
  `CategoryTheory.Functor.map_id`, and `dsimp only` first to beta-reduce structure-
  field lambdas (raw goals after structure elaboration are not type-correct at
  instance transparency and confuse `rw`).
- **G-RA5 (`IsIso (Q.map f)` is an instance)**: `[QuasiIso f]` alone makes
  `DerivedCategory.Q.map f` invertible by instance resolution
  (DerivedCategory/Basic.lean:103) — no `Localization.inverts` plumbing at use sites.
- **G-RA6 (`sheafFiber` additivity is not an instance)**: close it with
  `Functor.additive_of_preserves_binary_products _`; everything else
  (`PreservesFiniteLimits/Colimits/Homology`) is `inferInstance` on the small site.
- **G-RA7 (two stalk dialects)**: classical `TopCat.Presheaf.stalk` (used by
  `holomorphicSheafEval`, `smoothSheaf.eval`) and `Point.presheafFiber` (used by RA1+)
  are separate colimit APIs; Points.lean's own TODO says they are not yet unified.
  Do not mix in one proof; a bridge iso is a deferred item.
- **G-RA8 (presheaf-level quasi-iso is a trap)**: `quasiIso_iff_evaluation`
  (Homology/Functor.lean) detects quasi-isos of PRESHEAF complexes objectwise — but the
  de Rham augmentation is NOT an objectwise quasi-iso (annulus). Only the sheaf-level
  statement, via stalks, is true; briefs must never route through the functor-category
  lemma.

---

## 9. Decision

**Commission RA1 → RA2 → RA3 → RA4 (RA1 and RA2 may run in parallel — disjoint files,
disjoint imports), total ≈ 2.5–4 units on tonight's three compiled starters, yielding
the n = 1 resolution flag `H^n(U, ℂ) ≃+ ℍ^n(U, Ω^•_an)` for opens of ℂ. Do NOT
commission RA5 from this memo (gate: S4(iii) green + wedge pre-probe + own memo). At
charts-S2 time, commission the 1-unit mini-recon for chartwise `Ω^p_an` on `X_an` —
the one genuinely new gap this recon found.** Route decisions: derived-native over
classical resolutions (§3.1 — the classical route has no role, not merely a worse
one); conservative-points over hand-rolled stalk plumbing (§3.2); pushforward-style
junction over raw `π⁻¹Ω_alg` (§3.3). The wall-map update this memo licenses: objective
4's last unpriced piece is now priced at 2.5–4 (n = 1) / ≈ +3–4 more on the X_an
upgrade path, `TopCat.Sheaf.pullback` exactness moves from "confirmed absent" to
"compiled", and the two remaining honest walls of the affine comparison THEOREM are
named: Cartan-B-grade SCV vanishing (analytic side) and affine degeneration/Serre
vanishing (algebraic side) — neither unit-costable at this pin, neither needed for
any claim in §7.*
