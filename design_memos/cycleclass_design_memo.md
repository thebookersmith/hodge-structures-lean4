# Design memo — Wall 2: the p = 1 cycle class map (S5, dlog route) and the Chern ladder above it

*2026-07-08, late evening. Recon agent (memo-only; no module shipped). Pin: hodge_pilot
Mathlib (manifest fabf563a, Lean v4.31.0), HEAD fd49d9f. This is the S5 recon that
`comparison_design_memo.md` §5 gated its 2–3-unit price on. Every load-bearing pin claim is
grep-verified in `.lake/packages/mathlib`; the THREE decisive uncertainties are
ELABORATION-VERIFIED via scratch compiles under `lake env lean` (§4 — ALL THREE GREEN,
kernel-audited `[propext, Classical.choice, Quot.sound]`, zero sorries). Context assumed:
DeRham.lean, Hyper.lean, Betti.lean, Div.lean, RatEquiv.lean shipped; S4 (scheme-level
`ℍ^n_dR` with `F^p` via the de Rham presheaf on `X.AffineZariskiSite` + localization
theorem) completes per the R1 report (verdict there: factory-provable).*

---

## 0. Executive summary and verdict

**The question asked**: cheapest honest route to "the first cycle class map into a
cohomology theory in a proof assistant" (p = 1, target `F^1 ℍ^2_dR`), and in particular
whether `CH^1 → Pic` is buildable at this pin or whether the honest v1 is divisor-level.

**The verdict, sharpened beyond the question's own dichotomy.** Neither `CH^1 → Pic` nor a
map out of our Weil-divisor `CH^1` (RatEquiv.lean) is buildable at this pin — and not
because of cohomology: the pin has **no scheme-level Picard group at all** (only the
ring-level `CommRing.Pic`), no tensor product of sheaves of modules (so no group structure
to put on line bundles), no Čech↔derived comparison (so no `Pic ≅ H^1(O^*)`), and no
Auslander–Buchsbaum (so no Weil = Cartier even on regular schemes). **But the map itself is
cheaper than everyone priced, because its honest source is neither `CH^1` nor `Pic`: it is
`H^1(X, O_X^*)` — and that object EXISTS at this pin tonight** (probe P3, compiled: the
sheaf of units of any scheme is a one-liner through `sheafCompose`, and its `Sheaf.H` fires
on the small Zariski site). The dlog construction then factors entirely through machinery
we already shipped:

> `c₁ : H^1(X, O_X^*) →+ ℍ^2_dR(X)`, landing in `F^1` **by construction** (it factors
> through the brutal truncation `σ≥1 Ω^•` — membership in `hodgeFiltration 1 2` is
> definitional, zero Hodge theory needed),

with exactly three previously-uncompiled ingredients, all three probed GREEN tonight:
ring-level `dlog` with additivity + closedness + functoriality (P1, on our DeRham.lean —
the "division by a unit is scalar action" hunch is right, no fractions ever appear); the
degree-1 single-complex shift bridge `Ext^1 ↔ ℍ^2(·[-1])` (P2, `SingleFunctors.shiftIso`,
first try); the units sheaf `O_X^*` and its `H^1` (P3). **Core price: ≈ 2–2.5 units**
(S1–S3 below), consistent with the parent memo's 2–3.

**And the divisor-level answer exists too, above the core**: the pin's skyscraper-sheaf +
`Ext`-LES machinery makes the *Cartier* divisor group `CDiv(X) := H^0(X, K^*/O_X^*)`
(X integral; `K^*` = skyscraper at the generic point) constructible, its map to
`H^1(O_X^*)` is formal (postcomposition with `ShortExact.extClass`), and **"the class of a
principal divisor is zero" is FREE** (`comp_extClass` — one pin lemma, no geometry). That
stage (S4, +1.5–2.5 units) upgrades the claim from "first Chern class map" to "a cycle
class map from divisors, annihilating principal divisors". The identification of `CDiv`
with RatEquiv.lean's Weil-divisor `CH^1` is the wall above, precisely named in §7/§9:
Cartier→Weil is buildable-with-work (v2 candidate); Weil→Cartier needs Auslander–Buchsbaum
(absent from Mathlib entirely — upstream).

**Recommended route: (B) + (C)** — build S1–S3 (the c₁ core, probe-de-risked, gated only
on S4(i)/(ii) of the comparison campaign), then S4 (Cartier stage) as the flag upgrade.
Total 3.5–5 units. Cut order in §5.

---

## 1. The classical composite, arrow by arrow

For `X` a scheme, p = 1, the textbook cycle class map is the composite

```
CH^1(X) ──(1)──> Pic(X) ──(2)──> H^1(X, O_X^*) ──(3)──> ℍ^2(X, σ≥1 Ω^•) ──(4)──> F^1 ℍ^2_dR(X)
```

| Arrow | Content | Status at pin | Verdict |
|---|---|---|---|
| (1) `CH^1 → Pic` | Weil divisor ↦ `O(D)`; iso for `X` regular integral | No scheme `Pic`, no `O(D)`, no invertible sheaves-of-modules, no Weil=Cartier (needs Auslander–Buchsbaum: `RingTheory/RegularLocalRing/` has **Defs.lean only**) | **WALL** (two named sub-walls, §7 R6/R7) |
| (2) `Pic ≅ H^1(O^*)` | torsor/Čech classification | No Čech↔derived comparison in any degree (`Sites/SheafCohomology/Cech.lean` is the bare complex functor, Riou 2026, no comparison); no torsor H^1; no monoidal structure on `X.Modules` (no tensor ⇒ no group `Pic`) | **WALL** |
| (3) dlog | `u ↦ du/u`, chain map `O^*[-1] → σ≥1 Ω^•`, ℍ-functoriality | **BUILDABLE NOW** — probes P1+P2+P3 (§4); needs S4(i)/(ii) for the sheaf-level target | **GREEN** |
| (4) `ℍ^2(σ≥1) → F^1ℍ^2` | inclusion of the brutal filtration | shipped (Hyper.lean `ιBrutalTruncGE` + `hodgeFiltration` = range of `hyperHMap`) — membership is definitional | **DONE** |

The honest v1 therefore starts the composite at `H^1(X, O_X^*)` — which the classical
literature calls `Pic(X)`, a name we are **not** entitled to and will not use (§8). The
divisor-level extension (S4) prepends the *connecting map* of `1 → O^* → K^* → K^*/O^* → 1`,
which the pin's `Ext` long-exact-sequence machinery provides formally — sidestepping both
walls (1) and (2) at the price of "Cartier" replacing "Chow" in the claim.

## 2. Survey (receipts; paths relative to `.lake/packages/mathlib/Mathlib/`)

**Picard-group inventory — what exists:**
- `RingTheory/PicardGroup.lean` (2026): `CommRing.Pic R` — invertible **modules** up to
  iso, `CommGroup`, functorial (`Pic.mapRingHom`, `Pic.functor`), `ClassGroup.equivPic`,
  trivial for (semi)local rings. Ring-level only; no sheaf, no scheme, no gluing. (A
  useful FUTURE ingredient: "Pic of an affine scheme = `CommRing.Pic`" is the natural
  affine-local anchor for any eventual scheme `Pic`.)
- `AlgebraicGeometry/Modules/{Presheaf,Sheaf,Tilde}.lean`: `X.Modules` abelian ✓ — but
  **no monoidal structure** (`Algebra/Category/ModuleCat/Sheaf/` has no Monoidal file), so
  no tensor of sheaves of modules, so no group of invertible sheaves. `SheafOfModules.IsLocallyFree`
  exists (`Sheaf/LocallyFree.lean`) — "line bundle" is *definable* as a predicate, but the
  Picard group is not formable.
- Scheme-level `Pic`/`PicardGroup`/Cartier/Weil-divisor-class: **zero hits pin-wide.**
  The upstream #38953 head (divisors → line bundles) is NOT in this pin; nothing of it is.
- `H^1`-machinery: `Sheaf.H F n := Ext (const ℤ) F n` (`Sites/SheafCohomology/Basic.lean`)
  with functoriality `H.map`, `H.equiv₀` at a terminal object; MayerVietoris LES; **no**
  Čech comparison, **no** torsor description of `H^1`, **no** `Pic ≅ H^1` statement of any
  kind anywhere.
- **`Ext` long exact sequences** (`Algebra/Homology/DerivedCategory/Ext/ExactSequences.lean`):
  covariant LES for a short exact `S` with connecting map = postcomposition with
  `ShortComplex.ShortExact.extClass : Ext S.X₃ S.X₁ 1` (`Ext/ExtClass.lean:78`), and —
  the S4 crown jewel — **`comp_extClass : (mk₀ S.g).comp hS.extClass = 0`**
  (`ExtClass.lean:104`) plus `covariant_sequence_exact₃'`.
- **Skyscraper sheaves** (`Topology/Sheaves/Skyscraper.lean`): `skyscraperSheaf p₀ A` ✓,
  with `stalkSkyscraperSheafAdjunction` (stalk ⊣ skyscraper). For `X` integral the sheaf
  `U ↦ κ(X)ˣ` (nonempty `U`) IS the skyscraper at `genericPoint X` — no
  "constant-presheaf-on-irreducible-is-a-sheaf" lemma needed.
- Function fields (`AlgebraicGeometry/FunctionField.lean`): `X.functionField`,
  `Scheme.germToFunctionField` with `germToFunctionField_injective` for `[IsIntegral X]` ✓.
- units-of-structure-sheaf: **no sheaf of units anywhere in the pin** — but all its parts
  exist and compose (probe P3): `HasForget₂ CommRingCat CommMonCat` (`Ring/Basic.lean:708`),
  `CommMonCat.units : CommMonCat ⥤ CommGrpCat` **IsRightAdjoint**
  (`Grp/Adjunctions.lean:202,225`), `CommGrpCat.toAddCommGrp` (equivalence half,
  `Grp/EquivalenceGroupAddGroup.lean:81` — gotcha W2-G1: no instance registered on it),
  `sheafCompose` + `hasSheafCompose_of_preservesLimitsOfSize` (`Sites/Whiskering.lean:158`).
  Locality of invertibility, if ever needed section-wise: `RingedSpace.isUnit_of_isUnit_germ`
  (`Geometry/RingedSpace/Basic.lean:93`).
- dlog: **nothing algebraic** pin-wide (all `logDeriv` hits are analytic/special-functions);
  ours (P1) is first.
- Single-complex plumbing for the shift bridge: `HomologicalComplex.mkHomFromSingle` at any
  degree (`Homology/Single.lean:167`); `SingleFunctors.shiftIso (n a a' ) (h : n + a = a')
  : functor a' ⋙ shiftFunctor D n ≅ functor a` (`Shift/SingleFunctors.lean:45`);
  `DerivedCategory.singleFunctors` with the definitional
  `Q.obj ((single C _ n).obj X) = (singleFunctor C n).obj X` (`DerivedCategory/Basic.lean:255`);
  `Ext.add_hom` (`Ext/Basic.lean:364`), `ShiftedHom.add_comp` (`Shift/ShiftedHom.lean:136`).
- Epi-of-sheaves ↔ locally surjective (`Sites/LocallySurjective.lean:378`) — the v2
  Cartier→Weil ingredient.

## 3. Routes evaluated

### 3.A Full composite from `CH^1` — REJECTED at this pin
Requires walls (1) and (2) of §1 simultaneously. Sub-walls named: (i) tensor/monoidal
structure on `SheafOfModules` (upstream-sized; nothing started); (ii) Čech↔derived
comparison (the Čech complex just landed upstream *without* comparison — building it
ourselves is a real campaign and duplicates obvious future Mathlib work); (iii)
`O(D)`-construction + Weil=Cartier (Auslander–Buchsbaum absent: `IsRegularLocalRing` has
only Defs.lean — upstream). None of this touches dlog; all of it is source-side
bookkeeping. Timescale: months, mostly upstream-shaped. **Do not start.**

### 3.B The c₁ core: `H^1(X, O_X^*) → F^1 ℍ^2_dR(X)` — RECOMMENDED (S1–S3)
Everything is either shipped or probe-compiled tonight:
1. **Ring level** (P1 GREEN): `dlog u := (↑u⁻¹ : B) • gen A B (konst ↑u) ∈ DR A B 1`;
   `dlog_mul`, `dlog_one`, `dlogHom : Additive Bˣ →+ DR A B 1`, closedness
   `d_dlog : d A B 1 (dlog u) = 0`, functoriality `map_dlog : DeRham.map φ 1 (dlog u) =
   dlog (Units.map φ u)`. No fractions, no signs — alternation + Leibniz + unit
   cancellation only.
2. **Sheaf of units** (P3 GREEN): `unitsAb X := (sheafCompose _ (forget₂ CommRingCat
   CommMonCat ⋙ CommMonCat.units ⋙ CommGrpCat.toAddCommGrp)).obj X.sheaf`, sections over
   `U` = `Additive Γ(X,U)ˣ` **by `rfl`**; `Sheaf.H (unitsAb X) 1 : Type u` with
   `AddCommGroup` — all instances fire (gotchas W2-G1/G2/G3 below are the tripwires).
3. **The chain map**: on the affine Zariski site (S4(i) interface), a sheaf morphism
   `dlogSheaf : unitsAffine X ⟶ (deRhamPresheafSheaf X).X 1` with components `dlogHom` and
   naturality = P1's `map_dlog` along the localization algebra maps; then
   `mkHomFromSingle` at degree 1 into `σ≥1(reindexZ Ω^•)` (the degree-(1→2) vanishing is
   sheaf-level `d ∘ dlog = 0`, componentwise P1 `d_dlog` + `stupidTrunc_d_eq`).
4. **The bridge and the map** (P2 GREEN): `singleShiftedHom M :=
   ((DerivedCategory.singleFunctors C).shiftIso 1 0 1 _).symm.hom.app M : hyperH M (single₁ M) 1`,
   and for ANY chain map `u : single₁ M ⟶ L`:
   `chernShape Z M L u : Ext Z M 1 →+ hyperH Z L 2`, `x ↦ x.hom.comp (hyperHMap M u 1
   (singleShiftedHom M))`. With `Z :=` the constant sheaf, `Ext Z (unitsAb X) 1` **is**
   `Sheaf.H (unitsAb X) 1` (it is an `abbrev`) — the source needs no identification at all.
   With `L := σ≥1 K_dR`, postcompose `hyperHMap _ (ιBrutalTruncGE K_dR 1) 2`: the image
   lies in `hodgeFiltration Z K_dR 1 2 = F^1 ℍ^2` **by definition** (it is the range of
   exactly that map).
No Čech, no torsors, no Pic, no comparison theorems. The one external dependency: S4(i)
(de Rham presheaf on the affine site) and S4(ii) (localization theorem, so that the
degree-1 term over affines IS `DR(Γ(U))1` and dlog's naturality is P1's `map_dlog`).
**Decoupled from S4(iii)**: if `sheafEquiv`-transport is late or cut, ship ℍ² and `F^1` on
the affine site directly (Hyper.lean's `sheafHyperH` is site-generic) — see cut order.

### 3.C The Cartier stage: divisors as `H^0(K^*/O^*)` — RECOMMENDED as S4 (the flag upgrade)
For `X` integral (`[IsIntegral X]`, pin class):
1. `KUnitsAb X := skyscraperSheaf (genericPoint X) (AddCommGrpCat.of (Additive
   (X.functionField)ˣ))` — sections over nonempty `U` are `κ(X)ˣ` (generic point lies in
   every nonempty open of an irreducible space).
2. `ι : unitsAb X ⟶ KUnitsAb X` componentwise `Units.map (germToFunctionField)`
   (hand-rolled app + naturality; the `stalkSkyscraperSheafAdjunction` route is available
   but exchanges the problem for a stalk-of-units vs units-of-stalk commutation — avoid).
   Mono: componentwise injective (`germToFunctionField_injective` + `Units.map` of an
   injective ring hom) and `sheafToPresheaf` is faithful ⇒ reflects monos.
3. `divisorsSheaf X := cokernel ι` in the abelian `Sheaf J AddCommGrpCat`;
   `S := (ι, cokernel.π)` is `ShortExact` (mono + epi + kernel-of-cokernel, stock abelian
   lemmas). **`CDiv X := Sheaf.H (divisorsSheaf X) 0`** — the Cartier divisor group —
   concretely `≃+ Γ(⊤, K^*/O^*)` via `Sheaf.H.equiv₀` at the terminal `⊤ : Opens X`
   (Betti.lean's `opensTopTerminal` idiom, already shipped).
4. **`cdivClass : CDiv X →+ H^1(X, O_X^*)`** `:= x ↦ x.comp hS.extClass (zero_add 1)` —
   the connecting homomorphism, purely formal.
5. **Principal divisors die, for free**: `divOf : (X.functionField)ˣ → CDiv X` is the
   composite `H^0(K^*) → H^0(K^*/O^*)` (i.e. `H.map (cokernel.π)` after `H.equiv₀`), and
   `cdivClass (divOf f) = 0` is literally `ShortComplex.ShortExact.comp_extClass`
   (associativity form `comp_extClass_assoc` is also in the pin). Composing with S3's c₁:
   **a divisor-class map `CDiv X ⧸ prin → F^1 ℍ^2_dR(X)` — a cycle class map on the
   Cartier class group, with rational equivalence at p = 1 (principal divisors) genuinely
   quotiented out.**
Risks are real but bounded (§7 R3–R5): skyscraper componentwise plumbing (`if`-dependent
sections), the `ShortExact` package, `H.equiv₀` naturality. No new mathematics.

### 3.D Weil-side connection (Div.lean / RatEquiv.lean) — DEFERRED, named
- **Cartier → Weil** (`CDiv X → Scheme.Cycle X ℤ`, matching `divCycle` on principal
  divisors): buildable-with-work at this pin: local lifts exist by
  `isLocallySurjective_iff_epi` applied to `cokernel.π`; well-definedness of the order at
  a codim-1 point across two local lifts is RatEquiv's units-have-trivial-ord lemma
  (`ordFrac_algebraMap_eq_one_of_isUnit` — shipped); local finiteness of the resulting
  support needs a Noetherian gluing argument on top of `support_divFun_finite`. ≈ 2 units,
  medium-high variance. Good v2; NOT in v1.
- **Weil → Cartier** (hence `CH^1` as source): needs every Weil divisor locally principal
  = stalks are UFDs = Auslander–Buchsbaum for regular local rings — **absent from Mathlib
  entirely** (RegularLocalRing/Defs.lean only). Upstream wall; do not attempt. This is the
  precise reason "the p = 1 cycle class map **from CH^1**" remains unclaimable even after
  S4, and the memo's honest name for the remaining fog at p = 1.

## 4. Probe receipts (all GREEN, `lake env lean` at the pin, 2026-07-08 evening)

Scratch files (shared scratchpad, `w2_` prefix):

| Probe | File | Contents | Result |
|---|---|---|---|
| **P1** | `w2_probe_dlog.lean` | imports `HodgePilot.DeRham`. `konst`-tuple bridge (`update_fin_one_apply` + funext); `dlog u := ↑u⁻¹ • gen A B (konst ↑u) : DR A B 1`; `dlog_mul` (unit arithmetic done inside `Bˣ`, cast via `← Units.val_mul, mul_inv_rev, mul_assoc, inv_mul_cancel`); `dlog_one`; `dlogHom : Additive Bˣ →+ DR A B 1` (`AddMonoidHom.mk'`, the divHom idiom); **`d_dlog : d A B 1 (dlog u) = 0`** (via `d_mk_single` ⇒ `gen (cons ↑u⁻¹ (konst ↑u))`, killed by `gen_cons_mul` at `u·u⁻¹` + `gen_cons_one` + alternation + `u⁻¹ •` cancellation); **`map_dlog`** (functoriality along `φ : B →ₐ[A] B'`, via `map_mk_single` + `Units.coe_map/coe_map_inv`) | **GREEN** (one iteration: a `show`-based `Fin 2` index proof misparses — do the `htij` rewrite inline, gotcha W2-G6). All three `#print axioms` = `[propext, Classical.choice, Quot.sound]` |
| **P2** | `w2_probe_shift.lean` | imports `HodgePilot.Hyper`. **`singleShiftedHom (M : C) : hyperH M ((CochainComplex.singleFunctor C 1).obj M) 1 := ((DerivedCategory.singleFunctors C).shiftIso 1 0 1 (by omega)).symm.hom.app M`** — typechecks against `hyperH` (i.e. against `Q.obj (single₁ M)`) with NO `eqToHom`, first try (Basic.lean:255 is definitional); **`chernShape (Z M : C) (L) (u : single₁ M ⟶ L) : Abelian.Ext Z M 1 →+ hyperH Z L 2`**, `x ↦ x.hom.comp (hyperHMap M u 1 (singleShiftedHom M)) (by omega)`, additivity by `Ext.add_hom` + `ShiftedHom.add_comp` | **GREEN, first try.** Axioms clean |
| **P3** | `w2_probe_units.lean` | imports Mathlib. Registered instance `CommGrpCat.toAddCommGrp.IsEquivalence := inferInstanceAs commGroupAddCommGroupEquivalence.functor.IsEquivalence` (pin gap); `ringUnitsAb := forget₂ CommRingCat CommMonCat ⋙ CommMonCat.units ⋙ CommGrpCat.toAddCommGrp` + `PreservesLimitsOfSize.{u,u}` by `unfold; infer_instance`; **`unitsAb X := (sheafCompose _ ringUnitsAb).obj X.sheaf`**; sections example **by `rfl`**: `(unitsAb X).val.obj (op U) = AddCommGrpCat.of (Additive Γ(X,U)ˣ)`; **`unitsH1 X : Type u := Sheaf.H (unitsAb X) 1`** with `AddCommGroup` synthesized | **GREEN** (three iterations: default-heartbeat timeout, missing toAddCommGrp instance, and a `Type (u+1)` mis-ascription — gotchas W2-G1/G2/G3). Axioms clean |

`chernShape` composed at `Z := zConstSheaf`, `M := unitsAb X`, `u := ` the S3 dlog chain
map, then `hyperHMap _ (ιBrutalTruncGE _ 1) 2`, IS the c₁ map with `F^1` membership
definitional — every segment of the pipeline is now either shipped code or one of these
three receipts.

## 5. Staging (per-stage briefs; assumes S4(i)/(ii) of the comparison campaign)

- **W2-S1 — ring-level dlog** (0.25–0.5 units). New section in a new module
  `HodgePilot/DLog.lean` (do NOT edit DeRham.lean). Starter: `w2_probe_dlog.lean`
  VERBATIM (compiled), namespace `HodgePilot.DLog`, generalize the `konst` helpers, add
  `dlog_inv`, `dlog_units_smul`-style convenience lemmas only if free. Fix P1's two
  cosmetic linter warnings (`omit [CommRing B] in`, underscore binders). Zero risk.
- **W2-S2 — the units sheaf + `H^1`** (0.5 units, same module or `HodgePilot/UnitsSheaf.lean`).
  Starter: `w2_probe_units.lean` VERBATIM. Deliverables: `unitsAb X`, sections-`rfl`
  lemma, restriction-map lemma (`(unitsAb X).map = Units.map` of the ring restriction —
  should be `rfl`-adjacent), `unitsH1 X` + `AddCommGroup`, functoriality of `unitsAb` in
  open immersions ONLY if free (cut first). Also: the affine-site avatar
  `(sheafEquiv …).inverse.obj (unitsAb X)` and its sections-over-affines description via
  the equivalence unit (needed by S3; keep as a stated iso if it fights).
- **W2-S3 — the c₁ map** (1–1.5 units; THE deliverable). Requires S4(i)/(ii) shipped.
  (a) sheaf-level `dlogSheaf` on the affine site (components = S1's `dlogHom`, naturality
  = S1's `map_dlog` over the arrows' localization algebra maps); (b) sheaf-level
  closedness from `d_dlog`; (c) `mkHomFromSingle` at degree 1 into
  `brutalTruncGE (reindexZ deRhamSheafComplex) 1` (compose with `(brutalTruncGEXIso … 1 1
  le_rfl).inv`; degreewise vanishing conditions from (b) + `stupidTrunc_d_eq` +
  `isZero_brutalTruncGE_X`); (d) instantiate P2's `chernShape` + postcompose
  `hyperHMap _ (ιBrutalTruncGE _ 1) 2`; state `c₁ : Sheaf.H (unitsAb X) 1 →+ sheafHyperH … 2`
  AND `range c₁ ≤ sheafHodgeFiltration … 1 2` (the latter a 3-line lemma: the map factors
  through the truncation by construction). Fix ONE `HasDerivedCategory.standard`
  instantiation point (Hyper G4).
- **W2-S4 — the Cartier stage** (1.5–2.5 units, `[IsIntegral X]`). §3.C items 1–5:
  skyscraper `KUnitsAb`, mono `ι`, `cokernel`, `ShortExact` package, `CDiv` + `H.equiv₀`
  description, `cdivClass := ·.comp extClass`, `divOf` + **`cdivClass_divOf = 0`**
  (`comp_extClass`), and the composite `cdivCycleClass := c₁ ∘ cdivClass` with its `F^1`
  range lemma. Documentation Props (Fulton-1.4 style, stated never used):
  `CartierWeilComparison` (the §3.D(α) map exists and matches `divCycle` on principal
  divisors) and `WeilCartierOnRegular` (§3.D(β)) — the precise names of the p = 1 fog.

**Cut order** (bottom first): S4 entirely (claim falls back to c₁, still a first);
S3(d)'s naturality/polish lemmas; S2's affine-site sections iso (fallback: state c₁ with
the affine-site `H^1` as source — the site equivalence makes this the same group up to
R4-transport, but say "H^1 of the affine Zariski site" honestly); S1 convenience lemmas.
NOT cuttable: S1 core, S2 `unitsAb`+`unitsH1`, S3 (a)–(d) — they ARE the deliverable.

## 6. Interface contract with the comparison campaign (S4 there = "CS4" here)
Needed: CS4(i) the de Rham presheaf-sheaf on `X.AffineZariskiSite` with degreewise
sections over an affine `U` = `DR (Γ(X,U)) p` and restrictions = `DeRham.map`;
CS4(ii) so this is honestly THE de Rham complex. NOT needed: CS4(iii) transport (we can
ship on the affine site); Betti/S1; Analytic/S2. If CS4 ships only the
formally-sheafified fallback (R1 fallback carrier), S3(a) must postcompose with the
`toSheafify` unit — the dlog chain map survives, the sections-description of c₁'s target
weakens accordingly (document, don't block).

## 7. Risk register (with probes)

- **R1 — sheaf-level dlog naturality over the affine site** (S3a). The arrows of
  `AffineZariskiSite` are basic-open inclusions; naturality squares are `map_dlog` at
  localization maps — compiled shape (P1), but the site's arrow-plumbing (op-categories,
  `Over`-style objects) can cost a day. PROBE (0.1 unit, first hour of S3): one square for
  `D(f) ⟶ U` on `Spec R`.
- **R2 — `mkHomFromSingle` vs `reindexZ`+`brutalTruncGE` composite** (S3c). Three layers
  of `extend`/`stupidTrunc` isos; eqToHom-shaped friction is the known cost center
  (Hyper's ιStupidTrunc was built through exactly this and survived). Mitigation: state
  the degree-1 component ONCE via `brutalTruncGEXIso` and never unfold again. Fallback:
  define the chain map into the UNtruncated `reindexZ K` first (still gives c₁ into ℍ²),
  add the truncation factoring as a second lemma.
- **R3 — skyscraper componentwise plumbing** (S4.2). `skyscraperPresheaf` sections are
  `if p₀ ∈ U`-dependent; the `ι` components and naturality need the `dif_pos` discipline
  (Hyper's `ιStupidTruncF` pattern). Medium.
- **R4 — `ShortExact` package for `(ι, cokernel.π)`** (S4.3). Stock abelian-category
  lemmas; find the pin's exact spelling (`ShortComplex.exact_of_f_is_kernel`-family or
  `Abelian` simp set). PROBE in-run (≤ 1h) on `ModuleCat ℤ` before touching sheaves.
- **R5 — `H.equiv₀` concreteness for `CDiv`** (S4.3). `H.equiv₀` needs the terminal-object
  argument (Betti's `opensTopTerminal`, shipped); naturality lemmas `H.equiv₀_naturality`
  exist in the pin. Low.
- **R6 — (named wall, not a risk) Weil→Cartier**: Auslander–Buchsbaum absent; nothing at
  this pin makes `CH^1` a source. Upstream.
- **R7 — (named wall) `Pic`**: no tensor on `X.Modules`, no Čech comparison; `Pic` and
  `Pic ≅ H^1(O^*)` are a separate campaign (L2 of the ladder, §9).
- **R8 — universe/instance fragility around `sheafCompose` and `Sheaf.H`** — fully
  characterized by gotchas W2-G1/G2/G3; probes compiled, so this is now a checklist, not
  a risk.

## 8. Entitled-claims ladder (verbatim calibration; each rung = may be said after that stage)

1. After S1: "the logarithmic differential `dlog : Bˣ → Ω¹_{B/A}` of a commutative
   algebra — a group homomorphism into the additive group of 1-forms, with
   `d(dlog u) = 0` and functoriality in `B` — on the presented algebraic de Rham complex."
2. After S2: "the sheaf of units `O_X^*` of a scheme as an abelian sheaf on the Zariski
   site, and its sheaf cohomology `H^n(X, O_X^*)`." (Commentary MAY note `H^1(X, O_X^*)`
   is *classically* the Picard group, with an explicit statement that no Picard group is
   constructed and no such identification is claimed — Betti.lean's naming pattern.)
3. After S3: "a first Chern class map `c₁ : H^1(X, O_X^*) →+ ℍ^2_dR(X)` via dlog, landing
   in `F^1` of the (brutal) Hodge filtration by construction — to our knowledge the first
   Chern-class-type map into a cohomology theory in any proof assistant."
4. After S4: "a cycle class map at p = 1: from the group `H^0(X, K^*/O_X^*)` of Cartier
   divisors of an integral scheme into `F^1 ℍ^2_dR(X)`, annihilating the divisors of
   rational functions — the divisor-class analogue, at p = 1, of the cycle class map the
   Hodge conjecture needs; to our knowledge the first cycle class map into a cohomology
   theory in a proof assistant." Immediately followed, always, by the calibration: "the
   identification of Cartier divisor classes with the Chow group `CH^1` (constructed
   separately in this project at Weil-divisor level) is classical for regular schemes and
   is NOT formalized; it is recorded as the named statements `CartierWeilComparison` /
   `WeilCartierOnRegular`."

FORBIDDEN at every rung (standing allowlists + this campaign): "Picard group" /
`Pic(X)` as a constructed object; "line bundle" for `unitsAb`- or `H^1`-classes;
"`CH^1 → H^2`" or "cycle class map on the Chow group"; Weil = Cartier in any form;
Lefschetz (1,1); "Chern classes" in the plural/general-p sense; everything on the
standing list (Tannakian without "ingredients of", reconstruction/duality, category-level
semisimplicity, Fulton 1.4 proven, GAGA, "analytification of a scheme" outside the
calibrated Stage-3 sense, Hodge decomposition, ANY comparison theorem, "Mumford–Tate",
"singular" for sheaf-cohomology objects, "the Hodge conjecture is now statable").

## 9. The Chern ladder above p = 1 (coarse; the wall's full height on one page)

- **L1 (this memo, 3.5–5 units)**: `c₁` on `H^1(O^*)`; Cartier divisor classes;
  principal divisors die. Factory-ready.
- **L2 — `Pic(X)` and `Pic ≅ H^1(O^*)`** (source-side completion of p = 1). Needs:
  (a) monoidal structure ⊗ on `SheafOfModules`/`X.Modules` (nothing at pin; upstream-sized
  — presheaf-level tensor + sheafification; Mathlib's `ModuleCat` monoidal machinery is
  the template); (b) invertible objects + iso-classes group (ring-level template exists:
  `CommRing.Pic`); (c) the classification map to `H^1` — the honest route at this pin is
  extension-classes/torsor-free: cocycle data → an explicit extension of the constant
  sheaf, OR the Čech↔derived comparison in degree 1. **Gate item: Čech↔derived** — the
  pin has the Čech complex functor (new, Riou) but zero comparison; degree-1-only is a
  plausible bounded campaign (~months, mixed factory/upstream). L2 is what turns S3's
  claim into "the first Chern class of a line bundle".
- **L3 — `CH^1` as source**: Auslander–Buchsbaum (regular local ⇒ UFD) — pure
  commutative algebra, absent, genuinely upstream (needs regular sequences/depth/global
  dimension; Mathlib's `RingTheory/RegularLocalRing` is Defs-only). Independent of L2.
- **L4 — general-p Chern classes via the projective bundle formula** (Grothendieck's
  axiomatic route, the standard proof-assistant-shaped path). Pin inventory says the
  gates, in dependency order, are:
  1. **Cup products / ring structure on `ℍ_dR`** — NOTHING at pin (no multiplicative
     structure on sheaf cohomology or hypercohomology of any kind). Needed even to STATE
     the PBF (`ℍ(P(E)) = ⊕ᵢ ℍ(X)·ξⁱ`). Derived-category route: `Ext`-Yoneda products
     exist (`Ext.comp`!) — a `ℍ`-cup via tensor of complexes needs monoidal derived
     machinery the pin lacks; a Čech-level product needs the Čech comparison again.
  2. **Relative Proj / projective bundles `P(E)`** — absent (only `Proj` of one graded
     algebra; no relative version, no `P(E)`, not even `ℙⁿ_X` as a bundle). Gluing
     campaign on `AffineZariskiSite`-style patterns.
  3. **Cohomology computations** (`ℍ_dR(ℙⁿ)`, semicontinuity-free PBF proof): needs
     Čech-style covers ⇒ the Čech↔derived comparison, full strength this time.
  4. PBF ⇒ Chern classes (axiomatic: `c_p(E) := ` coefficients of `ξⁿ` relation) ⇒
     Whitney via splitting principle ⇒ cycle class of a smooth subvariety via Koszul/
     `c_top` — same-kind ALGEBRA (factory-compatible, unlike the analytic comparison
     wall), but each of 1–3 is its own multi-month campaign. Alternative purity route
     (local cohomology): `Algebra/Homology/LocalCohomology.lean` is definitions-only;
     further away.
  **Full-height summary: p = 1 is reachable NOW (this memo); p = 2 is gated on three
  named infrastructure items (cup products, Čech comparison, relative Proj) of which cup
  products is the sharpest and most reusable first move.**

## 10. Cost summary

| Stage | Units (Fable builder runs) | Variance |
|---|---|---|
| W2-S1 ring dlog | 0.25–0.5 | trivial (probe = module) |
| W2-S2 units sheaf + H¹ | 0.5 | low (probe = core) |
| W2-S3 c₁ into F¹ℍ² | 1–1.5 | medium (R1/R2 plumbing; math risk zero) |
| **c₁ core total** | **≈ 2–2.5** | matches parent memo's S5 price |
| W2-S4 Cartier stage | 1.5–2.5 | medium-high (R3/R4) |
| **Full W2 total** | **≈ 3.5–5** | |
| L2 Pic ≅ H¹(O^*) | months (gate: Čech comparison, ⊗ on sheaves of modules) | not unit-costable |
| L3 CH¹ source | upstream (Auslander–Buchsbaum) | not unit-costable |
| L4 general p | 3 named gates (§9), then same-kind algebra | own campaign map needed |

## 11. New gotchas (ledger candidates)

- **W2-G1 (`CommGrpCat.toAddCommGrp` is instance-naked)**: no `IsEquivalence` /
  `PreservesLimits` registered on it at the pin (the equivalence
  `commGroupAddCommGroupEquivalence` has `functor := CommGrpCat.toAddCommGrp`
  syntactically) — register
  `instance : CommGrpCat.toAddCommGrp.IsEquivalence := inferInstanceAs
  commGroupAddCommGroupEquivalence.functor.IsEquivalence` once per file before any
  `sheafCompose`/limits use.
- **W2-G2 (`HasSheafCompose` synthesis chokes on composites)**: for a composite functor,
  name it (`def ringUnitsAb := …`), register `PreservesLimitsOfSize.{u,u}` on the NAMED
  functor by `unfold; infer_instance` (after W2-G1), and raise
  `synthInstance.maxHeartbeats` (default 20k dies; 1M suffices once the factor instances
  exist). Note `forget₂ CommRingCat CommMonCat` and `CommMonCat.units` are both
  `IsRightAdjoint` at the pin — never hand-prove their limit preservation.
- **W2-G3 (`Sheaf.H` universe ascription)**: never ascribe `Sheaf.H F n : Type (u+1)` —
  forcing `w'` derails `HasExt` synthesis into `HasSmallLocalizedHom` recursion
  (maxRecDepth). Leave it to the small-site chain (`Type u`), exactly as Betti.lean.
- **W2-G4 (unit arithmetic for dlog)**: do all inverse-juggling inside `Bˣ` and cast once
  (`← Units.val_mul` then `mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one`;
  commutativity of `Bˣ` needed for the second Leibniz summand). `Units.coe_map` /
  `Units.coe_map_inv` are `rfl` — functoriality of dlog is nearly free.
- **W2-G5 (1-tuple constant bridge)**: `update_fin_one_apply` + `funext` converts every
  `Function.update`-shaped DeRham gen-lemma to constant-tuple (`konst`) form; with
  `mk_single_eq_smul_gen` + `d_mk_single`, `d(u⁻¹ • du)` becomes
  `gen (Fin.cons ↑u⁻¹ (konst ↑u))` and dies by `gen_cons_mul` at `u·u⁻¹` + alternation —
  no signs, no fractions. When proving the alternation hypothesis on `Fin 2`, do the
  index rewrite inline in the argument (`by rw [show (1 : Fin 2) = (0 : Fin 1).succ from
  rfl, Fin.cons_succ, Fin.cons_zero]; rfl`) — a standalone `show` misparses the implicit
  tuple.
- **W2-G6 (`SingleFunctors.shiftIso` orientation)**: `shiftIso n a a' (h : n + a = a') :
  functor a' ⋙ shiftFunctor D n ≅ functor a`; the Ext¹↔ℍ² bridge is `shiftIso 1 0 1`,
  `.symm.hom.app M`, and it typechecks against `Q.obj ((CochainComplex.singleFunctor C
  1).obj M)` with no `eqToHom` (`DerivedCategory/Basic.lean:255` is definitional).
- **W2-G7 (survey)**: pin has NO scheme `Pic`, NO sheaf of units, NO algebraic dlog, NO
  Čech↔derived comparison, NO Cartier/Weil divisor classes, NO tensor on sheaves of
  modules, NO Auslander–Buchsbaum, NO relative Proj, NO cup products on sheaf cohomology;
  pin HAS `CommRing.Pic` (ring-level), `Ext` LES with `extClass` connecting maps +
  `comp_extClass`, skyscraper sheaves with stalk adjunction, `functionField` +
  injective `germToFunctionField` on integral schemes, `isLocallySurjective_iff_epi`,
  `SheafOfModules.IsLocallyFree`.
