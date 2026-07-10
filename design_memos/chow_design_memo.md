# Design memo: algebraic cycles and Chow groups in Lean 4 — Z^p(X), rational equivalence, CH^p(X)

Produced 2026-07-07 by Fable (memo-only run; NO module shipped, NO file touched).
First flag on summit-1 block 9 ("Algebraic cycles / Chow groups / intersection
theory" — see `summit1_map.md`). Every load-bearing Mathlib name below was
**grep-verified against the pinned checkout**
`hodge_pilot\.lake\packages\mathlib` (Lean v4.31.0, manifest
`fabf563a7c95a166b8d7b6efca11c8b4dc9d911f`), and the ten riskiest API claims
were **compiled** in a scratch probe (§2). Where it says VERIFY, grep before
use. House rules apply: pipeline of §6 of PROJECT_NOTES, gotcha ledger §8,
write-the-file-early discipline.

---

## 0. Strategic context — what exists, who owns what

**In the pin (v4.31.0): no cycles, no divisors, no Chow — but the entire
substructure is already there.** The decisive discovery of this survey:
Raphael Douglas Giles (Raph-DG, the Weil-divisor/Riemann–Roch pipeline person
flagged in the summit map) has already landed his *infrastructure* layers in
our pinned snapshot:

- `Mathlib/Topology/LocallyFinsupp.lean` + `LocallyFinsupp/Pushforward.lean`
  — functions with locally finite support, full `AddCommGroup` + lattice API,
  and a weighted pushforward along spectral maps ("used for defining the
  (proper) pushforward of algebraic cycles" — his own docstring).
- `Mathlib/RingTheory/OrderOfVanishing/{Basic,Noetherian}.lean` — **Fulton's
  order function, exactly**: `Ring.ord` via `Module.length R (R ⧸ span {x})`
  (Stacks 02MD), multiplicativity, and `Ring.ordFrac : K →*₀ ℤᵐ⁰` on the
  fraction field of any Noetherian domain of Krull dimension ≤ 1, with the
  DVR comparison lemmas.
- The full Krull-dimension suite: `Order.height/coheight/krullDim`,
  `Ideal.height`, Krull's Hauptidealsatz
  (`RingTheory/Ideal/KrullsHeightTheorem.lean`), and — crucially — the
  scheme-side bridges in `AlgebraicGeometry/Properties.lean`:
  `ringKrullDim_stalk_eq_coheight` (Stacks 02IZ) and
  `coheight_eq_of_isOpenImmersion` (Stacks 02I4).

**One release ahead (bump worktree, v4.32.0-rc1):** exactly ONE new file,
`Mathlib/AlgebraicGeometry/AlgebraicCycle/Basic.lean` (79 lines, Raph-DG):
`AlgebraicCycle X R := Function.locallyFinsupp X R` (an `abbrev`), a
`residueDegree`-weighted pushforward `map`, and `map_id`. Nothing else: **no
graded cycle groups, no divisor of a rational function, no rational
equivalence, no Chow group** — not in the pin, not in the rc, not anywhere in
Lean (summit-map result, re-confirmed by grep on both checkouts today).

**Strategy this memo commits to:** build the *graded/Chow layer* in OUR
namespace on exactly *his carrier shape*. This is (a) bump-safe — when the pin
moves to ≥4.32 we delete a 3-line vendored def and inherit his file; (b)
credit-clean — his name goes in the module docstring; (c) upstream-convertible
— if he ships Chow groups first, our layer becomes a PR-shaped diff instead of
a competing design. Watch mathlib4 PRs #38472/#38953 before each stage.

What our program ultimately needs from this block: `Z^p(X)` for the
statement-level cycle side of the Hodge conjecture (cycle class map is block
10). `CH^p` is the standard packaging; `Z^p ⊗ ℚ` modulo an equivalence is
what the statement will quantify over. Stage 1 alone already unlocks
"the free abelian group on codimension-p subvarieties exists in Lean".

---

## 1. Verified Mathlib API (grep receipts; paths relative to the mathlib checkout)

### 1a. Schemes, points, integrality

| Name | Signature (abridged) | File:line |
|---|---|---|
| `AlgebraicGeometry.Scheme` | the scheme category | `AlgebraicGeometry/Scheme.lean` |
| global `Preorder X` on points | `instance {X : Scheme} : Preorder X := specializationPreorder X` — `x ≤ y ↔ y ⤳ x ↔ x ∈ closure {y}`; generic points are at the TOP | `Scheme.lean:158` |
| `instance : T0Space X`, `instance : QuasiSober X` | for every scheme | `Properties.lean:38,43` |
| `AlgebraicGeometry.IsReduced`, `IsIntegral` | classes; `isIntegral_iff_irreducibleSpace_and_isReduced` | `Properties.lean:69,238,305` |
| `instance [IsIntegral X] : OrderTop X` | top = `genericPoint X` | `Properties.lean:354` |
| `genericPoint`, `IsGenericPoint` | sober-space generic points | `Topology/Sober.lean:140` |
| `irreducibleSetEquivPoints` | `[QuasiSober α] [T0Space α] : IrreducibleCloseds α ≃o α` — **compiles for a Scheme with the global Preorder, no instance diamond (probe 8)** | `Topology/Sober.lean:160` |
| `TopologicalSpace.IrreducibleCloseds` | structure | `Topology/Sets/Closeds.lean:401` |
| `AlgebraicGeometry.IsLocallyNoetherian` / `IsNoetherian` | `IsNoetherian extends IsLocallyNoetherian X, CompactSpace X`; gives `NoetherianSpace X` | `Noetherian.lean:57,278,318` |
| `instance [IsLocallyNoetherian X] : IsNoetherianRing (X.presheaf.stalk x)` | | `Noetherian.lean:346` |
| `finite_irreducibleComponents_of_isNoetherian` | `[IsNoetherian X] : (irreducibleComponents X).Finite` (Stacks 0BA8) | `Noetherian.lean:361` |

### 1b. Dimension theory (usable, and better than feared)

| Name | Signature | File:line |
|---|---|---|
| `Order.height/coheight` | `Preorder α → α → ℕ∞`; big lemma pack: `coheight_anti`, `coheight_add_one_le (hab : b < a) : coheight a + 1 ≤ coheight b`, `coheight_eq_zero ↔ IsMax`, `coheight_orderIso`, `coheight_le_coe_iff`, … | `Order/KrullDimension.lean:87,100,270,304,469,356` |
| `Order.coheight_eq_of_strictMono` | `(hf : StrictMono f) (h : ∀ a b, f a < b → ∃ a', a < a' ∧ f a' = b) : coheight a = coheight (f a)` | `Order/KrullDimension.lean:329` |
| `Order.height_eq_of_strictMono` | dual: `(h : ∀ a b, b < f a → ∃ a', a' < a ∧ f a' = b) : height a = height (f a)` — **this is the closed-immersion dimension lemma shape** | `Order/KrullDimension.lean:342` |
| `topologicalKrullDim` | `= krullDim (IrreducibleCloseds T)` | `Topology/KrullDimension.lean:39` |
| `ringKrullDim` | `= Order.krullDim (PrimeSpectrum R)` | `RingTheory/KrullDimension/Basic.lean:30` |
| `Ring.KrullDimLE n R` | abbrev, with `Ring.krullDimLE_iff : KrullDimLE n R ↔ ringKrullDim R ≤ n` | `KrullDimension/Basic.lean:34,39` |
| `Ideal.height`, `Ideal.FiniteHeight` | + `Ideal.finiteHeight_of_isNoetherianRing` (instance), `height_eq_zero_iff`, `IsLocalization.AtPrime.ringKrullDim_eq_height` | `RingTheory/Ideal/Height.lean:37,56,400; KrullsHeightTheorem.lean:271` |
| Krull's Hauptidealsatz | `Ideal.height_span_singleton_le_one`, `…_eq_one_of_mem_nonZeroDivisors` | `Ideal/KrullsHeightTheorem.lean:131,139` |
| **`ringKrullDim_stalk_eq_coheight`** | `{X : Scheme} (x : X) : ringKrullDim (X.presheaf.stalk x) = coheight x` (Stacks 02IZ) — **codim of a point = coheight = stalk dimension, all identified in the pin** | `AlgebraicGeometry/Properties.lean:372` |
| `idealHeight_eq_coheight` | `(R) (x : Spec R) : x.asIdeal.height = coheight x` | `Properties.lean:364` |
| `coheight_eq_of_isOpenImmersion` | codim invariant under open immersions (Stacks 02I4) | `Properties.lean:360` |
| `Topology.IsInducing.specializes_iff` | `f x ⤳ f y ↔ x ⤳ y` for inducing maps | `Topology/Inseparable.lean:176` |

**Not in Mathlib at all (grep: zero hits):** catenary/universally catenary,
dimension functions, biequidimensionality. Design consequence: never convert
between height- and coheight-grading; never claim `coheight_X = coheight_W +
codim(W)` (§7 F2, F5).

### 1c. Function fields, residue fields, order of vanishing

| Name | Signature | File:line |
|---|---|---|
| `Scheme.functionField` | `[IrreducibleSpace X] : CommRingCat := X.presheaf.stalk (genericPoint X)`; `Field` instance when `[IsIntegral X]` | `FunctionField.lean:37,51` |
| **`instance [IsIntegral X] (x : X) : IsFractionRing (X.presheaf.stalk x) X.functionField`** | every stalk sits in K(X) as a fraction ring | `FunctionField.lean:156` |
| `instance [IsIntegral X] : IsDomain (X.presheaf.stalk x)` | | `FunctionField.lean:171` |
| `Scheme.residueField x`, `Scheme.Hom.residueFieldMap`, `residue_residueFieldMap`, `Scheme.residue_surjective`, `Γevaluation` | residue-field pack | `ResidueField.lean:45,123,128,70,156` |
| `Scheme.Spec.residueFieldIso` | `(Spec R).residueField x ≅ .of x.asIdeal.ResidueField` | `ResidueField.lean:286` |
| `Ideal.ResidueField I` (`[I.IsPrime]`) | `:= IsLocalRing.ResidueField (Localization.AtPrime I)`; **`instance : IsFractionRing (R ⧸ I) I.ResidueField`**; `Ideal.ResidueField.map`; `RingHom.SurjectiveOnStalks.residueFieldMap_bijective` | `RingTheory/LocalRing/ResidueField/Ideal.lean:33,110,38,50` |
| `Ring.ord` | `(x : R) : ℕ∞ := Module.length R (R ⧸ span {x})` (Stacks 02MD); `ord_mul`, `ord_pow`, `ord_of_isUnit = 0`, `ord_of_irreducible = 1` (PIR) | `RingTheory/OrderOfVanishing/Basic.lean:36,106,143,205,215` |
| `Ring.ordMonoidWithZeroHom` | `[Nontrivial R] : R →*₀ ℤᵐ⁰` | `OrderOfVanishing/Basic.lean:238` |
| **`Ring.ordFrac`** | `[IsNoetherianRing R] [Ring.KrullDimLE 1 R] [Nontrivial R] [IsFractionRing R K] : K →*₀ ℤᵐ⁰` — multiplicative by construction; `ord_ne_top` for nonzerodivisors | `OrderOfVanishing/Basic.lean:325,308` |
| DVR comparison | `ord_eq_addVal`, `ordFrac_eq_valuation_inv` (**note the inverse!**), `ordFrac_irreducible = WithZero.exp 1`, `ordFrac_add` (ultrametric), `isUnit_iff_ordFrac_one_of_isDiscreteValuationRing` | `OrderOfVanishing/Noetherian.lean:90,184,188,212,196` |
| `isFiniteLength_quotient_span_singleton` | Noetherian + KrullDimLE 1 ⇒ `R ⧸ (x)` finite length | `OrderOfVanishing/Basic.lean:292` |
| `Module.length` | composition-series length | `RingTheory/Length.lean` (+ `LocalRing/Length.lean`, `FiniteLength.lean`) |
| `WithZero.exp/log` | `exp : M → Mᵐ⁰`, `log : Mᵐ⁰ → M` (junk `log 0 = 0`); notation `ℤᵐ⁰` is **scoped** (`open scoped WithZero`) | `Algebra/GroupWithZero/WithZero.lean:363,394,358` |
| `IsLocalization.AtPrime.orderIsoOfPrime` | `{p : Ideal S // p.IsPrime} ≃o {p : Ideal R // p.IsPrime ∧ p ≤ I}` for S = localization at I | `Localization/AtPrime/Basic.lean:145` |
| `Ideal.primeSpectrumQuotientOrderIsoZeroLocus` | `PrimeSpectrum (R ⧸ I) ≃o zeroLocus I` | `RingTheory/Spectrum/Prime/RingHom.lean:289` |
| `Scheme.fromSpecStalk` | `Spec 𝒪_{X,x} ⟶ X`, `IsPreimmersion` instance, **`range_fromSpecStalk : Set.range _ = {y | y ⤳ x}`** | `Stalk.lean:64,89,152` |
| `TopCat.Presheaf.exists_germ_eq` | every stalk element is a germ (old `germ_exist`, renamed 2026-05-16) | `Topology/Sheaves/Stalks.lean:436` |
| `Scheme.mem_basicOpen` | `x ∈ X.basicOpen f ↔ IsUnit (germ … f)` | `Scheme.lean:658` |

### 1d. Cycles carrier, morphism classes, free abelian groups

| Name | Signature | File:line |
|---|---|---|
| `Function.locallyFinsuppWithin U Y` / `Function.locallyFinsupp X Y` | structure (fun + support-in-U + locally finite); `FunLike`; `AddCommGroup` when `[AddCommGroup Y]`; `Lattice`; `single` (**namespace `Function.locallyFinsuppWithin`**, needs `DecidableEq X`); `ext`; `restrict` | `Topology/LocallyFinsupp.lean:48,61,125,397,161,147,584` |
| `LocallyFiniteSupport.finite_inter_support_of_isCompact` | compact ∩ support is finite | `LocallyFinsupp.lean:106` |
| `Function.locallyFinsupp.map` | `(f) (w : X → R) (hf : IsSpectralMap f) (c) : locallyFinsupp Y R`, value `∑ᶠ x ∈ f⁻¹' {z}, c x * w x`; `map_apply`, `map_id` (needs `∀ z, w z = 1`), `support_map_subset_of_forall_mem` | `LocallyFinsupp/Pushforward.lean:49,67,77,70` |
| `quasiCompact_iff_isSpectralMap`, `Scheme.Hom.isSpectralMap` | `[QuasiCompact f]` | `Morphisms/QuasiCompact.lean:49,52` |
| `IsClosedImmersion` | `extends SurjectiveOnStalks f` + `isClosedEmbedding`; instance for `IdealSheafData.subschemeι`; comp-stable | `Morphisms/ClosedImmersion.lean:45,93` |
| `IsProper` | `extends IsSeparated, UniversallyClosed, LocallyOfFiniteType` | `Morphisms/Proper.lean:42` |
| `AlgebraicGeometry.Flat`, `Smooth`, `SmoothOfRelativeDimension` | classes | `Morphisms/Flat.lean:42, Smooth.lean:62,135` |
| `FreeAbelianGroup.equivFinsupp` | `FreeAbelianGroup X ≃+ (X →₀ ℤ)` (noncomputable) | `Algebra/FreeAbelianGroup/Finsupp.lean:87` |
| `finite_of_finite_type_of_isJacobsonRing` | `[Field S] [IsJacobsonRing R] [Algebra.FiniteType R S] : Module.Finite R S` (Zariski-lemma family, root namespace) | `RingTheory/Jacobson/Ring.lean:676` |
| `Scheme.IdealSheafData` + `subscheme`/`subschemeι` | closed subschemes from ideal sheaf data; `Scheme.irreducibleComponent` (Noetherian, NOT reduced-induced) | `IdealSheaf/Basic.lean:65, Subscheme.lean:448,465, IrreducibleComponent.lean:63` |

**Missing from the pin (build or design around):** `Scheme.Hom.residueDegree`
(3-line vendor, §4 item 6); reduced-induced closed subscheme structure on a
closed subset (no radical for `IdealSheafData` — design dodges it entirely,
§3 D2); any Jacobson-scheme layer tying `LocallyOfFiniteType` to residue
fields (degree design dodges it, §4 item 9).

---

## 2. Probe receipt (all compiled against the pin)

Scratch file `chow_probe.lean` (session scratchpad; throwaway, do not ship;
rerun with `lake env lean <path>` from `hodge_pilot`). **Ten probes, zero
errors** on 2026-07-07:

1. `Cycle X R := Function.locallyFinsupp X R` + `AddCommGroup (Cycle X ℤ)` by `inferInstance`.
2. `codimSubgroup p : AddSubgroup (Cycle X ℤ)` — cycles supported on coheight-p points; full proof (pattern in §9 brief).
3. `Function.locallyFinsuppWithin.single x 1 : Cycle X ℤ` (under `classical`).
4. `[IsNoetherian X] → (support ⇑c).Finite` via `finite_inter_support_of_isCompact` + `CompactSpace.isCompact_univ`.
5. **`[IsIntegral X] [IsLocallyNoetherian X]`, `coheight x = 1` ⇒ `Ring.ordFrac (X.presheaf.stalk x) : X.functionField →*₀ ℤᵐ⁰` elaborates**, with `Ring.KrullDimLE 1` derived in two rewrites: `rw [Ring.krullDimLE_iff, ringKrullDim_stalk_eq_coheight, hx]`. Plus ℤ-extraction via `WithZero.log`.
6. Stage-2 shape: `Ring.ordFrac (R ⧸ q) : q.ResidueField →*₀ ℤᵐ⁰` elaborates given `[IsNoetherianRing R]` `[q.IsPrime]` `[Ring.KrullDimLE 1 (R ⧸ q)]` `[Nontrivial (R ⧸ q)]` (fraction-ring instance found automatically).
7. Vendored `residueDegree` (upstream text) compiles on the pin.
8. Vendored upstream pushforward `map` shape compiles on the pin.
9. `irreducibleSetEquivPoints : IrreducibleCloseds X ≃o X` for a Scheme — **no instance diamond** between `specializationOrder` and the scheme's global `Preorder`.
10. **Closed immersions have surjective `residueFieldMap`** — complete 12-line proof (inlined in §9); the CommRingCat elementwise idiom that works is `congrArg CommRingCat.Hom.hom` + `CommRingCat.hom_comp` + `RingHom.congr_fun` + `simp [RingHom.coe_comp]`.

Probe-learned parse gotchas: `ℤᵐ⁰` needs `open scoped WithZero`; `≫` needs
`open CategoryTheory`; don't write `⇑(f ≫ g)` for CommRingCat morphisms —
go through `.hom`.

---

## 3. Design decisions (settled)

**D1 — Carrier: adopt Raph-DG's shape verbatim.**
`Scheme.Cycle X R := Function.locallyFinsupp X R` in OUR namespace
(`HodgePilot`). NOT `Finsupp` (would diverge from upstream and lose the
non-quasi-compact generality for free), NOT `FreeAbelianGroup` (no useful
API for pointwise support reasoning). `AddCommGroup`, lattice order, `single`
all come free from the pin. **Never define anything named
`AlgebraicGeometry.AlgebraicCycle`** — it lands upstream in 4.32 and would
clash at the first bump.

**D2 — Points are the subvarieties.** A codim-p "integral closed subscheme"
is represented by its generic point (schemes are sober; probe 9's order iso
is the dictionary). We do NOT construct reduced-induced subscheme structures
(the pin can't); the interpretive bridge ships as an
`IrreducibleCloseds`-level equivalence plus docstring honesty (§7 F3).

**D3 — Grading by `Order.coheight` (codim) as an `AddSubgroup`, with the
`Order.height` (dim) variant defined by the same three-line pattern.**
Homogeneous cycle groups are subgroups of the one ambient group, not a
type-indexed family — mirrors the repo's lattice-first style (no cast layer,
no dependent grading; the graded-total-category memo lesson transfers). The
Hodge program consumes the codim grading and never converts (§1b note).

**D4 — Coefficients ℤ**, generalized to a `Semiring`/`AddCommGroup` R only
where it costs nothing (the carrier and subgroup layers).

**D5 — Order of vanishing = `Ring.ordFrac` on stalks.** Numeric order
`ordℤ := WithZero.log ∘ ordFrac` (junk 0 at 0 — harmless: div of the zero
"function" is 0). Both conventions gotchas recorded in §8 (G1, G2).

**D6 — Hypothesis policy.** Definitions total with junk values where
possible; theorems under `[IsIntegral X] [IsLocallyNoetherian X]`
(+ `[IsNoetherian X]` for finiteness statements). **No catenary hypotheses
anywhere** — statements that would need them are either restated
ungraded (§5), carried as explicit hypotheses, or deferred (§6).

---

## 4. STAGE 1 — `HodgePilot/Cycle.lean` (one agent-run, shippable)

Target: the group of algebraic cycles with codimension grading, generators,
Noetherian finiteness, the free-abelian-group theorem, closed-immersion
pushforward, degree for 0-cycles. Order of construction = order below;
**write the file to disk immediately and keep it compiling** (post-mortem
rule). Estimated 350–500 lines.

Imports (all probe-verified):
`Mathlib.AlgebraicGeometry.FunctionField`, `…AlgebraicGeometry.Noetherian`,
`…Properties`, `…ResidueField`, `…Morphisms.QuasiCompact`,
`…Morphisms.ClosedImmersion`, `Mathlib.Topology.LocallyFinsupp.Pushforward`,
`Mathlib.Algebra.FreeAbelianGroup.Finsupp`
(+ `Mathlib.RingTheory.OrderOfVanishing.Noetherian` only when Stage 2 starts).

1. **Carrier.** `abbrev Scheme.Cycle (X : Scheme.{u}) (R : Type v) [Zero R] :=
   Function.locallyFinsupp X R` + re-exported `single`, `ext`, support
   lemmas, `AddCommGroup` example-test. (Free.)

2. **Codim/dim of a point, named.** `noncomputable abbrev Scheme.codim (x : X) :
   ℕ∞ := Order.coheight x` and `Scheme.dimClosure (x) := Order.height x`,
   with the two bridge restatements as simp-available lemmas:
   `codim_eq_ringKrullDim_stalk` (from `ringKrullDim_stalk_eq_coheight`) and,
   for `[IsIntegral X]`, `codim_genericPoint = 0`
   (`Order.coheight_eq_zero.mpr isMax_top`-shape; VERIFY `isMax_top`
   spelling). Purpose: the module reads like Fulton, and downstream files
   never mention `coheight` raw.

3. **Graded subgroups.** `def Scheme.cyclesOfCodim (X) (p : ℕ∞) :
   AddSubgroup (Cycle X ℤ)` — probe-2 proof verbatim (carrier
   `{c | ∀ x ∈ Function.support ⇑c, Order.coheight x = p}`; `add_mem'` via
   `Function.support_add`; `neg_mem'` via `simpa`). Same pattern
   `cyclesOfDim`. Lemmas: `single_mem_cyclesOfCodim (h : coheight x = p)`,
   `mem_cyclesOfCodim_iff`. (~40 lines.)

4. **Noetherian finiteness.** `lemma Cycle.finite_support [IsNoetherian X]
   (c : Cycle X ℤ) : (Function.support ⇑c).Finite` — probe-3 proof verbatim.
   (Actually only `CompactSpace X` is used; state with `[CompactSpace X]` and
   provide the `[IsNoetherian X]` corollary — free generality.)

5. **HEADLINE: free abelian group theorem.** For `[CompactSpace X]`:
   ```
   noncomputable def Cycle.toFinsupp : Cycle X ℤ ≃+ (X →₀ ℤ)
   noncomputable def cyclesOfCodimEquiv (p : ℕ∞) :
       cyclesOfCodim X p ≃+ ({x : X // Order.coheight x = p} →₀ ℤ)
   noncomputable def cyclesOfCodimEquivFreeAbelian (p) :
       cyclesOfCodim X p ≃+ FreeAbelianGroup {x : X // Order.coheight x = p}
   ```
   Plan for `toFinsupp`: `toFun c := Finsupp.onFinset c.finite_support.toFinset ⇑c
   (by simp)`-shape (VERIFY `Finsupp.onFinset` signature: `(s : Finset α)
   (f : α → M) (hf : ∀ a, f a ≠ 0 → a ∈ s)` — standard); `invFun F :=
   ⟨F, by simp, fun z _ => ⟨Set.univ, Filter.univ_mem, (F.finite_toSet.subset
   (by simp)).inter_of_left _⟩⟩`-shape (a `Finsupp` has finite hence locally
   finite support; massage `supportLocallyFiniteWithinDomain'` — its exact
   Prop shape is `∀ z ∈ U, ∃ t ∈ 𝓝 z, (t ∩ support).Finite`, read it off
   `LocallyFinsupp.lean:48` before writing); both directions `DFunLike`-ext.
   Additivity: `map_add'` by `Finsupp.ext` + `rfl`-level coe lemmas.
   For the subtype version: conjugate `toFinsupp` with
   `Finsupp.subtypeDomain`/`Finsupp.extendDomain` OR (simpler, recommended)
   build it directly: same `onFinset` construction with subtype-valued
   support (the membership proof is exactly the `cyclesOfCodim` condition).
   Compose with `(FreeAbelianGroup.equivFinsupp _).symm` for the third def.
   FALLBACK if Finsupp friction eats the run: ship `toFinsupp` as an
   injective `AddMonoidHom` + `single`-generation lemma
   (`AddSubgroup.closure (single-image) = ⊤` via induction on finite
   support), and DOWNGRADE the public claim accordingly (§11 has both
   versions). Cut order: 5c, then 5b — never 5a.

6. **Vendored `residueDegree`** (upstream text, with attribution + a
   `-- DELETE after Mathlib ≥ 4.32 bump; upstream AlgebraicCycle.Basic` note):
   ```
   noncomputable def Scheme.Hom.residueDegree (f : X ⟶ Y) (x : X) : ℕ :=
     letI := (f.residueFieldMap x).hom.toAlgebra
     Module.finrank (Y.residueField (f x)) (X.residueField x)
   ```
   (probe 6) + `residueDegree_id = 1` (upstream proof:
   `rw [residueFieldMap_id]; exact CommSemiring.finrank_self _` — VERIFY the
   finrank-self name on the pin; fallback `Module.finrank_self`).

7. **Pushforward.** Vendor upstream's `map` specialized to the constant
   weight (Stage-1 simplification, honesty note §7 F6):
   ```
   noncomputable def Cycle.map (f : X ⟶ Y) [QuasiCompact f] (c : Cycle X ℤ) :
       Cycle Y ℤ :=
     Function.locallyFinsupp.map f (fun x => (f.residueDegree x : ℤ))
       f.isSpectralMap c
   ```
   (probe 7) + `map_apply` (rfl from upstream `map_apply`), additivity
   `map_add` (finsum distributivity over the fiber — plan:
   `finsum_mem_add_distrib` needs finiteness of the two supports *within the
   fiber*; that is exactly `locallyFiniteSupport.finite_inter_support_of_isCompact`
   applied to the fiber… CAUTION: fibers need not be compact. Correct route:
   additivity pointwise from `finsum` over the set
   `f⁻¹' {z} ∩ (support c₁ ∪ support c₂)` — finite because `{z}` is contained
   in a compact open (PrespectralSpace basis, as in upstream
   `map`'s own `supportLocallyFiniteWithinDomain'` proof); this is REAL WORK
   (~40 lines). If it drags, cut `map_add` (defer to Stage 3, where the
   weighted map gets its full API) and keep the definition + the
   closed-immersion lemmas, which don't need it.)
   `map_id`: from upstream pattern via `residueDegree_id`.

8. **Closed-immersion pushforward is coefficient-preserving.**
   - `lemma Scheme.Hom.residueFieldMap_surjective [IsClosedImmersion f] :
     Function.Surjective (f.residueFieldMap x)` — probe-10 proof VERBATIM
     (§9 has the full text).
   - `residueFieldMap_bijective` (add `RingHom.injective` for the field side)
     ⇒ `residueDegree_eq_one_of_isClosedImmersion`. Plan: promote the
     bijection to `≃+*` (`RingEquiv.ofBijective`), then `letI` the algebra
     and use `(LinearEquiv.ofBijective (Algebra.linearMap …) …)`-shape +
     `LinearEquiv.finrank_eq` + `Module.finrank_self` (VERIFY all three names;
     alternates: `Module.finrank_eq_one_iff_of_nonzero'`,
     `Algebra.toLinearEquiv…`). ~25 lines.
   - `lemma Cycle.map_single [IsClosedImmersion f] :
     Cycle.map f (single x n) = single (f x) n`. Plan: `ext z`; fiber of a
     closed embedding over `f x` is `{x}` (injectivity), finsum over a
     singleton (`finsum_mem_singleton`), `residueDegree_eq_one…`; other `z`:
     empty-fiber finsum. (~30 lines.)
   - STRETCH (cut freely): `lemma Order.height_eq_of_isClosedImmersion
     [IsClosedImmersion f] : Order.height (f x) = Order.height x` via
     `Order.height_eq_of_strictMono`: strict-mono from
     `Topology.IsInducing.specializes_iff` (closed immersions are inducing);
     the surjectivity-below hypothesis from
     `b < f a ⟹ b ∈ closure {f a} = f '' closure {a} ⊆ range f`
     (`IsClosedEmbedding.closure_image_eq`? VERIFY name; alternates
     `IsClosedMap.closure_image_subset` + antisymmetry). Corollary: graded
     pushforward `map f : cyclesOfDim d Z →+ cyclesOfDim d X`. If the
     closure-image lemma hunt stalls, state the graded corollary with
     hypothesis `(h : ∀ x ∈ support c, height (f x) = height x)` and move on.

9. **Degree of 0-cycles over a field.** Route through `toFinsupp` (synergy
   with item 5): for `k : Type u` `[Field k]`, `[CompactSpace X]`, and
   `inst : X.Over (Spec (CommRingCat.of k))`:
   ```
   noncomputable def Cycle.degree (c : Cycle X ℤ) : ℤ :=
     (Cycle.toFinsupp c).sum fun x n => n * (Module.finrank k (X.residueField x))
   ```
   with the k-algebra structure on `κ(x)` via
   `((Scheme.ΓSpecIso (.of k)).inv ≫ (X ↘ Spec (.of k)).appTop ≫ X.Γevaluation x).hom.toAlgebra`
   (all three components verified: `ΓSpecIso` exists — VERIFY exact
   namespace `Scheme.ΓSpecIso`; `Γevaluation` at `ResidueField.lean:156`
   region; `Scheme.Over`/`X ↘ Y` in `Over.lean`). Additivity from
   `Finsupp.sum_add_index` (weights are additive in n). `degree_single`.
   Junk-value honesty (§7 F7): `finrank = 0` when infinite — the DEFINITION
   is total; positivity/finiteness for closed points on finite-type X
   (`finite_of_finite_type_of_isJacobsonRing`) is deliberately Stage 3.
   FALLBACK: if the `Over`/algebra plumbing fights back, ship
   `degree` parameterized by an arbitrary weight `w : X → ℤ`
   (`weightedDegree w c := (toFinsupp c).sum fun x n => n * w x`, an
   `→+` in c) and instantiate the geometric weight in Stage 3. This
   preserves the API shape at near-zero cost.

10. **Tail of file:** module docstring (credit Raph-DG's carrier +
    order-of-vanishing infrastructure explicitly), `#lint`-clean, audit
    lines for Tier4 integration listed in the final report (house pattern).

**NOT in Stage 1** (resist scope creep): anything with `ordFrac`; rational
equivalence; `IsProper`/`Flat`; graded pushforward beyond item 8's stretch;
Weil-divisor special-casing (p = 1 naming can wait for Stage 2).

---

## 5. STAGE 2 — rational equivalence (two runs: 2a = div, 2b = finiteness + subgroup)

Fulton §1.3: for W an integral closed subscheme of codim p−1 with generic
point `w`, and `f ∈ K(W)ˣ`, `div(f) = Σ_V ord_V(f)·[V]` over codim-1
subvarieties V of W. Our translation, fully point-based:

- `K(W) = X.residueField w` — because the function field of the reduced
  closed subscheme with generic point w IS κ(w). No subscheme is constructed.
- "codim-1 subvariety V of W" = point `x` with `x ⋖ w` (covering relation in
  the specialization order; probe 1 confirms `⋖` elaborates on scheme points).
- The local ring `O_{W,V}` = `(X.presheaf.stalk x) ⧸ q_w`, where `q_w` is the
  prime of the stalk corresponding to the generization `w` of `x`; its
  fraction field is κ(w) via the pin's
  `IsFractionRing (R ⧸ q) q.ResidueField` instance + a κ-transport.

### Exists (verified) vs build

**EXISTS** (all §1 receipts): `Ring.ordFrac` + lemma pack; stalk instances
(domain, Noetherian, fraction-ring-in-K(X)); the probe-4 `KrullDimLE 1`
two-rewrite derivation; `Ideal.ResidueField` + its `IsFractionRing` instance +
`Spec.residueFieldIso`; `fromSpecStalk` (`IsPreimmersion`) +
`range_fromSpecStalk = generizations`; `IsLocalization.AtPrime.orderIsoOfPrime`;
`Ideal.primeSpectrumQuotientOrderIsoZeroLocus`; `Order.coheight_add_one_le`;
`finite_irreducibleComponents_of_isNoetherian`; `exists_germ_eq`;
`mem_basicOpen`; probe-10 surjectivity pattern.

**BUILD — the bridging lemmas** (each with plan):

**B1. The stalk-primes ↔ generizations dictionary at a covering pair.**
For `x ⋖ w` define `q x w : Ideal (X.presheaf.stalk x)` — recommended
construction: pick (noncomputably, via `range_fromSpecStalk`) the point
`w' : Spec (X.presheaf.stalk x)` with `(X.fromSpecStalk x) w' = w`; set
`q := w'.asIdeal`. Then prove:
- (i) `Ring.KrullDimLE 1 ((X.presheaf.stalk x) ⧸ q)`. Plan: primes of the
  quotient ≃o `zeroLocus q` (`primeSpectrumQuotientOrderIsoZeroLocus`);
  primes of the stalk ≃o `{p // p.IsPrime ∧ p ≤ m_x}` — but more useful
  topologically: `fromSpecStalk` is an embedding onto the generization set
  `{y | y ⤳ x} = {y | x ≤ y}`, so primes over `q` inside the stalk
  correspond to points `y` with `x ≤ y ≤ w`; `x ⋖ w` says this poset is the
  two-element chain; `krullDim ≤ 1` follows by `Order.krullDim` monotonicity
  along the order isos (`Order.krullDim_eq_of_orderIso` — used at
  `Properties.lean:379`, so it exists). This is the fiddliest single lemma of
  2a; budget half the run. FALLBACK: define `ord` with the `KrullDimLE`
  fact as a hypothesis-carrying `def` and discharge it in 2b — do NOT let it
  block the file.
- (ii) κ-transport: `q.ResidueField ≃+* X.residueField w`. Plan:
  `fromSpecStalk` is `IsPreimmersion` hence `SurjectiveOnStalks`;
  its `residueFieldMap` at `w'` is bijective (probe-10 pattern gives
  surjective; injective free for field homs); compose with
  `Scheme.Spec.residueFieldIso` on the Spec side. All three pieces verified
  in §1; the assembly is CommRingCat-plumbing (use the probe-10 elementwise
  idiom, G6).

**B2. The order function and pointwise div.**
```
noncomputable def ordAt (x w : X) (h : x ⋖ w) : (X.residueField w) →*₀ ℤᵐ⁰ :=
  (Ring.ordFrac ((X.presheaf.stalk x) ⧸ q x w)).comp (κ-transport …)
noncomputable def divFun (w : X) (f : X.residueField w) : X → ℤ :=
  fun x => if h : x ⋖ w then WithZero.log (ordAt x w h f) else 0
```
Pointwise pack (all from `ordFrac` being a `→*₀` + `WithZero.log` mul lemma —
VERIFY `WithZero.log_mul`-shape name): `divFun_mul` (= add, for f, g ≠ 0),
`divFun_one = 0`, `divFun_inv = -`.

**B3. THE theorem of Stage 2: local finiteness of div**
(`Stacks 31.26.4` analogue). `[IsIntegral X] [IsNoetherian X]`,
`w : X`, `f ≠ 0`:
`(Function.support (divFun w f)).Finite` (finite, not just locally finite —
X is Noetherian). Worked plan, runs ENTIRELY in X's specialization order (no
subspace transport — this is the memo's key proof-design):

1. Choose affine open `U ∋ w`, `A := Γ(X, U)`, `p_w := hU.primeIdealOf w`.
   κ(w) is the fraction field of `A ⧸ p_w'` (via `Spec.residueFieldIso` +
   the `IsAffineOpen.isLocalization_stalk` route — same technology as
   `FunctionField.lean:141–169`, mirror it).
2. Write `f = a/b` with `a, b ∈ A ⧸ p_w` nonzero (`IsFractionRing.div_surjective`).
3. Let `Z := (closure {w} ∩ zeroLocusish(a·b)) ∪ (closure {w} \ U)` — closed,
   and `w ∉ Z` (a, b nonzero in the domain `A ⧸ p_w`).
4. Claim: `x ⋖ w` and `divFun w f x ≠ 0` ⟹ `x ∈ Z`. Contrapositive: if
   `x ∈ U`, `x ≤ w`, and a, b are "units at x rel w", then the images of a, b
   in `(stalk x) ⧸ q` are units, so `ordAt … f = 1` by
   `Ring.ord_of_isUnit`-composition (`map_mul`, `map_inv` of the `→*₀`).
   The unit step is `mem_basicOpen`-technology pushed through the quotient
   (localization of quotient = quotient of localization — the
   `Ideal.ResidueField` file's `IsScalarTower` instances carry this; MEDIUM).
5. Points `x ⋖ w` inside the closed set Z are generic points of irreducible
   components of `Z' := Z ∩ closure {w}`: given such x, its component-generic
   point c satisfies `x ≤ c ≤ w` (c ∈ closure{w} means `c ≤ w`) and `c ≠ w`
   (w ∉ Z'); covering kills the middle: `x = c`. So
   `support ⊆ genericPoints(components of Z')` — finite by
   `finite_irreducibleComponents_of_isNoetherian` on the closed subspace
   (or: components of a closed subset of a Noetherian space, via
   `NoetherianSpace` instance on subsets — VERIFY
   `TopologicalSpace.NoetherianSpace.set`-shape instance; it exists for
   Noetherian spaces).

**B4. Assembly.** `div (w) (f) (hf : f ≠ 0) : Cycle X ℤ` from B2 + B3;
`Scheme.rationallyTrivial (p : ℕ∞) : AddSubgroup (Cycle X ℤ) :=
AddSubgroup.closure {div w f hf | Order.coheight w = p - 1 …} ⊓
(cyclesOfCodim X p).toAddSubgroup`-shape — **note the deliberate ungraded
dodge**: without catenary hypotheses, `x ⋖ w` does not force
`coheight x = coheight w + 1`, so `div w f` is defined in the ambient group
and rational equivalence in codim p is *cut out* by intersecting with
`cyclesOfCodim` (§7 F5; equals Fulton on varieties). Watch the ℕ∞
subtraction (`p - 1` junk at 0 and ⊤): spell the condition
`Order.coheight w + 1 = p` instead — total and correct.

---

## 6. STAGE 3 — CH^p and functoriality (statement-level scoping only)

- `def Scheme.ChowGroup (p) := cyclesOfCodim X p ⧸ (rationallyTrivial X p).addSubgroupOf _`
  (`QuotientAddGroup` machinery; all pin-standard).
- Statements to write (proofs are follow-on blocks, some multi-run):
  - **Proper pushforward.** Weighted `map` with Fulton's dimension test
    (upstream `mapCoeff` with `wx = wy = Order.height`), `[IsProper f]`;
    functoriality `map_comp` (Stacks 02R6-shape); descent to CH:
    `f_*(div) = div(norm)` — **Fulton Prop 1.4 / Stacks 02RS. This is the
    single hardest theorem in the entire block** (needs
    `Algebra.norm`/`Algebra.intNorm` on fraction-field extensions + length
    calculus `Module.length` vs finite extensions; Mathlib has `Algebra.norm`
    and `RamificationInertia` — ingredients exist but the assembly is a
    paper-sized formalization). State; do not attempt.
  - **Flat pullback** `[Flat f]` (+ relative-dimension bookkeeping;
    `SmoothOfRelativeDimension` exists, a flat analogue may need building);
    multiplicities = lengths of fiber-ring quotients; `pullback_comp`,
    proper-flat compatibility (statement only).
  - **Degree descends to CH_0** for X proper over k (needs Fulton 1.4 for
    the structure map — same wall).
  - **Excision right-exactness** `CH(Z) → CH(X) → CH(X \ Z) → 0`
    (statement; restriction map = `Function.locallyFinsupp.restrict` +
    open-immersion codim invariance `coheight_eq_of_isOpenImmersion` —
    the pin already holds both halves of the *cycle-level* map).
  - Cycle class map: block 10, out of scope here; CH^p is its domain.

**Where the real difficulty lives (be ruthless):**
1. **Fulton Prop 1.4** (pushforward ∘ div compatibility) — the block-sinker;
   everything else in Stages 1–2 is bounded work with pin-verified
   ingredients. Nothing in Stage 1–2 depends on it.
2. **Dimension-theory bookkeeping without catenary** — solved by design
   (ungraded div + intersect-to-grade; height-graded pushforward; no
   height↔coheight conversion ever).
3. **Order-of-vanishing well-definedness** — historically the feared item;
   **retired**: Raph-DG's length-based `ord`/`ordFrac` is already in the pin
   with the multiplicativity proved. We consume it (probes 5–6).
4. B1(i)'s interval-dimension lemma — fiddly but locally contained, with a
   hypothesis-carrying fallback that cannot block a run.

---

## 7. Honest fidelity divergences from Fulton

- **F1.** Cycles = locally-finite-support functions (Stacks ch. 42 / upstream
  Mathlib convention), not finite formal sums. Equivalent on Noetherian
  schemes — Stage 1 item 5 *proves* the equivalence (that's the free-abelian
  theorem).
- **F2.** Fulton grades by dimension; the Hodge program (and our Z^p) grades
  by codimension = `Order.coheight`. Both gradings are provided; NO
  conversion lemma is claimed (needs catenary/biequidimensional theory absent
  from Mathlib). On smooth projective varieties the codim grading is the
  right one and never converts.
- **F3.** "Integral closed subscheme" is represented by its generic point;
  the reduced-induced scheme structure is never constructed (pin has no
  radical ideal-sheaf machinery). Bridge shipped at the
  `IrreducibleCloseds ≃o points` level.
- **F4.** Rational functions on W live in `X.residueField w` (= Frac of the
  honest coordinate rings; standard), not in a sheaf of rational functions.
- **F5.** div lands in the ungraded cycle group; codim-p rational
  equivalence is cut out by intersection (§5 B4). Agrees with Fulton for
  varieties (catenary); on pathological schemes ours is the conservative
  subgroup.
- **F6.** Stage-1 pushforward uses the constant-weight specialization
  (correct for closed immersions and finite morphisms — residue degree only);
  Fulton's dimension test (kill positive-dimensional fibers) enters with the
  weighted map in Stage 3, matching upstream's `mapCoeff` design.
- **F7.** `degree` uses junk-value `finrank` (0 when infinite); positivity/
  finiteness at closed points of finite-type schemes is a deferred theorem
  (`finite_of_finite_type_of_isJacobsonRing` is the pin-side key), not a
  definitional guarantee.

---

## 8. Gotchas for this block (new; §8 master ledger still applies)

- **G1 (conventions).** `Ring.ordFrac = (valuation)⁻¹` on DVRs
  (`ordFrac_eq_valuation_inv`) — ordFrac of a uniformizer is `exp 1`, of a
  unit is `1`. And ℕ∞'s ⊤ vs ℤᵐ⁰'s 0 are OPPOSITE ends of their orders —
  every ≤ statement must say which codomain it's in (the OrderOfVanishing
  docstrings warn about exactly this; `Ring.ord_le_iff` is the bridge).
- **G2 (notation).** `ℤᵐ⁰` is scoped: `open scoped WithZero`. `≫` needs
  `open CategoryTheory`. Both produced bare "expected token" parse errors in
  the probe.
- **G3 (order direction).** On scheme points `x ≤ y ↔ y ⤳ x ↔ x ∈ closure{y}`;
  generic = ⊤; codim = `coheight`, dim of closure = `height`. Getting this
  backwards typechecks and proves garbage — write the two abbrevs of §4
  item 2 first and use only them.
- **G4 (no diamond, confirmed).** `irreducibleSetEquivPoints` works against
  the scheme's global `Preorder` instance (probe 8) — don't re-derive a
  `specializationOrder` locally.
- **G5 (namespaces).** `single` is `Function.locallyFinsuppWithin.single`
  (returns a `locallyFinsupp`); pushforward arg order is
  `map f w hf c`; `germ_exist` is now `exists_germ_eq` (renamed 2026-05-16).
- **G6 (CommRingCat elementwise).** Never fight `⇑(f ≫ g)`. Idiom:
  `congrArg CommRingCat.Hom.hom h` → `rw [CommRingCat.hom_comp, …]` →
  `RingHom.congr_fun … b` → `simp only [RingHom.coe_comp, Function.comp_apply]`.
  (Probe 10, compiled.)
- **G7 (bump safety).** Never define in `AlgebraicGeometry.AlgebraicCycle`'s
  namespace or name; mark vendored decls (`residueDegree`, `map`-shape) with
  delete-on-bump comments. The three load-bearing pin files
  (`LocallyFinsupp*`, `OrderOfVanishing*`, `Properties`) are byte-identical
  in spirit pin→rc (rc's cycle file imports them unchanged) — re-diff at
  each bump.
- **G8 (ℕ∞ arithmetic).** Avoid `p - 1` on `ℕ∞` (junk at 0/⊤); state
  codim conditions additively (`coheight w + 1 = p`).
- **G9 (`DecidableEq` on points).** `single` needs it; use `classical` in
  defs, never add `[DecidableEq X]` to public signatures.

---

## 9. Builder-agent brief — Stage 1 (ready to hand)

> **Mission.** Create `HodgePilot/Cycle.lean` in
> `C:\Users\Booker\Desktop\hodge\hodge_pilot`: the group of algebraic cycles
> on a scheme, graded by codimension, with the free-abelian-group theorem on
> Noetherian schemes, pushforward along closed immersions, and a degree map
> for zero-cycles. Zero sorries — CUT scope instead (cut order at the
> bottom). Do NOT touch any existing file (main session wires imports +
> audit). Do NOT spawn sub-agents. Write the file to disk in the first ten
> minutes and keep it compiling after every addition
> (`lake env lean HodgePilot/Cycle.lean` from the repo root; grep the WHOLE
> log for `error` — tail lies under parallel error recovery).
>
> **Read first:** `chow_design_memo.md` §§1,3,4,8 (this memo);
> `PROJECT_NOTES.md` §8 (gotcha ledger). Mathlib pin is
> `.lake/packages/mathlib` (v4.31.0/fabf563a) — grep it for every name you
> did not see in the memo's §1 tables; names drift.
>
> **Imports** (all verified to exist and to be sufficient for the probes):
> `Mathlib.AlgebraicGeometry.FunctionField`,
> `Mathlib.AlgebraicGeometry.Noetherian`,
> `Mathlib.AlgebraicGeometry.Properties`,
> `Mathlib.AlgebraicGeometry.ResidueField`,
> `Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact`,
> `Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion`,
> `Mathlib.Topology.LocallyFinsupp.Pushforward`,
> `Mathlib.Algebra.FreeAbelianGroup.Finsupp`.
> Namespace `HodgePilot`; `open AlgebraicGeometry CategoryTheory Order
> TopologicalSpace`; module docstring credits Raphael Douglas Giles for the
> `locallyFinsupp` carrier + pushforward and order-of-vanishing
> infrastructure this builds on, and notes the vendored decls are deleted at
> the ≥4.32 bump (upstream `AlgebraicGeometry.AlgebraicCycle`).
>
> **Deliverables, in order** (signatures in memo §4; compiled starter code
> below):
> 1. `Scheme.Cycle X R := Function.locallyFinsupp X R` (abbrev) + AddCommGroup
>    smoke-test `example`.
> 2. `Scheme.codim x := Order.coheight x`, `Scheme.dimClosure x :=
>    Order.height x` (abbrevs) + `codim_eq_ringKrullDim_stalk` restatement.
> 3. `Scheme.cyclesOfCodim X p : AddSubgroup (Cycle X ℤ)` + `cyclesOfDim` +
>    `single_mem` lemmas — use the compiled block below.
> 4. `Cycle.finite_support [CompactSpace X]` + `[IsNoetherian X]` corollary.
> 5. HEADLINE `Cycle.toFinsupp : Cycle X ℤ ≃+ (X →₀ ℤ)` ([CompactSpace X]),
>    `cyclesOfCodimEquiv p : cyclesOfCodim X p ≃+ ({x // codim x = p} →₀ ℤ)`,
>    `…EquivFreeAbelian` via `FreeAbelianGroup.equivFinsupp`. Plan §4.5;
>    read `Function.locallyFinsuppWithin`'s constructor fields off
>    `Topology/LocallyFinsupp.lean:48` before writing `invFun`.
> 6. Vendored `Scheme.Hom.residueDegree` + `residueDegree_id` (memo §4.6).
> 7. `Cycle.map f [QuasiCompact f]` (memo §4.7) + `map_id`; `map_add` only if
>    time allows (its finsum bookkeeping is the priciest lemma — see plan).
> 8. `residueFieldMap_surjective [IsClosedImmersion f]` (compiled proof
>    below), `residueDegree_eq_one_of_isClosedImmersion`,
>    `Cycle.map_single [IsClosedImmersion f] : map f (single x n) = single (f x) n`.
> 9. `Cycle.weightedDegree (w : X → ℤ) : Cycle X ℤ →+ ℤ` via `toFinsupp` +
>    `Finsupp.sum`; then geometric `Cycle.degree` over a field k with
>    `[X.Over (Spec (CommRingCat.of k))]` per memo §4.9 — if the `Over`
>    plumbing fights, ship `weightedDegree` only.
> 10. End-of-file audit `example`s: `#guard`-free; report the declaration
>    list + `#print axioms` results for every public decl in your final
>    message (expect exactly propext/Classical.choice/Quot.sound).
>
> **Compiled starter code** (these EXACT blocks passed `lake env lean` on the
> pin today — reuse verbatim, adjusting names/namespaces):
>
> ```lean
> open scoped WithZero  -- only when Stage-2 preview needed; else omit
>
> abbrev Cycle (X : Scheme.{u}) (R : Type v) [Zero R] := Function.locallyFinsupp X R
>
> def codimSubgroup (X : Scheme.{u}) (p : ℕ∞) : AddSubgroup (Cycle X ℤ) where
>   carrier := {c | ∀ x ∈ Function.support ⇑c, Order.coheight x = p}
>   zero_mem' := by intro x hx; simp at hx
>   add_mem' {a b} ha hb := by
>     intro x hx
>     have : x ∈ Function.support ⇑a ∪ Function.support ⇑b := by
>       have h := Function.support_add (f := ⇑a) (g := ⇑b)
>       exact h (by simpa using hx)
>     rcases this with h | h
>     · exact ha x h
>     · exact hb x h
>   neg_mem' {a} ha := by intro x hx; exact ha x (by simpa using hx)
>
> example (X : Scheme.{u}) [IsNoetherian X] (c : Cycle X ℤ) :
>     (Function.support ⇑c).Finite := by
>   have h := c.locallyFiniteSupport.finite_inter_support_of_isCompact
>     (W := Set.univ) CompactSpace.isCompact_univ
>   simpa using h
>
> noncomputable def residueDegree {X Y : Scheme.{u}} (f : X ⟶ Y) (x : X) : ℕ :=
>   letI := (f.residueFieldMap x).hom.toAlgebra
>   Module.finrank (Y.residueField (f x)) (X.residueField x)
>
> noncomputable def mapCycle {X Y : Scheme.{u}} (f : X ⟶ Y) [QuasiCompact f]
>     (c : Cycle X ℤ) : Cycle Y ℤ :=
>   Function.locallyFinsupp.map f (fun x => (residueDegree f x : ℤ))
>     f.isSpectralMap c
>
> example {X Y : Scheme.{u}} (f : X ⟶ Y) [IsClosedImmersion f] (x : X) :
>     Function.Surjective (f.residueFieldMap x) := by
>   intro y
>   obtain ⟨a, ha⟩ := X.residue_surjective x y
>   obtain ⟨b, hb⟩ := f.stalkMap_surjective x a
>   refine ⟨Y.residue (f x) b, ?_⟩
>   have h2 := congrArg CommRingCat.Hom.hom
>     (Scheme.residue_residueFieldMap (f := f) (x := x))
>   rw [CommRingCat.hom_comp, CommRingCat.hom_comp] at h2
>   have h3 := RingHom.congr_fun h2 b
>   simp only [RingHom.coe_comp, Function.comp_apply] at h3
>   rw [← ha, ← hb]
>   exact h3
> ```
>
> **Gotchas in force:** memo §8 G2–G9; ledger §8 of PROJECT_NOTES (BOM-free
> UTF-8 when writing the file from PowerShell — use
> `[System.IO.File]::WriteAllText` or the Write tool, never
> `Set-Content`); `omit`/`set_option … in` before docstrings; grep-verify
> any name not in memo §1.
>
> **Cut order under time pressure** (never sorry): 9-geometric (keep
> `weightedDegree`) → 8-stretch height lemma (keep hypothesis-carrying
> graded corollary) → 7 `map_add` → 5c FreeAbelianGroup composite (keep 5a/5b)
> → 5b subtype equiv (keep 5a `toFinsupp` + injectivity + a
> `single`-generation lemma). Items 1–4, 6, and 8's `map_single` are the
> non-negotiable core.
>
> **Final report format:** declaration list with one-line statements; axiom
> audit per declaration; which stretch items were cut and why; any name
> drift discovered (for the ledger); the exact `lake env lean` invocation
> that is green.

---

## 10. Risk register — top 3 block-sinkers, each with a probe to run FIRST

**R1. Fulton Prop 1.4 (proper pushforward commutes with div) proves too
expensive, stranding CH^p functoriality (Stage 3).**
Likelihood medium, impact high — it is THE known wall; CH^p as a
*definition* (Stages 1–2) survives regardless, but "Chow functor" claims
would be capped at statement level for a paper cycle.
*Probe:* one cheap-model day: write the STATEMENT of Stacks 02RS in Lean
against the pin (norm map `Algebra.norm`/`Algebra.intNorm` on
`K(W')/K(W)` for a finite dominant morphism-of-points setup) and inventory
what fails to even statement-typecheck. If the statement won't elaborate
in a day, plan Stage 3 as statement-only and say so publicly.

**R2. The interval-dimension lemma B1(i) (KrullDimLE 1 for stalk-quotients
at covering pairs) resists the order-iso assembly, undermining Stage-2's
`ordAt`.** Likelihood low-medium (all four ingredient isos verified in the
pin; only the gluing is untested), impact high for Stage 2 (not Stage 1).
*Probe:* half-day scratch compile: for `R` Noetherian local domain and
`w' : PrimeSpectrum R` with `w'.asIdeal ⋖ maximalIdeal`-shape hypothesis,
derive `Ring.KrullDimLE 1 (R ⧸ w'.asIdeal)` via
`primeSpectrumQuotientOrderIsoZeroLocus` + `Order.krullDim_eq_of_orderIso` +
`Order.krullDimLE_iff`. If it compiles, Stage 2a is de-risked end-to-end
(everything else already compiled in probes 5–6).

**R3. Upstream collision: Raph-DG lands graded cycles/divisors/Chow in
Mathlib before we publish, or reshapes the carrier under us.**
Likelihood medium over a 6-month horizon (his PRs #38472/#38953 are
divisor-flavored, Apr–May 2026; the rc still has only the 79-line file),
impact strategic (priority claim), not technical (our layer is
carrier-compatible by design D1 and converts to a PR).
*Probe:* before EACH stage run: 15 minutes — diff
`Mathlib/AlgebraicGeometry/AlgebraicCycle/` + grep
`WeilDivisor|RationalEquiv|Chow` on current mathlib master (bump worktree or
GitHub), and check the two PR numbers. If he ships first: pivot the same
memo into "graded layer + rational equivalence PR on top of upstream cycles"
— the design was chosen so that this costs a namespace rename, not a
redesign.

(Watchlist, below top-3: the `Finsupp`-equiv friction in Stage 1 item 5 —
mitigated by the staged fallback and cut order; `map_add` finsum
bookkeeping — cuttable; both are run-level risks, not block-sinkers.)

---

## 11. Entitled public-claim sentence (Stage 1)

If Stage 1 lands in full (items 1–9):

> "We define the group Z^p(X) of codimension-p algebraic cycles on an
> arbitrary scheme in Lean 4 — with locally-finite supports, following the
> carrier design Mathlib itself adopted for ungraded cycles — and prove that
> on a Noetherian scheme it is the free abelian group on the codimension-p
> points (equivalently, integral closed subschemes), with pushforward along
> closed immersions and a degree homomorphism on zero-cycles over a field."

If the free-abelian equiv is cut to the fallback (5a only), the entitled
sentence weakens to: "…and prove that on a Noetherian scheme every cycle is
a finite ℤ-combination of prime cycles, with pushforward along closed
immersions…" — do not claim "free abelian group" in that case. Never claim
"Chow groups", "intersection theory", or "Fulton Chapter 1" at Stage 1; the
entitled Stage-2 ceiling (if it lands) is "rational equivalence via
order-of-vanishing at codimension-one points, for integral Noetherian
schemes", and CH^p may be named only when the quotient is DEFINED (Stage 3),
with functoriality explicitly flagged as statement-level.
