# Build memo: `HodgePilot/Div.lean` — Chow campaign Stage 2, RUN 1 (SHIPPED)

Produced 2026-07-08 by the Stage-2 RUN-1 builder agent, per the Stage-2 design
in `chow_design_memo.md` §5 and the Stage-2 interface at the end of
`cycle_design_memo.md`. Records decisions, the R2 probe outcome, and the exact
interface RUN 2 (local finiteness) consumes. Read `chow_design_memo.md` first
for design rationale; this memo assumes it.

## Outcome

**ALL RUN-1 deliverables landed, ZERO cuts, ZERO sorries, first-try green
build.** 38 public declarations in `HodgePilot/Div.lean` (536 lines), every
one kernel-audited to exactly `[propext, Classical.choice, Quot.sound]`.
Green under `lake build HodgePilot.Div` (2640 jobs); full logs grepped —
no errors, no warnings. File is UNCOMMITTED (`??` in git status); main
session integrates (import into `HodgePilot.lean`, audit lines into
`Tier4.lean`, commit, push). Import line: `import HodgePilot.Div`.

Beyond the brief (all cheap, all landed): `divFun_div`/`div_div`
(quotient shape — exactly what RUN 2's `f = a/b` reduction consumes),
`divFun_pow`, `finite_support_divFun_div`, the **exact** support equality
`support_div` (not just the inclusion), the definitional unfolding lemma
`ordAt_apply` for downstream computation, and
`residueFieldMap_bijective_of_surjectiveOnStalks` at `SurjectiveOnStalks`
generality (strictly generalizes Cycle.lean's closed-immersion version).

## R2 probe: GREEN — no fallback needed

The memo's risk-register R2 probe (interval-dimension lemma) was run as a
scratch compile BEFORE the module, per instructions. **It compiled**, so
Stage 2a is de-risked end-to-end and `ordAt` carries no hypothesis-baggage.
Two better-than-expected discoveries made it easy:

1. `ringKrullDim_quotient (I) : ringKrullDim (R ⧸ I) = Order.krullDim
   (PrimeSpectrum.zeroLocus (R := R) I)` **already exists** in the pin
   (`RingTheory/KrullDimension/NonZeroDivisors.lean:32`) — no hand assembly
   of `primeSpectrumQuotientOrderIsoZeroLocus` + `krullDim_eq_of_orderIso`.
2. `Order.krullDim_le_one_iff : krullDim α ≤ 1 ↔ ∀ x, IsMin x ∨ IsMax x`
   (`Order/KrullDimension.lean:633`) is Preorder-general and turns the
   two-element-chain argument into a four-line case split.

The abstract form is shipped as `HodgePilot.krullDimLE_one_quotient` (local
ring, prime `q`, hypothesis "every prime over `q` is `q` or the maximal
ideal" ⟹ `Ring.KrullDimLE 1 (R ⧸ q)`); the scheme-glued form is
`HodgePilot.Scheme.krullDimLE_one_stalkQuotient` (covering pair `x ⋖ w` on
any scheme — no Noetherian hypothesis needed for the dimension bound itself).

## What the module contains (shipped names)

Namespace `HodgePilot` / `HodgePilot.Scheme` (N3-style: call qualified or
`open HodgePilot.Scheme` downstream). `X : Scheme.{u}` throughout;
`[IsLocallyNoetherian X]` from `ordAt` on (section variable — everything
above it is hypothesis-free).

| memo §5 sketch | shipped |
|---|---|
| `q x w` via `range_fromSpecStalk` + choice | `generizationPt (h : w ⤳ x) : Spec (X.presheaf.stalk x)` — **explicit, no choice**: `Spec.map (X.presheaf.stalkSpecializes h) (closedPoint 𝒪_{X,w})`; the ideal is `(generizationPt h).asIdeal`; `fromSpecStalk_generizationPt : X.fromSpecStalk x (generizationPt h) = w` (`@[simp]`) |
| B1(i) KrullDimLE 1 | `krullDimLE_one_quotient` (abstract) + `eq_generizationPt_or_eq_closedPoint` (interval dictionary) + `krullDimLE_one_stalkQuotient` |
| B1(ii) κ-transport | `residueFieldEquivGenerization (h : w ⤳ x) : X.residueField w ≃+* ((generizationPt h).asIdeal).ResidueField` (via `residueFieldCongr` ⬝ bijective `residueFieldMap` of `fromSpecStalk` ⬝ `Scheme.Spec.residueFieldIso`); bijectivity from new `Scheme.Hom.residueFieldMap_bijective_of_surjectiveOnStalks` |
| B2 `ordAt` | `ordAt (h : x ⋖ w) : X.residueField w →*₀ ℤᵐ⁰` = `Ring.ordFrac (𝒪_{X,x} ⧸ q) ∘ κ-transport`; `ordAt_apply` (rfl-unfolding), `ordAt_ne_zero (hf : f ≠ 0)` |
| B2 `divFun` | `divFun (w) (f) : X → ℤ` = `fun x => if h : x ⋖ w then WithZero.log (ordAt h f) else 0`; pack: `divFun_apply_of_covby/_not_covby`, `divFun_zero/_one` (`@[simp]`), `divFun_mul (hf hg)`, `divFun_inv` (unconditional), `divFun_div (hf hg)`, `divFun_pow` (ℕ, unconditional), `divFun_ne_zero_iff (h) (hf) : … ↔ ordAt h f ≠ 1`, `support_divFun_subset : support ⊆ {x | x ⋖ w}`, `finite_support_divFun_mul/_div` |
| B4 assembly (finiteness-carrying half) | `div (w) (f) (hfin : (Function.support (divFun w f)).Finite) : Scheme.Cycle X ℤ`; `div_apply` (`@[simp]`, rfl), `div_apply_of_covby` (the Fulton formula), `div_apply_of_not_covby`, `div_zero_fun`, `div_one` (both `@[simp]`), `div_mul`, `div_div`, `div_inv`, `support_div` (**exact equality** `= {x | ∃ h : x ⋖ w, ordAt h f ≠ 1}`, needs `f ≠ 0`), `support_div_subset` |
| helpers | `point_le_antisymm` (T0 antisymmetry for Preorder-only scheme points), `specializes_of_covby (h : x ⋖ w) : w ⤳ x`, `le_fromSpecStalk_apply`, `fromSpecStalk_apply_le` |

## Decisions taken while building

1. **No choice in `generizationPt`.** The memo suggested picking a preimage
   via `range_fromSpecStalk` (noncomputable choice); instead the point is the
   image of the closed point of `Spec 𝒪_{X,w}` under
   `Spec.map (stalkSpecializes h)` — explicit, and the over-`w` property is a
   4-line calc from `SpecMap_stalkSpecializes_fromSpecStalk` +
   `fromSpecStalk_closedPoint`. Everything downstream (`ordAt`, `divFun`,
   `div`) is stated against this concrete point.
2. **Hypothesis-carrying `div`, `Set.Finite` shape** (per task instruction):
   `Cycle X ℤ` needs locally finite support and RUN 2's theorem (chow memo B3)
   produces plain finiteness on Noetherian `X`, so `div` carries
   `(Function.support (divFun w f)).Finite` and converts it to the
   `locallyFinsuppWithin` field via `Filter.univ_mem` + `inter_of_right`
   (same idiom as Cycle.lean's `toFinsupp.invFun`). All algebraic lemmas
   (`div_mul` etc.) take each finiteness hypothesis as an explicit argument —
   proof irrelevance makes them compose freely.
3. **`f ≠ 0` is NOT required by `div`** (junk-value honesty, house D6):
   `divFun w 0 = 0` since `ordAt h 0 = 0` (it is a `→*₀`) and
   `WithZero.log 0 = 0`. Lemmas that need nonvanishing take it.
4. **No grading claim** (memo F5 dodge): `div` lands in the ambient
   `Cycle X ℤ`; without catenary theory `x ⋖ w` does not force
   `codim x = codim w + 1`. Docstring says so; `rationallyTrivial` (graded by
   intersection with `cyclesOfCodim`) is Stage-2b/3 per chow memo B4.
5. **`[IsLocallyNoetherian X]` scope**: only from `ordAt` on (ordFrac needs
   Noetherian stalks). The interval-dimension theorem, `generizationPt`, and
   the κ-transport are hypothesis-free. No `[IsIntegral X]` ANYWHERE in this
   file — κ(w) is a field for every point of every scheme; integrality enters
   only in RUN 2's finiteness proof.
6. **Prop-decidability**: `divFun`'s `if h : x ⋖ w` uses
   `attribute [local instance] Classical.propDecidable` (the covering
   relation is undecidable). Downstream files stating NEW lemmas that unfold
   `divFun`'s dite should adopt the same local attribute (same class of
   decision as Cycle.lean's `Classical.decEq`).
7. **Instance plumbing for `ordFrac`** all fires automatically at
   `((generizationPt h).asIdeal).ResidueField`: `PrimeSpectrum.isPrime` is an
   instance on `.asIdeal` even for Spec-typed scheme points;
   `Ideal.Quotient.isDomain` supplies `Nontrivial`;
   `Ideal.Quotient.isNoetherianRing` + the `IsLocallyNoetherian` stalk
   instance supply Noetherianity; `IsFractionRing (R⧸q) q.ResidueField` and
   the `Algebra` instance come from `RingTheory/LocalRing/ResidueField/
   Ideal.lean`. (Chow memo probe 6's explicit `[Nontrivial (R ⧸ q)]` was
   unnecessary.) `KrullDimLE 1` is supplied by `haveI :=
   krullDimLE_one_stalkQuotient h` inside `ordAt` (it cannot be an instance —
   it mentions the covering proof).

## Sign/direction conventions (restated; G1/G3 of the chow memo apply)

- `x ≤ y ↔ y ⤳ x`; generic points at the top; `x ⋖ w` = "`closure {x}` is a
  codimension-one subvariety of `W = closure {w}`" (`CovBy`, root namespace).
- `Ring.ordFrac` sends a uniformizer to `WithZero.exp 1`
  (= inverse of the valuation, `ordFrac_eq_valuation_inv`), so
  `WithZero.log ∘ ordAt` is ≥ 0 on functions vanishing at `x` — matches
  Fulton's `ord_V`. `div w f x = WithZero.log (ordAt h f)` at `x ⋖ w`.

## THE RUN-2 HANDOFF (local finiteness) — exact interface

RUN 2 proves, per chow memo §5 B3 (Stacks 31.26.4 analogue; worked 5-step
plan there):

```lean
theorem support_divFun_finite {X : Scheme.{u}} [IsIntegral X] [IsNoetherian X]
    [IsLocallyNoetherian X]  -- (or derive: IsNoetherian → IsLocallyNoetherian is an instance)
    (w : X) {f : X.residueField w} (hf : f ≠ 0) :
    (Function.support (Scheme.divFun w f)).Finite
```

and can then define the unconditional divisor and the divisor homomorphism:

```lean
def divCycle (w : X) (f : X.residueField w) (hf : f ≠ 0) : Scheme.Cycle X ℤ :=
  Scheme.div w f (support_divFun_finite w hf)
-- κ(w)ˣ →+ Cycle X ℤ : additivity is div_mul + Units.ne_zero; use
-- AddMonoidHom.mk' on (Additive κ(w)ˣ) or a bare def + lemmas.
```

Tools already in place for the B3 proof:

- **Reduction to `f = a/b`**: `divFun_div hf hg` and
  `finite_support_divFun_div` reduce finiteness to elements in the image of a
  coordinate ring (`IsFractionRing.div_surjective` on κ(w) — note κ(w) is the
  fraction field of `A ⧸ p_w` via `IsAffineOpen.primeIdealOf` technology,
  chow memo B3 step 1).
- **Support bound**: `support_divFun_subset` (only covering points matter)
  and `divFun_ne_zero_iff` (a covering point is in the support iff
  `ordAt h f ≠ 1`) — so B3 needs exactly: "for all but finitely many `x ⋖ w`,
  `ordAt h f = 1`".
- **Unit step**: `ordAt_apply` unfolds `ordAt` to
  `Ring.ordFrac (𝒪_{X,x} ⧸ q) (residueFieldEquivGenerization _ f)`; combine
  with `Ring.ord_of_isUnit`/`ordFrac_eq_ord` (pin,
  `RingTheory/OrderOfVanishing/Basic.lean`) — an element of the local ring
  that is a unit has `ordFrac = 1`. The missing (RUN-2) ingredient is the
  commutation of `residueFieldEquivGenerization` with germs/evaluation: how a
  section `a ∈ Γ(X, U)` that is a "unit at x rel w" (i.e. `x ∈ basicOpen a`
  pushed through the quotient) lands as a unit of `𝒪_{X,x} ⧸ q`. Expect this
  to be the real work of RUN 2 (chow memo B3 step 4, flagged MEDIUM there);
  `residueFieldEquivGenerization` is a composition of three concrete pieces
  (`residueFieldCongr`, `residueFieldMap` of `fromSpecStalk`,
  `Spec.residueFieldIso`) each with its own simp pack in the pin —
  `Scheme.residue_residueFieldMap`, `Spec.residue_residueFieldIso_hom`,
  `Spec.algebraMap_residueFieldIso_inv` are the levers.
- **Component-counting step** (B3 step 5): points `x ⋖ w` inside a closed
  `Z ∌ w` are generic points of irreducible components of `Z ∩ closure {w}` —
  use `point_le_antisymm` for the Preorder-safe antisymmetry and
  `finite_irreducibleComponents_of_isNoetherian`
  (`AlgebraicGeometry/Noetherian.lean:361`, Stacks 0BA8).

**Do NOT redefine** `generizationPt`/`ordAt`/`divFun` in RUN 2 — import
`HodgePilot.Div` and state the finiteness theorem against `Scheme.divFun`
verbatim (the dite's classical instance matches under
`Classical.propDecidable`, decision 6).

Stage-2b (`rationallyTrivial`) per chow memo B4: use the additive condition
`Order.coheight w + 1 = p` (G8), intersect with `cyclesOfCodim`.

## New gotchas for the ledger

- **D1 (defeq under `rw`)**: `rw [Scheme.Hom.comp_apply]` cannot close a goal
  `φ (generizationPt h) = φ (Spec.map … pt)` even though it is rfl-after-delta
  — a def application does not unfold under `rw`. Use the term
  `(Scheme.Hom.comp_apply _ _ _).symm` as a calc step (same doctrine as the
  ledger's "bundled-instance boundary poisons rw": state concrete facts as
  term-mode defeq proofs).
- **D2 (order bridges are free in the pin)**: `specOrderIsoPrimeSpectrum
  (R : CommRingCat) : Spec R ≃o (PrimeSpectrum R)ᵒᵈ` (Scheme.lean:535),
  `PrimeSpectrum.le_iff_specializes`, `PrimeSpectrum.asIdeal_le_asIdeal`.
  `p.asIdeal` works directly on Spec-typed scheme points (carriers defeq).
  Cross between the scheme Preorder (`a ≤ b ↔ b ⤳ a`) and the PrimeSpectrum
  PartialOrder (inclusion) ONLY via `⤳` — never via bare `≤` (the two `≤`
  are different instances on defeq types; the `⤳` is literally the same
  topology, and `IsInducing.specializes_iff` transports it along
  `fromSpecStalk`, which is `IsPreimmersion` hence an embedding).
- **D3 (`ringKrullDim_quotient` exists)**: quotient dimension =
  `krullDim (zeroLocus I)` in ONE rewrite
  (`RingTheory/KrullDimension/NonZeroDivisors.lean:32`); pair with the
  Preorder-general `Order.krullDim_le_one_iff` (∀ x, IsMin ∨ IsMax). No
  order-iso assembly needed for interval-dimension arguments.
- **D4 (`CovBy.eq_or_eq` needs PartialOrder)**: it is proved via `eq_or_lt`;
  on Preorder-only scheme points hand-roll the covering case split:
  `lt_iff_le_not_ge` + T0 antisymmetry
  (`Specializes.antisymm : x ⤳ y → y ⤳ x → x ~ᵢ y`, then `Inseparable.eq`).
  Shipped as `point_le_antisymm` — reuse it.
- **D5 (explicit generization point)**: `Spec.map (X.presheaf.stalkSpecializes
  h) (IsLocalRing.closedPoint _)` + `SpecMap_stalkSpecializes_fromSpecStalk`
  + `fromSpecStalk_closedPoint` = the choice-free preimage of a generization
  under `fromSpecStalk`. `range_fromSpecStalk` is never needed.
- **D6 (`Function.support_sub` does not exist)** in the pin; route through
  `support_add` + `Pi.neg_apply`/`neg_eq_zero` (or `divFun_inv` here).
- **D7 (RingEquiv → `→*₀`)**: `RingHom` extends `MonoidWithZeroHom`, so
  `e.toRingHom.toMonoidWithZeroHom` is the free conversion for
  `MonoidWithZeroHom.comp` — no `MonoidWithZeroHom.ofClass` hunting.
- **D8 (root-name shadowing, N1 class)**: this file defines
  `HodgePilot.Scheme.div_one/div_mul/div_inv/div_div/div_apply/support_div` —
  inside `HodgePilot.Scheme`, unqualified `rw [div_mul]` etc. now grabs OURS,
  not Mathlib's field lemmas. Write `_root_.div_mul` (etc.) downstream when
  the field lemma is meant. (`div_eq_mul_inv` is unshadowed and was used
  instead, deliberately.)
- **D9 (`WithZero` log pack)**: `log_inv` and `log_pow` are UNconditional
  (junk-friendly); `log_mul`/`log_div` need both args ≠ 0. `ℤᵐ⁰` needs
  `open scoped WithZero` (chow memo G2 confirmed again).

## Entitled public-claim sentence (RUN 1 only)

> "For a rational function f ∈ κ(w) on an integral closed subscheme of an
> arbitrary locally Noetherian scheme — represented, subscheme-free, by a
> point w and its residue field — we define the order of vanishing of f at
> every codimension-one point x of closure {w} via Mathlib's length-based
> order function on the one-dimensional local ring 𝒪_{X,x}/q (proving the
> required interval-dimension theorem for covering pairs), and the divisor
> div(f) as an algebraic cycle satisfying div(fg) = div(f) + div(g),
> div(f⁻¹) = −div(f), and an exact support characterization; local
> finiteness of the support is carried as an explicit hypothesis and is
> discharged for integral Noetherian schemes in the follow-up run."

Do NOT claim: rational equivalence (Stage 2b), Chow groups (Stage 3),
unconditional divisors (RUN 2), or any codimension-grading of div (catenary).
