# Build memo: `HodgePilot/RatEquiv.lean` — Chow campaign Stage 2, RUN 2 (SHIPPED)

Produced 2026-07-08 by the Stage-2 RUN-2 builder agent, per `chow_design_memo.md`
§5 B3/B4 and the RUN-2 handoff in `div_design_memo.md`. Records what shipped,
the two design deltas that made the crown cheap, the kernel-timeout doctrine
(the run's big new gotcha class), and the Stage-3 handoff.

## Outcome

**ALL FOUR deliverables landed, INCLUDING the stretch — zero cuts, zero
sorries.** 41 public declarations in `HodgePilot/RatEquiv.lean` (~600 lines),
kernel-audited: 39 on exactly `[propext, Classical.choice, Quot.sound]`, 2
(the generic coercion bridges) on `[propext, Quot.sound]`. Green under
`lake build HodgePilot.RatEquiv` (2649 jobs, full log grepped: 0 errors /
0 warnings / 0 sorries). File UNCOMMITTED; main session integrates
(`import HodgePilot.RatEquiv` into `HodgePilot.lean`, audit lines into
`Tier4.lean`, commit, push).

1. **THE CROWN — `support_divFun_finite`** (Stacks 31.26.4 analogue):
   on `[IsNoetherian X]`, `f ≠ 0` in `κ(w)` ⟹ `(support (divFun w f)).Finite`.
2. **Unconditional divisor**: `divCycle w f hf`, full lemma pack
   (`divCycle_mul/_inv/_div/_one`, exact `support_divCycle`,
   `support_divCycle_finite`, `divCycle_congr`), and the divisor homomorphism
   `divHom w : Additive κ(w)ˣ →+ Cycle X ℤ`.
3. **Rational equivalence**: `rationallyTrivial X p` = ⟨divisors over `w` with
   `codim w + 1 = p`⟩ ⊓ `cyclesOfCodim X p` (grading cut out by intersection,
   per the memo's F5 catenary dodge; additive codim condition per G8).
4. **`ChowGroup X p := Z^p(X) ⧸ Rat^p(X)`** (an `abbrev` — see gotcha R4)
   with `AddCommGroup` by synthesis, `cycleClass` (`QuotientAddGroup.mk'`),
   `cycleClass_surjective`, `cycleClass_eq_zero_iff`, `cycleClass_eq_iff`,
   `pointClass`/`cycleClass_single`/`pointClass_add`, and the
   zero-equivalence theorem `cycleClass_divCycle`.
5. **STRETCH — `ProperPushforwardDiv`** (Fulton 1.4 / Stacks 02RS,
   STATEMENT ONLY, `Prop`-valued, no proof attempted): dimension-test
   dichotomy with `Algebra.norm` of the residue extension along
   `f.residueFieldMap w`; docstring names the proof ingredients
   (`Algebra.norm`/`intNorm`, `Module.length` calculus,
   `Ideal.ramificationIdx`/`inertiaDeg`, `locallyFinsupp.map` fibre sums).

## The two design deltas that made the crown cheap

**Δ1 — No integrality, no fractions.** The chow memo's B3 plan (affine open,
`f = a/b` via `IsFractionRing.div_surjective`, zero-locus of `a·b`) is NOT
what shipped. Key observation: `κ(w)` is the *residue field* of `𝒪_{X,w}`,
so a nonzero `f` lifts along `X.residue_surjective` to an element outside the
maximal ideal — i.e. to a **unit** `t` of `𝒪_{X,w}`
(`IsLocalRing.residue_ne_zero_iff_isUnit`). `exists_germ_eq` spreads `t` to a
section `s ∈ Γ(X, U)`; `w ∈ X.basicOpen s` (`mem_basicOpen`), and at every
covering point `x` inside the basic open the germ of `s` is a unit of
`𝒪_{X,x}`, so `ordAt = 1`. Consequences: **`[IsIntegral X]` is never used**
(the theorem holds for every Noetherian scheme, strictly more general than
the RUN-1 interface anticipated — call sites are unaffected since instance
arguments are synthesized), and both `finite_support_divFun_div` and
`divFun_div` from RUN 1 turned out unnecessary for the crown (they remain
useful API).

**Δ2 — Unit step via one commutation lemma.**
`residueFieldEquivGenerization_residue`: for `h : w ⤳ x`, `a ∈ 𝒪_{X,x}`,
the `κ(w) ≃ κ(q)` dictionary sends `residue_w (stalkSpecializes h a)` to
`algebraMap (𝒪_{X,x} ⧸ q) κ(q) (mk q a)`. Proved from the **Ψ-identity**
`stalkSpecializes_stalkMap_stalkIso`:
`stalkSpecializes h ≫ stalkCongr ≫ (fromSpecStalk x).stalkMap pt ≫
Spec.stalkIso = ofHom (algebraMap 𝒪_x (𝒪_x)_q)` — proved in SIX rewrites via
`Spec.map_injective` + `cancel_mono (fromSpecStalk x)` (preimmersions are
Mono) + `SpecMap_stalkSpecializes_fromSpecStalk` (twice; `stalkCongr_hom`
turns the congr into a specializes) + `SpecMap_stalkMap_fromSpecStalk` +
`Spec.fromSpecStalk_eq` + `Spec.germ_stalkMapIso_hom`. The component-counting
step is `finite_setOf_covby_mem_closed` via
`NoetherianSpace.exists_finite_set_isClosed_irreducible` (Set-level — no
`Closeds`/subspace transport needed) + sober generic points + RUN 1's
`point_le_antisymm`.

## THE BIG NEW GOTCHA CLASS: kernel deterministic timeouts at stalk types

This run's dominant failure mode (three separate 3-minute kernel timeouts,
all elaboration-green). **The elaborator's `show`/`rfl`/rw-chains at
scheme-stalk types can produce terms the KERNEL cannot re-check**;
`set_option maxHeartbeats` does NOT reach the kernel (tested up to 4M — no
effect). Specifically:

- **R1 (`show`-defeq poison).** `show` of an unfolded
  `residueFieldEquivGenerization h t` (RingEquiv-trans coercion vs
  CommRingCat-hom application, at stalk/residue-field types) elaborates
  instantly and kernel-times-out — even with `sorry` as the rest of the
  proof. Same for `rfl` mixing my-context `algebraMap` spellings with
  upstream ones, and for rw-chains whose motives live at these types.
- **R2 (the cure — the "generic rfl + opaque instantiation" doctrine).**
  Prove every definitional bridge as its OWN lemma at MAXIMALLY GENERIC types
  (where the kernel's defeq check is small), then only ever *instantiate* it:
  `commRingCat_hom_apply`, `commRingCatIsoToRingEquiv_apply` (generic
  `R S : CommRingCat` — kernel-cheap `rfl`), `residueFieldIso_residue_apply`
  (generic `R`, `p` — `rfl` in 8s), `residue_localization_algebraMap`
  (generic ring `R` — pure term of `.trans`/`congrArg`/`RingHom.congr_fun`
  applications, NO rw). Unfold defs with `unfold` (equation lemmas = opaque
  rewrites), never with `show`. Elementwise forms of category lemmas via the
  G6 idiom (`congrArg CommRingCat.Hom.hom` + `hom_comp` + `RingHom.congr_fun`)
  are kernel-safe as STANDALONE lemmas; inlining the same chain into a bigger
  proof at stalk types is not.
- **R3 (rw-with-rfl-lemmas).** `rw [lemma-proved-by-rfl]` at big types is as
  toxic as the rfl itself when the motive mentions
  `Localization.AtPrime q`-of-a-stalk. Replace with fully-applied `have h1 :
  A = B := lemma args; rw [h1]` only when unavoidable; prefer term-mode
  `.trans` chains.
- **R4 (bundled-instance boundary, again).** `def ChowGroup := quotient` +
  `instance : AddCommGroup (ChowGroup X p) := inferInstanceAs _` poisons
  `QuotientAddGroup.mk'_apply` (`Application type mismatch` on the instance
  path at `instances` transparency). Cure: **make the quotient an `abbrev`**
  (house pattern, same as `Cycle`); then the whole `QuotientAddGroup` API
  applies verbatim and the instance is found by synthesis.

## Smaller gotchas

- `Ring.ordFrac_eq_ord` and `Ring.ordMonoidWithZeroHom_eq_coe` take `R`
  EXPLICIT (positional); the latter needs `(n := 0)` pinned or the inner
  `simp` faces a metavariable (`0 = ↑?n` unprovable).
- `x ∈ ↑(X.basicOpen s)` (Set-coe) vs `x ∈ X.basicOpen s` (Opens): defeq but
  `rw [mem_basicOpen]` fails on the former — re-`have` at Opens membership
  first.
- `TopCat.Presheaf.germ_stalkSpecializes_apply` (elementwise, `nosimp`)
  produces the germ membership `h.mem_open U.isOpen hy` — proof irrelevance
  makes it match any other `w ∈ U` proof, so `exact` closes against `hs`.
- `NoetherianSpace.exists_finite_set_isClosed_irreducible` (Set-level,
  `s = ⋃₀ S`) is strictly more convenient than `exists_finset_irreducible`
  (Closeds) — no `Finset.sup`/coe massaging. Pair with
  `{y | IsGenericPoint y t}` being subsingleton (T0, `IsGenericPoint.eq`) to
  avoid choosing generic points as a function.
- `toMul_add` is root-namespace and `rfl`; `AddMonoidHom.mk'` +
  `divCycle_congr` (subst-based, since `hf` depends on `f`) is the clean way
  to build `divHom` — never try to `rw` the `f` argument of `divCycle`
  directly (dependent hypothesis).
- `quasiCompact_of_noetherianSpace_source`: with `[IsNoetherian X]`, EVERY
  `f : X ⟶ Y` is `QuasiCompact` — `Cycle.map` needs no extra hypothesis in
  the pushforward statement.

## THE STAGE-3 HANDOFF

Stage 3 (per chow memo §6) consumes, all unconditional now:

```lean
import HodgePilot.RatEquiv
-- CH^p(X)  : Scheme.ChowGroup X p     (abbrev, AddCommGroup by synthesis)
-- class map: Scheme.cycleClass X p    : cyclesOfCodim X p →+ ChowGroup X p
-- divisors : Scheme.divCycle w f hf   : Scheme.Cycle X ℤ   (no finiteness arg)
-- vanishing: Scheme.cycleClass_divCycle, Scheme.cycleClass_eq_zero_iff/_eq_iff
-- target   : Scheme.ProperPushforwardDiv f  (the Fulton-1.4 Prop, unproven)
```

Recommended Stage-3 order (nothing here depends on Fulton 1.4 except item 4):

1. **Excision / restriction exactness** (cheapest): cycle-level restriction is
   `Function.locallyFinsupp.restrict`; codim invariance is
   `coheight_eq_of_isOpenImmersion` (pin). State
   `CH^p(Z) → CH^p(X) → CH^p(X \ Z) → 0` at cycle level first.
2. **Graded pushforward to CH** along closed immersions: `Cycle.map_single` +
   `dimClosure_map` (Cycle.lean) already give the `Z_d`-graded pushforward;
   the CH-descent for closed immersions still needs the div-compatibility
   (special case of Fulton 1.4 where the extension is trivial — possibly
   provable directly with `residueFieldMap_bijective` + norm = identity).
   Probe this before attempting the general statement.
3. **Degree descends to CH_0** for proper X over a field — blocked by
   Fulton 1.4 for the structure morphism; statement-level only.
4. **Fulton 1.4 itself** (`ProperPushforwardDiv`): the wall. Paper-sized.
   Ingredient inventory in the `ProperPushforwardDiv` docstring. Do NOT
   attempt in a single run; if attacked, start with the `κ(w) = κ(f w)`
   (birational/closed-immersion) case where the norm is the identity.
5. `WeilDivisor` naming layer (`p = 1` on integral X: `div` of a global
   rational function lands in `cyclesOfCodim X 1` when X is... — catenary
   caveat; keep hypothesis-carrying).

Bump watch (chow memo R3): before each Stage-3 run, 15 min diff of
`Mathlib/AlgebraicGeometry/AlgebraicCycle/` on master + PRs #38472/#38953 —
if Raph-DG ships rational equivalence upstream, pivot this layer to a
PR-shaped diff (design was chosen to make that a rename).

## Entitled public-claim sentence (Stage 2 complete)

> "On an arbitrary Noetherian scheme we prove that the divisor of a nonzero
> rational function f ∈ κ(w) has finite support — the proof runs entirely in
> the specialization order, lifting f to a unit of the local ring at w and
> counting irreducible components — and define rational equivalence and the
> Chow group CH^p(X) as the quotient of the free abelian group Z^p(X) of
> codimension-p cycles by the subgroup generated by divisors of rational
> functions on codimension-(p−1) subvarieties, with the class map and the
> vanishing of divisor classes; proper-pushforward functoriality (Fulton
> Prop. 1.4) is stated but deliberately not proved."

Do NOT claim: Fulton 1.4 / pushforward functoriality as a theorem; any
codimension-grading of `div` itself (catenary); intersection products; "the
Chow ring"; degree descent to CH_0. The word "Tannakian" does not occur in
this module and must not occur in claims about it.
