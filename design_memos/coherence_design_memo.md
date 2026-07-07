# Design memo: `HodgePilot/Coherence.lean` — pentagon, triangle, hexagon, and the weight-0 monoidal bundle

Targets (task brief, priority order): (1) pentagon at the `HodgeHom` level,
(2) triangle identity, (3) hexagon at the `HodgeHom` level, (4, stretch)
bundled `CategoryTheory.MonoidalCategory (HodgeStructCat 0)` instance.
**All four shipped green** (`lake build HodgePilot.Coherence`, 8572 jobs);
targets 1–3 compiled on the **first build attempt**; the stretch took three
fix iterations (all in the instance's *law fields*, none in the mathematics).
All 6 new declarations audit to exactly `[propext, Classical.choice,
Quot.sound]`. Every Mathlib name was grep-verified against the pinned checkout
at `hodge_pilot\.lake\packages\mathlib`. Only `HodgePilot/Coherence.lean` was
written; no existing file touched.

## 0. What shipped, at a glance

`HodgePilot/Coherence.lean` (imports `HodgePilot.Monoidal` +
`HodgePilot.Braiding` — the first file to combine the two parallel coherence
layers), four sections:

1. `Pentagon`: `assocHom_pentagon_linear` (underlying maps, proof
   `TensorProduct.ext_fourfold fun _ _ _ _ => rfl` — Mathlib's own comment on
   `ext_fourfold` reads "We'll need this one for checking the pentagon
   identity!"), and `assocHom_pentagon` — the two composites of associator
   morphisms `((h ⊗ k) ⊗ l) ⊗ j ⟶ h ⊗ (k ⊗ (l ⊗ j))` agree as `HodgeHom`s,
   each leg `castWeight` to the common weight `n + (m + (p + q))`.
2. `Triangle`: `unitor_triangle_linear` (`(1 ⊗ λ) ∘ α = ρ ⊗ 1`; the only
   non-`rfl` generator identity in the file — see §2) and `unitor_triangle`
   (`HodgeHom` level, associator leg cast from `n + (0 + m)` to `n + m`).
3. `Hexagon`: `braidHom_hexagon_hom` — `Braiding.lean`'s linear hexagon
   lifted to an equality of `HodgeHom` composites (all legs cast to
   `n + (m + l)`); the proof after `hodgeHom_ext` is *literally*
   `braidHom_hexagon f h k` — the composite `toLinearMap`s are definitionally
   Mathlib's `lTensor`/`rTensor`/`assoc`/`comm` composites.
4. `MonoidalInstance`: `HodgeStructCat.monoidalCategory :
   MonoidalCategory (HodgeStructCat.{0} 0)` — the full bundled Mathlib
   instance: `tensorObj` via `QHodgeStructure.tensor` (+ one collapsing
   `weightCast (zero_add 0)`), whiskering and `tensorHom` via
   `HodgeHom.tensorHom` (+ `castWeight (zero_add 0)`), unit `hodgeUnit`,
   associator/unitors the isos of `Monoidal.lean`, and ALL eleven law fields
   discharged by `hodgeHom_ext` + a `TensorProduct` ext lemma.

## 1. Cast placement: the "cast every leg to the final weight" recipe

The braiding memo's prediction ("compose directly and let defeq collapse the
`weightCast` stacks") held with zero exceptions, but the pentagon/hexagon
composites need a *systematic* placement, worth recording as the recipe:

* Pick the target weight ω = the weight of the composite's **target** object
  (`n + (m + (p + q))` for the pentagon, `n + (m + l)` for the hexagon).
* `castWeight` **each morphism in the chain except the last one** by the
  equation `its ambient weight = ω` (`show … by omega`). The last morphism
  (whose target already lives at ω) stays bare.
* All middle objects then unify definitionally: a cast stack
  `(x.weightCast e).weightCast e'` collapses against `x.weightCast e''` by
  projection reduction + proof irrelevance, and `tensor`-of-`weightCast`
  unifies with `weightCast`-of-`tensor` because `tensorPiece` only reads `.H`
  (the unifier delta-unfolds `tensorPiece` when the weight arguments differ
  as *terms* — congruence fails on `(n+m)+p` vs `n+(m+p)` — and succeeds on
  the bodies).
* The two sides of the equation may have *syntactically different* source
  types (`(A.weightCast …).weightCast …` vs `((A'.weightCast …).tensor j).weightCast …`);
  `Eq` forces unification and it goes through. Zigzag precedent, now
  stress-tested on a 4-object diagram.

Proofs are then uniformly two-liners: `apply HodgeStructCat.hodgeHom_ext;
exact <linear lemma>`.

## 2. The linear layer: `rfl` everywhere except the triangle

* Pentagon: both routes reassociate generators identically —
  `ext_fourfold fun _ _ _ _ => rfl`. (`assoc_tmul`, `map_tmul`,
  `LinearMap.id`, `LinearMap.comp` all reduce definitionally in this pin.)
* Hexagon: already `rfl`-proved in `Braiding.lean`; the `HodgeHom` statement
  is defeq to it through `comp_toLinearMap`/`castWeight_toLinearMap`
  (`LinearMap.lTensor f` IS `TensorProduct.map id f` by delta).
* Triangle: the one genuine identity. On `(v ⊗ c) ⊗ w` the two routes give
  `v ⊗ (c • w)` and `(c • v) ⊗ w` — equal by
  `(TensorProduct.smul_tmul c v w).symm`
  (`Defs.lean:194`, `(r • m) ⊗ₜ n = m ⊗ₜ (r • n)`; instances resolve at
  `R' = R = ℚ`). The `lid`/`rid` generator actions are `rfl` (Monoidal.lean
  lines 78/101 precedent), so a single `show v ⊗ₜ[ℚ] (c • w) = (c • v) ⊗ₜ[ℚ] w`
  re-types the goal and `smul_tmul` closes it.

Statement style: the linear lemmas are stated through
`(….assocHom …).toLinearMap` etc. (not bare `TensorProduct.assoc`), mirroring
`braidHom_hexagon`, so they read as facts about the Hodge morphisms and are
*defeq* to what `hodgeHom_ext` produces — the `HodgeHom`-level theorems then
`exact` them with no rewriting.

Universes: sections declare all carriers in a single `Type u`
(`hodgeHom_ext` wants source and target in one universe; with mixed
universes the carrier levels are `max`-expressions that should normalize, but
single-`u` removes the risk for free — matches the `AssocIso` precedent).

## 3. The weight-0 monoidal bundle (stretch, shipped)

The monoidal memo §6 predicted "pure bookkeeping, but a nontrivial amount" —
accurate. The mathematics was zero new lines; the bookkeeping had three
traps, all now solved:

* **Universe:** the unit's carrier is `ℚ : Type 0`, so the instance is on
  `HodgeStructCat.{0} 0` (fin-dim ℚ-vector spaces up to equivalence all live
  there; a `ULift`ed unit would buy generality nobody needs).
* **Syntactic weights in the data fields.** `(0 : ℤ) + 0` *does* reduce to
  `0` definitionally, and a cast-free `tensorObj X Y := of _ (X.str.tensor
  Y.str)` elaborates fine — but it plants `0 + 0`-weighted terms inside the
  class-field types, and the law-field elaborations then failed
  *nondeterministically* (one run: `whiskerLeft_id` green, `id_whiskerRight`
  red; next run, after touching only the latter: both red — postponed-field
  elaboration order effects). Fix: put the collapsing cast in the data —
  `tensorObj` gets `.weightCast (zero_add 0)`, the three morphism fields get
  `.castWeight (zero_add 0)` — so every field type is *syntactically* at
  weight `0` and no unification ever needs to reduce `Int.add`. After this,
  all eleven law fields compiled first try.
* **`hodgeHom_ext`, NOT `hom_ext`, inside the instance.** See gotcha G1.

The law proofs are the same three ext lemmas as §2 plus two naturality
identities: unitor naturality needs `(f.toLinearMap.map_smul c v).symm`
(`LinearMap.map_smul`, protected, `Module/LinearMap/Defs.lean:336`) — linear
maps commute with the scalar the unitor produces. `triangle` is
`unitor_triangle_linear X.str Y.str` verbatim. `pentagon` is
`ext_fourfold fun _ _ _ _ => rfl` again (the whiskered legs are
`castWeight`ed `tensorHom`s, whose `toLinearMap`s are the same `map`
composites).

What the instance does NOT give: `BraidedCategory`/`SymmetricCategory` at
weight 0 — the natural next 30 lines (braiding data is on the shelf in
`Braiding.lean`; the hexagon field would be `braidHom_hexagon` through
`hodgeHom_ext`, same pattern). The all-weights graded monoidal structure
still needs a total category first.

## 4. Compile-time incidents (all in the stretch; targets 1–3 were first-try)

1. **G1 — `hom_ext` is un-`apply`-able when the goal's `Eq` lives at a raw
   `HodgeHom` type.** `HodgeStructCat.hom_ext`'s conclusion is
   `(f : X ⟶ Y) = g`; if the goal's two sides are typed at raw
   `HodgeHom hV hW` (as happens for `MonoidalCategory` law fields, whose
   morphisms are `castWeight`ed `tensorHom`s), the unifier must solve
   `?X.str ≡ hV` — a metavariable under a projection — and gets stuck; the
   error is an unhelpful "could not unify `@Eq (?X ⟶ ?Y) ?f ?g`".
   `hodgeHom_ext`'s conclusion is at raw `HodgeHom ?hV ?hW`, so congruence
   assigns directly, and goals in `⟶`-form ALSO work (the goal side unfolds
   through the category instance). **Reflex: inside instance fields and
   anywhere object-level metavariables could appear, always
   `apply hodgeHom_ext`, never `apply hom_ext`.** (`hom_ext` remains right
   for `@[ext]`/user-facing category work.)
2. **Nondeterministic field-order failures with mixed `0 + 0`/`0` weights**
   (§3) — cured structurally by the syntactic-weight-0 design, not by
   proof-side tinkering.
3. **Tooling, Windows:** editing a Lean file via PowerShell 5.1
   `Set-Content -Encoding utf8` writes a **BOM**, which Lean rejects with
   `error: <file>:1:0: expected token` + "invalid 'import' command". Never
   regex-edit Lean sources through PS 5.1; use the session's file tools
   (or `[System.IO.File]::WriteAllText` with a BOM-less encoding).

## 5. Verification status

* `lake build HodgePilot.Coherence` green (8572 jobs). No lock contention
  with the two sibling agents (Abelian/Additive) observed in any build.
* Axiom audit (scratch file + `lake env lean`, then deleted): all 6
  declarations exactly `[propext, Classical.choice, Quot.sound]`.
* NOT done here (per contract): no edits to `Tier4.lean`/`HodgePilot.lean`,
  no commit, no push — the 6 audit lines and the import line are in the
  session report for integration.

## 6. Notes for the next session

* The public claim can now upgrade from "coherence *data*" to: **"the
  pentagon, triangle and hexagon laws hold as equalities of morphisms of
  Hodge structures, and at weight 0 they assemble into a Mathlib
  `MonoidalCategory` instance."** Still do NOT say "Tannakian" (abelian +
  fiber functor still missing — the sibling agents' territory).
* `SymmetricCategory (HodgeStructCat 0)` is ~30 lines away (braiding +
  involutivity + hexagon all on the shelf; use the §3 syntactic-weight-0
  pattern and `hodgeHom_ext`).
* The §1 cast-placement recipe (cast every leg but the last to the final
  weight) is the template for any future coherence-shaped equation, e.g. the
  braiding's compatibility with duals, or MacLane-style composite rewrites.
