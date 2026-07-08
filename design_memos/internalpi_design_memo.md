# Design memo: `HodgePilot/InternalPi.lean` — finitely-supported-family internality (design-B infrastructure)

**STATUS: LANDED.** `lake build HodgePilot.InternalPi` green (8565 jobs, zero
errors, zero warnings, zero sorries); **40 declarations**, every one
kernel-audited to a subset of `[propext, Classical.choice, Quot.sound]`
(scratch `#print axioms` file outside the repo, via `lake env lean`). Only
`HodgePilot/InternalPi.lean` and this memo were written; nothing committed.
Every Mathlib name grep-verified (name AND namespace) against the pinned
checkout. File: 658 lines, imports only `HodgePilot.Tensor`.

## 0. THE CARRIER DECISION (final — design-B core must match)

**DFinsupp/DirectSum over the FULL index type: `⨁ i : ι, N i` (`DirectSum ι N`),
NOT a Finset-indexed product `Π i : ↥S, N i`.**

Concretely, for the design-B convolution tensor the weight-`n` carrier is

```
(V ⊗ W) n  carried by  ⨁ i : ℤ, ((V i).carrier ⊗[ℚ] (W (n - i)).carrier)
```

indexed by ALL of `ℤ`, with finiteness recovered through
cofinitely-subsingleton hypotheses, never through a support `Finset` stored in
the type.

Why:

1. **The type is canonical.** A `Finset`-indexed product carries the support
   set as data; two objects with different (but adequate) support choices give
   *different carriers*, and every functorial construction (tensor of tensors,
   associators, duals with support reflected through `n ↦ −n`) would need
   support-transport isomorphisms — a new cast layer, exactly what design B
   exists to kill. `⨁ i : ι, N i` is one type, independent of support.
2. **Finiteness is free where needed.** `DirectSum.unique` (Mathlib instance)
   gives `Subsingleton (⨁ i, N i)` from componentwise subsingletons;
   `TensorProduct.uniqueLeft/uniqueRight` kill tensors with a subsingleton
   factor; and this file provides `moduleFinite_directSum(_of_finite)`.
3. **The Mathlib API is on this side** — decisive:
   **`TensorProduct.directSumRight ℚ ℂ ℂ M : (ℂ ⊗[ℚ] ⨁ i, M i) ≃ₗ[ℂ]
   ⨁ i, ℂ ⊗[ℚ] M i` exists WITH the algebra (S-linear) form**
   (`Mathlib/LinearAlgebra/DirectSum/TensorProduct.lean`), so the ℂ-linear
   analogue of `Additive.lean`'s `prodBaseChange` is free.
4. **Internality needs no finiteness at all** — the lemmas below hold for an
   arbitrary index type `ι`; finiteness enters only through `Module.Finite`.

## 1. What shipped (40 declarations, by layer)

All in namespace `HodgePilot`. `α` a complete lattice (modular where said);
`R` a ring, `N : ι → Type*` a family of `R`-modules, `κ` an arbitrary piece
index (design B: `κ = ℤ × ℤ`, bidegrees).

**Layer 1 — two-level independence (complete MODULAR lattices; pure order
theory, prime upstream candidates):**
* `iSupIndep_sigma_of_le {C : ι → α} {A : ∀ i, κ i → α}` — if `C` is
  independent, each `A i` is independent with `A i k ≤ C i`, then
  `fun p : Σ i, κ i => A p.1 p.2` is independent. Proof isolates the
  under-`C i₀` part of the complement with `sup_inf_assoc_of_le` (the modular
  law); Mathlib has no composition lemma for `iSupIndep`.
* `iSupIndep_prod_of_le` — the constant-fiber `ι × κ` form (what the
  direct-sum layer consumes).

**Layer 2 — fiber-sup reindexing (complete lattices; companions to
`Tensor.lean`'s `biSup_fiber_eq_iSup`):**
* `biSup_fiber_snd` / `biSup_fiber_fst` — `⨆_{p.2 = k} f p = ⨆ i, f (i, k)`.
* `biSup_fiber_comp` — regrouping along `g` then `h` = regrouping along
  `h ∘ g` (the piece identity for ITERATED `IsInternal.regroup`, i.e.
  convolution associativity bookkeeping).
* `biSup_fiber_add` — over an `AddCommGroup` index:
  `⨆_{p.1+p.2=n} B p = ⨆ i, B (i, n - i)`.

**Layer 3 — the DirectSum carrier (the finite-family `isInternal_prod`):**
* `lof_injective`, `iSupIndep_range_lof`, `iSup_range_lof_eq_top`,
  `isInternal_range_lof` — the ranges of `DirectSum.lof` are an internal
  decomposition of `⨁ i, N i` (Mathlib lacks this; upstream candidate).
* `iSupIndep_map_of_injective` — independence transports along injective
  linear maps (Mathlib has only the order-iso version; upstream candidate).
* `directSumPiece A k := ⨆ i, (A i k).map (DirectSum.lof R ι N i)` +
  `directSumPiece_def`.
* `mem_directSumPiece_iff` — membership is componentwise:
  `x ∈ directSumPiece A k ↔ ∀ i, x i ∈ A i k`.
* `directSumPiece_eq_iInf_comap` — sup-of-images = inf-of-preimages, a
  DFinsupp speciality (upstream candidate).
* `directSumPiece_congr` — componentwise-equal families give equal pieces
  (use to rewrite along componentwise `conj_symm`/`supported`).
* `directSumPiece_eq_bot` — all components `⊥` ⇒ piece `⊥` (the `supported`
  field's engine).
* `iSupIndep_map_lof_prod`, `iSupIndep_directSumPiece`,
  `iSup_directSumPiece_eq_top`, and the headline
  **`isInternal_directSumPiece : (∀ i, DirectSum.IsInternal (A i)) →
  DirectSum.IsInternal (directSumPiece A)`** — arbitrary `ι`, no finiteness.
* `directSumPiece_map_of_comm` — semilinear diagonal transport: `g` on the
  direct sums restricting to `gi` on components (through `lof`) carries
  `directSumPiece A` to `directSumPiece` of the componentwise images
  (`RingHomSurjective τ`; covers `σ`).

**Layer 4 — convolution regroup:**
* `isInternal_biSup_fiber_add` — an internal family on `γ × γ` (`γ` an
  `AddCommGroup`) regroups along `i + j = n` to an internal family
  `fun n => ⨆ i, B (i, n - i)`; this is `IsInternal.regroup` + the
  `biSup_fiber_add` parametrization. Doubly-indexed weights → weight grading,
  one level up from `Tensor.lean`'s bidegree regroup, as briefed.

**Layer 5 — finiteness/support helpers (upstream candidates marked ★):**
* ★ `moduleFinite_directSum (S : Finset ι)` — componentwise finite +
  subsingleton off `S` ⇒ `Module.Finite R (⨁ i, N i)` (Mathlib has only the
  `Finite ι` pi instance).
* `moduleFinite_directSum_of_finite` — same with a
  `{i | ¬ Subsingleton (N i)}.Finite` hypothesis, matching `HodgeFamily`'s
  `finite_support` field shape exactly.
* `finite_conv_support` — `{n | ∃ i, i ∈ SV ∧ n - i ∈ SW}` is finite when
  `SV, SW` are (it sits in the Minkowski sum; `Set.Finite.add`).
* `subsingleton_directSum` — restatement of Mathlib's `DirectSum.unique`.
* `finite_not_subsingleton_conv` — the one-shot support field for the
  convolution tensor: componentwise-finite non-subsingleton supports of `P`,
  `Q` give `{n | ¬ Subsingleton (⨁ i, P i ⊗[S] Q (n - i))}.Finite`.

**Layer 6 — base change and conjugation (the `prodBaseChange` analogues):**
* `directSumBaseChange M : (ℂ ⊗[ℚ] ⨁ i, M i) ≃ₗ[ℂ] ⨁ i, ℂ ⊗[ℚ] M i` — a
  thin wrapper on `TensorProduct.directSumRight ℚ ℂ ℂ M`.
* `directSumBaseChange_tmul_lof` / `_symm_lof_tmul` (both `@[simp]`) /
  `_tmul_apply` — generator and componentwise evaluation.
* `sigmaDiag M : (⨁ i, ℂ ⊗[ℚ] M i) →ₗ[ℚ] …` — componentwise conjugation via
  `DFinsupp.mapRange.linearMap` (σ is ℚ-linear at bottom — the `Tensor.lean`
  insight again; no semilinear DFinsupp API needed), with `sigmaDiag_lof`,
  `sigmaDiag_apply`, `sigmaDiag_sigmaDiag` (involutivity).
* `directSumBaseChange_sigmaQR` + symm form — σ intertwines the base change
  with `sigmaDiag` (double induction, `TensorProduct` then
  `DirectSum.induction_on`).
* `sigmaDiag_mem_directSumPiece` and the `conj_symm` engine
  **`map_sigma_directSumPiece`**:
  `((directSumPiece A k).map (directSumBaseChange M).symm).map (sigmaQ (⨁ M))
  = (directSumPiece (fun i k => (A i k).map (sigmaQ (M i))) k).map (…).symm`.

## 2. The convolution-tensor recipe (for the design-B tensor module)

For `(V ⊗ W) n` on `⨁ i : ℤ, M i` with `M i := (V i).carrier ⊗[ℚ] (W (n-i)).carrier`,
take the componentwise Hodge structures `T i := (V i).str.tensor ((W (n-i)).str)`
(weight `i + (n - i)`) and set `A i := (T i).H : ℤ × ℤ → Submodule ℂ (ℂ ⊗[ℚ] M i)`:

* `H pq := (directSumPiece A pq).map (directSumBaseChange M).symm.toLinearMap`;
* `isInternal := (isInternal_directSumPiece fun i => (T i).isInternal).mapEquiv
  (directSumBaseChange M).symm`;
* `supported pq h := by rw [directSumPiece_eq_bot (fun i => (T i).supported pq
  (by omega-from i + (n-i) = n)), Submodule.map_bot]` — the weight identity
  `i + (n - i) = n` is consumed only inside a `Prop`, so no cast layer
  appears;
* `conj_symm p q := by rw [map_sigma_directSumPiece]; exact congrArg _
  (directSumPiece_congr fun i => (T i).conj_symm p q)` — morally; use
  `directSumPiece_congr` to rewrite the componentwise images to the swapped
  pieces, then `rfl`-level `Submodule.map` congruence;
* `Module.Finite ℚ (⨁ i, M i)` := `moduleFinite_directSum_of_finite
  (finite_not_subsingleton_conv …)` with componentwise
  `Module.Finite.tensorProduct`; the OBJECT-level support field is
  `finite_not_subsingleton_conv` applied to the two `finite_support` fields.
* Associativity bookkeeping later: `biSup_fiber_comp` is the piece identity
  for iterated regrouping; the carrier-level reassociation will additionally
  want `DirectSum.sigmaLcurry`-style equivalences (NOT provided here — check
  `DFinsupp.sigmaCurry` API when you get there).

## 3. Upstream candidates (flagged in-file)

`iSupIndep_sigma_of_le` / `iSupIndep_prod_of_le` (complete modular lattices —
the strongest of the batch), `isInternal_range_lof` (+ its two halves),
`iSupIndep_map_of_injective`, `mem_directSumPiece_iff` +
`directSumPiece_eq_iInf_comap` + `isInternal_directSumPiece` (as a
`DirectSum` API family), `moduleFinite_directSum`, `biSup_fiber_comp`,
`biSup_fiber_add`, `isInternal_biSup_fiber_add`.

## 4. Compile-time gotchas (new ledger entries)

1. **`subst` eliminates the RHS name.** With `hi : i = i₀` (both plain
   locals), `subst hi` removes `i₀`; terms written after it must say `A i k`,
   not `A i₀ k` (bit twice — identical sigma/prod proofs).
2. **`abel` dies on literal-pair projections.** A goal
   `(i, n−i).1 + (i, n−i).2 = n` half-normalizes and fails (projections are
   treated as atoms) even though they iota-reduce. Fix: `show i + (n-i) = n`
   first (defeq), then `abel`. New tactic-side instance of the ledger's
   Prod-projection hazard.
3. **`ext` + `rintro` leave Set-coe memberships.** After `ext x` on a
   `Submodule` equality, destructured memberships read `t ∈ ↑p`;
   `rw [mem_lemma] at ht` fails syntactically (and `rintro` into an `iSup`
   membership explodes into its `sInf` unfolding). Bridge with defeq
   `have ht' : t ∈ p := ht` / `show _ ∈ p`, then rewrite. Also: patterns must
   match the NUMBER of `.map` layers — `⟨-, ⟨t, ht, rfl⟩, rfl⟩` on a
   single-`map` membership is what triggers the `iSup` explosion.
4. **Coercion residue at rw-chain ends**: `⇑e.symm` vs `⇑e.symm.toLinearMap`
   leaves `e.symm t = ↑e.symm t`; a trailing `rfl` closes it (cheap defeq).
5. **This Lake pin has no `-j/--jobs` flag** (`lake 5.0.0`); irrelevant in
   practice — one new module builds serially against cached oleans.
6. Positive finds: `TensorProduct.directSumRight` has the S-linear algebra
   form (base change over ⨁ is free); `DirectSum.unique` and
   `TensorProduct.uniqueLeft/Right` give all needed subsingleton transport;
   `Module.Finite` pi instance needs only `[Finite ι]`;
   `DirectSum.induction_on` (zero/of/add) + `← DirectSum.lof_eq_of ℚ` is the
   clean way to reach `lof`-form generators inside inductions.
7. In σ-naturality inductions, count `map_add` rewrites carefully: the first
   `tmul_add` rewrites BOTH sides at once (same instance), after which each
   `map_add` fires once per composite layer — the symmetric-looking chain is
   wrong.

## 5. Verification status

* `lake build HodgePilot.InternalPi`: green, 8565 jobs, zero errors AND zero
  warnings (full log grepped, not tail-trusted).
* Axiom audit: all 40 declarations exactly within
  `[propext, Classical.choice, Quot.sound]` (several need fewer:
  `biSup_fiber_snd/fst/comp` are axiom-free, `biSup_fiber_add` is
  propext-only, `subsingleton_directSum` propext+Quot.sound).
* Repo: only `HodgePilot/InternalPi.lean` added (`git status`: `??` on it and
  the sibling's in-flight `GradedFin.lean`, which was not touched). No
  commits, no pushes. Integration: `import HodgePilot.InternalPi` in
  `HodgePilot.lean`, 40 audit lines into `Tier4.lean` (list in the session
  report), full `lake build`.
