# Design memo: `HodgePilot/GradedFinRigid.lean` — rigidity and the monoidal fiber functor for `HodgeFamily`

**STATUS: LANDED, FULL SCOPE — all four brief items.** `lake build
HodgePilot.GradedFinRigid` green (8582 jobs, zero errors, zero warnings,
zero sorries; full log grepped, not tail-trusted). **77 declarations**, every
one kernel-audited by scratch `#print axioms` outside the repo via
`lake env lean`: 76 exactly `[propext, Classical.choice, Quot.sound]`,
1 strictly fewer (`coevIdx`, an abbrev, `[propext]` only). Only
`HodgePilot/GradedFinRigid.lean` (1194 lines) and this memo were written;
nothing committed; tree otherwise untouched (four sibling `??` files from
concurrent agents present, not mine). Import: `HodgePilot.GradedFinTensor`
(hence GradedFin + InternalPi transitively).

Brief items, all landed:

1. **Fiber functor**: already ON DISK — `GradedFin.lean` shipped
   `HodgeFamily.toModuleCat` (direct sum of components) with
   `toModuleCat_faithful` as its stretch item. Verified, not re-done.
2. **Monoidal + braided upgrade**: `toModuleCatCoreMonoidal` /
   `toModuleCatMonoidal : (toModuleCat : HodgeFamily.{0} ⥤ ModuleCat.{0} ℚ).Monoidal`
   / `toModuleCatBraided` — genuinely non-identity ε/μ (see §1).
3. **Duals**: `dualObj` (componentwise dual, support reflected through
   `n ↦ -n`), `evalFam`/`coevFam` concentrated in weight 0, both zigzags,
   `exactPairing : ExactPairing X (dualObj X)`, `hasRightDual`,
   `rightRigidCategory`, **`rigidCategory : RigidCategory (HodgeFamily.{0})`**
   (left duals through the braiding, as in `Graded.lean`).
4. Entitled sentence: §5.

## 1. The monoidal fiber functor: `CoreMonoidal.mk'` is the whole trick

* `ε : ℚ ≃ₗ ⨁ n, (𝟙_)ₙ` = `lof 0 ∘ unitη`, bijective by
  `lof_bijective_of_subsingleton` + `unitη_bijective` (both already in
  GradedFinTensor).
* `μ : (⨁ i, X_i) ⊗ (⨁ j, Y_j) ≃ₗ ⨁ n, ⨁_{a+b=n} X_a ⊗ Y_b` = Mathlib's
  `TensorProduct.directSumLeft`, then `directSumRight` summandwise (via
  `DirectSum.lmap`), then a `fiberRegroup` of the double ℤ-index into
  `ConvIndex` — nested `toModule` of `lof (i+j) ∘ lof ⟨(i,j), rfl⟩`,
  exactly the assocRegroup pattern. The INVERSE is defined independently
  (`toModule` of `TensorProduct.map (lof p.1) (lof p.2)`) and glued by
  `LinearEquiv.ofLinear`: this gives a generator lemma for μ⁻¹ **at a
  general summand element** (`fiberMu_symm_lof_lof`, no elementarity
  needed), which is what every coherence proof consumes.
* **The pin has `Functor.CoreMonoidal.mk'`** — the oplax constructor whose
  axioms are stated on the INVERSES of ε and μ. This matches our category
  exactly: HodgeFamily's unitors are explicit only in the inverse direction
  (the hom is strictness-derived and opaque), and mk''s
  `oplax_left/right_unitality` mention only `F.map (λ_ X).inv` — explicit.
  Every mk' axiom became a finite rewrite chain on generators; the oplax
  associativity is CAST-FREE (both sides end at syntactically equal
  elementary tensors — the propositional weight `r.2 + q.2` is consumed by
  μ⁻¹ before comparison). Only the braided law needs one `lof_cast_eq`
  (`i + j` vs `j + i`).

## 2. Duals: where the one unavoidable cast lives

* `dualObj X` component at `n` := structure literal (reducible, per the
  tensorObj gotcha) with carrier `Module.Dual ℚ (X.component (-n)).carrier`
  and str `((X.component (-n)).str.dual).weightCast (neg_neg n)`. Support:
  preimage of the support under `Neg.neg` (duals of subsingletons are
  subsingletons).
* **Coevaluation is cast-free** by indexing its summands with the
  DUAL-side weight: the summand at `k` is inserted at splitting
  `⟨(-k, k)⟩`, so its carrier is literally `X_{-k} ⊗ Dual(X_{-k})` and
  Mathlib's `coevaluation ℚ (X.component (-k)).carrier` drops in. The sum
  is over `coevSupport X := image Neg X.finite_support.toFinset`.
* **Evaluation carries the single cast**: the summand at `p : ConvIndex 0`
  pairs `Dual(X_{-p.1})` against `X_{p.2}` with `p.2 = -p.1` only
  propositional. Device: `compCast X (h : a = b)` by rfl-pattern-match,
  with `compCast_self … = LinearMap.id := rfl` (definitional proof
  irrelevance!) and the subst-lemma `heq_compCast`. Its `maps_pieces` is a
  one-subst reduction to the fixed-weight `evalHom.maps_pieces`
  (Rigidity.lean), consumed at defeq through `weightCast`'s untouched `H`.
* Both morphisms are dite-concentrated: `evalFam n := if h : n = 0 then
  (rfl-matched transport of the weight-0 hom) else 0`, and the weight-0
  branch composes with `unitη`/its reverse `eqToHom` so the ℚ-vs-carrier
  boundary is crossed exactly once (GradedFinTensor discipline).

## 3. The zigzags: everything elementary, scalars carry the case split

The key design decision (after a false start with lTensor-composites):
**never apply eval/coev to non-elementary elements.** Expand the
coevaluation element through `coevaluation_apply_one` FIRST (zeta-reduced
as `coevaluation_one_expand`), so the whole zigzag is a finite double sum
of elementary chains, and every step is one of: `associatorHom_apply`,
the new `associator_inv_apply_lof` (derived from the forward lemma +
componentwise `hom_inv_id`, term-mode-ascribed as a defeq composite),
`tensorHom_apply_lof_tmul`, and the new **`evalFam_apply_lof`**:

> `evalFam` at ANY weight `m` on `lof B (φ ⊗ ξ)` equals
> `evalScalar X φ ξ • unitGenAt m`,

where `evalScalar := if h : b = -a then φ (compCast X h ξ) else 0` and
`unitGenAt m := if h : m = 0 then (rfl-matched unitGen) else 0`. This
single lemma makes the `k ≠ -n` summands die by `evalScalar_neg` + `omega`
(no subsingleton arguments in the main flow), turns the surviving summand
into a basis sum closed by `Basis.sum_repr` (zigzag 1) or
`Basis.sum_dual_apply_smul_coord` (zigzag 2 — this exact dual-expansion
lemma exists in the pin), and defers ALL weight-propositionality to one
final `lof_cast_eq` + `heq_tmul_both` (a new two-slot HEq congruence) +
`heq_unitGenAt`/`heq_compCast`. Both zigzags are stated in all-explicit
inverse-unitor form (`λ⁻¹ ≫ coev▷X ≫ α ≫ X◁ev = ρ⁻¹` etc.) and converted
to the `ExactPairing` fields by `← cancel_epi (λ_ X).inv` +
`Iso.inv_hom_id_assoc` — two lines each.

## 4. Compile-time incidents → new ledger gotchas

1. **simp-under-`Finset.sum`-binders silently refused generator rewrites**
   that fired verbatim as `rw` outside the binder (`simp made no
   progress`), and `Finset.sum_congr rfl (fun i _ => ?_) |>.trans ?_`
   dies with unsynthesizable `g`-metavariables. Fix: hoist the
   per-summand computation into a standalone lemma (`zig1_term`,
   `zig2_term`) and pass it to `sum_congr` fully applied. General rule:
   **under big-operator binders, rewrite with a pre-proved per-index
   lemma, never with a tactic block.**
2. **Inline `refine lof_cast_eq (Subtype.ext (Prod.ext rfl h)) ?_` fails**
   ("expected `(↑?m).2 = (↑?m).2`") because `Prod.ext`'s pair metavars are
   not yet fixed; the two-goal form `refine lof_cast_eq ?_ ?_` then
   `exact Subtype.ext (Prod.ext rfl h)` works. Expected-type propagation
   order matters even for the SAME term.
3. **State boundary-crossing equations at the ℚ-typed RHS.** Rewriting
   `(eqToHom …).toLinearMap unitGen = unitOne` (carrier-typed) into a goal
   whose function expects `ℚ` produces an instances-transparency-poisoned
   target that blocks every later rewrite; stating the same lemma as
   `… = (1 : ℚ)` (defeq ascription) keeps the goal type-correct.
4. **`ext`-style helpers over generic direct-sum families need explicit
   family annotations** (`fiberTensor_ext (A := …) (B := …)` or a
   preceding full `show`): the `T`/family implicits stick as
   `Module ℚ ?m`-stuck metavariables under `refine`.
5. Positive finds: `Functor.CoreMonoidal.mk'` (oplax-axiom constructor) is
   in the pin and is THE constructor for categories whose structural isos
   are inverse-explicit; `Basis.sum_dual_apply_smul_coord` closes the dual
   zigzag in one rewrite; definitional proof irrelevance lets
   `compCast X (h : a = a) = LinearMap.id` be `rfl` even for opaque `h`;
   dite + rfl-pattern-match (`evalComp`, `unitGenCast`) reduces on literal
   `0` (`dif_pos rfl` + iota), giving clean `_zero` lemmas.

## 5. Entitled public claim (calibrated)

> **The category of finitely-supported weight families of pure rational
> Hodge structures (`HodgeFamily.{0}`) is an abelian, rigid, symmetric
> monoidal category equipped with a faithful monoidal (indeed braided)
> fiber functor to ℚ-vector spaces — every one of these a bundled Mathlib
> instance on a single category. This is the full ingredient list of a
> neutral Tannakian category realized in one category, with exactness of
> the fiber functor the one deferred property (its componentwise
> ingredients already exist in `Symmetric.lean`).**

NEVER a bare "Tannakian" — "ingredients of" remains the ceiling. Exactness
was explicitly out of tonight's scope; it is the natural next quick win
(the fixed-weight kernels/cokernels are componentwise, so the fiber
functor preserves them by the `Symmetric.lean` recipe transported along
`eval n`).

## 6. Verification status

* `lake build HodgePilot.GradedFinRigid`: "Build completed successfully
  (8582 jobs)", zero errors/warnings/sorries; full-log grep for `error`.
* Axiom audit: scratch files outside the repo via `lake env lean`; all 77
  declarations within `[propext, Classical.choice, Quot.sound]` (76 exact,
  `coevIdx` on `[propext]`).
* `git status --porcelain`: only `?? HodgePilot/GradedFinRigid.lean` from
  this agent (siblings' `??` files untouched). Nothing committed, no
  existing file edited. HEAD `ec03b99` at build time.
* Integration (main session): `import HodgePilot.GradedFinRigid` into
  `HodgePilot.lean` + `Tier4.lean`, append the 77 audit lines, full
  `lake build`. This module must land together with (or after)
  GradedFin/GradedFinTensor/InternalPi (already in Tier4 as of the
  Tannakian-tier commit).
