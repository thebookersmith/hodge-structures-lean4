# Design memo: `HodgePilot/Tensor.lean` — tensor product of pure Hodge structures

Target: `QHodgeStructure.tensor : QHodgeStructure n V → QHodgeStructure m W →
QHodgeStructure (n + m) (V ⊗[ℚ] W)`. Weight-(n) ⊗ weight-(m) = weight-(n+m),
with `H^{p,q}(V ⊗ W) = ⨁_{(a,b)+(c,d)=(p,q)} H^{a,b}(V) ⊗ H^{c,d}(W)`.
This memo was produced by Fable with every load-bearing Mathlib name verified by
grep against the pinned checkout at
`hodge_pilot\.lake\packages\mathlib` (Lean 4 v4.31.0 era, manifest fabf563a).
Follow it closely; where it says VERIFY, grep before use.

## 0. Repo context you must read first

- `HodgePilot/Tier6.lean` — `QHodgeStructure` (fields: `H : ℤ × ℤ → Submodule ℂ (ℂ ⊗[ℚ] V)`,
  `supported`, `isInternal : DirectSum.IsInternal H`, `conj_symm : (H (p,q)).map (sigmaQ V) = H (q,p)`).
- `HodgePilot/Tier5.lean` — `sigmaQR V : ℂ ⊗[ℚ] V →ₗ[ℚ] ...` = `TensorProduct.map conjQ LinearMap.id`;
  `sigmaQ V : ... →ₛₗ[starRingEnd ℂ] ...`; simp lemmas `sigmaQR_tmul`, `sigmaQ_apply`.
- `HodgePilot/Tier3.lean:15` — `instance : RingHomSurjective (starRingEnd ℂ)` (already there; enables `Submodule.map_iSup` for `sigmaQ`).
- `HodgePilot/Internal.lean:81` — OUR lemma
  `biSup_inf_biSup_le_of_iSupIndep {A : ι → Submodule R M} (hA : iSupIndep A) (P Q : ι → Prop) :
   (⨆ (i) (_ : P i), A i) ⊓ (⨆ (i) (_ : Q i), A i) ≤ ⨆ (i) (_ : P i ∧ Q i), A i`
  (+ equality form at :109). This does the heavy lifting for regrouping.
- `HodgePilot/Filtration.lean:57–69` — copy this proof pattern for conj_symm:
  local `hswap`, then `simp_rw [Submodule.map_iSup, hswap]`, then
  `le_antisymm (iSup₂_le fun pq hq => le_iSup₂ (f := ...) (witness) proof) (...)`.
- Mirror the import style / `noncomputable section` / `namespace HodgePilot` /
  `open scoped TensorProduct` conventions of `Polarization.lean` and `Opposed.lean`.

## 1. Verified Mathlib API (grep evidence; file paths relative to the mathlib checkout)

| Name | Signature (abridged) | File |
|---|---|---|
| `TensorProduct.mapIncl` | `abbrev mapIncl (p : Submodule R P) (q : Submodule R Q) : p ⊗[R] q →ₗ[R] P ⊗[R] Q` | `LinearAlgebra/TensorProduct/Map.lean:90` |
| `TensorProduct.range_mapIncl` | `range (mapIncl p q) = .map₂ (mk R _ _) p q` | same file :93 |
| `TensorProduct.range_mapIncl_mono` | monotone in both args | same file :125 |
| `Submodule.map₂` lemma pack | `map₂_bot_right :79, map₂_bot_left :86, map₂_sup_right :105, map₂_sup_left :113, map₂_eq_span_image2 :128, map₂_iSup_left :137, map₂_iSup_right :143, map_map₂ :162` | `Algebra/Module/Submodule/Bilinear.lean` |
| `TensorProduct.map₂_mk_top_top_eq_top` | `Submodule.map₂ (mk R M N) ⊤ ⊤ = ⊤` | `LinearAlgebra/TensorProduct/Defs.lean:434` |
| `TensorProduct.span_tmul_eq_top` | | `Defs.lean:423` |
| `TensorProduct.AlgebraTensorModule.cancelBaseChange` | `cancelBaseChange R A B M N : M ⊗[A] (A ⊗[R] N) ≃ₗ[B] M ⊗[R] N`; `cancelBaseChange_tmul : ... (m ⊗ₜ (a ⊗ₜ n)) = (a • m) ⊗ₜ n` (rfl/simp) | `LinearAlgebra/TensorProduct/Tower.lean:436,447` |
| `TensorProduct.AlgebraTensorModule.assoc` | `assoc R A B M P Q : (M ⊗[A] P) ⊗[R] Q ≃ₗ[B] M ⊗[A] (P ⊗[R] Q)`; `assoc_tmul` rfl | `Tower.lean:402,412` |
| `TensorProduct.AlgebraTensorModule.congr` | `congr (f : M ≃ₗ[A] P) (g : N ≃ₗ[R] Q) : (M ⊗[R] N) ≃ₗ[A] (P ⊗[R] Q)` | `Tower.lean:322` |
| `TensorProduct.congr` (plain, semilinear) | `Map.lean:248` | |
| `TensorProduct.directSum` | `TensorProduct.directSum R S M₁ M₂ : ((⨁ i₁, M₁ i₁) ⊗[R] ⨁ i₂, M₂ i₂) ≃ₗ[S] ⨁ i : ι₁ × ι₂, M₁ i.1 ⊗[R] M₂ i.2` — needs `[DecidableEq ι₁] [DecidableEq ι₂]` (ℤ×ℤ has it) | `LinearAlgebra/DirectSum/TensorProduct.lean:50` |
| `TensorProduct.directSum_lof_tmul_lof` / `directSum_symm_lof_tmul` | simp lemmas, `:83/:89` | same file |
| `DirectSum.toModule_lof` | `toModule R ι N φ (lof R ι M i x) = φ i x` | `Algebra/DirectSum/Module.lean:120` |
| `DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top` | `:517` | `Algebra/DirectSum/Module.lean` |
| `DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top` | `:508` | same |
| `DirectSum.IsInternal.submodule_iSupIndep` / `.submodule_iSup_eq_top` | `:455 / :450` | same |
| `iSupIndep.map_orderIso` | `(f : α ≃o β) : iSupIndep a → iSupIndep (f ∘ a)`-shaped, VERIFY exact form | `Order/SupIndep.lean:457` |
| `iSupIndep.disjoint_biSup` | `x ∉ y → Disjoint (t x) (⨆ i ∈ y, t i)` | `Order/SupIndep.lean:471` |
| `TensorProduct.map_injective_of_flat_flat` | injective `f`,`g` + flat ⇒ injective `map f g` — VERIFY exact file (referenced from `RingTheory/Flat/Domain.lean:30`; definition likely `RingTheory/Flat/...`) | grep it |
| `Module.Finite.tensorProduct` | instance | `RingTheory/TensorProduct/Finite.lean:96` |
| `Submodule.orderIsoMapComap` | `(e : M ≃ₗ[R] N) : Submodule R M ≃o Submodule R N`, maps `p ↦ p.map e` — VERIFY name/apply-lemma | grep |
| `DFinsupp.mapRange.linearEquiv` | `(e : Π i, β i ≃ₗ[R] β' i) : (Π₀ i, β i) ≃ₗ[R] Π₀ i, β' i` — VERIFY; `DirectSum` is defeq `Π₀` | grep |
| `DirectSum.linearMap_ext` | `(∀ i, f ∘ₗ lof .. i = g ∘ₗ lof .. i) → f = g` — VERIFY name | grep |
| `LinearMap.rangeRestrict` + `LinearMap.surjective_rangeRestrict`-ish | VERIFY exact coe/surjectivity lemma names | grep |

Known gotchas (from the repo's ledger — do not relearn):
`omit [..] in` / `set_option .. in` go BEFORE docstrings; verify every remembered
name by grep FIRST; `Submodule.map_iSup` for `sigmaQ` works because of the
`RingHomSurjective (starRingEnd ℂ)` instance in Tier3; `Prod` eta is
definitional (exploit: `x : (ℤ×ℤ)×(ℤ×ℤ)` is defeq `(x.1, x.2)`); avoid
positional `_` before conjunction hypotheses (HO-unification misparse).

## 2. Definitions (write exactly this architecture)

Ambient: `variable (V W : Type*) [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V]` (same for `W`).
`Module.Finite ℚ (V ⊗[ℚ] W)` is found by the `Module.Finite.tensorProduct` instance — confirm with a `#check`/example, don't restate.

### 2a. The base-change equivalence

```lean
/-- `(ℂ ⊗[ℚ] V) ⊗[ℂ] (ℂ ⊗[ℚ] W) ≃ₗ[ℂ] ℂ ⊗[ℚ] (V ⊗[ℚ] W)`. -/
noncomputable def tensorEquiv :
    ((ℂ ⊗[ℚ] V) ⊗[ℂ] (ℂ ⊗[ℚ] W)) ≃ₗ[ℂ] ℂ ⊗[ℚ] (V ⊗[ℚ] W) :=
  (TensorProduct.AlgebraTensorModule.cancelBaseChange ℚ ℂ ℂ (ℂ ⊗[ℚ] V) W) ≪≫ₗ
    (TensorProduct.AlgebraTensorModule.assoc ℚ ℚ ℂ ℂ V W)
```

Explicit-argument sanity: `cancelBaseChange R A B M N` with `R:=ℚ, A:=ℂ, B:=ℂ,
M:=ℂ⊗[ℚ]V, N:=W` gives `(ℂ⊗[ℚ]V) ⊗[ℂ] (ℂ⊗[ℚ]W) ≃ₗ[ℂ] (ℂ⊗[ℚ]V) ⊗[ℚ] W`;
`assoc R A B M P Q` with `R:=ℚ, A:=ℚ, B:=ℂ, M:=ℂ, P:=V, Q:=W` gives
`(ℂ⊗[ℚ]V) ⊗[ℚ] W ≃ₗ[ℂ] ℂ ⊗[ℚ] (V ⊗[ℚ] W)`. (Alternative if argument
elaboration fights you: `Tower.lean:441` has `distribBaseChange` whose `.symm`
is this composite — check its variable order.) Key simp lemma to prove
immediately (should be `rfl`-adjacent via `cancelBaseChange_tmul`,
`assoc_tmul`, `smul_tmul'`, `smul_eq_mul`):

```lean
@[simp] theorem tensorEquiv_tmul (c d : ℂ) (v : V) (w : W) :
    tensorEquiv V W ((c ⊗ₜ[ℚ] v) ⊗ₜ[ℂ] (d ⊗ₜ[ℚ] w)) = (d * c) ⊗ₜ[ℚ] (v ⊗ₜ[ℚ] w)
```
(`cancelBaseChange` yields `(d • (c ⊗ₜ v)) ⊗ₜ w`; `d • (c ⊗ₜ v) = (d*c) ⊗ₜ v`.
Keep whatever product order falls out definitionally; `mul_comm` when needed.)

### 2b. The pieces

Use `LinearMap.range (TensorProduct.mapIncl p q)` as the primitive (definitional
`rangeRestrict` access for §4; convert to `Submodule.map₂ (mk ℂ _ _) p q` via
`range_mapIncl` whenever the map₂ lemma pack is needed).

```lean
/-- The `(p,q)`-piece of the tensor product: the sum over all bidegree splittings. -/
noncomputable def tensorPiece (h : QHodgeStructure n V) (k : QHodgeStructure m W)
    (pq : ℤ × ℤ) : Submodule ℂ (ℂ ⊗[ℚ] (V ⊗[ℚ] W)) :=
  ⨆ (x : (ℤ × ℤ) × (ℤ × ℤ)) (_ : x.1 + x.2 = pq),
    (LinearMap.range (TensorProduct.mapIncl (h.H x.1) (k.H x.2))).map
      (tensorEquiv V W : _ →ₗ[ℂ] _)
```

Addition `x.1 + x.2` is componentwise in `ℤ × ℤ` (`Prod.instAdd`; `Prod.fst_add`,
`Prod.snd_add`, `Prod.mk_add_mk`, `Prod.ext_iff` are the simp tools).

## 3. General lemmas (put in a `section Regroup` at the top of the file; these are upstream candidates — docstring them well)

Ambient for these: `variable {R M ι κ : Type*} [Ring R] [AddCommGroup M] [Module R M]`
(match Internal.lean's variable style).

**L2 (regrouped independence — uses OUR Internal.lean lemma):**
```lean
theorem iSupIndep_biSup_fiber {A : κ → Submodule R M} (hA : iSupIndep A) (f : κ → ι) :
    iSupIndep fun i => ⨆ (k) (_ : f k = i), A k
```
Proof plan: `intro i₀`; `rw [disjoint_iff_inf_le]`. The right disjunct
`⨆ (i) (_ : i ≠ i₀), ⨆ (k) (_ : f k = i), A k ≤ ⨆ (k) (_ : f k ≠ i₀), A k`
by `iSup₂_le fun i hi => iSup₂_le fun k hk => le_iSup₂ ... k (hk ▸ hi)`
(named binders, not positional `_`). Then
`biSup_inf_biSup_le_of_iSupIndep hA (fun k => f k = i₀) (fun k => f k ≠ i₀)`
and the target `⨆ (k) (_ : f k = i₀ ∧ f k ≠ i₀), A k = ⊥` by
`iSup₂_le fun k hk => absurd hk.1 hk.2` into `le_bot_iff`/`simp`.

**L3 (regrouped sup):**
```lean
theorem biSup_fiber_eq_iSup (f : κ → ι) (A : κ → Submodule R M) :
    (⨆ i, ⨆ (k) (_ : f k = i), A k) = ⨆ k, A k
```
Try `rw [iSup_comm]; exact iSup_congr fun k => by simp` — the inner
`⨆ (i) (_ : f k = i), A k = A k` should be `iSup_iSup_eq_left` or
`iSup_iSup_eq_right` (VERIFY which orientation; else `le_antisymm` by hand).
This one holds in any complete lattice — if trivial to state generally, do so.

**L4 (transport along a linear equivalence):**
```lean
theorem DirectSum.IsInternal.mapEquiv {A : ι → Submodule R M} [DecidableEq ι]
    (hA : DirectSum.IsInternal A) {N : Type*} [AddCommGroup N] [Module R N]
    (e : M ≃ₗ[R] N) : DirectSum.IsInternal fun i => (A i).map (e : M →ₗ[R] N)
```
Proof plan: `rw [isInternal_submodule_iff_iSupIndep_and_iSup_eq_top] at hA ⊢`;
independence via `hA.1.map_orderIso (Submodule.orderIsoMapComap e)` — VERIFY
that `orderIsoMapComap` applied is defeq/simp-equal to `.map`; spanning via
`← Submodule.map_iSup, hA.2, Submodule.map_top, LinearEquiv.range`.

**L5 (regrouped internality):**
```lean
theorem DirectSum.IsInternal.regroup {A : κ → Submodule R M} [DecidableEq ι]
    (hA : DirectSum.IsInternal A) (f : κ → ι) :
    DirectSum.IsInternal fun i => ⨆ (k) (_ : f k = i), A k :=
  isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (iSupIndep_biSup_fiber hA.submodule_iSupIndep f)
    (by rw [biSup_fiber_eq_iSup]; exact hA.submodule_iSup_eq_top)
```
(Adjust DecidableEq hypotheses to whatever the `isInternal_submodule_*` lemmas
demand — recover with `classical` if needed.)

## 4. The hard theorem: internality of the ungrouped tensor family

```lean
theorem isInternal_tensor_family (h : QHodgeStructure n V) (k : QHodgeStructure m W) :
    DirectSum.IsInternal fun x : (ℤ × ℤ) × (ℤ × ℤ) =>
      LinearMap.range (TensorProduct.mapIncl (h.H x.1) (k.H x.2))
```

Build the composite equivalence and match it against `DirectSum.coeLinearMap`:

1. `εV : (⨁ ab, h.H ab) ≃ₗ[ℂ] ℂ ⊗[ℚ] V` from `h.isInternal`. VERIFY the idiom:
   `DirectSum.IsInternal` is `Function.Bijective (DirectSum.coeLinearMap A)`-or-
   `coeAddMonoidHom` — grep how Mathlib itself builds the equiv (look inside
   `IsInternal.collectedBasis` in `Algebra/DirectSum/Module.lean:460`); expect
   `LinearEquiv.ofBijective (DirectSum.coeLinearMap h.H) h.isInternal` possibly
   with a coercion bridge. Companion: `εV (lof ℂ _ _ ab a) = ↑a` via `toModule_lof`.
2. `Θ : (⨁ x, ↥(h.H x.1) ⊗[ℂ] ↥(k.H x.2)) ≃ₗ[ℂ] (ℂ⊗[ℚ]V) ⊗[ℂ] (ℂ⊗[ℚ]W) :=
   (TensorProduct.directSum ℂ ℂ _ _).symm ≪≫ₗ TensorProduct.congr εV εW`
   (plain `TensorProduct.congr` from `Map.lean:248` with identity ring homs, or
   `AlgebraTensorModule.congr` — whichever elaborates; both factors ℂ-linear).
3. Per-index corestriction equivalence, using flatness over the field ℂ:
   `mapIncl` is `map p.subtype q.subtype`; both subtypes injective
   (`Submodule.subtype_injective` — VERIFY name, maybe `injective_subtype`);
   `TensorProduct.map_injective_of_flat_flat` gives `Function.Injective (mapIncl ...)`
   (flat instances over a field should be found automatically — if not, grep
   the `Module.Flat` instance chain for free/vector-space modules and `haveI` it).
   Then
   `φ x : (↥(h.H x.1) ⊗[ℂ] ↥(k.H x.2)) ≃ₗ[ℂ] ↥(range (mapIncl ...)) :=
    LinearEquiv.ofBijective ((mapIncl ..).rangeRestrict) ⟨injective-of-rangeRestrict-from-injective, surjective_rangeRestrict⟩`
   (VERIFY the two rangeRestrict lemma names by grep; injectivity of the
   corestriction follows from injectivity of the map itself —
   `(injective_codRestrict ..).mpr`-style or a one-line `fun a b hab => ...`).
4. `Dφ := DFinsupp.mapRange.linearEquiv φ` (VERIFY name; `⨁` is reducibly `Π₀`).
5. Key identity, by `DirectSum.linearMap_ext` + per-summand `TensorProduct.ext'`
   (or elementwise on `a ⊗ₜ b`):
   `DirectSum.coeLinearMap _ ∘ₗ (Dφ : _ →ₗ[ℂ] _) = (Θ : _ →ₗ[ℂ] _)`.
   LHS on `lof x (a ⊗ₜ b)`: `DFinsupp.mapRange_single`-style commutation +
   `toModule_lof` + rangeRestrict-coe ⇒ `↑a ⊗ₜ ↑b`.
   RHS: `directSum_symm_lof_tmul` (note `x` vs `(x.1, x.2)` — Prod eta is
   definitional) + `congr_tmul` + `toModule_lof` ⇒ `↑a ⊗ₜ ↑b`. Equal.
6. Conclude `Function.Bijective (coeLinearMap ...)` from
   `coe = Θ ∘ Dφ.symm` (rearranged from 5) — composite of two bijectives.
   If `IsInternal` is stated via `coeAddMonoidHom`, the function coercions agree
   definitionally; keep to `Function.Bijective` level and it will unify.

Then:
```lean
theorem isInternal_tensorPiece (h ...) (k ...) :
    DirectSum.IsInternal (tensorPiece h k) :=
  -- transport, then regroup; definitional match with tensorPiece:
  ((isInternal_tensor_family h k).mapEquiv (tensorEquiv V W)).regroup (fun x => x.1 + x.2)
```
The `tensorPiece` definition in §2b was written so that the output of
`.regroup (fun x => x.1 + x.2)` is SYNTACTICALLY the `tensorPiece` family
(`⨆ (x) (_ : x.1 + x.2 = pq), (range ..).map ..` with `f x = i` ≡
`x.1 + x.2 = pq`) — if it doesn't unify by `rfl`, fix the definition to match
the lemma output, not vice versa.

## 5. `supported`

For `pq` with `pq.1 + pq.2 ≠ n + m`: show the whole `⨆` is `⊥` via
`le_bot_iff`/`eq_bot_iff` + `iSup₂_le fun x hx => ?_`. For each `x` with
`hx : x.1 + x.2 = pq`: at least one of `x.1.1 + x.1.2 = n`, `x.2.1 + x.2.2 = m`
fails (else `pq.1 + pq.2 = n + m` by `Prod.ext_iff`/`Prod.fst_add`/`Prod.snd_add`
component arithmetic — extract components then `omega`). In the failing case,
`h.supported x.1 hn : h.H x.1 = ⊥` (or `k.supported x.2 hm`), and
`range (mapIncl ⊥ q) = ⊥` via `range_mapIncl` + `Submodule.map₂_bot_left`
(resp. `map₂_bot_right`), then `Submodule.map_bot`.

## 6. Spanning is FREE (inside isInternal via §4) — no separate proof needed.
If you need `⨆ pq, tensorPiece h k pq = ⊤` standalone for a docstring example,
it is `(isInternal_tensorPiece h k).submodule_iSup_eq_top` — do not reprove.

## 7. `conj_symm`

Statement: `(tensorPiece h k (p, q)).map (sigmaQ (V ⊗[ℚ] W)) = tensorPiece h k (q, p)`.

**Step 1 — pointwise key lemma** (the design insight: σ is ℚ-linear
`TensorProduct.map conjQ id` at bottom, so NO semilinear-tensor API is needed):
```lean
theorem sigmaQR_tensorEquiv (x : ℂ ⊗[ℚ] V) (y : ℂ ⊗[ℚ] W) :
    sigmaQR (V ⊗[ℚ] W) (tensorEquiv V W (x ⊗ₜ[ℂ] y)) =
      tensorEquiv V W (sigmaQR V x ⊗ₜ[ℂ] sigmaQR W y)
```
Nested `TensorProduct.induction_on` (outer on `x`, inner on `y` in the tmul
case). zero: `simp`. add: `add_tmul`/`tmul_add` + `map_add` (both `tensorEquiv`
and `sigmaQR` are additive) — rewrite then the two IHs. Core case
`x = c ⊗ₜ v, y = d ⊗ₜ w`: both sides compute by
`simp [tensorEquiv_tmul, sigmaQR_tmul, map_mul]` to
`conj(d*c) ⊗ₜ (v ⊗ w) = (conj d * conj c) ⊗ₜ (v ⊗ w)`.

**Step 2 — per-summand submodule lemma** (span chase; all σ-map-of-span moves
have precedent in Tier8 `map_span_w1`):
```lean
theorem map_sigma_summand (h ...) (k ...) (x : (ℤ × ℤ) × (ℤ × ℤ)) :
    ((LinearMap.range (TensorProduct.mapIncl (h.H x.1) (k.H x.2))).map
        (tensorEquiv V W : _ →ₗ[ℂ] _)).map (sigmaQ (V ⊗[ℚ] W)) =
      (LinearMap.range (TensorProduct.mapIncl (h.H (x.1.2, x.1.1)) (k.H (x.2.2, x.2.1)))).map
        (tensorEquiv V W : _ →ₗ[ℂ] _)
```
Chain: `range_mapIncl` → `Submodule.map₂_eq_span_image2` → `Submodule.map_span`
(for `tensorEquiv`, linear) → `Submodule.map_span` (for `sigmaQ`, semilinear —
works, Tier8 precedent). Now a `Set`-level computation:
`⇑(sigmaQ _) '' (⇑(tensorEquiv V W) '' Set.image2 (· ⊗ₜ ·) ↑p ↑q)
 = ⇑(tensorEquiv V W) '' Set.image2 (· ⊗ₜ ·) (⇑(sigmaQ V) '' ↑p) (⇑(sigmaQ W) '' ↑q)`
via `Set.image_image2`, `Set.image2_image_left`, `Set.image2_image_right`
(VERIFY names) and `sigmaQR_tensorEquiv` pointwise (`sigmaQ_apply` bridges
`sigmaQ`/`sigmaQR`). Then `Submodule.map_coe`-style
(`σ '' ↑p = ↑(p.map (sigmaQ V))` — VERIFY: `Submodule.map_coe` exists) and
`h.conj_symm x.1.1 x.1.2 : (h.H (x.1.1, x.1.2)).map (sigmaQ V) = h.H (x.1.2, x.1.1)`
— note `h.H x.1` needs Prod-eta (`x.1 = (x.1.1, x.1.2)` definitionally).
Reverse the span rewrites to reassemble the RHS.

**Step 3 — reindex the sup.** Following Filtration.lean:61–69:
`simp_rw [Submodule.map_iSup, map_sigma_summand]` (the `RingHomSurjective`
instance makes `map_iSup` fire for `sigmaQ`; it must fire for BOTH iSup layers,
as in Filtration). Then `le_antisymm`, each direction `iSup₂_le fun x hx => le_iSup₂ (f := ...) witness proof` with
witness `((x.1.2, x.1.1), (x.2.2, x.2.1))` and predicate transport:
`hx : x.1 + x.2 = (p, q)` gives `(x.1.2, x.1.1) + (x.2.2, x.2.1) = (q, p)` by
`Prod.ext_iff`/`Prod.mk_add_mk` component juggling (components: from
`x.1.1 + x.2.1 = p` and `x.1.2 + x.2.2 = q` conclude swapped — `omega` after
extraction, or `Prod.ext` + `simp`). Give `le_iSup₂` its `f :=` explicitly
(repo gotcha: implicit-function unification fails here).

## 8. Assembly + audit hooks

```lean
/-- Tensor product of pure Hodge structures: weight `n` ⊗ weight `m` has weight `n + m`. -/
noncomputable def QHodgeStructure.tensor (h : QHodgeStructure n V)
    (k : QHodgeStructure m W) : QHodgeStructure (n + m) (V ⊗[ℚ] W) where
  H := tensorPiece h k
  supported := ...
  isInternal := isInternal_tensorPiece h k
  conj_symm := ...
```
plus a `#check @QHodgeStructure.tensor` smoke line. Do NOT add examples that
need computation of concrete pieces (Tate ⊗ Tate is a later corollary file).
Do NOT touch Tier4.lean (Fable adds the axiom audit after compile).

## 9. Draft-agent contract (non-negotiable)

1. DRAFT ONLY: write the complete `HodgePilot/Tensor.lean` to disk. Do NOT run
   `lake build` or any lake/elan command. Do NOT modify any other file.
2. GREP-VERIFY every Mathlib identifier you use against the pinned checkout
   before writing it (this memo's names included — trust but verify; if a name
   differs, use what the checkout says and note the deviation).
3. Do NOT spawn sub-agents. Do all work with direct Read/Grep/Glob/Write calls.
4. Every `sorry` is forbidden. If a step resists, write your best complete
   attempt and flag it in your report (Fable fixes at compile time).
5. Final report (your last message): list of (a) any names that differed from
   the memo, (b) steps you're least confident about, ranked, (c) any design
   deviations and why. No pleasantries, no code in the report — the code goes
   in the file.
