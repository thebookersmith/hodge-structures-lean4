# Design memo — SEMISIMPLICITY FROM POLARIZATIONS (`HodgePilot/Semisimplicity.lean`)

Date: 2026-07-07. Pipeline template #8 (memo-first). Target: one new file,
`HodgePilot/Semisimplicity.lean`, importing `HodgePilot.Polarization` and
`HodgePilot.AbelianInstance`. No existing file is touched.

**Verification status of this memo.** Every Mathlib name below was grep-verified
against the pinned Mathlib (`.lake/packages/mathlib`, manifest fabf563a, Lean
v4.31.0) AND — for the load-bearing ones — **elaboration-verified**: the scratch
file

```
C:\Users\Booker\AppData\Local\Temp\claude\C--Users-Booker-Desktop-hodge\ad2e4162-a6a2-449d-b688-de9c3418bd73\scratchpad\semis_scratch.lean
```

compiles with **zero errors** via `lake env lean <path>` from the repo root. It
`#check`s every cited signature and, more importantly, contains ten `example`s
that pre-compile the risky steps of this design (instance resolution
`Module.FaithfullyFlat ℚ ℂ`, the ℚ-side `IsCompl` reuse, the defeq
`Submodule.baseChange = range`, the `comap_of_injective` slot-in, the
`IsRefl`-from-`symm` derivation, the conj/ℚ-smul compatibility). A builder agent
should re-run that scratch first; if it is green, every external interface in
this memo is live.

---

## 0. Executive summary

We formalize, for a polarized pure rational Hodge structure `(h, P)` of weight
`n` on `V`:

1. **Sub-Hodge-structure** (`SubHodge h`): a ℚ-submodule `N ≤ V` whose base
   change `N.baseChange ℂ ≤ ℂ ⊗[ℚ] V` is invariant under the Hodge projections
   of `h`. Equivalently (lemma): `N.baseChange ℂ` is the (internal) sum of its
   intersections with the pieces `H^{p,q}`.
2. **Induced Hodge structure** `h.sub N : QHodgeStructure n ↥N.toSubmodule` —
   the kernel comap route of `Abelian.lean` transfers **verbatim** (§3, table).
3. **Restriction of the polarization** `P.restrict N : Polarization (h.sub N)`.
4. **THE THEOREM.** The orthogonal complement
   `W := P.form.orthogonal N.toSubmodule` (Mathlib's
   `LinearMap.BilinForm.orthogonal`) is again a sub-Hodge-structure
   (`P.orthoComplement N : SubHodge h`), and `IsCompl N.toSubmodule W` —
   so `h ≅ (h.sub N) ⊕ (h.sub (P.orthoComplement N))` as Hodge structures,
   packaged as an iso in `HodgeStructCat n` via the existing
   `QHodgeStructure.prod` + `isoOfBijective`.
5. **Categorical packaging**: the pin has **no semisimple-category API at all**
   (§7 — exact inventory). Honest target = the splitting theorem above;
   category-level "semisimple" packaging deferred, by design.

The one place with genuine design risk — the mismatch between the positivity we
POSSESS (on complex points of the pieces) and the nondegeneracy the ℚ-side
NEEDS (on rational points of the sub) — is analyzed in §5.3 and discharged by a
single bridging "master separating lemma" (§5.4) with a fully worked plan and a
hand-computed micro-example (§6.1). The design deliberately avoids **both** of
the two classically tempting but Lean-expensive routes: no Weil operator `C` is
ever bundled, and no dimension counting over ℂ is ever done (§5.8 explains why
the σ-descent shortcut is *mathematically false* and why the finrank route is
unnecessary).

Entitled public-claim sentence for this module (calibrated):

> "Every sub-Hodge-structure of a polarized pure rational Hodge structure is a
> direct summand: its orthogonal complement with respect to the polarization
> form is again a sub-Hodge-structure, and the two are complementary — the
> splitting theorem that underlies semisimplicity of polarizable Hodge theory,
> with the direct-sum decomposition realized as an isomorphism in the abelian
> category `HodgeStructCat n`."

Never say "the category of Hodge structures is semisimple" (unproved and, for
the full non-polarizable category, not even claimed by the classical
literature), and never "Tannakian" except inside "ingredients of a neutral
Tannakian category" (standing rule; not needed here at all).

---

## 1. What we already have (read carefully before building)

### 1.1 `Polarization.lean` — the exact fields

```lean
structure Polarization {n : ℤ} (h : QHodgeStructure n V) where
  form : LinearMap.BilinForm ℚ V
  symm : ∀ x y, form x y = (-1) ^ n * form y x            -- ℚ-valued, zpow in n
  orthogonal : ∀ p q p' q' : ℤ, (p', q') ≠ (q, p) →
    ∀ x ∈ h.H (p, q), ∀ y ∈ h.H (p', q'), baseChangeℂ form x y = 0
  hermitian_real : ∀ (p q : ℤ), p + q = n → ∀ x ∈ h.H (p, q),
    (Iexp (p - q) * baseChangeℂ form x (sigmaQ V x)).im = 0
  positive : ∀ (p q : ℤ), p + q = n → ∀ x ∈ h.H (p, q), x ≠ 0 →
    0 < (Iexp (p - q) * baseChangeℂ form x (sigmaQ V x)).re
```

Facts that matter for the design:

* `baseChangeℂ B` is an `abbrev` for `B.baseChange ℂ`. **Elaboration-verified:
  it does NOT carry a `[Module.Finite ℚ V]` argument** (only
  `[AddCommGroup V] [Module ℚ V]`), so it can be used on arbitrary ℚ-spaces,
  including `↥N`.
* `orthogonal` quantifies four separate integers with the exclusion
  `(p', q') ≠ (q, p)` — first argument in `H^{p,q}`, second in `H^{p',q'}`.
  This single field powers ALL the collapse lemmas of §5.5.
* `positive` and `hermitian_real` take `p q : ℤ` **separately** and pieces at
  the literal pair `(p, q)` — the Prod-projection hazard from the ledger
  applies: when working at an index `pq : ℤ × ℤ`, do `obtain ⟨p, q⟩ := pq`
  BEFORE applying these fields (Prod eta is definitional, so `h.H (p, q)` and
  `h.H pq` then agree).
* `hermitian_real` is **never needed** in this module (only `positive` and
  `orthogonal` are). Less to thread.
* NAMING HAZARD: `Polarization.orthogonal` is a **field**. The new
  sub-structure construction must NOT be named `Polarization.orthogonal` —
  we use `Polarization.orthoComplement`.

### 1.2 `Abelian.lean` — the kernel/sub machinery we reuse

All of the following are public and reused as-is (grep-verified, and the
comap slot-in is elaboration-verified in the scratch):

* `sigmaQ_baseChange (g : V →ₗ[ℚ] W) (x) : sigmaQ W (g.baseChange ℂ x) = g.baseChange ℂ (sigmaQ V x)`
  — σ-naturality; instantiated at `g := N.subtype` this is exactly
  "σ-stability of `N.baseChange ℂ`".
* `subtype_baseChange_injective (p : Submodule ℚ V) : Function.Injective ⇑(p.subtype.baseChange ℂ)`.
* `map_sigmaQ_comap_baseChange (g) (A) : (A.comap (g.baseChange ℂ)).map (sigmaQ V') = (A.map (sigmaQ V)).comap (g.baseChange ℂ)`
  — gives `conj_symm` of the induced structure in one rewrite.
* `DirectSum.IsInternal.comap_of_injective (hA) (hj : Injective j) (hfin) (hinv : ∀ i, ∀ x ∈ j.range, ↑(hA.proj i x) ∈ j.range) : IsInternal fun i => (A i).comap j`
  — the engine. Its `hinv` argument is **definitionally** the
  `SubHodge.proj_stable` field below (verified: an `example` in the scratch
  feeds a `Submodule.baseChange`-phrased hypothesis straight into it).
* `HodgeHom.proj_mem_ker_baseChange`, `ker_baseChange_eq_range`,
  `range_subtype_baseChange`, `HodgeHom.proj_mem_range_baseChange` — these
  make `ker f` and `range f` *instances* of `SubHodge` for free (§2.3).
* From `Rigidity.lean`: `DirectSum.IsInternal.proj (i) : M →ₗ[R] ↥(A i)`,
  `proj_of_mem (hx : x ∈ A i) : hA.proj i x = ⟨x, hx⟩`,
  `proj_of_mem_ne (hij : j ≠ i) (hx : x ∈ A j) : hA.proj i x = 0`
  (NOTE argument order `j ≠ i`),
  `sum_coe_proj (u) (hs : ∀ i, A i ≠ ⊥ → i ∈ s) : (∑ i ∈ s, ↑(hA.proj i u)) = u`.
* `WellFoundedGT.finite_ne_bot_of_iSupIndep h.isInternal.submodule_iSupIndep :
  {pq | h.H pq ≠ ⊥}.Finite` — the standard finite-support move.

### 1.3 `Additive.lean` / `AbelianInstance.lean` — packaging we reuse

* `QHodgeStructure.prod (M K) : QHodgeStructure n (V × W)` with `inlHom`,
  `inrHom`, `fstHom`, `sndHom` and the `HodgeHom` additive group
  (`instAdd`, `HodgeHom.ext`).
* `HodgeHom.inverse (f) (e : V ≃ₗ[ℚ] W) (he : ↑e = f.toLinearMap) : HodgeHom hW hV`
  (Rigidity) and `HodgeStructCat.isoOfBijective (f : X ⟶ Y) (hf : Bijective ⇑f.toLinearMap) : X ≅ Y`
  (AbelianInstance) — turn the bijective sum map into a categorical iso.
* `hodgeHom_ext` / unconstrained `HodgeHom.ext` for any morphism equalities
  (NEVER `hom_ext` where object metavariables can appear — ledger).

---

## 2. Sub-Hodge-structures — the definition (task item 1)

### 2.1 The definition

```lean
/-- A sub-Hodge-structure of `h`: a ℚ-submodule whose base change is invariant
under the Hodge projections of `h`. -/
structure SubHodge {n : ℤ} {V : Type*} [AddCommGroup V] [Module ℚ V]
    [Module.Finite ℚ V] (h : QHodgeStructure n V) where
  toSubmodule : Submodule ℚ V
  proj_stable : ∀ (pq : ℤ × ℤ), ∀ x ∈ toSubmodule.baseChange ℂ,
    ((h.isInternal.proj pq x : h.H pq) : ℂ ⊗[ℚ] V) ∈ toSubmodule.baseChange ℂ
```

Two deliberate choices:

* **Use Mathlib's `Submodule.baseChange`.** Verified in the pin
  (`Mathlib/LinearAlgebra/TensorProduct/Tower.lean:830`):
  `Submodule.baseChange A p := LinearMap.range (p.subtype.baseChange A)` — this
  is **definitionally** (`rfl`, elaboration-verified) the range formulation
  that `Abelian.lean` already standardizes on, so nothing in the existing
  machinery needs rephrasing, while we gain Mathlib's lemmas for free:
  `Submodule.tmul_mem_baseChange_of_mem (a : A) (hm : m ∈ p) : a ⊗ₜ m ∈ p.baseChange A`,
  `Submodule.toBaseChange_surjective' (hy : y ∈ p.baseChange A) : ∃ x : A ⊗[R] ↥p, ↑(p.toBaseChange A x) = y`
  (obtain-friendly!), `baseChange_bot`, `baseChange_top`, `baseChange_mono`,
  `baseChange_le_iff`. There is **no** `Submodule.baseChange_sup` in the pin —
  we prove the one instance we need (§5.8) as a generic lemma (upstream
  candidate).
* **`proj_stable` matches the `hinv` slot of `comap_of_injective` verbatim**
  (elaboration-verified) — internality of the induced structure is a one-liner.

Provide the trivial membership coercion lemma up front (bundled-boundary
hygiene, per ledger — state it as `Iff.rfl`):

```lean
theorem SubHodge.mem_baseChange_iff (N : SubHodge h) {x : ℂ ⊗[ℚ] V} :
    x ∈ N.toSubmodule.baseChange ℂ
      ↔ x ∈ LinearMap.range (N.toSubmodule.subtype.baseChange ℂ) := Iff.rfl
```

### 2.2 Equivalent characterization: pieces-compatible

The classical definition ("`N_ℂ` is the direct sum of its pieces
`N_ℂ ∩ H^{p,q}`") is a lemma, not the definition — the projection form is the
one every proof consumes:

```lean
theorem SubHodge.baseChange_eq_biSup (N : SubHodge h) :
    N.toSubmodule.baseChange ℂ
      = ⨆ pq : ℤ × ℤ, (N.toSubmodule.baseChange ℂ ⊓ h.H pq)
```

Plan (≤): for `x ∈ N_ℂ`, `x = ∑_{pq ∈ hfin.toFinset} ↑(proj pq x)`
(`sum_coe_proj`), each summand lies in `N_ℂ ⊓ H^{pq}` (`proj_stable` +
subtype membership), conclude by `Submodule.sum_mem` +
`Submodule.mem_iSup_of_mem`. (≥): `iSup_le fun pq => inf_le_left`. ~15 lines.

The **converse** (pieces-compatible ⇒ proj_stable) closes the equivalence:
from `x ∈ ⨆ pq (N_ℂ ⊓ H^{pq})`, get a `DFinsupp` decomposition
(`Submodule.mem_biSup_iff_exists_dfinsupp` — Submodule namespace, needs
`DecidableEq (ℤ × ℤ)`, recover via `classical`; ledger note), then
`proj pq x = the pq-component` by `proj_of_mem`/`proj_of_mem_ne` termwise. This
direction is **stretch layer** (nothing downstream needs it); land the ≤/≥
lemma, cut the converse cleanly if time runs out.

### 2.3 Relation to the kernel construction (task item 1, "relate precisely")

`Abelian.lean`'s kernel and image ARE instances of this pattern; the new file
records them as `SubHodge`s with zero new mathematics:

```lean
/-- The kernel of a Hodge morphism as a sub-Hodge-structure (re-packaging the
invariance lemmas of `Abelian.lean`). -/
def SubHodge.ofKernel (f : HodgeHom hV hW) : SubHodge hV where
  toSubmodule := LinearMap.ker f.toLinearMap
  proj_stable pq x hx := by
    -- `(ker f).baseChange ℂ = range ((ker f).subtype.baseChange ℂ)` is `rfl`;
    -- `ker_baseChange_eq_range` converts range-membership to `ker f_ℂ`;
    -- `f.proj_mem_ker_baseChange` is the invariance.
    rw [SubHodge-side Iff.rfl, ← ker_baseChange_eq_range f.toLinearMap] at hx ⊢
    exact f.proj_mem_ker_baseChange pq hx

def SubHodge.ofImage (f : HodgeHom hV hW) : SubHodge hW where
  toSubmodule := LinearMap.range f.toLinearMap
  proj_stable pq x hx := by
    rw [show _ = _ from rfl, range_subtype_baseChange f.toLinearMap] at hx ⊢
    exact f.proj_mem_range_baseChange pq hx
```

(The `rw [show _ = _ from rfl]` spelling is schematic — in practice `hx` is
*already* range-membership by defeq and `exact` after the two named rewrites
suffices; see the kernel `isInternal` field in `Abelian.lean` lines 354–359 for
the exact incantation to mirror.) Validation `example`s, both `rfl`:

```lean
example (f : HodgeHom hV hW) (pq : ℤ × ℤ) :
    (hV.sub (SubHodge.ofKernel f)).H pq = f.kernel.H pq := rfl
example (f : HodgeHom hV hW) (pq : ℤ × ℤ) :
    (hW.sub (SubHodge.ofImage f)).H pq = f.image.H pq := rfl
```

If these two `rfl`s hold (they should: both sides are
`comap (subtype.baseChange ℂ) (…)` at syntactically identical submodules), the
memo's claim "the kernel comap route transfers verbatim" is *machine-checked*.

---

## 3. The induced Hodge structure on a sub (task item 2)

```lean
def QHodgeStructure.sub (h : QHodgeStructure n V) (N : SubHodge h) :
    QHodgeStructure n ↥N.toSubmodule where
  H pq := (h.H pq).comap (N.toSubmodule.subtype.baseChange ℂ)
  supported pq hpq := by
    rw [h.supported pq hpq, Submodule.comap_bot, LinearMap.ker_eq_bot]
    exact subtype_baseChange_injective _
  isInternal :=
    h.isInternal.comap_of_injective (subtype_baseChange_injective _)
      (WellFoundedGT.finite_ne_bot_of_iSupIndep h.isInternal.submodule_iSupIndep)
      N.proj_stable
  conj_symm p q := by
    rw [map_sigmaQ_comap_baseChange, h.conj_symm p q]

def SubHodge.incl (N : SubHodge h) : HodgeHom (h.sub N) h where
  toLinearMap := N.toSubmodule.subtype
  maps_pieces _ := Submodule.map_comap_le _ _
```

**Verbatim-transfer table** (kernel construction, `Abelian.lean` lines 348–381
→ `sub`):

| field | kernel proof | `sub` proof | transfer |
|---|---|---|---|
| `H pq` | `comap ((ker f).subtype.baseChange ℂ)` | `comap (N.subtype.baseChange ℂ)` | rename only |
| `supported` | `comap_bot` + `ker_eq_bot` + `subtype_baseChange_injective` | identical | verbatim |
| `isInternal` | `comap_of_injective` + finiteness + `hinv` *derived* from `ker_baseChange_eq_range` + `proj_mem_ker_baseChange` | `comap_of_injective` + finiteness + `hinv := N.proj_stable` | verbatim, minus the ker-specific `hinv` derivation — which *becomes* `SubHodge.ofKernel.proj_stable` (§2.3) |
| `conj_symm` | `map_sigmaQ_comap_baseChange` + `hV.conj_symm` | identical | verbatim |
| inclusion | `subtype` + `Submodule.map_comap_le` | identical | verbatim |

100% of the route transfers; the only "new" content in §2–§3 is the structure
declaration itself. Also provide the membership simp lemma (defeq, but stated
once so nobody re-derives it):

```lean
@[simp] theorem QHodgeStructure.sub_H (h) (N) (pq) :
    (h.sub N).H pq = (h.H pq).comap (N.toSubmodule.subtype.baseChange ℂ) := rfl
theorem SubHodge.mem_sub_H_iff (N) {pq} {x : ℂ ⊗[ℚ] ↥N.toSubmodule} :
    x ∈ (h.sub N).H pq ↔ N.toSubmodule.subtype.baseChange ℂ x ∈ h.H pq := Iff.rfl
```

`Module.Finite ℚ ↥N.toSubmodule` resolves by instance (elaboration-verified;
same resolution already carries `HodgeHom.kernel`).

---

## 4. Restriction of a polarization to a sub (task item 3)

### 4.1 The bridge lemma (the only real content)

```lean
theorem restrict_baseChangeℂ (B : LinearMap.BilinForm ℚ V) (p : Submodule ℚ V)
    (x y : ℂ ⊗[ℚ] ↥p) :
    baseChangeℂ (B.restrict p) x y
      = baseChangeℂ B (p.subtype.baseChange ℂ x) (p.subtype.baseChange ℂ y)
```

Mathlib interface (all elaboration-verified):
`LinearMap.BilinForm.restrict (B) (W) : BilinForm R ↥W := B.domRestrict₁₂ W W`,
application is **`rfl`** (`LinearMap.domRestrict₁₂_apply`; scratch confirms
`B.restrict W x y = B ↑x ↑y := rfl`), and
`LinearMap.BilinForm.baseChange_tmul : B.baseChange A (a ⊗ₜ m) (a' ⊗ₜ m') = (B m m') • (a * a')`.

Proof plan: double `TensorProduct.induction_on` (outer on `x`, inner on `y`).
`zero`: `map_zero` / `LinearMap.zero_apply` on both sides (for the first slot,
`map_zero` of the bilinear map then `LinearMap.zero_apply`). `add`: `map_add` /
`LinearMap.add_apply`. `tmul c ⟨v, hv⟩ / tmul d ⟨w, hw⟩`: LHS
`= (B v w) • (c * d)` by `baseChange_tmul` + the `rfl` restrict application;
RHS: `LinearMap.baseChange_tmul` twice (`p.subtype.baseChange ℂ (c ⊗ₜ ⟨v,hv⟩) = c ⊗ₜ v`)
then `baseChange_tmul` again — same value. The exact double-induction pattern
is in the codebase at `Tensor.lean` (`sigmaQR_tensorEquiv`) and
`Abelian.lean` (`sigmaQR_baseChange`). ~25 lines.

### 4.2 The restriction, field by field

```lean
def Polarization.restrict (P : Polarization h) (N : SubHodge h) :
    Polarization (h.sub N) where
  form := P.form.restrict N.toSubmodule
  symm x y := P.symm (x : V) (y : V)          -- restrict-apply is rfl
  orthogonal p q p' q' hne x hx y hy := by
    rw [restrict_baseChangeℂ]
    exact P.orthogonal p q p' q' hne _ hx _ hy   -- hx/hy ARE ambient memberships (Iff.rfl)
  hermitian_real p q hpq x hx := by
    rw [restrict_baseChangeℂ, ← sigmaQ_baseChange]   -- σ_V (j x) = j (σ_N x), reversed
    exact P.hermitian_real p q hpq _ hx
  positive p q hpq x hx hxne := by
    rw [restrict_baseChangeℂ, ← sigmaQ_baseChange]
    refine P.positive p q hpq _ hx (fun hz => hxne ?_)
    exact subtype_baseChange_injective _ (by rw [hz, map_zero])
```

Notes: `hx : x ∈ (h.sub N).H (p,q)` unfolds by `Iff.rfl` to
`j x ∈ h.H (p, q)` — pass it directly (no rewriting through the bundled
boundary). The `sigmaQ_baseChange` rewrite orientation: the goal after
`restrict_baseChangeℂ` contains `j (sigmaQ ↥N x)`; rewrite RIGHT-to-left to
`sigmaQ V (j x)` (`← sigmaQ_baseChange`). If `rw` misbehaves at the semilinear
map (it can — `sigmaQ` is `→ₛₗ`), state the equation as a `have` via
`(sigmaQ_baseChange N.toSubmodule.subtype x).symm` and use `rw [hσ]` on the
plain equation — term-mode fallback per ledger.

**Corollary for free**: the orthogonal complement (§5) is itself polarized —
`P.restrict (P.orthoComplement N)` — which is what makes decomposition into
simples an induction in a future module. One line, land it.

---

## 5. THE THEOREM (task item 4)

### 5.1 What `Polarization.lean` already gives us — precisely

* **Orthogonality across pieces** (`P.orthogonal`): `B_ℂ` pairs `H^{p,q}` with
  `H^{p',q'}` trivially unless `(p',q') = (q,p)`. This is COMPLETE for our
  needs: both collapse lemmas (§5.5) and the piece-orthogonality of the
  invariance proof use only this field.
* **Positivity on complex points of pieces** (`P.positive`): for
  `0 ≠ x ∈ H^{p,q}` (a COMPLEX vector, `p+q=n`),
  `0 < Re (Iexp (p−q) · B_ℂ(x, σx))`.
* **(−1)^n-symmetry over ℚ** (`P.symm`) — gives reflexivity (§5.7).
* Nothing else. In particular: NO rational positivity of any kind, NO
  nondegeneracy statement, NO Weil operator, NO Hermitian form object.

### 5.2 What the pinned Mathlib offers — exact names (all verified)

File `Mathlib/LinearAlgebra/BilinearForm/Orthogonal.lean`
(+ `SesquilinearForm/Basic.lean` for the root notions):

```lean
LinearMap.BilinForm.orthogonal (B : BilinForm R M) (N : Submodule R M) : Submodule R M
  -- := N.orthogonalBilin B ; membership (Iff.rfl, scratch-verified):
  --    m ∈ B.orthogonal N ↔ ∀ n ∈ N, B n m = 0
  -- CHIRALITY: the new element sits in the SECOND slot. Keep this straight.
LinearMap.BilinForm.mem_orthogonal_iff : m ∈ B.orthogonal N ↔ ∀ n ∈ N, B.IsOrtho n m
LinearMap.BilinForm.IsOrtho B x y : Prop  -- := B x y = 0 (defeq; isOrtho_def)
LinearMap.BilinForm.orthogonal_bot : B.orthogonal ⊥ = ⊤            -- @[simp]
LinearMap.BilinForm.orthogonal_le (h : N ≤ L) : B.orthogonal L ≤ B.orthogonal N
LinearMap.BilinForm.le_orthogonal_orthogonal (b : B.IsRefl) : N ≤ B.orthogonal (B.orthogonal N)
LinearMap.BilinForm.restrict (B) (W) : BilinForm R ↥W               -- apply is rfl
LinearMap.BilinForm.nondegenerate_restrict_of_disjoint_orthogonal
  (B : BilinForm R₁ M₁) (b : B.IsRefl) (hW : Disjoint W (B.orthogonal W)) :
  (B.restrict W).Nondegenerate                                      -- CommRing, no findim
-- THE WORKHORSE (Field K + [FiniteDimensional K V]):
LinearMap.BilinForm.isCompl_orthogonal_of_restrict_nondegenerate
  (b₁ : B.IsRefl) (b₂ : (B.restrict W).Nondegenerate) : IsCompl W (B.orthogonal W)
LinearMap.BilinForm.restrict_nondegenerate_iff_isCompl_orthogonal (b₁ : B.IsRefl) :
  (B.restrict W).Nondegenerate ↔ IsCompl W (B.orthogonal W)
-- also available if ever needed (not used in this design):
LinearMap.BilinForm.orthogonal_orthogonal (hB : B.Nondegenerate) (hB₀ : B.IsRefl) (W) :
  B.orthogonal (B.orthogonal W) = W
LinearMap.BilinForm.finrank_orthogonal (hB : B.Nondegenerate) (W) :
  finrank K (B.orthogonal W) = finrank K V - finrank K W
-- root notions:
LinearMap.IsRefl, LinearMap.SeparatingLeft, LinearMap.SeparatingRight,
LinearMap.Nondegenerate  -- := SeparatingLeft ∧ SeparatingRight
LinearMap.IsRefl.nondegenerate_iff_separatingLeft (hB : B.IsRefl) :
  B.Nondegenerate ↔ B.SeparatingLeft   -- CommRing; scratch-verified on B.restrict over ℚ
```

`FiniteDimensional K V` is an **abbrev** of `Module.Finite K V`
(`FiniteDimensional/Defs.lean:75`), so our standing `[Module.Finite ℚ V]`
IS the required instance — scratch-verified: the `IsCompl` lemma applies in our
context with zero glue.

Also verified for the bridge: `Module.FaithfullyFlat.one_tmul_eq_zero_iff
(m : M) : (1 : A) ⊗ₜ[R] m = 0 ↔ m = 0` with instance `Module.FaithfullyFlat ℚ ℂ`
found automatically (`FaithfullyFlat R M` for `[Nontrivial M] [Module.Free R M]`
+ `Module.Free.of_divisionRing`). NOT in Mathlib: `Nondegenerate.baseChange`
(no base-change-of-nondegenerate lemma exists in the pin — irrelevant to this
design, see §5.8, but worth knowing).

### 5.3 THE GAP — stated loudly (this is where the design risk lives)

**What we possess** is positivity of `x ↦ Re (Iexp(p−q) · B_ℂ(x, σx))` on the
NONZERO COMPLEX points of each piece `H^{p,q} ⊆ ℂ ⊗[ℚ] V`.

**What the ℚ-side theorem needs** (`isCompl_orthogonal_of_restrict_nondegenerate`)
is `(P.form.restrict N.toSubmodule).Nondegenerate` — a statement about
RATIONAL vectors: `v ∈ N`, `(∀ w ∈ N, B v w = 0) → v = 0`, for the ℚ-VALUED
form `B`.

These live on different sides of the base change, and there is **no rational
positivity to fall back on**: for odd `n` the form is alternating
(`B(v,v) = 0` identically), so nothing like "B is positive definite on `N`"
is even true. The ONLY positivity in the theory is the complex one, and the
bridge must cross `ℚ → ℂ ⊗ ℚ` in the forward direction (rational vector ↦ its
image `1 ⊗ v`), decompose THERE, and come back only through a contradiction.
Concretely the bridge needs, and this design provides:

1. `v ≠ 0 ⟹ 1 ⊗ₜ v ≠ 0` — faithful flatness of `ℂ/ℚ`
   (`Module.FaithfullyFlat.one_tmul_eq_zero_iff`, instance auto-resolves;
   elaboration-verified).
2. The pieces of `1 ⊗ v` stay inside `N_ℂ` — exactly `N.proj_stable`
   (this is WHY the definition of sub-Hodge-structure is the projection one).
3. Cross-terms vanish — the collapse lemma (§5.5), powered by `P.orthogonal`.
4. σ-bookkeeping — `sigmaQ_baseChange` (exists) + ONE new lemma: conjugation
   compatibility of `B_ℂ` (§5.6).
5. Per-piece contradiction — `P.positive` applied at each nonzero piece.

There is a real subtlety we designed AROUND (it would otherwise be the
worked-plan's sinkhole): the naive computation of the "Hermitian norm" of a
piece, `B_ℂ(z_pq, σ z_pq)`, wants the commutation `σ ∘ π_{p,q} = π_{q,p} ∘ σ`
of conjugation with the projections — a genuinely new lemma with a fiddly
uniqueness-of-decomposition proof. **The plan below never needs it**: instead
of relating `σ z_pq` to a projection of `σ z`, we flip the pairing with the
conj-compatibility of `B_ℂ` FIRST and then collapse on the *other* slot, where
the projection is `π_{p,q} z = z_pq` on the nose. See step (d) of §5.4.

**Verdict: the gap is real but fully bridgeable; no showstopper.** The bridging
lemma below is ~60 lines of Lean along entirely proven patterns, and its
arithmetic was hand-verified on the weight-one example (§6.1).

### 5.4 The master separating lemma (the bridging lemma) — worked plan

Everything downstream (rational nondegeneracy on `N` AND the ℂ-side
disjointness in §5.8) is THE SAME statement, so prove it once, at the complex
level, in the chirality that matches Mathlib's `orthogonal`:

```lean
/-- Hodge–Riemann positivity separates the complex points of a
sub-Hodge-structure: a vector of `N_ℂ` that `B_ℂ`-pairs to zero with all of
`N_ℂ` (in the second slot) is zero. -/
theorem Polarization.baseChange_separating (P : Polarization h) (N : SubHodge h)
    {z : ℂ ⊗[ℚ] V} (hz : z ∈ N.toSubmodule.baseChange ℂ)
    (horth : ∀ x ∈ N.toSubmodule.baseChange ℂ, baseChangeℂ P.form x z = 0) :
    z = 0
```

Worked plan (letters = actual proof steps):

(a) `classical`. `hfin := WellFoundedGT.finite_ne_bot_of_iSupIndep
    h.isInternal.submodule_iSupIndep`. Decompose:
    `hdecomp : (∑ pq ∈ hfin.toFinset, ↑(h.isInternal.proj pq z)) = z`
    by `sum_coe_proj` with coverage `fun pq hpq => hfin.mem_toFinset.mpr hpq`.

(b) Reduce to per-piece vanishing: it suffices to prove
    `hpiece : ∀ pq, (↑(h.isInternal.proj pq z) : ℂ ⊗[ℚ] V) = 0`;
    then `z = ∑ … = 0` by `hdecomp ▸ Finset.sum_eq_zero`.

(c) Fix `pq`; `obtain ⟨p, q⟩ := pq` (Prod-eta hygiene, §1.1). Case
    `hn : p + q = n` or not. If NOT: `h.supported (p,q) hn : h.H (p,q) = ⊥`,
    and the coerced projection lies in `h.H (p,q)`, hence is `0`
    (`(Submodule.eq_bot_iff _).mp` — the exact three-line move is in
    `Abelian.lean` lines 92–96).

(d) If `hn` holds: `by_contra hne`. Set
    `zpq := (↑(h.isInternal.proj (p,q) z) : ℂ ⊗[ℚ] V)` and collect:
    * `hmemH : zpq ∈ h.H (p, q)` — subtype membership of the projection;
    * `hmemN : zpq ∈ N.toSubmodule.baseChange ℂ` — `N.proj_stable (p,q) z hz`;
    * `hσH : sigmaQ V zpq ∈ h.H (q, p)` — `h.conj_symm p q ▸ Submodule.mem_map_of_mem hmemH`;
    * `hσN : sigmaQ V zpq ∈ N.toSubmodule.baseChange ℂ` — σ-stability:
      `obtain ⟨u, rfl⟩ := hmemN` (range form, defeq), then
      `sigmaQ_baseChange N.toSubmodule.subtype u` rewrites
      `σ (j u) = j (σ u)`, which is `⟨σ u, rfl⟩`-membership.
    Now the two-step kill, avoiding σ-vs-projection commutation entirely:
    * **collapse** (right-slot, lemma §5.5 with `x := sigmaQ V zpq ∈ H^{q,p}`,
      so the surviving index is `(p, q)`):
      `baseChangeℂ P.form (sigmaQ V zpq) z
         = baseChangeℂ P.form (sigmaQ V zpq) zpq`
      — because `π_{(p,q)} z = zpq` *by definition of `zpq`* (no σ involved);
    * hence by `horth _ hσN`:  `h0 : baseChangeℂ P.form (sigmaQ V zpq) zpq = 0`.
    * **flip** with conjugation compatibility (§5.6, applied at
      `x := sigmaQ V zpq`, `y := zpq`, then `sigmaQ_sigmaQ`):
      `baseChangeℂ P.form zpq (sigmaQ V zpq)
         = starRingEnd ℂ (baseChangeℂ P.form (sigmaQ V zpq) zpq) = conj 0 = 0`.

(e) Contradiction with positivity:
    `hpos := P.positive p q hn zpq hmemH hne` gives
    `0 < (Iexp (p−q) * baseChangeℂ P.form zpq (sigmaQ V zpq)).re`; rewrite the
    inner pairing to `0` by (d), `mul_zero`, `Complex.zero_re`, and
    `lt_irrefl` (or `simp at hpos`). ∎

Fallback if (d)'s `rw` fights the `set`-bound `zpq` (ledger: `set`-bound
functions are simp-opaque): don't `set`; work with the raw
`(↑(h.isInternal.proj (p,q) z))` term throughout, exactly as
`baseChange_proj_comm` in `Abelian.lean` does. That proof is the style guide
for this one.

### 5.5 The collapse lemmas (new, powered only by `P.orthogonal`)

```lean
/-- Pairing against a pure-(a,b) vector only sees the (b,a)-component. -/
theorem Polarization.apply_proj_right (P : Polarization h) {a b : ℤ}
    {x : ℂ ⊗[ℚ] V} (hx : x ∈ h.H (a, b)) (y : ℂ ⊗[ℚ] V) :
    baseChangeℂ P.form x y
      = baseChangeℂ P.form x ((h.isInternal.proj (b, a) y : h.H (b, a)) : ℂ ⊗[ℚ] V)

/-- Mirror image: pairing INTO a pure-(p,q) vector only sees the (q,p)-component. -/
theorem Polarization.apply_proj_left (P : Polarization h) {p q : ℤ}
    {y : ℂ ⊗[ℚ] V} (hy : y ∈ h.H (p, q)) (x : ℂ ⊗[ℚ] V) :
    baseChangeℂ P.form x y
      = baseChangeℂ P.form ((h.isInternal.proj (q, p) x : h.H (q, p)) : ℂ ⊗[ℚ] V) y
```

Plan for `apply_proj_right` (`apply_proj_left` is the mirror, summing in the
first slot via `map_sum` + `LinearMap.sum_apply`):

* `classical`; `hfin` as usual; `s := insert (b, a) hfin.toFinset` —
  the insert guarantees the surviving index is in the sum even when
  `h.H (b,a) = ⊥` (in which case its projection term is 0 on both sides and
  the lemma is the statement that everything else dies too).
* `y = ∑ pq ∈ s, ↑(proj pq y)` by `sum_coe_proj`
  (coverage: `Finset.mem_insert_of_mem ∘ hfin.mem_toFinset.mpr`).
* Push `baseChangeℂ P.form x` through the sum (`map_sum` — the partial
  application is a `ℂ`-linear map).
* `Finset.sum_eq_single_of_mem (b, a) (Finset.mem_insert_self _ _)`:
  for `pq ∈ s`, `pq ≠ (b, a)`, `obtain ⟨p', q'⟩ := pq`, the term is
  `P.orthogonal a b p' q' hne x hx _ (proj-membership)` where
  `hne : (p', q') ≠ (b, a)` is the hypothesis re-paired via `Prod.mk.injEq`.
* What remains is precisely the right-hand side. ~30 lines each. The whole
  skeleton — finite support, `sum_coe_proj`, `sum_eq_single_of_mem`,
  `proj_of_mem`/`proj_of_mem_ne` — is a copy of
  `HodgeHom.baseChange_proj_comm` (`Abelian.lean` 64–102), our most battle-
  tested pattern.

CHIRALITY CHECK (do this before writing code, it is the easiest way to ship a
false lemma): `P.orthogonal p q p' q' (hne : (p',q') ≠ (q,p))` kills
`B_ℂ(x, y)` for `x ∈ H^{p,q}`, `y ∈ H^{p',q'}`. In `apply_proj_right` the
fixed vector `x ∈ H^{a,b}` is in the FIRST slot, so the surviving second index
is `(b, a)`. In `apply_proj_left` the fixed `y ∈ H^{p,q}` is in the SECOND
slot; a first-slot piece `H^{a',b'}` survives iff `(p,q) = (b',a')`, i.e.
`(a',b') = (q,p)`.

### 5.6 Conjugation compatibility of the base-changed form (new)

```lean
theorem baseChangeℂ_sigmaQ_sigmaQ (B : LinearMap.BilinForm ℚ V) (x y : ℂ ⊗[ℚ] V) :
    baseChangeℂ B (sigmaQ V x) (sigmaQ V y)
      = starRingEnd ℂ (baseChangeℂ B x y)
```

Double `TensorProduct.induction_on`. Pure tensors: LHS
`= B_ℂ(c̄ ⊗ v, d̄ ⊗ w) = (B v w) • (c̄ * d̄)`; RHS
`= conj ((B v w) • (c * d))`. Close with `map_mul (starRingEnd ℂ)` and
conj-vs-ℚ-smul: **`(HodgePilot.conjQ).map_smul q z : conj (q • z) = q • conj z`
— term-mode, elaboration-verified** (`conjQ` from Tier 5 is conj as a ℚ-linear
map; its `map_smul` is definitionally about `starRingEnd ℂ`). Zero/add cases:
`map_zero`/`map_add` on both slots and on `conj`. ~25 lines.

### 5.7 The ℚ-side: reflexivity, restricted nondegeneracy, IsCompl

```lean
theorem Polarization.isRefl (P : Polarization h) : P.form.IsRefl
```
From `P.symm`: if `B x y = 0` then `0 = (-1)^n * B y x`, and
`(-1 : ℚ)^n ≠ 0` by `zpow_ne_zero n (by norm_num)` (signature verified:
`zpow_ne_zero (n : ℤ) : a ≠ 0 → a ^ n ≠ 0`), so `mul_eq_zero` forces
`B y x = 0`. **This exact derivation compiles** — it is an `example` in the
scratch file. Weight-generic; never case on the parity of `n`.

```lean
theorem Polarization.restrict_nondegenerate (P : Polarization h) (N : SubHodge h) :
    (P.form.restrict N.toSubmodule).Nondegenerate
```
Plan:
* restricted reflexivity: `fun x y hxy => P.isRefl _ _ hxy` (restrict-apply is
  `rfl`, scratch-verified).
* `SeparatingLeft`: take `v : ↥N` with `hv : ∀ w, (restrict) v w = 0`.
  * Feed the master lemma at `z := (1 : ℂ) ⊗ₜ (v : V)`:
    `hz := Submodule.tmul_mem_baseChange_of_mem 1 v.2`.
  * `horth`: a small helper (new, generic):
    ```lean
    theorem forall_baseChange_pairing_one_tmul (B) {p : Submodule ℚ V} {v : V}
        (hB : ∀ w ∈ p, B w v = 0) :
        ∀ x ∈ p.baseChange ℂ, baseChangeℂ B x ((1:ℂ) ⊗ₜ[ℚ] v) = 0
    ```
    by `obtain`-ing the `toBaseChange` preimage
    (`Submodule.toBaseChange_surjective'`) and one `TensorProduct.induction_on`:
    pure tensor `c ⊗ₜ ⟨w, hw⟩` pairs to `(B w v) • (c * 1) = 0`. The needed
    `hB` comes from `hv` through reflexivity:
    `P.isRefl ↑v ↑w (hv ⟨w, hw⟩) : B w v = 0`.
  * Master lemma ⟹ `1 ⊗ₜ ↑v = 0` ⟹ `↑v = 0`
    (`Module.FaithfullyFlat.one_tmul_eq_zero_iff`, rewrite form verified in
    scratch) ⟹ `v = 0` (`Submodule.coe_eq_zero` / `ZeroMemClass`).
* `Nondegenerate` from `SeparatingLeft`:
  `(LinearMap.IsRefl.nondegenerate_iff_separatingLeft hrefl).mpr` —
  scratch-verified to apply to `B.restrict W : BilinForm ℚ ↥W`.

```lean
theorem Polarization.isCompl_orthogonal (P : Polarization h) (N : SubHodge h) :
    IsCompl N.toSubmodule (P.form.orthogonal N.toSubmodule) :=
  LinearMap.BilinForm.isCompl_orthogonal_of_restrict_nondegenerate
    P.isRefl (P.restrict_nondegenerate N)
```
One line; Mathlib does the finrank bookkeeping internally. This term
compiles modulo the two inputs (scratch has the exact `example`).

### 5.8 The ℂ-side descent: `W_ℂ` is the complex orthogonal — WITHOUT finrank

Let `W := P.form.orthogonal N.toSubmodule`. To make `W` a `SubHodge` we must
show `W.baseChange ℂ` is projection-stable. The invariance argument (§5.9)
works for the COMPLEX orthogonal
`orthℂ := (baseChangeℂ P.form).orthogonal (N.toSubmodule.baseChange ℂ)`
(Mathlib's `orthogonal` again, now over `ℂ` — membership is `Iff.rfl`), so the
missing link is:

```lean
theorem Polarization.baseChange_orthogonal (P : Polarization h) (N : SubHodge h) :
    (P.form.orthogonal N.toSubmodule).baseChange ℂ
      = (baseChangeℂ P.form).orthogonal (N.toSubmodule.baseChange ℂ)
```

**Two rejected routes, for the record.**
(i) *σ-descent* ("a σ-stable complex subspace is defined over ℚ") is
**mathematically false**: `σ = conj ⊗ id` only sees the `ℂ/ℝ` layer, so
σ-stable subspaces of `ℂ ⊗_ℚ V` are those defined over `ℝ ⊗_ℚ V` — e.g.
`ℂ·(1⊗e₁ + √2 (1⊗e₂))` in `ℂ ⊗ ℚ²` is σ-stable and not rational. Do not go
near it.
(ii) *Dimension counting* (`finrank_orthogonal` over ℂ + `finrank_baseChange`
+ `eq_of_le_of_finrank_le`) works but needs `B_ℂ` nondegenerate over ℂ (no
Mathlib lemma; would need its own positivity derivation) plus a stack of
finrank glue. All of it is avoidable:

**The chosen route (sup + separating; no finrank, no `B_ℂ`-nondegeneracy).**

* (⊆) Generic pairing-vanishing lemma (new):
  ```lean
  theorem baseChangeℂ_pairing_eq_zero (B : LinearMap.BilinForm ℚ V)
      {p r : Submodule ℚ V} (hpr : ∀ v ∈ p, ∀ w ∈ r, B v w = 0) :
      ∀ x ∈ p.baseChange ℂ, ∀ y ∈ r.baseChange ℂ, baseChangeℂ B x y = 0
  ```
  Double induction via `toBaseChange_surjective'` preimages; pure×pure is
  `(B v w) • (c*d) = 0 • _ = 0` (`zero_smul`). Applied with
  `p := N.toSubmodule`, `r := W`, `hpr := fun v hv w hw => hw v hv` (the
  DEFINITION of `W`-membership, chirality: `w ∈ W ↔ ∀ v ∈ N, B v w = 0`).
  This gives `W.baseChange ℂ ≤ orthℂ` via `mem_orthogonal_iff`.
* (⊇) Sup lemma (new, generic, upstream candidate — verified absent from the
  pin):
  ```lean
  theorem Submodule.baseChange_sup_of_codisjoint {p r : Submodule ℚ V}
      (h : Codisjoint p r) : p.baseChange ℂ ⊔ r.baseChange ℂ = ⊤
  ```
  `eq_top_iff` + take any `x : ℂ ⊗[ℚ] V`, `TensorProduct.induction_on`:
  pure tensor `c ⊗ₜ v` — split `v = a + b`, `a ∈ p`, `b ∈ r`
  (`Submodule.codisjoint_iff_exists_add_eq`, signature verified:
  `Codisjoint p p' ↔ ∀ z, ∃ x y, x ∈ p ∧ y ∈ p' ∧ x + y = z`), then
  `c ⊗ₜ v = c ⊗ₜ a + c ⊗ₜ b` (`TensorProduct.tmul_add`), memberships by
  `tmul_mem_baseChange_of_mem`, close with `Submodule.add_mem`,
  `mem_sup_left/right`. Zero/add cases trivial. ~20 lines.
  (A full `baseChange_sup : (p ⊔ r).baseChange A = p.baseChange A ⊔ r.baseChange A`
  is the same proof plus `baseChange_mono`; land the general form if it costs
  nothing — nicer upstream shape.)
* Assemble (⊇): take `y ∈ orthℂ`. By the sup lemma with
  `(P.isCompl_orthogonal N).codisjoint` (§5.7 — note the ℚ-side theorem is an
  INPUT here; order the file accordingly) write `y = u + w`,
  `u ∈ N.baseChange ℂ`, `w ∈ W.baseChange ℂ` (`Submodule.mem_sup`).
  `w ∈ orthℂ` by (⊆), so `u = y − w ∈ orthℂ` (submodule `sub_mem`). Now `u`
  satisfies BOTH hypotheses of the master lemma (§5.4):
  `hz := u ∈ N.baseChange ℂ` and
  `horth := fun x hx => (mem_orthogonal_iff.mp u-mem) x hx` — so `u = 0` and
  `y = w ∈ W.baseChange ℂ`. ∎

### 5.9 Projection-stability of the orthogonal, and the payoff object

```lean
theorem Polarization.proj_mem_orthogonal (P : Polarization h) (N : SubHodge h)
    (pq : ℤ × ℤ) {y : ℂ ⊗[ℚ] V}
    (hy : y ∈ (baseChangeℂ P.form).orthogonal (N.toSubmodule.baseChange ℂ)) :
    ((h.isInternal.proj pq y : h.H pq) : ℂ ⊗[ℚ] V)
      ∈ (baseChangeℂ P.form).orthogonal (N.toSubmodule.baseChange ℂ)
```

Pure orthogonality, no positivity. Take `x ∈ N.baseChange ℂ`;
`obtain ⟨p, q⟩ := pq`; must show `B_ℂ(x, π_{(p,q)} y) = 0`. Chain of the two
collapse lemmas:

1. `apply_proj_left` (the projection `π_{(p,q)} y` lives in `h.H (p,q)`, so
   only the `(q,p)`-component of `x` matters):
   `B_ℂ(x, π_{(p,q)} y) = B_ℂ(π_{(q,p)} x, π_{(p,q)} y)`.
2. `apply_proj_right` at `π_{(q,p)} x ∈ h.H (q,p)` — surviving second index
   `(p, q)` — read BACKWARDS to un-collapse the second slot:
   `B_ℂ(π_{(q,p)} x, π_{(p,q)} y) = B_ℂ(π_{(q,p)} x, y)`.
3. `π_{(q,p)} x ∈ N.baseChange ℂ` by `N.proj_stable`, so the value is `0` by
   `hy`. ∎ (~15 lines.)

```lean
def Polarization.orthoComplement (P : Polarization h) (N : SubHodge h) :
    SubHodge h where
  toSubmodule := P.form.orthogonal N.toSubmodule
  proj_stable pq x hx := by
    rw [P.baseChange_orthogonal N] at hx ⊢     -- plain ∈-rewrites, no dependent coercion
    exact P.proj_mem_orthogonal N pq hx
```

(`rw` at a membership in an equality of `Submodule ℂ (ℂ ⊗[ℚ] V)` is safe — the
ledger's dependent-coercion hazard concerns rewriting under `↥·`, which never
happens here.)

### 5.10 Complementarity, packaged

At this point we have, for `WS := P.orthoComplement N`:

* `P.isCompl_orthogonal N : IsCompl N.toSubmodule WS.toSubmodule` — "the two
  are complementary" in the strongest lattice sense (⊓ = ⊥, ⊔ = ⊤).
* Both carry induced structures `h.sub N`, `h.sub WS` and polarizations
  `P.restrict N`, `P.restrict WS`.

Direct-sum recovery (the splitting theorem in object form):

```lean
def Polarization.sumHom (P : Polarization h) (N : SubHodge h) :
    HodgeHom ((h.sub N).prod (h.sub (P.orthoComplement N))) h :=
  ((N.incl).comp ((h.sub N).fstHom (h.sub (P.orthoComplement N))))
    + (((P.orthoComplement N).incl).comp ((h.sub N).sndHom (h.sub (P.orthoComplement N))))

theorem Polarization.sumHom_bijective (P) (N) :
    Function.Bijective (P.sumHom N).toLinearMap
```

Plan: `(P.sumHom N).toLinearMap` sends `(x, y) ↦ ↑x + ↑y`; identify it with
`N.toSubmodule.subtype.coprod (P.form.orthogonal N.toSubmodule).subtype` by
`LinearMap.ext` (both sides are literally `↑x + ↑y`; likely `rfl` after
`LinearMap.coprod_apply`), then transport bijectivity from
`Submodule.prodEquivOfIsCompl` — verified signatures:
`Submodule.prodEquivOfIsCompl (p q) (h : IsCompl p q) : (↥p × ↥q) ≃ₗ[R] E`,
`Submodule.coe_prodEquivOfIsCompl : ↑(p.prodEquivOfIsCompl q h) = p.subtype.coprod q.subtype`.
So: `(p.prodEquivOfIsCompl q hcompl).bijective`, rewritten along the two
coe-identifications (use `congrArg DFunLike.coe`/`⇑`-congruence in term mode if
`rw` balks at the function coercion — ledger discipline). ~20 lines.

Categorical packaging (universe-polymorphic, any weight):

```lean
def Polarization.splitIso {X : HodgeStructCat.{u} n} (P : Polarization X.str)
    (N : SubHodge X.str) :
    HodgeStructCat.of (↥N.toSubmodule × ↥(P.form.orthogonal N.toSubmodule))
        ((X.str.sub N).prod (X.str.sub (P.orthoComplement N))) ≅ X :=
  HodgeStructCat.isoOfBijective (P.sumHom N) (P.sumHom_bijective N)
```

(Or state it over raw `V, h` and wrap both endpoints in `of` — builder's
choice; the `Hom` unfolds to `HodgeHom` by `rfl`, as everywhere in
`AbelianInstance.lean`.) An alternative weight-level inverse without the
category: `HodgeHom.inverse (P.sumHom N) (equiv) (he)` with
`equiv := LinearEquiv.ofBijective _ (P.sumHom_bijective N)` — include if free,
skip if the category iso lands.

**THE THEOREM, as it should be stated in the final report:**
`Polarization.orthoComplement` (the orthogonal complement is a
sub-Hodge-structure) + `Polarization.isCompl_orthogonal` (complementary) +
`Polarization.splitIso` (the induced decomposition is an isomorphism of Hodge
structures).

---

## 6. Worked micro-examples

### 6.1 Master lemma, hand-run on `weightOne` (sanity of §5.4's arithmetic)

`V = ℚ²`, `B = symplectic2`, pieces `H^{1,0} = ℂ·w₁`, `H^{0,1} = ℂ·w₂` with
`w₁ = bc₀ + i·bc₁`, `w₂ = bc₀ − i·bc₁`; `B_ℂ(w₁,w₂) = −2i`,
`B_ℂ(w₂,w₁) = 2i`, `B_ℂ(wᵢ,wᵢ) = 0` (all proved in `Polarization.lean`).
Take rational `v = (a, b)`, `z = 1 ⊗ v = a·bc₀ + b·bc₁`. Using
`bc₀ = (w₁+w₂)/2`, `bc₁ = −(i/2)(w₁−w₂)`:
`z = α w₁ + β w₂` with `α = (a − ib)/2`, `β = (a + ib)/2`. So
`z_{1,0} = α w₁`, `z_{0,1} = β w₂`, and

* `T_{1,0} = Iexp(1)·B_ℂ(αw₁, σ(αw₁)) = i·α·ᾱ·B_ℂ(w₁,w₂) = i·|α|²·(−2i) = 2|α|²`
* `T_{0,1} = Iexp(−1)·B_ℂ(βw₂, σ(βw₂)) = (−i)·|β|²·(2i) = 2|β|²`
* `T_{1,0} + T_{0,1} = 2(|α|² + |β|²) = a² + b²` — visibly the positive
  rational quadratic form the classical `B(v, Cv)` story predicts.

If `B(v, ·) = 0` on `ℚ²` then already `B(v,e₀) = −b = 0`, `B(v,e₁) = a = 0`;
the complex route reaches the same conclusion through
`T_{p,q} = 0 ⇒ z_{p,q} = 0 ⇒ z = 0 ⇒ v = 0`. Both sides agree: no sign error
survives in §5.4. (This uses `hermitian_w1`/`hermitian_w2` values already in
the repo.)

### 6.2 `weightOne` is simple (definition sanity)

A sub-Hodge-structure `N ⊊ ℚ²`, `N ≠ 0`, would be `ℚv` with
`N_ℂ = ℂ·(1⊗v)` (1-dimensional). Projection-stability puts both components
`π_{1,0}(1⊗v) ∈ ℂw₁` and `π_{0,1}(1⊗v) ∈ ℂw₂` inside the 1-dimensional
`N_ℂ`; since `ℂw₁ ⊓ ℂw₂ = ⊥` and the components sum to `1⊗v ≠ 0`, exactly one
is nonzero, i.e. `1⊗v ∈ ℂw₁` or `ℂw₂`. But `1⊗v = a·bc₀ + b·bc₁` has
RATIONAL coordinates, while `c·w₁ = c·bc₀ + ci·bc₁` forces `b/a = i ∉ ℚ`
(and symmetrically for `w₂`). Contradiction — `weightOne` has no proper
nonzero sub-Hodge-structure. NOT in scope to formalize (needs a `Simple`
instance and a mono classification), but it is the natural first theorem of
the follow-up module and a good paper example.

### 6.3 A genuine proper split (memo-level; Lean needs `Polarization.prod`, stretch)

`h₂ := weightOne.prod weightOne` on `ℚ⁴`, form `B ⊕ B`
(`(x,y),(x',y') ↦ B x x' + B y y'`), `N :=` the diagonal
`{(v, v)}` — proj-stable since the projections of a product act
componentwise (`Additive.lean`'s `prod` pieces are products of pieces). Its
orthogonal complement: `B⊕B((d,d),(x,y)) = B(d, x+y) = 0` for all `d` iff
`x + y = 0` (nondegeneracy of `B` on `ℚ²`), i.e. the ANTI-diagonal
`{(x, −x)}`. Complementary: `(z,w) = ((z+w)/2, (z+w)/2) + ((z−w)/2, −(z−w)/2)`,
intersection `0`. Everything rational, everything checkable by hand — this is
the worked example the eventual paper section should print. Formalizing it
requires `Polarization.prod` (direct sum of polarizations) — listed as stretch;
its `orthogonal/positive` fields reduce componentwise through
`prodBaseChange`, mirroring `QHodgeStructure.prod`.

### 6.4 In-file smoke tests (cheap, land them)

```lean
example : P.form.orthogonal (⊥ : Submodule ℚ V) = ⊤ :=
  LinearMap.BilinForm.orthogonal_bot          -- complement of 0 is everything
example (f : HodgeHom hV hW) (pq) :
    (hV.sub (SubHodge.ofKernel f)).H pq = f.kernel.H pq := rfl   -- §2.3
```

---

## 7. Categorical packaging (task item 5): exact pin inventory + recommendation

Grep results over the ENTIRE `Mathlib/CategoryTheory/` tree of the pin:

* **`CategoryTheory.Simple`** — EXISTS. `Mathlib/CategoryTheory/Simple.lean`:
  `class Simple (X : C) : Prop` requiring `[Category C] [HasZeroMorphisms C]`
  (verified signature in scratch). Supporting:
  `simple_iff_subobject_isSimpleOrder`, `subobject_simple_iff_isAtom`,
  `simple_of_cosimple` (abelian).
* **Schur's lemma** — EXISTS. `Mathlib/CategoryTheory/Preadditive/Schur.lean`:
  `isIso_of_hom_simple`; `DivisionRing (End X)` for simple `X` (with
  `[HasKernels C]`); the `finrank_hom_simple_simple_*` suite over a field with
  `[Linear 𝕜 C]`.
* **Semisimple categories — NOTHING.** Case-insensitive grep for "semisimple"
  across `Mathlib/CategoryTheory/` returns exactly ONE hit, a docstring in
  `Preadditive/HomOrthogonal.lean`: "This is preliminary to defining
  semisimple categories." There is **no class, no definition, no theorem**
  about semisimple (abelian or otherwise) categories in this pin.
* Module-side analogue for calibration: `IsSemisimpleModule` =
  `ComplementedLattice (Submodule R M)` (`RingTheory/SimpleModule/Basic.lean:66`)
  — i.e. Mathlib's own idiom for "semisimple" is *every subobject has a
  complement*, which is EXACTLY the shape of our splitting theorem.

**Recommendation (the honest target).** Ship the splitting theorem as the
headline — it is the fallback named in the task, and per the module-side
Mathlib idiom it IS the semisimplicity content:

> every sub-Hodge-structure of a polarized pure rational Hodge structure
> admits a complement (its polarization-orthogonal), realized as a
> direct-sum decomposition in `HodgeStructCat n`.

Defer ALL of the following, explicitly and by design:
* a `Simple (HodgeStructCat.of V2 weightOne)` instance (needs a
  mono ↔ injective characterization plus §6.2's argument — a clean small
  follow-up);
* the bridge `Subobject X ↔ SubHodge X.str` (Mathlib `Subobject` machinery;
  monos in an abelian category; medium follow-up);
* decomposition into finitely many simples (induction on `finrank` using
  `P.restrict` on both summands — the natural companion of the `Simple`
  follow-up);
* any "semisimple category" CLASS — does not exist in Mathlib; defining it
  well (à la `ComplementedLattice (Subobject X)` for all `X`, or
  every-object-a-finite-biproduct-of-simples) is a Mathlib-design
  conversation, i.e. paper-2 / upstream-arc material, not a pilot-module
  afterthought. Note the polarizable-objects caveat: the splitting is per
  polarized structure; the FULL category `HodgeStructCat n` contains
  non-polarizable objects, so no category-wide semisimplicity claim is
  entitled even informally.

---

## 8. Risk register and fallback layering

Ordered so that the file compiles and is valuable after EVERY layer (write to
disk early, keep it green, cut from the top):

* **Layer 1 (foundation, low risk):** `SubHodge`, `mem_baseChange_iff`,
  `QHodgeStructure.sub`, `sub_H`, `SubHodge.incl`, `ofKernel`/`ofImage` +
  `rfl` examples, `baseChange_eq_biSup` (≤ direction bundled in the equality).
* **Layer 2 (bilinear toolkit, low risk — pure induction patterns):**
  `restrict_baseChangeℂ`, `baseChangeℂ_sigmaQ_sigmaQ`,
  `baseChangeℂ_pairing_eq_zero`, `forall_baseChange_pairing_one_tmul`,
  `Submodule.baseChange_sup_of_codisjoint`, `Polarization.isRefl`.
* **Layer 3 (collapse lemmas, medium):** `apply_proj_right`,
  `apply_proj_left`. Risk: Finset bookkeeping around `insert`; mitigation:
  mirror `baseChange_proj_comm` line by line.
* **Layer 4 (the bridge + ℚ-side theorem, medium):**
  `baseChange_separating`, `Polarization.restrict_nondegenerate`,
  `Polarization.isCompl_orthogonal`. Risk concentrated in §5.4(d)'s rewrite
  choreography; mitigation: term-mode `have`-chains, no `set`.
* **Layer 5 (restriction of P, low):** `Polarization.restrict` (+ corollary
  on the complement once Layer 6 lands).
* **Layer 6 (ℂ-descent + the object, medium):**
  `baseChange_orthogonal`, `proj_mem_orthogonal`,
  `Polarization.orthoComplement`.
* **Layer 7 (packaging, low-medium):** `sumHom`, `sumHom_bijective`,
  `splitIso`, smoke `example`s.
* **Stretch (cut freely):** converse of pieces-compatibility;
  `Polarization.prod` + the §6.3 example; `HodgeHom.inverse`-based weight-level
  inverse.

Layer-4-fails contingency (not expected): Layers 1–3 + 5 alone are still a
shippable module ("sub-Hodge-structures, induced structures, restricted
polarizations") — but do not announce the splitting claim in that case.

---

## 9. New gotchas for the ledger (from this design pass)

1. **`Polarization.orthogonal` is a FIELD** of the structure; any orthogonal-
   complement construction needs a different name (`orthoComplement`).
2. **Mathlib `BilinForm.orthogonal` chirality:** `m ∈ B.orthogonal N ↔ ∀ n ∈ N, B n m = 0`
   — the tested element is in the SECOND slot ("right" orthogonal). With a
   reflexive form it doesn't matter mathematically, but every membership
   unfold in Lean sees the stated chirality; write hypotheses to match.
3. **`Submodule.baseChange A p` is definitionally
   `LinearMap.range (p.subtype.baseChange A)`** (`rfl`-verified) — Mathlib's
   `tmul_mem_baseChange_of_mem` / `toBaseChange_surjective'` /
   `baseChange_top` therefore compose with our existing range-based machinery
   with zero glue. Mathlib has NO `baseChange_sup` (our codisjoint version is
   an upstream candidate).
4. **`FiniteDimensional` is an abbrev of `Module.Finite`** — Mathlib's
   `[FiniteDimensional K V]` lemmas apply under our `[Module.Finite ℚ V]`
   directly (scratch-verified for `isCompl_orthogonal_of_restrict_nondegenerate`).
5. **σ-vs-projection commutation (`σ ∘ π_{p,q} = π_{q,p} ∘ σ`) is NOT needed
   and should not be proved casually** — flip the pairing with
   `baseChangeℂ_sigmaQ_sigmaQ` first, then collapse on the slot where the
   projection is definitionally the piece (§5.4(d)). σ-descent of complex
   subspaces to ℚ is mathematically false (only ℝ-descent); never argue
   rationality of a subspace from σ-stability.
6. **conj vs ℚ-smul on ℂ:** `(HodgePilot.conjQ).map_smul q z` proves
   `starRingEnd ℂ (q • z) = q • starRingEnd ℂ z` by defeq (Tier 5's `conjQ`
   IS `starRingEnd` as a ℚ-linear map). No `Rat.smul_def` exists in the pin;
   don't hunt for it.
7. **`Module.FaithfullyFlat ℚ ℂ` resolves by instance** (Free-of-divisionRing
   + Nontrivial), making `one_tmul_eq_zero_iff` the canonical
   "`1 ⊗ v = 0 ⟹ v = 0`" — no basis argument needed.
8. `zpow_ne_zero` signature: `(n : ℤ)` explicit FIRST, then `a ≠ 0`.
   `proj_of_mem_ne` hypothesis order: `j ≠ i` (source-index ≠ target-index).

## 10. Upstream candidates created by this module

* `Submodule.baseChange_sup` (and/or the codisjoint form) — verified gap.
* `baseChangeℂ_sigmaQ_sigmaQ` in the general form "`B.baseChange A` intertwines
  `conj ⊗ id` with `starRingEnd`" — probably wants a Mathlib-general statement
  over a star ring; keep ours concrete, note the generalization.
* The collapse lemmas are Hodge-specific (stay local); the master lemma is the
  paper's Lemma "polarization ⇒ nondegenerate on every sub" — a headline
  formalization first.

---

## 11. BUILDER-AGENT TASK BRIEF (ready to hand)

**Mission.** Create `C:/Users/Booker/Desktop/hodge/hodge_pilot/HodgePilot/Semisimplicity.lean`
— sub-Hodge-structures and the splitting theorem for polarized pure rational
Hodge structures, per the design memo
`C:/Users/Booker/Desktop/hodge/semisimplicity_design_memo.md` (read it in
full; §5 is the mathematical core, §8 the layer order you must follow).
Write ONLY this file. Build ONLY `lake build -j4 HodgePilot.Semisimplicity`.

**Before writing any code:** (1) read PROJECT_NOTES.md §8 + all 2026-07-07
entries; (2) re-run the memo's scratch check
`lake env lean "C:\Users\Booker\AppData\Local\Temp\claude\C--Users-Booker-Desktop-hodge\ad2e4162-a6a2-449d-b688-de9c3418bd73\scratchpad\semis_scratch.lean"`
from the repo root — it must report zero errors (if the file is gone,
reconstruct the `#check`s from memo §1/§5.2); (3) read `Polarization.lean`,
`Abelian.lean` (esp. `baseChange_proj_comm` and the kernel construction —
your style guides), `Additive.lean` (prod + HodgeHom add),
`AbelianInstance.lean` (`isoOfBijective`), `Rigidity.lean` lines 55–110
(`IsInternal.proj` API).

**File header:** `import HodgePilot.Polarization` and
`import HodgePilot.AbelianInstance`; `open scoped TensorProduct`;
`noncomputable section`; `namespace HodgePilot`. Variables follow
`Abelian.lean`: `{n : ℤ} {V : Type*} [AddCommGroup V] [Module ℚ V]
[Module.Finite ℚ V] {h : QHodgeStructure n V}` (universe-polymorphic
throughout; the category section may use `HodgeStructCat.{u}` like
`AbelianInstance.lean`).

**Deliverables in layer order (memo §8; each layer compiles before the next
starts; NEVER a sorry — cut incomplete layers cleanly):**
L1 `SubHodge`, `SubHodge.mem_baseChange_iff`, `QHodgeStructure.sub` (+
`sub_H` simp, `mem_sub_H_iff`), `SubHodge.incl`, `SubHodge.ofKernel`,
`SubHodge.ofImage`, two `rfl` examples, `SubHodge.baseChange_eq_biSup`.
L2 `restrict_baseChangeℂ`, `baseChangeℂ_sigmaQ_sigmaQ`,
`baseChangeℂ_pairing_eq_zero`, `forall_baseChange_pairing_one_tmul`,
`Submodule.baseChange_sup_of_codisjoint` (as `_root_.Submodule.…` if you keep
it generic), `Polarization.isRefl`.
L3 `Polarization.apply_proj_right`, `Polarization.apply_proj_left`
(chirality table in memo §5.5 — copy it into your comments).
L4 `Polarization.baseChange_separating` (memo §5.4 steps (a)–(e) verbatim),
`Polarization.restrict_nondegenerate`, `Polarization.isCompl_orthogonal`.
L5 `Polarization.restrict`.
L6 `Polarization.baseChange_orthogonal`, `Polarization.proj_mem_orthogonal`,
`Polarization.orthoComplement`.
L7 `Polarization.sumHom`, `Polarization.sumHom_bijective`,
`Polarization.splitIso`, smoke examples (memo §6.4).
Stretch (only if all green with time left): pieces-compat converse;
`Polarization.prod` + diagonal example.

**Hard rules (standing contract):** grep-verify EVERY Mathlib name before use
(the memo's names are verified against THIS pin, but re-verify anything you
add); never edit with `Set-Content` (BOM); after every build, grep the WHOLE
log for `error` (tail lies); use `hodgeHom_ext`/`HodgeHom.ext`, never
`hom_ext`, when object metavars can appear; state bundled-boundary facts as
term-mode defeq proofs; `obtain ⟨p, q⟩ := pq` before applying
`positive`/`orthogonal` fields; on lake lock errors wait 60s and retry; no
commits, no pushes, no sub-agents. FINAL REPORT format per contract:
paste-ready `#print axioms HodgePilot.<decl>` lines for every public
declaration (kernel-audited via a scratch file), the import line
(`import HodgePilot.Semisimplicity`), declaration count + landed-vs-cut,
entitled claim sentence (memo §0 verbatim), new gotchas.

Estimated size: 550–700 lines, ~30 public declarations. Everything hard has a
worked plan; the only genuinely new mathematics is §5.4, and its arithmetic is
hand-verified in §6.1.
