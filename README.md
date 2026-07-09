# Pure Hodge Structures in Lean 4

A Lean 4 / Mathlib formalization of pure rational Hodge structures. To our
knowledge, based on a search conducted 2026-07-01, this is the first
formalization of pure Hodge structures in any proof assistant.

This is an early-stage pilot library, not a finished theory. See
[Status](#status) and [Roadmap](#roadmap) below for what is and is not yet
covered.

## AI disclosure

This library was developed through human-AI collaboration. Substantial
portions of the Lean code were written by Claude (Anthropic) under the
direction of, and reviewed by, a human author (see [Authorship](#authorship)).
This is disclosed prominently and honestly, in line with community norms for
AI-assisted formalization:

- **Every declaration in this repository is checked by the Lean kernel.**
  Lean's kernel does not trust its elaborator, tactics, or the process
  (human or AI) that produced a proof term — it independently rechecks each
  one. A proof that type-checks is correct relative to the stated axioms,
  regardless of how it was written.
- **Axiom hygiene is audited, not assumed.** `HodgePilot/Tier4.lean` runs
  `#print axioms` on the library's main constructions and theorems. As of
  this writing, everything depends on at most Lean/Mathlib's three standard
  axioms — `propext`, `Classical.choice`, `Quot.sound` — and nothing else
  (in particular, no `sorryAx`, i.e. no `sorry` anywhere in the load-bearing
  path).
- **Statements still need human judgment.** The kernel guarantees a proof
  matches its stated type; it does not guarantee the stated type is the
  right mathematical definition. Every definition in this library (the
  `QHodgeStructure` record, the conjugation map, the Tate and weight-one
  examples) was written and reviewed with that in mind, but readers should
  still check the statements against the mathematics, not just trust that
  "it compiles."
- **Upstreaming will follow Mathlib's AI policy.** Any contribution derived
  from this repository that is proposed for Mathlib will be labeled and
  handled according to Mathlib's policy on LLM-assisted contributions,
  including the `LLM-generated` label and any associated review
  requirements, at the time of submission.

If you are reviewing this repository for correctness, the axiom audit in
`HodgePilot/Tier4.lean` and the `lake build` in CI are the two artifacts to
check first.

## What this formalizes

The library builds a working, sorry-free definition of a **pure rational
Hodge structure**, constructs nontrivial examples, and proves the two
classical structure theorems relating the Hodge decomposition to the Hodge
filtration, on top of Mathlib.

### The core definition (`HodgePilot/Tier6.lean`)

```lean
structure QHodgeStructure (n : ℤ) (V : Type*) [AddCommGroup V] [Module ℚ V]
    [Module.Finite ℚ V] where
  H : ℤ × ℤ → Submodule ℂ (ℂ ⊗[ℚ] V)
  supported : ∀ pq : ℤ × ℤ, pq.1 + pq.2 ≠ n → H pq = ⊥
  isInternal : DirectSum.IsInternal H
  conj_symm : ∀ p q : ℤ, (H (p, q)).map (sigmaQ V) = H (q, p)
```

A `QHodgeStructure n V` is a pure Hodge structure of weight `n` on a
finite-dimensional `ℚ`-vector space `V`. Concretely, it is:

- a family `H (p, q)` of `ℂ`-submodules of the complexification
  `ℂ ⊗[ℚ] V`, indexed by bidegree `(p, q) : ℤ × ℤ`;
- **supported** on the diagonal `p + q = n` (weight `n`), all other pieces
  forced to `⊥`;
- an **internal direct sum**: `DirectSum.IsInternal H`, i.e. the pieces are
  independent and span `ℂ ⊗[ℚ] V`, matching the classical
  `⊕_{p+q=n} H^{p,q}` decomposition;
- symmetric under complex conjugation: `conj_symm` says the semilinear
  involution `sigmaQ V` carries `H^{p,q}` onto `H^{q,p}`, the Hodge symmetry
  condition `σ(H^{p,q}) = H^{q,p}`.

### Conjugation (`HodgePilot/Tier1.lean`, `Tier2.lean`, `Tier5.lean`)

The conjugation map `σ = conj ⊗ id` on a complexification is built up in
stages: first as a plain `ℝ`-linear map on `ℂ ⊗[ℝ] V` (`sigmaR`), then
repackaged as a `starRingEnd ℂ`-semilinear involution (`sigma`), and finally
transported to the `ℚ`-coefficient setting actually used by
`QHodgeStructure` (`sigmaQ`, in `Tier5.lean`), where it is upgraded to a
semilinear equivalence `sigmaQEquiv : (ℂ ⊗[ℚ] V) ≃ₛₗ[starRingEnd ℂ] (ℂ ⊗[ℚ] V)`.
A small integral (`ℂ ⊗[ℤ] W`) version included as a smoke test is developed
into a full integral theory in `HodgePilot/ZHodge.lean` (see below).

### Internal-direct-sum helpers (`HodgePilot/Internal.lean`)

General-purpose lemmas over an arbitrary `Ring R`. Two discharge the
`isInternal` field of `QHodgeStructure` for the concrete examples below:
`isInternal_of_eq_bot` (a family that is `⊥` away from one index and `⊤` at
that index is internal) and `isInternal_of_isCompl_of_eq_bot` (a family that
is `⊥` away from two complementary indices is internal). These complement
Mathlib's `DirectSum.isInternal_submodule_iff_isCompl` and
`DirectSum.isInternal_ne_bot_iff`.

The third is the engine behind the filtration theorems below, and appears to
be absent from Mathlib in this generality (Mathlib covers only disjoint index
sets, `iSupIndep.disjoint_biSup_biSup`, or distributive lattices,
`biSup_inter_of_pairwise_disjoint`; submodule lattices are merely modular):

```lean
theorem biSup_inf_biSup_le_of_iSupIndep {A : ι → Submodule R M}
    (hA : iSupIndep A) (P Q : ι → Prop) :
    (⨆ (i) (_ : P i), A i) ⊓ (⨆ (i) (_ : Q i), A i) ≤
      ⨆ (i) (_ : P i ∧ Q i), A i
```

For an *independent* family, spans of two subfamilies intersect inside the
span of the common subfamily (with the equality form
`biSup_inf_biSup_of_iSupIndep`). The proof goes through uniqueness of
`DFinsupp` decompositions.

### Examples

- **Tate structures `ℚ(m)`** (`HodgePilot/Tier7.lean`): the one-dimensional
  Hodge structure of weight `-2m`, concentrated in bidegree `(-m, -m)`.
  A genuine, `sorry`-free construction discharging `isInternal` and
  `conj_symm`.
- **A weight-1 example** (`HodgePilot/Tier8.lean`): the rational Hodge
  structure of an elliptic curve on `V = ℚ²`, with
  `H^{1,0} = ℂ·(e₀ + i e₁)` and `H^{0,1} = ℂ·(e₀ - i e₁) = σ(H^{1,0})`. This
  is the first genuinely two-piece example and forces a real
  `DirectSum.IsInternal` discharge (independence and spanning, not just a
  single nonzero piece).

### Morphisms (`HodgePilot/Morphisms.lean`)

`HodgeHom hV hW` is a morphism of pure rational Hodge structures of the same
weight: a `ℚ`-linear map `V →ₗ[ℚ] W` whose base change to `ℂ` carries each
`H^{p,q}` of `hV` into the corresponding `H^{p,q}` of `hW`. Identity,
composition, and the associativity/unit laws are proved (`HodgeHom.id`,
`HodgeHom.comp`, `comp_id`, `id_comp`, `comp_assoc`), and
`HodgePilot/CategoryInstance.lean` packages them into a
`CategoryTheory.Category` instance on the bundled object type
`HodgeStructCat n` (following the `ModuleCat` idiom), with an `ext` lemma
and `toLinearMap` simp lemmas.

### The Hodge filtration and the structure theorems (`HodgePilot/Filtration.lean`)

`QHodgeStructure.filtration h p = ⨆ (pq) (_ : p ≤ pq.1), h.H pq` is the
decreasing filtration `F^p = ⊕_{p' ≥ p} H^{p',q'}` attached to a Hodge
structure. Beyond the basics (`filtration_antitone`, `H_le_filtration`,
`map_filtration_sigmaQ`), the file proves the two classical theorems that
make the filtration an equivalent presentation of the Hodge structure:

- **Theorem 1: decomposition ↔ filtration equivalence**
  (`H_eq_filtration_inf_conj`). For `p + q = n`,
  `H^{p,q} = F^p ∩ σ(F^q)`: the decomposition is recovered from the
  filtration, so the two presentations carry the same data. The hard
  inclusion (`filtration_inf_conj_le`) is where internality enters, via
  `biSup_inf_biSup_le_of_iSupIndep`.
- **Theorem 2: opposedness** (`isCompl_filtration_conj`). For
  `p + q = n + 1`, `F^p` and `σ(F^q)` are complementary
  (`IsCompl`) — Deligne's condition that the filtration is `n`-opposed to
  its conjugate (Théorie de Hodge II, §1.2), with the two halves available
  separately as `filtration_inf_conj_eq_bot` (`n < p + q`) and
  `filtration_sup_conj_eq_top` (`p + q ≤ n + 1`).

Morphisms are automatically filtered: `HodgeHom.maps_filtration` shows the
complexification of any morphism carries `F^p` into `F^p`.

### Opposed filtrations: the converse (`HodgePilot/Opposed.lean`)

The converse construction completes the equivalence.
`OpposedFiltration n V` packages a decreasing, exhaustive filtration on
`ℂ ⊗[ℚ] V` that is `n`-opposed to its conjugate, and

- **Theorem 3: filtration ⇒ decomposition**
  (`OpposedFiltration.toQHodgeStructure`). An opposed filtration determines
  a pure Hodge structure of weight `n` with pieces
  `H^{p,q} = F^p ⊓ σ(F^q)`. The proof is element-free lattice theory:
  independence of the pieces is two applications of the modular law plus
  opposedness (`inf_step`), and spanning is a descending induction along
  the one-step splitting `F^p = H^{p,n-p} ⊔ F^{p+1}`
  (`F_eq_piece_sup_succ`).
- **The round trips** (`toOpposedFiltration_toQHodgeStructure` and
  `toQHodgeStructure_toOpposedFiltration`). Every `QHodgeStructure` yields
  an `OpposedFiltration` (`QHodgeStructure.toOpposedFiltration`, with
  exhaustiveness derived from finite-dimensionality), and the two
  constructions are **mutually inverse on the nose** — in particular
  `filtration_toQHodgeStructure` identifies the filtration of the
  constructed Hodge structure with the original filtration. The
  decomposition and opposed-filtration presentations of a pure Hodge
  structure are equivalent in the strongest sense.

### The forgetful functor (`HodgePilot/Forget.lean`)

`HodgeStructCat.toModuleCat : HodgeStructCat n ⥤ ModuleCat ℚ` forgets the
Hodge structure; it is faithful (`Functor.Faithful`).

### Polarizations (`HodgePilot/Polarization.lean`)

A `Polarization` of a weight-`n` pure Hodge structure: a `(-1)^n`-symmetric
rational bilinear form whose complexification (`LinearMap.BilinForm.baseChange`)
satisfies the Hodge–Riemann bilinear relations — orthogonality of `H^{p,q}`
against every piece other than `H^{q,p}`, and reality + positivity of the
Hermitian value `i^{p-q}·B_ℂ(x, σx)` on each piece. The coefficient `i^{p-q}`
is the total function `Iexp` built from the 4-periodicity of `Complex.I`
(validated against the integer power once, in `Iexp_eq_zpow`, and never needed
again). Both examples are polarized sorry-free: `tatePolarization` (the form
`B(x,y) = x·y` on `ℚ(m)`) and `weightOnePolarization` (the standard symplectic
form `[[0,1],[-1,0]]` on the weight-one structure, with positivity
`2·normSq a` on both pieces).

### Integral Hodge structures (`HodgePilot/ZHodge.lean`)

The integral variant: `sigmaZ`, conjugation on `ℂ ⊗[ℤ] V` for an abelian
group `V` as a `starRingEnd ℂ`-semilinear involutive equivalence, the
`ZHodgeStructure` record over finite free `ℤ`-modules, and the integral Tate
structure `ℤ(m)` (`zTate`).

## Status

Everything described above compiles against the Mathlib revision pinned in
`lake-manifest.json`, is imported by the root `HodgePilot.lean` module, and
is checked by `HodgePilot/Tier4.lean`'s axiom audit (see
[AI disclosure](#ai-disclosure)).

**Scope note (2026-07-09):** this README's prose sections describe the
original pilot layer (the pure-Hodge-structure definitions, filtration
equivalence, and polarizations) and have not yet been expanded to cover the
library's later growth. As of 2026-07-09 the library contains **2,284
kernel-audited declarations across ~70 files** — including tensor/dual/Hom
and full rigid symmetric monoidal + abelian structure, the ingredients of a
neutral Tannakian category as bundled instances, comodule categories and a
coefficient Hopf algebra with its affine group scheme, algebraic cycles and
Chow groups, algebraic and sheaf-level de Rham cohomology with its (brutal)
filtration, singular and constant-sheaf cohomology on analytic point-spaces,
a complex-manifold structure on the ℂ-points of smooth affine presentations,
a first Chern class map into de Rham hypercohomology, and a constructed
(iso-ness not claimed) comparison morphism between the de Rham and analytic
sides. The authoritative, per-claim scope statement is
[`formalization.yaml`](formalization.yaml); the raw kernel-audit witnesses
are in [`audit/`](audit/). A full README rewrite is queued.

## Building

Requires [`elan`](https://github.com/leanprover/elan) (the Lean version
manager); it will install the correct Lean toolchain automatically from
`lean-toolchain`.

```sh
git clone https://github.com/thebookersmith/pure-hodge-structures-lean4.git
cd hodge_pilot
lake build
```

- **Lean toolchain**: `leanprover/lean4:v4.31.0` (see `lean-toolchain`).
- **Mathlib**: pinned to `v4.31.0` in `lakefile.toml`, resolved to commit
  `fabf563a7c95a166b8d7b6efca11c8b4dc9d911f` in `lake-manifest.json`.

The first build fetches and compiles Mathlib and its dependencies (aesop,
batteries, Qq, ProofWidgets4, etc.), which takes a while unless Mathlib's
prebuilt `.olean` cache is available (`lake exe cache get` fetches it); CI
uses [`leanprover/lean-action`](https://github.com/leanprover/lean-action)
with its Mathlib cache support to avoid rebuilding Mathlib from source.

**Windows note:** clone to a short path (e.g. `C:\projects\`). Mathlib's
build tree contains very long file names, and a deep clone directory can
exceed the legacy 260-character `MAX_PATH` limit, which surfaces as
`cache`/build errors like "The system cannot find the path specified".
Alternatively enable Windows long paths (`git config core.longpaths true`
plus the `LongPathsEnabled` registry setting).

## Repository layout

```
HodgePilot.lean          -- root module, imports every file below
HodgePilot/
  Tier0.lean              -- sanity check: the Mathlib declarations this
                             project depends on all exist
  Tier1.lean              -- σ = conj ⊗ id on ℂ ⊗[ℝ] V, as an ℝ-linear map
  Tier2.lean              -- σ repackaged as a starRingEnd ℂ-semilinear
                             involution
  Tier3.lean              -- HodgeStructure record over ℝ (superseded by
                             Tier6's ℚ-coefficient version)
  Tier5.lean              -- σ transported to ℂ ⊗[ℚ] V (sigmaQ, sigmaQEquiv);
                             ℤ-coefficient smoke test
  Tier6.lean              -- QHodgeStructure: the main definition
  Tier7.lean              -- the Tate structures ℚ(m)
  Tier8.lean              -- the weight-1 (elliptic curve) example
  Internal.lean           -- internal-direct-sum helpers and the
                             biSup-inf-biSup lemma for independent families
  Morphisms.lean          -- HodgeHom: morphisms of Hodge structures
  Filtration.lean         -- the Hodge filtration F^p; Theorems 1 (H^{p,q} =
                             F^p ∩ σ(F^q)) and 2 (opposedness, IsCompl)
  Opposed.lean            -- OpposedFiltration; Theorem 3 (filtration ⇒
                             decomposition) and the round trip
  CategoryInstance.lean   -- HodgeStructCat and its Category instance
  Forget.lean             -- the faithful forgetful functor to ModuleCat ℚ
  ZHodge.lean             -- ZHodgeStructure (integral coefficients) and ℤ(m)
  Polarization.lean       -- polarizations (Hodge–Riemann relations); both
                             examples polarized
  Tier4.lean              -- axiom audit (#print axioms) over all of the above
```

The `TierN` naming reflects the order in which the pilot was built up
(each tier a checkpoint against a fixed design plan); it is not a
public-facing API grouping and may be reorganized as the library matures.

## Roadmap

Rough order of priority:

1. **Tensor and Hom operations.** Tensor product and internal Hom of pure
   Hodge structures (weight addition/subtraction), and duals.
2. **Weight-1 ↔ complex tori / abelian varieties.** Connect the weight-1
   theory to complex structures on real/rational vector spaces (cf. the
   in-review Mathlib `ComplexStructure` work).
3. **Upstreaming.** Propose the `Internal.lean` helpers — in particular
   `biSup_inf_biSup_le_of_iSupIndep` — for Mathlib, per its AI policy.

Contributions and issues on any of the above are welcome.

## Authorship

Developed by Booker (bookers7@gmail.com), working with Claude (Anthropic).
See [AI disclosure](#ai-disclosure) above and the git history for the
division of labor commit-by-commit (each AI-assisted commit is marked with
a `Co-Authored-By: Claude ... <noreply@anthropic.com>` trailer).

## License

Apache License 2.0. See [`LICENSE`](LICENSE). This matches Mathlib's own
license, which this project depends on.
