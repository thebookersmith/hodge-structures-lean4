# Design memo — TANNAKA RECONSTRUCTION: the campaign design (memo only, no module)

Date: 2026-07-07 (late night). Pipeline template #9 (memo-first). This memo
designs a MULTI-MODULE campaign, not a single file: the target is the program's
next headline theorem — **recovering an affine group scheme (for Hodge
structures: the Mumford–Tate group) from the fiber functor, with the category
recovered as its representations**. Nothing ships with this memo; Stage 1 has a
ready-to-hand builder brief (§10).

**Verification status.** Every load-bearing Mathlib name below was grep-verified
against the pinned Mathlib (`.lake/packages/mathlib`, manifest fabf563a, Lean
v4.31.0) and the crucial ones **elaboration-verified**: the scratch file

```
C:\Users\Booker\AppData\Local\Temp\claude\C--Users-Booker-Desktop-hodge\ad2e4162-a6a2-449d-b688-de9c3418bd73\scratchpad\reconstruction_scratch.lean
```

compiles with **zero errors** via `lake env lean <path>` from the repo root. It
`#check`s the coend API, the coalgebra-category equivalences, the finite-group
Tannaka theorem, and — as `example`s/`def`s — pre-compiles the four riskiest
instance resolutions (`HasCoend` for small diagrams in `ModuleCat ℚ`, the
convolution group of points of a Hopf algebra, the cartesian monoidal structure
on `(CommAlgCat R)ᵒᵖ`, `Group (Aut (forget k G))`). Builders re-run it first.

---

## 0. Executive summary

* The pinned Mathlib is **far richer than expected** on the algebra side:
  coalgebras/bialgebras/Hopf algebras are mature, the bundled categories exist,
  **coends exist** (Riou 2024), and — decisive — **"commutative Hopf algebras
  = affine group schemes" is already a theorem**
  (`commHopfAlgCatEquivCogrpCommAlgCat : CommHopfAlgCat R ≌ (Grp (CommAlgCat R)ᵒᵖ)ᵒᵖ`).
* The pin has **exactly one all-encompassing gap: comodules do not exist** —
  zero hits for "comodule"/"coaction" in all of Mathlib. Every route to the
  reconstruction statement ("the category is the representations of the group
  scheme") passes through comodules, because representations of an affine group
  scheme ARE comodules over its Hopf algebra.
* Route decision (§5): **hybrid**. Construct the Hopf algebra by the **coend
  route (a)** — but only ever over *small, single-generator* index categories
  (the "tensor word" diagram of one Hodge structure), which is precisely the
  **semisimple shortcut (c)**: our splitting theorem (`Semisimple.lean`, on
  disk tonight) makes subobjects summands, so the generated Tannakian
  subcategory needs no quotient bookkeeping and the equivalence proof avoids
  the two classically hard exactness arguments. The **functor-of-points route
  (b)** is demoted to *packaging vocabulary*: once the Hopf algebra exists, the
  pin's convolution group (`Group (WithConv (A →ₐ[R] C))`) IS the group of
  `C`-points, for free.
* Staging (§6): Stage 1 = **the comodule library** (my call over "finite coends
  first", justified in §6.1); then comodule categories, the coefficient
  coalgebra of a fiber functor on the word diagram, bialgebra→Hopf→commutative,
  group-scheme packaging + the points-group theorem (the finite-group-Tannaka
  analogue, quotable early), then the category equivalence, then the
  **Mumford–Tate group of a single Hodge structure** (§7) — whose *definition*
  needs only Stages 1–4, not the full equivalence.
* Cost (§9): **12–14 Fable-sized module-units** for the full reconstruction
  theorem with the semisimple shortcut (≈ two more nights at tonight's pace if
  Fable were available; realistically 20–28 smaller Opus-scoped units over
  several weeks post-reset). The shortcut saves **4–6 units and removes the two
  highest-variance proofs** (§9.1). The affine-group-scheme-exists milestone
  (Stages 1–4b) is ~7–8 units; MT-group-defined is ~9–10.

Entitled-claim ceiling while the campaign runs (calibrated, standing rule):
never "Tannaka reconstruction done" until Stage 6 lands; after Stage 4b the
entitled sentence is *"the coefficient Hopf algebra of the fiber functor is
constructed, and its spectrum — an affine group scheme over ℚ, bundled through
Mathlib's own equivalence — has as its points the tensor-automorphisms of the
fiber functor"*.

---

## 1. Where we stand (inputs to this design)

On-disk state (2026-07-07 night; five files UNCOMMITTED, not yet imported into
`HodgePilot.lean` — integration session pending):

| file | lines | status | what it contributes here |
|---|---|---|---|
| `Semisimple.lean` | 820 | 0 sorries on disk | the splitting theorem: every `SubHodge` of a polarized structure is a direct summand (`Polarization.orthoComplement`/`isCompl_orthogonal`/`splitIso`) — the engine of the shortcut (c) |
| `Tannakian.lean` | 464 | 0 sorries on disk | proposed `FiberFunctor` + `NeutralTannakianCategory` classes; instance at `HodgeStructCat.{0} 0`; `ℚ`-linear + `MonoidalLinear` + `End(𝟙) = ℚ` + bundled `RigidCategory (HodgeStructCat 0)` |
| `GradedFin.lean` | 884 | 0 sorries on disk | `HodgeFamily` (finitely-supported weight families), abelian |
| `GradedFinTensor.lean` | 1805 | 0 sorries on disk | convolution tensor product; `HodgeFamily` simultaneously abelian AND symmetric monoidal |
| `InternalPi.lean` | 658 | 0 sorries on disk | direct-sum internality machinery used by the above |

Committed (through `ac2e816`): abelian at every weight/universe, symmetric
monoidal + rigid + faithful exact monoidal fiber functor at weight 0, graded
total category. So the *source* category of the reconstruction is ready at
weight 0 today; `HodgeFamily` becomes a second (better) source once its fiber
functor is made monoidal and its rigidity lands (declared follow-ups in
`gradedfintensor_design_memo.md` §5 — NOT prerequisites for this campaign,
see §6 note).

There is no `tannakian_class_design_memo.md` on disk (the docstring of
`Tannakian.lean` names it; treat the docstring itself as the class-design
record).

---

## 2. Pinned-Mathlib survey — algebra side (all names verified)

### 2.1 Coalgebras, bialgebras, Hopf algebras: mature

`Mathlib/RingTheory/Coalgebra/` (Basic, Hom, Equiv, TensorProduct,
Convolution, GroupLike, MonoidAlgebra, MulOpposite, CoassocSimps):

* `CoalgebraStruct R A` (`comul : A →ₗ[R] A ⊗[R] A`, `counit : A →ₗ[R] R`),
  `Coalgebra R A` (+ coassoc/counit laws), `IsCocomm`.
* `Coalgebra.Repr` — finite-sum representations of `comul a` with scoped `ℛ`
  notation; the pin's idiom for Sweedler notation. All convolution proofs use
  it; ours will too.
* Morphisms `CoalgHom` (`→ₗc[R]`), equivs `≃ₗc[R]`; bialgebra morphisms
  `BialgHom` (`→ₐc[R]`), `≃ₐc[R]`. NO separate Hopf-morphism type (correct:
  bialgebra maps of Hopf algebras preserve the antipode; the internal-category
  version of that fact is `CategoryTheory.HopfObj.hom_antipode`).
* `Bialgebra R A`; `HopfAlgebra R A` with `antipode : A →ₗ[R] A`,
  `mul_antipode_rTensor_comul` etc.; `antipode_mul_antidistrib`;
  **`HopfAlgebra.antipodeAlgHom : A →ₐ[R] A` in the commutative case**.
* Convolution: `WithConv` (`Mathlib/Algebra/WithConv.lean`) type tag;
  `Monoid (WithConv (C →ₐ[R] A))` for `C` a bialgebra, `A` commutative
  (`RingTheory/Bialgebra/Convolution.lean`); **`AlgHom.convGroup :
  Group (WithConv (A →ₐ[R] C))`** for `A` a *commutative* Hopf algebra
  (`RingTheory/HopfAlgebra/Convolution.lean`) — the group of points!
  ELABORATION-VERIFIED WART: as declared, the instance also demands
  `[Bialgebra R C]` on the *target* (variable-inclusion accident; the minimal
  `[Algebra R C]` context fails to synthesize). Workaround options in §8
  gotcha 1.
* Group-likes: `Bialgebra.GroupLike`, `GroupLike.toUnits : GroupLike R A →* Aˣ`.
* **`(Add)MonoidAlgebra.instHopfAlgebra`** (group algebras are Hopf) and
  **`LaurentPolynomial.instHopfAlgebra`** — the coordinate ring of 𝔾ₘ is in
  the pin. This is the anchor for the MT-group example (§7).

### 2.2 The bundled categories and the internal-object dictionary

* `CoalgCat R`, `BialgCat R`, `HopfAlgCat R` (each `Basic.lean` +
  `Monoidal.lean` under `Mathlib/Algebra/Category/`), plus single-file
  `CommBialgCat R`, `CommHopfAlgCat R` (Dillies–Mrugała 2025).
* Internal objects in this pin are **underscore-free in declarations** (files
  keep the old names): `MonObj`/`Mon`, `ComonObj`/`Comon`, `BimonObj`/`Bimon`,
  `HopfObj`/`Hopf` (braided C, full antipode lemma suite: `mul_antipode`,
  `antipode_comul`, `antipode_antipode` under commutativity),
  `GrpObj`/`Grp` (cartesian monoidal C, with `ofInvertible`, `isPullback`,
  tensor-of-groups, forgetful functors).
* The dictionary theorems that EXIST:
  - `CoalgCat.comonEquivalence : CoalgCat R ≌ Comon (ModuleCat R)`;
  - `ModuleCat.monModuleEquivalenceAlgebra : Mon (ModuleCat R) ≌ AlgCat R`;
  - `commBialgCatEquivComonCommAlgCat : CommBialgCat R ≌ (Mon (CommAlgCat R)ᵒᵖ)ᵒᵖ`;
  - **`commHopfAlgCatEquivCogrpCommAlgCat : CommHopfAlgCat R ≌ (Grp (CommAlgCat R)ᵒᵖ)ᵒᵖ`**
    — with `CartesianMonoidalCategory (CommAlgCat R)ᵒᵖ` an instance
    (elaboration-verified). I.e. **"affine group scheme over R" already has a
    Mathlib-native spelling: an object of `Grp (CommAlgCat R)ᵒᵖ`**, and it is
    equivalent to a commutative Hopf algebra. We never need `Scheme`.
  - TODO in the pin (docstring of `Hopf_.lean`): `Hopf (ModuleCat R) ≌
    HopfAlgCat R` — NOT done; do not rely on it.
* `AlgebraicGeometry/Group/` (Abelian.lean, Smooth.lean, Andrew Yang &
  Christian Merten 2026): actual group *schemes* as `G : Over (Spec (.of K))`
  with `[GrpObj G]` — geometry-side (properness ⇒ commutative, i.e. abelian
  varieties). Right vocabulary if we ever want the geometric `Spec`; for the
  reconstruction target the `CommAlgCat`-opposite spelling is strictly better
  (no gluing, no topology, and the equivalence to Hopf algebras is done).

### 2.3 THE GAP: comodules — nothing at all

Case-insensitive grep over the entire pin: **zero** hits for `comodule`,
`coaction`, `Comod`. No comodule class, no comodule morphisms, no category of
comodules, no cotensor, no local-finiteness ("fundamental theorem of
comodules"), nothing. `Rep k G` / `FDRep k G` exist for *groups* `G`
(`Action`-based), but there is no representation category of a Hopf algebra or
group scheme in any form. This is the single biggest build item of the
campaign and drives the Stage-1 choice (§6.1).

Calibration datapoint: even `FDRep k G` — Mathlib's flagship — has "abelian"
in its TODO list. Our `HodgeStructCat` is *ahead* of `FDRep` on that axis.
Consequence: nothing about `Comod` can be cribbed; we set the design.

---

## 3. Pinned-Mathlib survey — category-theory side

### 3.1 The Tannaka precedents (read as house style)

**`Mathlib/RepresentationTheory/Tannaka.lean`** (Yacine Benmeuraiem, 2025,
233 lines): Tannaka duality for **finite groups**. Exactly:

> `TannakaDuality.FiniteGroup.equiv : G ≃* Aut (forget k G)` for `k` any
> integral domain, `G` finite, where
> `forget k G := LaxMonoidalFunctor.of (forget₂ (FDRep k G) (FGModuleCat k))`.

What it proves: the *abstract group* `G` is recovered as the **monoidal**
natural automorphisms of the fiber functor. What it does NOT do: no group
scheme, no Hopf algebra, no coalgebra, no reconstruction of the *category*,
no non-neutral/base-changed points. Method (relevant to us):

1. `Aut (forget k G)` is literally `Aut` of an object of the category
   `LaxMonoidalFunctor (FDRep k G) (FGModuleCat k)` (instance
   `Category (LaxMonoidalFunctor C D)` exists; morphisms are monoidal natural
   transformations via `NatTrans.IsMonoidal`). Group structure is free.
2. Injectivity: evaluate at the **right regular representation**.
3. Surjectivity: an automorphism's component at the regular representation is
   an *algebra* map `(G → k) →ₐ (G → k)` (monoidality + the multiplication
   morphism `mulRepHom`), algebra maps out of a function algebra are
   evaluations (`eq_piEvalAlgHom`, needs `IsDomain`), and naturality against
   the maps `ofRightFDRep X v : rightFDRep ⟶ X` (matrix-coefficient morphisms
   generated from single vectors) propagates the conclusion to all of the
   category.

House-style lessons we adopt: (i) `Aut (LaxMonoidalFunctor.of F)` is the
correct spelling of `Aut^⊗(F)` — we get the ℚ-points group of our
Mumford–Tate objects for free TODAY; (ii) a distinguished "regular" object
carrying an algebra structure does the heavy lifting — in the affine-scheme
setting that role is played by the coefficient Hopf algebra itself (the
regular representation of the group scheme is `A(F)` as a comodule over
itself); (iii) generation-from-one-vector morphisms (`ofRightFDRep`) is the
same move as our matrix-coefficient maps in Stage 5.

**`Mathlib/Algebra/Category/ModuleCat/Tannaka.lean`** (46 lines):
`ringEquivEndForget₂ : R ≃+* End (AdditiveFunctor.of (forget₂ (ModuleCat R) AddCommGrpCat))`
— Tannaka for rings: recover `R` from End of the forgetful functor, one
Yoneda-style trick (`LinearMap.toSpanSingleton` naturality). Precedent for:
"End/Aut of a forgetful functor" statements are cheap and quotable.

### 3.2 Coends and ends: EXIST, but bare

`Mathlib/CategoryTheory/Limits/Shapes/End.lean` (Joël Riou, 2024): for
`F : Jᵒᵖ ⥤ J ⥤ C`, `end_ F` and **`coend F`** as multi(co)equalizers over
`Arrow J`; `Wedge`/`Cowedge`, `coend.ι (j) : (F.obj (op j)).obj j ⟶ coend F`,
`coend.condition` (the coequalizing square), `coend.hom_ext` (`@[ext]`),
`coend.desc` (universal property against explicit cowedge data — exactly the
shape our comultiplication/counit constructions need), `coend.map`
(functoriality in natural transformations), `coendFunctor`. Also
`Limits/Chosen/End.lean`, `Limits/Types/End.lean`.

ELABORATION-VERIFIED: for `J` a small category,
`HasCoend F` for `F : Jᵒᵖ ⥤ J ⥤ ModuleCat.{0} ℚ` resolves **by instance
search** (through `HasMulticoequalizer` ← small colimits of `ModuleCat`).

What does NOT exist around coends: no Fubini/interchange, no "coend of a
tensor is tensor of coends", no ninja-Yoneda, no invariance of coends under
equivalence of index categories, no relation to left Kan extensions, no
enriched/linear coend variant. Every coend manipulation beyond the raw
universal property is ours to prove. Kan extensions themselves are strong
(`Functor/KanExtension/{Basic,Pointwise,Adjunction,Preserves}`, pointwise
characterizations) and `Monoidal/DayConvolution.lean` (typeclass-based Day
convolution as pointwise left Kan extension along `⊗`) exists — good
precedent code for Kan-flavored plumbing, but we do not need Day convolution.

### 3.3 Size and smallness

`coend` over the WHOLE of `HodgeStructCat.{0} 0` is a **large** colimit
(objects form a `Type 1`; `ModuleCat.{0} ℚ` only has small colimits) — the
classical "the Tannakian coend is over an essentially small category" point
becomes a hard type-theoretic wall in Lean. Options, both viable:

* restrict the index to an explicitly small diagram — the **tensor-word
  category** of a single object (§6, Stage 3): objects indexed by `ℕ × ℕ`
  through `CategoryTheory.InducedCategory` (homs are Hom-sets of `C`, in
  `Type 0`) — smallness is free, no transport lemmas needed. CHOSEN.
* prove `EssentiallySmall (HodgeStructCat.{0} 0)` by the house pattern of
  `Mathlib/Algebra/Category/FGModuleCat/EssentiallySmall.lean` (`FGModuleRepr`:
  skeletal representatives on fixed carriers; ours: `Σ n, QHodgeStructure 0
  (Fin n → ℚ)` is a `Type 0`) — then coends over `SmallModel`. Needs a new
  "coend transport along an equivalence" lemma (absent from the pin). FALLBACK
  and independently a nice module; not on the critical path.

### 3.4 k-linear machinery

`CategoryTheory/Linear/{Basic,LinearFunctor,FunctorCategory,Yoneda}`:
`Linear R C`, `Functor.Linear`, **`linearYoneda`/`linearCoyoneda` : hom
functors valued in `ModuleCat R`** (the right raw material for
matrix-coefficient functors), `Monoidal/Linear.lean` (`MonoidalLinear`),
`Monoidal/Preadditive.lean`. Schur (`Preadditive/Schur.lean`):
`isIso_of_hom_simple`, division-ring `End`, `finrank_hom_simple_simple_*`.
`FGModuleCat` is `RightRigidCategory` with explicit
`FGModuleCatDual/Evaluation/Coevaluation`. Semisimple-category API: still
nothing (unchanged from the semisimplicity memo §7 survey). Linear-algebra
side: `TensorProduct.dualDistrib : Dual R M ⊗ Dual R N →ₗ Dual R (M ⊗ N)` and
basis-powered `dualDistribEquivOfBasis` (`LinearAlgebra/Dual/Lemmas.lean`),
`contractLeft`, `coevaluation`, `contractLeft_assoc_coevaluation`(`'`) — all
already battle-tested by `Rigidity.lean`/`Tannakian.lean`.

---

## 4. The mathematics: three standard routes

Fix `k` a field, `C` a rigid abelian `k`-linear symmetric monoidal category
with `End (𝟙_ C) = k`, and `F : C ⥤ ModuleCat k` a faithful exact `k`-linear
braided monoidal functor (our weight-0 category verbatim, per
`Tannakian.lean`).

**(a) The coend route** (Deligne–Milne §2, EGNO ch. 5, "reconstruction"):
`A(F) := ∫^{X ∈ C} F(X)^∨ ⊗ F(X)` — a `k`-coalgebra (comultiplication: split
the matrix coefficient through the diagonal, i.e. `(id ⊗ coeval ⊗ id)` on
components; counit: `contractLeft`). Rigidity of `C` + finite-dimensionality
of the `F(X)` make each component a *matrix coalgebra*; the coequalizer over
`Arrow C` implements "matrix coefficients modulo naturality" (including,
silently, the `⊗_{End(S)}`-quotients over the division algebras `End(S)` —
important over `k = ℚ`, where simples have non-trivial endomorphism algebras;
NEVER hand-roll matrix coalgebras as `M_n(k)^∨`, the coequalizer does it
right). Monoidality of `F` makes `A(F)` a bialgebra; rigidity gives the
antipode (transpose along `X ↦ X^∨`); the symmetry makes it commutative.
Every `F(X)` is naturally a right `A(F)`-comodule; the theorem is
`C ≌ Comod_fd(A(F))` and the affine group scheme is `Spec A(F)` — in the
pin's vocabulary, the `Grp (CommAlgCat k)ᵒᵖ` object corresponding to `A(F)`
under `commHopfAlgCatEquivCogrpCommAlgCat`.

**(b) The pro-affine / functor-of-points route** (Saavedra, Deligne "Catégories
tannakiennes" §8): define `Aut^⊗(F) : CommAlgCat k ⥤ Grp`,
`R ↦ Aut^⊗(F ⊗ R)` (monoidal natural automorphisms of the base-changed
functor), prove it corepresentable by a Hopf algebra. Verdict: as a
*construction* route it is formalization-unfriendly — the corepresentability
proof either constructs the coalgebra of (a) anyway or invokes limit/adjoint
machinery far from the pin's strengths, base-changing a functor pointwise
(`X ↦ F(X) ⊗ R` via `ModuleCat.extendScalars`, verified present) drags
`R`-linear structure through every monoidal axiom, and naturality-in-`R`
bookkeeping is pure pain. As *packaging* it is nearly free once (a) delivers
the Hopf algebra `A`: the pin's `Group (WithConv (A →ₐ[k] R))` IS `G(R)`, and
the theorem "`G(R) ≃ Aut^⊗(F ⊗ R)`" (Stage 4b, `R`-points comparison) is the
honest formal content of route (b) — with the `R = k` case directly
comparable to the finite-group precedent's `Aut (forget k G)`.

**(c) The semisimple restriction** (killer shortcut — and we QUALIFY: tonight's
`Semisimple.lean` proves every sub-Hodge-structure of a polarized structure is
a direct summand, and the polarized objects include everything we will
generate from a polarizable `V`). What semisimplicity buys, precisely:

1. **Subquotients = summands.** The Tannakian subcategory `⟨V⟩^⊗` generated
   by a polarizable `V` is just: summands of finite biproducts of tensor words
   `T^{a,b} = V^{⊗a} ⊗ (V^∨)^{⊗b}`. No quotient-closure bookkeeping, no image
   factorizations in the generation argument.
2. **The coend is finite-stage-computable.** Over the word diagram the coend
   at each stage is a finite biproduct of matrix coalgebras (coequalizer of
   finitely many finite-dimensional pieces); the full `A(V)` is a plain
   ℕ×ℕ-indexed small colimit. No local-finiteness theory of comodules is
   needed to *construct* anything.
3. **The equivalence proof collapses.** Classically the hard steps of
   `C ≌ Comod_fd(A)` are (i) fullness and (ii) essential surjectivity, proved
   with exactness arguments and "largest subobject such that…" constructions
   (DM Prop. 2.14, Waterhouse ch. 14–15). With semisimplicity: Hom-spaces and
   comodules both decompose into isotypic pieces; fullness reduces to
   Schur-type matching (pin HAS Schur), essential surjectivity to "every
   finite-dimensional `A(V)`-comodule is a summand of a finite biproduct of
   the `F(T^{a,b})`" — an idempotent-splitting argument in an abelian
   category, no filtered-colimit machinery.
4. **Exactness for free.** Short exact sequences split, so the exactness of
   `F` is never fought over in the equivalence proof.

**DECISION: (a) restricted per (c), packaged per (b).** Construct
`A(V)` as the coend over the small word diagram of a single polarizable `V`
(and of the trivial diagram for the whole-category statement later);
semisimplicity carries the equivalence proof; the affine group scheme and its
points-group theorem are stated through the pin's own
`CommHopfAlgCat ≌ (Grp (CommAlgCat ℚ)ᵒᵖ)ᵒᵖ` and `WithConv` convolution
machinery. The generic layers (Stages 1–2 and the generic parts of 3–6) are
deliberately **Hodge-free** (any `k`, any rigid symmetric source): they are
the upstream-candidate spine, and they will re-instantiate on `HodgeFamily`
(all weights) once its monoidal fiber functor lands — no re-proof.

---

## 5. Why not the other orders (explicitly rejected designs)

* **Whole-category coend first** — blocked by size (§3.3) and buys nothing the
  word-diagram construction doesn't; the Mumford–Tate group (the actual
  mathematical payoff) is *defined* per generated subcategory anyway.
* **Internal `Hopf (ModuleCat ℚ)` as the output vocabulary** — the pin's own
  TODO (`Hopf (ModuleCat R) ≌ HopfAlgCat R` missing) means anything built as
  an internal Hopf monoid cannot reach `CommHopfAlgCat`/group-scheme
  vocabulary without us also building that bridge. Output the *unbundled*
  `HopfAlgebra ℚ A` instance directly (the coend carrier is a plain module;
  `Coalgebra`/`Bialgebra`/`HopfAlgebra` instances on it are ordinary instance
  declarations), then wrap in `CommHopfAlgCat.of`.
* **Deligne-torus definition of MT** (`h : 𝕊 → GL(V_ℝ)`, MT = smallest
  ℚ-subgroup with image) — needs real algebraic groups, Weil restriction,
  algebraic subgroup generation: none exist in the pin, and our piece-based
  encoding was designed to avoid exactly this. The Tannakian definition (§7)
  is the formalization-native one; the classical equivalence is a paper
  remark, not a Lean target.
* **Building `Rep(G)` for group schemes first, comodules second** — circular;
  representations of affine group schemes are *defined* as comodules in every
  treatment that doesn't already have a scheme theory of actions. Comodules
  are the primitive.

---

## 6. The staged campaign

Units are module-sized (one design-memo + one builder-agent file, 400–1800
lines, the demonstrated shape). Each stage compiles and is quotable on its
own; cut lines marked. Stages 1–2 and the generic halves of 3–6 target a
`HodgePilot/`-hosted but **HodgePilot-import-free** namespace (pure-Mathlib
files in the repo, like `Challenge.lean`) — maximal upstream value, zero risk
to the 340.

**Stage 0 (integration session, not a unit).** Land the five on-disk files
(imports into `HodgePilot.lean` + `Tier4.lean` audit lines, full `lake build`,
commit, push) — prerequisite for citing semisimplicity and the Tannakian
class in later memos.

**Stage 1 — the comodule library (`Comodule.lean`, pure Mathlib).** MY CALL
over "finite coends / coefficient coalgebra first". Justification: (i) it is
on the critical path of EVERY route AND of the final statement (the
reconstruction theorem's right-hand side is a comodule category; `Rep` of the
group scheme IS `Comod` of the Hopf algebra); (ii) coends already have a pin
foundation while comodules have literally nothing — the marginal-value
ordering is clear; (iii) it is self-contained, Hodge-free, mirrors an existing
house pattern (Livingston's coalgebra files + `Module`), hence
upstream-defensible and safe for a cheap-model draft; (iv) the coefficient
coalgebra without comodules is a coalgebra with nothing to act on — quotable
value only arrives with both. Contents in §10 (the builder brief). ~1 unit.

**Stage 2 — the comodule category (`ComodCat.lean`, pure Mathlib).** Bundled
`ComodCat R A` (objects: modules with a comodule structure; morphisms:
`ComodHom`), `ConcreteCategory` instance, faithful forgetful functor to
`ModuleCat R`; the regular comodule `A` over itself; comodules along a
`CoalgHom` (corestriction `ComodCat R A ⥤ ComodCat R B` for `f : A →ₗc B`);
finite-dimensional full subcategory `FComodCat k A` (ObjectProperty-style,
mirroring `FGModuleCat`). Stretch: `Preadditive` + biproducts (componentwise —
our `Additive.lean` playbook transfers). ~1 unit.

**Stage 3 — the word diagram and the coefficient coalgebra (2 units).**
3a (generic): for a small category `J`, a functor `F : J ⥤ ModuleCat k` with
finite-dimensional values, define the bifunctor
`coeff F : Jᵒᵖ ⥤ J ⥤ ModuleCat k`, `(X, Y) ↦ (F X)^∨ ⊗ F Y` (dual functor on
`ModuleCat k`: small new construction, `Module.Dual` + `LinearMap.dualMap` —
verify variance signs against `linearCoyoneda`), and
`coeffCoalgebra F := coend (coeff F)` with its `Coalgebra k` instance:
`counit` by `coend.desc` on `contractLeft`, `comul` by `coend.desc` on
`(id ⊗ coevaluation ⊗ id)` composed with `ι ⊗ ι` (the coassociativity and
counit laws are zigzag identities threaded through `coend.hom_ext` — the
proof obligations land on generators, exactly the pin's multicoequalizer
`@[ext]` discipline). Each `F X` gets its tautological right
`coeffCoalgebra F`-comodule structure (coaction `v ↦ Σ e_i ⊗ ι(e^i ⊗ v)`,
i.e. `coevaluation`-then-`ι`; naturality of `ι` = `coend.condition` gives
comodule-morphism-ness of `F f`). 3b (Hodge): the word diagram — `word V :
ℕ × ℕ → HodgeStructCat 0`, `(a, b) ↦ V^{⊗a} ⊗ (V^∨)^{⊗b}` (iterated
`tensorObj`/`dualObj`, fixed association order — NEVER re-associate in data,
associators only in proofs, per the coherence ledger), `WordCat V :=
InducedCategory _ (word V)` (small!), `F_V := incl ⋙ fiberFunctor`, and
`mtCoalgebra V := coeffCoalgebra F_V` — a genuine `CoalgCat ℚ` object. ~2
units total; 3a alone is shippable ("the coefficient coalgebra of a diagram
of vector spaces").

**Stage 4 — bialgebra, Hopf, commutative (2 units).** Multiplication
`μ : A ⊗ A → A`: on `(X, Y)`-components, `dualDistrib` + monoidality of `F`
land `(F X)^∨ ⊗ F X ⊗ (F Y)^∨ ⊗ F Y → F(X ⊗ Y)^∨ ⊗ F(X ⊗ Y)`, postcompose
`ι` at the concatenated word (word concatenation is `(a,b) ⊗ (c,d) ↝
(a+c, b+d)` up to a braiding iso that the coend relations absorb — this
"absorption" is the risk item R3, probed in §11). Unit: `ι` at the empty word.
`Bialgebra ℚ (mtCoalgebra V)` fields = compatibility squares, all proved by
`coend.hom_ext` on two-sided generators. Antipode: `X ↦ X^∨` transpose,
`(F X)^∨ ⊗ F X → (F X^∨)^∨ ⊗ F X^∨` via the pin's `contractLeft`-style
double-dual data (our `doubleDualIso` from `Rigidity.lean` is the model);
`mul_antipode_*` again by generator computation. Commutativity from the
symmetry of `HodgeStructCat 0` (braiding naturality against the coend
relations). Output: `mtHopf V : CommHopfAlgCat ℚ` (wrap the instances).
The two units split as bialgebra / (antipode + commutativity).

**Stage 4b — the group scheme and its points (1 unit).**
`mumfordTateGroup V : Grp (CommAlgCat ℚ)ᵒᵖ :=
((commHopfAlgCatEquivCogrpCommAlgCat ℚ).functor.obj (mtHopf V)).unop` — one
line through the pin's equivalence. Points-group theorem, finite-group-Tannaka
style: a group isomorphism between `WithConv ((mtHopf V) →ₐ[ℚ] ℚ)` (ℚ-points
by convolution — pin instance) and `Aut (LaxMonoidalFunctor.of F_V)` — an
algebra map out of a coend is a cowedge of functionals = a monoidal natural
family (evaluation against the tautological comodules); this is the DIRECT
analogue of `TannakaDuality.FiniteGroup.equiv` and the first headline quote:
*"the tensor-automorphisms of the fiber functor of ⟨V⟩ are the rational points
of an affine group scheme over ℚ, constructed from the fiber functor."*
Stretch in the same unit: the `R`-points version for commutative `R`
(navigating the `convGroup` wart, §8.1).

**Stage 5 — the comparison functor (1–2 units).**
`toComod : ⟨V⟩ ⥤ FComodCat ℚ (mtCoalgebra V)` on the tautological comodule
structures (extended from words to summands: idempotents transport comodule
structures — semisimplicity supplies the summand presentation), faithfulness
(free: `F` faithful), fullness via Schur + isotypic matching (semisimple
argument; the pin's `finrank_hom_simple_simple` suite is the tool). `⟨V⟩`
itself needs defining here: `ObjectProperty`-full-subcategory of summands of
finite biproducts of words — the summand-closure machinery is
`Semisimple.lean`'s `SubHodge`/`splitIso` plus biproducts from
`Additive.lean`.

**Stage 6 — essential surjectivity and the equivalence (2 units).** Every
finite-dimensional `mtCoalgebra V`-comodule embeds in a finite biproduct of
regular-comodule pieces (comodule axiom = the embedding `M → M ⊗ A` is a
comodule map into a cofree object — the ONE classical lemma we cannot dodge;
finite-dimensionality keeps it linear-algebraic), regular pieces are
isotypic sums of tautological ones (Stage 4's generator computations), and
semisimplicity of the comodule side (inherited through the equivalence
candidate or proved directly from the splitting theorem via `toComod`) turns
"embeds" into "is a summand". Assemble
`tannakaEquivalence : ⟨V⟩ ≌ FComodCat ℚ (mtCoalgebra V)` — **the
reconstruction theorem**. Entitled sentence at landing: *"the tensor
subcategory of pure rational Hodge structures generated by a polarizable V is
equivalent to the category of finite-dimensional representations
(= comodules) of its Mumford–Tate group scheme, and the group scheme is
recovered from the fiber functor."*

**Stage 7 — Mumford–Tate payoff (1–2 units).** §7. Anchors: MT of the unit is
the trivial group scheme (Hopf algebra ℚ — provable in-line); MT of a
weight-0 CM-type structure (pieces at `(1,-1)`/`(-1,1)`) is a rank-1 torus —
state, and compute the Hopf algebra against `LaurentPolynomial.instHopfAlgebra`
(𝔾ₘ) as the target isomorphism class (full computation may be its own unit).
After `HodgeFamily`'s monoidal fiber functor lands (independent follow-up),
re-instantiate the generic spine on `HodgeFamily` and state MT(ℚ(m)) ≅ 𝔾ₘ,
`m ≠ 0` — the textbook example, at all weights.

Dependency notes: 1→2→3a→{3b,4}→4b→5→6→7 is a chain except {3b,4} parallel
after 3a, and 7's definition-half only needs 4b. `HodgeFamily` follow-ups are
NOT on this critical path (weight 0 suffices for the campaign; the family
re-instantiation is paper-2 garnish).

---

## 7. The Mumford–Tate group of a single Hodge structure (statement level)

Definition (formalization-native, Tannakian): for `V : HodgeStructCat.{0} 0`
polarizable,

```lean
-- Stage 3b
def word (V : HodgeStructCat.{0} 0) : ℕ × ℕ → HodgeStructCat.{0} 0
  | (a, b) => (tensorPow V a) ⊗ (tensorPow (dualObj V) b)   -- fixed association
abbrev WordCat (V) := InducedCategory (HodgeStructCat.{0} 0) (word V)  -- small
noncomputable def mtCoalgebra (V) : Type := coend (coeff (wordFiber V))
-- Stage 4 instances: Coalgebra ℚ, Bialgebra ℚ, HopfAlgebra ℚ, CommRing
-- Stage 4b
noncomputable def mtHopf (V) : CommHopfAlgCat ℚ := .of ℚ (mtCoalgebra V)
noncomputable def mumfordTateGroup (V) : Grp (CommAlgCat ℚ)ᵒᵖ :=
  ((commHopfAlgCatEquivCogrpCommAlgCat ℚ).functor.obj (mtHopf V)).unop
-- points (Stage 4b theorem, ℚ-case):
--   Group-iso  (WithConv (mtCoalgebra V →ₐ[ℚ] ℚ)) ≃* Aut (LaxMonoidalFunctor.of (wordFiber V))
-- reconstruction (Stage 6): ⟨V⟩ ≌ FComodCat ℚ (mtCoalgebra V)
```

Remarks for the eventual paper: (i) this is Deligne–Milne's MT(V) = the
Tannakian group of ⟨V⟩ with its fiber functor — the classical
"smallest ℚ-subgroup of GL(V) whose ℝ-points contain the image of the Deligne
torus" definition is equivalent but formalization-hostile (§5); (ii) the
classical "MT fixes exactly the Hodge tensors" characterization becomes, in
this vocabulary, the statement that an algebra map `mtCoalgebra V →ₐ[ℚ] C`
is determined by (and acts through) its effect on matrix coefficients — a
Stage-4b corollary shape, worth stating; (iii) "MT is a closed subgroup
scheme of GL(V)" corresponds to surjectivity of the evident Hopf-algebra map
from the coefficient algebra of the single word `(1,0)` — a clean stretch
statement (Hopf-image machinery not in the pin; statement only).

---

## 8. New gotchas for the ledger (from this design pass — all verified)

1. **`AlgHom.convGroup` demands `[Bialgebra R C]` on the TARGET** `C` of
   `Group (WithConv (A →ₐ[R] C))` (variable-inclusion wart; minimal
   `[Algebra R C]` context fails synthesis — elaboration-verified both ways).
   Workarounds: instantiate `C` with something already bialgebraic (`ℚ`
   itself is — `Bialgebra R R` holds), or restate our points-group with a
   local `Group` instance built from `antipodeAlgHom` (10 lines), or upstream
   a fix. Do not let a builder discover this at 3am.
2. **Internal-object names are underscore-free in this pin** (`Mon`, `Comon`,
   `Bimon`, `Hopf`, `Grp`, classes `MonObj`/`ComonObj`/`GrpObj`/`HopfObj`/
   `BimonObj`) while FILES keep underscores (`Mon_.lean`, `Hopf_.lean`).
   Grep declarations, not filenames.
3. **Import paths**: `Mathlib.Algebra.Category.{CoalgCat,BialgCat,HopfAlgCat}.Basic`
   (directories) but `Mathlib.Algebra.Category.{CommBialgCat,CommHopfAlgCat}`
   (single files). `Mathlib.Algebra.WithConv` for the convolution tag.
4. **The coend API is bare**: `coend.map` is functoriality in the Jᵒᵖ⥤J⥤C slot
   ONLY — there is no transport along equivalences of `J`, no Fubini, no
   Kan-extension comparison. Anything of that shape is a new lemma; design
   around it (small index categories chosen ONCE) rather than through it.
5. **`FDRep k G` is not abelian in the pin** (their TODO). Nothing about
   comodule/rep categories can be cribbed; conversely our abelian machinery
   is the more advanced — transfer FROM HodgePilot patterns (Additive/
   AbelianInstance) into `ComodCat`, not the other way.
6. Pin source files use the new `module`/`public import` headers — harmless
   downstream, but greps for "import Mathlib.X" in the PIN must tolerate the
   `public import` prefix.

---

## 9. Cost and the shortcut's value

### 9.1 Unit count (question 3 of the task)

Tonight's demonstrated pace: 2026-07-07 as a whole landed **9 green
module-units committed** (126 → 340 audited declarations) **plus 5 more
complete on disk** (InternalPi, GradedFin, GradedFinTensor ≈1805 lines,
Semisimple, Tannakian) — call it a unit ≈ one memo'd agent file of 400–1800
lines, ~5–9 units/day under Fable with the factory running.

Full reconstruction theorem (Stages 1–6), WITH the semisimple shortcut:
**12–14 units** (S1:1, S2:1, S3:2, S4:2, S4b:1, S5:1–2, S6:2, integration+
slack:1–2). Add Stage 7's definition+anchors: **13–16**. At tonight's pace
that is ~2 more Fable-nights; post-reset (Opus-scoped, "hard-math modules
scoped smaller" per the standing note) expect ~1.5–2× the unit count at
lower burn — **20–28 Opus units, several weeks of sessions**. Milestone
ladder for morale/quotes: comodules (1 unit in), coefficient coalgebra
(4 in), **affine group scheme + points theorem (7–8 in)**, MT defined
(9–10 in), full equivalence (12–14 in).

### 9.2 What the semisimplicity shortcut saves (question 4)

* **Eliminated entirely** (would otherwise be needed): local-finiteness /
  "fundamental theorem of comodules" as a general theory (~1 unit);
  subquotient-closure machinery for `⟨V⟩^⊗` — image factorizations, quotient
  Hodge structures in the generation argument (~1 unit); the exactness-based
  fullness/essential-surjectivity arguments of DM 2.14 / Waterhouse 14–15,
  the two proofs with the worst variance in the whole campaign (~2–3 units
  plus overrun risk).
* **Replaced by** idempotent/summand arguments sitting directly on
  `Semisimple.lean`'s splitting theorem + Schur (both in hand).
* Net: **4–6 units saved (~30% of the campaign)** and the risk profile
  changes qualitatively — without semisimplicity the campaign has two
  open-ended proofs; with it, every stage has a finite generator-computation
  shape we have executed many times.
* It also moves the first *restricted* headline earlier: reconstruction for
  ⟨V⟩ of a polarizable V is quotable at Stage 6 without EVER treating
  non-polarizable objects — matching the honest scope of classical Hodge
  theory (the full weight-0 category contains non-polarizable objects and is
  NOT claimed semisimple; standing calibration from the semisimplicity memo).

---

## 10. STAGE-1 BUILDER BRIEF (ready to hand)

**Mission.** Create
`C:/Users/Booker/Desktop/hodge/hodge_pilot/HodgePilot/Comodule.lean` — right
comodules over a coalgebra, pure-Mathlib (NO HodgePilot imports), per the
reconstruction design memo
`C:/Users/Booker/Desktop/hodge/reconstruction_design_memo.md` (§6 Stage 1,
§8 gotchas). Write ONLY this file. Build ONLY
`lake build -j4 HodgePilot.Comodule`.

**Before writing any code:** (1) read PROJECT_NOTES.md §8 + the 2026-07-07
entries; (2) re-run the memo's scratch
`lake env lean "C:\Users\Booker\AppData\Local\Temp\claude\C--Users-Booker-Desktop-hodge\ad2e4162-a6a2-449d-b688-de9c3418bd73\scratchpad\reconstruction_scratch.lean"`
from the repo root — zero errors expected; (3) read, in the pin,
`Mathlib/RingTheory/Coalgebra/Basic.lean` (the `CoalgebraStruct`/`Coalgebra`
field style and the `Coalgebra.Repr`/`ℛ` idiom — your laws must be stated in
the same `rTensor`/`lTensor` composition style), `Coalgebra/Hom.lean`
(`CoalgHom`, the `→ₗc[R]` bundling pattern) and
`Mathlib/Algebra/Category/CoalgCat/Basic.lean` (bundling house style).

**File header:** imports `Mathlib.RingTheory.Coalgebra.Basic`,
`Mathlib.RingTheory.Coalgebra.Hom`, `Mathlib.RingTheory.Bialgebra.Basic`
(for the trivial-comodule section only); `open scoped TensorProduct`;
namespace `HodgePilot` (upstream-shaped content, local namespace — same
convention as our other general lemmas).

**Design decisions (fixed, do not relitigate):** RIGHT comodules —
`coaction : M →ₗ[R] M ⊗[R] A` (Waterhouse/Milne convention; the Tannakian
literature's matrix coefficients sit in the right factor). Two-layer classes
mirroring `CoalgebraStruct`/`Coalgebra`:

```lean
class ComoduleStruct (R A M) [CommSemiring R] [AddCommMonoid A] [Module R A]
    [CoalgebraStruct R A] [AddCommMonoid M] [Module R M] where
  coaction : M →ₗ[R] M ⊗[R] A
class Comodule (R A M) [CommSemiring R] [AddCommMonoid A] [Module R A]
    [Coalgebra R A] [AddCommMonoid M] [Module R M]
    extends ComoduleStruct R A M where
  coaction_counit :      -- (id_M ⊗ ε) ∘ ρ = (rid)⁻¹-normalized identity
    (TensorProduct.rid R M).toLinearMap ∘ₗ
      LinearMap.lTensor M Coalgebra.counit ∘ₗ coaction = LinearMap.id
  coaction_coassoc :     -- (ρ ⊗ id_A) ∘ ρ = α⁻¹ ∘ (id_M ⊗ Δ) ∘ ρ
    LinearMap.rTensor A coaction ∘ₗ coaction =
      (TensorProduct.assoc R M A A).symm.toLinearMap ∘ₗ
        LinearMap.lTensor M Coalgebra.comul ∘ₗ coaction
```

(Exact `lTensor`/`rTensor` argument orders and the associator direction are
the first thing your scratch file pins down — state both laws as `example`s
against the regular comodule BEFORE freezing the class.)

**Deliverables in layer order (each layer compiles before the next; never a
sorry — cut cleanly from the top):**
L1 `ComoduleStruct`, `Comodule` (+ a `Comodule.Repr`-style finite-sum
representation mirroring `Coalgebra.Repr`, if cheap — else cut).
L2 The **regular comodule**: `instance : Comodule R A A` with
`coaction := Coalgebra.comul` — the two laws ARE `Coalgebra.coassoc` (mind
the associator direction) and the counit law; this doubles as the design
validator.
L3 `ComodHom` (structure: `toLinearMap` + `coaction_comm`), `id`, `comp`,
`ext`, and the composition category axioms at the raw level (no bundled
category yet — that is Stage 2).
L4 Base comodule: `R` itself over a **bialgebra** `A` via `algebraMap`-unit
(`coaction := (TensorProduct.mk R R A 1).flip`-style `r ↦ r ⊗ 1`; needs
`[Bialgebra R A]` — keep this section's hypotheses separate).
L5 Comodule transport: along a `CoalgHom` `f : A →ₗc[R] B`, a `Comodule R A M`
yields `Comodule R B M` (postcompose `lTensor M f`); functoriality statements
as plain lemmas.
L6 (stretch) Submodule-comodules: `p : Submodule R M` with
`coaction-invariance` hypothesis gives `Comodule R A p`; kernels of
`ComodHom`s satisfy it. Cut freely.

**Hard rules (standing contract):** grep-verify EVERY Mathlib name in the pin
before use (`.lake/packages/mathlib`; names drift — `lTensor`/`rTensor`
argument conventions especially); write the file to disk EARLY and keep it
compiling; never `Set-Content` (BOM); after every build grep the WHOLE log for
`error` (tail lies); `omit`/`set_option` lines go BEFORE docstrings; no
commits, no pushes, no Zulip, do NOT spawn sub-agents. FINAL REPORT: paste-ready
`#print axioms` lines for every public declaration, the import line, declaration
count landed-vs-cut, the entitled sentence (*"right comodules over a coalgebra,
with the regular comodule, comodule morphisms, and corestriction — the
representation-theoretic substrate for Tannaka reconstruction; no comodule API
previously existed in Mathlib"*), and new gotchas for the ledger.

Estimated size: 350–550 lines, ~20 public declarations. Everything is
finite-dimensional-free linear algebra; the only subtlety is associator/
`lTensor`/`rTensor` orientation, which L2 forces immediately.

---

## 11. Risk register (top 3 sink-risks, each with a probe)

**R1 — Comodule design lock-in** (chirality, class layering, instance diamonds
with `Module` structures, `Repr` idiom compatibility). A wrong Stage-1 design
taxes every later stage. *Probe (cheap, before Stage 1 ships):* the L2 regular
comodule — if `Coalgebra.coassoc` slots into `coaction_coassoc` with at most
an associator-direction flip, the field shapes are right; if it needs
re-bracketing gymnastics, stop and re-orient the fields. Second probe: L5
corestriction typechecks without `Coalgebra B`-vs-`CoalgebraStruct B`
friction.

**R2 — Coend-level Hopf plumbing** (Stage 4): the multiplication must be
descended through TWO coends (`A ⊗ A` is not literally a coend in the pin —
no Fubini), and word concatenation lives up to a braiding iso the coend
relations must absorb. This is the campaign's hardest plumbing. *Probe (half
a session, generic):* single-object micro-model — `J := Discrete PUnit`,
`F := const (ModuleCat.of ℚ (Fin 2 → ℚ))`; build `coeffCoalgebra F`
(= the 2×2 matrix coalgebra), then attempt `μ` on generators via
`TensorProduct.lift` of `coend.desc`-composites and prove ONE bialgebra
square by `coend.hom_ext`. If the two-coend descent pattern closes there, it
closes everywhere; if not, fall back to constructing `A(V)` as an explicit
ℕ×ℕ-indexed `DirectSum` quotient (our `InternalPi`/`DirectSum` machinery is
strong) and retrofit the coend comparison later.

**R3 — Essential surjectivity residue** (Stage 6): even with semisimplicity,
"every fin-dim comodule embeds in (regular)^n" and "regular decomposes into
tautologicals" are the two lemmas where classical proofs wave hands
Lean cannot. *Probe (statement-level, do at Stage 2):* state both lemmas
precisely in the Stage-2 vocabulary and hand-verify them on the 𝔾ₘ model
(`A := LaurentPolynomial ℚ` with `instHopfAlgebra`: comodules = ℤ-graded
fin-dim spaces; embedding = grading; tautologicals = characters). If the
statements survive the model, the semisimple proof plan (§4c.3) is sound; the
model also becomes the Stage-7 anchor computation for free.

(Watchlist, below top-3: the `convGroup` target-bialgebra wart — workaround
known, §8.1; `InducedCategory` universe/hom-size at `WordCat` — expected fine
since homs are `Type 0`, verify in the Stage-3 scratch; `dualObj` vs
`Module.Dual` coercion boundaries — ledger discipline from `Dual.lean`
applies.)

---

## 12. Sources for the mathematics (for the eventual paper's citations)

Deligne–Milne, *Tannakian Categories* (LNM 900), §2 (Thm 2.11, Prop 2.14) —
the reconstruction theorem and the neutral formalism; Waterhouse,
*Introduction to Affine Group Schemes*, ch. 3 (comodules), 14–15
(reconstruction); EGNO, *Tensor Categories*, ch. 5 (coend reconstruction);
Saavedra Rivano / Deligne, *Catégories tannakiennes* (route (b)); Moonen's
Mumford–Tate notes for the MT-specific statements. The finite-group Lean
precedent: `Mathlib.RepresentationTheory.Tannaka` (Benmeuraiem), after
Commelin's Leiden notes.
