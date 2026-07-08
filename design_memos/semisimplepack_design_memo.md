# Design memo — SEMISIMPLE-CATEGORY PACKAGING (`HodgePilot/SemisimplePack.lean`)

Date: 2026-07-08. Pipeline template #9 (memo-first, written inside the build
run). Target: ONE new file `HodgePilot/SemisimplePack.lean`, importing
`HodgePilot.Semisimple` (which carries `Polarization` + `AbelianInstance`)
plus `Mathlib.CategoryTheory.Simple`. No existing file is touched. Paper
limitations gap #2: the splitting theorem exists (`Semisimple.lean`,
2026-07-07) but is not packaged in any category-level "semisimple" language.

---

## 0. Executive summary

1. **Pin survey re-verified and extended (§1).** The pinned Mathlib still has
   NO semisimple-category or semisimple-object API of any kind (case-insensitive
   grep over `Mathlib/CategoryTheory/`: exactly one docstring hit, in
   `Preadditive/HomOrthogonal.lean`). What DOES exist and is load-bearing here:
   `CategoryTheory.Simple` (class, mono-iso-iff-nonzero shape), `IsSplitMono` /
   `SplitMono` (retraction packaging), and a complete finite-biproduct toolkit.
   `ComplementedLattice (Subobject X)` appears NOWHERE in the pin.
2. **The honest packaging (core):** an upstream-proposal class in OUR namespace,

   ```lean
   class IsSemisimpleObject {C : Type*} [Category C] (X : C) : Prop where
     isSplitMono_of_mono : ∀ {Y : C} (f : Y ⟶ X) [Mono f], IsSplitMono f
   ```

   ("every monomorphism into `X` splits"), plus the theorem that **every
   polarized object of `HodgeStructCat n` satisfies it**, derived from
   `Polarization.splitIso`. Chosen over `ComplementedLattice (Subobject X)`
   (no Mathlib precedent in the pin, heavy `Subobject` machinery for zero
   extra content) and over any category-level class (calibration: the full
   category contains non-polarizable objects — a category-wide claim is
   FORBIDDEN). Shape mirrors `Simple` (instance-bracketed `Mono`) and the
   module-side idiom `IsSemisimpleModule` = every subobject complemented.
3. **Stretch A:** `Simple` criterion (`simple_of_subHodge_trivial`) and
   existence of a simple nonzero sub inside any nonzero polarized object
   (minimal-`finrank` argument via `Nat.find`).
4. **Stretch B:** full decomposition — for polarized `X`, there are `k` and
   simple objects `S : Fin k → HodgeStructCat n` with `⨁ S ≅ X`, by strong
   induction on `Module.finrank ℚ X.carrier`, splitting with
   `Polarization.splitIso` and recursing on both polarized factors
   (`P.restrict` / `P.restrictOrtho`). Needs two generic biproduct gluing
   lemmas absent from the pin (`isZero_biproduct_of_isEmpty`,
   `biproductSumElimIso`) — both upstream candidates.

**Entitled public-claim sentence (calibrated; exact quantifier):**

> "Every **polarized** object of the abelian category `HodgeStructCat n` is a
> semisimple object in the precise sense that every monomorphism into it
> splits (an upstream-proposal `IsSemisimpleObject` class, instantiated from
> the polarization splitting theorem), and decomposes as a finite biproduct
> of simple objects; no claim is made about non-polarizable objects, and no
> category-level semisimplicity is asserted."

NEVER: "the category `HodgeStructCat n` is semisimple". NEVER "Tannakian"
except inside "ingredients of a neutral Tannakian category" (not needed here).

---

## 1. Pin survey (re-verification + extension of semisimplicity memo §7)

All grep-verified in `.lake/packages/mathlib` during this run.

* `CategoryTheory.Simple` (`Mathlib/CategoryTheory/Simple.lean`):
  `class Simple (X : C) : Prop where mono_isIso_iff_nonzero : ∀ {Y : C} (f : Y ⟶ X) [Mono f], IsIso f ↔ f ≠ 0`
  (requires `[HasZeroMorphisms C]`). Supporting: `isIso_of_mono_of_nonzero`,
  `Simple.of_iso`, `Simple.not_isZero`. Schur (`Preadditive/Schur.lean`)
  exists but is not needed.
* **Semisimple: NOTHING** (re-verified 2026-07-08): one docstring hit
  ("preliminary to defining semisimple categories") in
  `Preadditive/HomOrthogonal.lean`; no `IsSemisimpleObject` anywhere in the
  pin; no `ComplementedLattice (Subobject _)` anywhere.
* Module-side calibration unchanged: `IsSemisimpleModule` extends
  `ComplementedLattice (Submodule R M)` (`RingTheory/SimpleModule/Basic.lean:66`).
* Split monos (`CategoryTheory/EpiMono.lean`):
  `structure SplitMono (f : X ⟶ Y)` with fields `retraction : Y ⟶ X`,
  `id : f ≫ retraction = 𝟙 X`; `class IsSplitMono (f) : Prop`;
  `IsSplitMono.mk' : SplitMono f → IsSplitMono f`.
* `cancel_mono (f) [Mono f] : g ≫ f = h ≫ f ↔ g = h` (used everywhere;
  root `CategoryTheory` namespace).
* Biproduct toolkit (`Limits/Shapes/Biproducts.lean`,
  `Limits/Shapes/BinaryBiproducts.lean`, `Preadditive/Biproducts.lean`):
  - `biproduct.lift/desc/π/ι`, `biproduct.lift_π`, `biproduct.ι_desc`,
    `biproduct.hom_ext` (postcompose π), `biproduct.hom_ext'` (precompose ι),
    `biproduct.ι_π_self`, `biproduct.ι_π_ne`;
  - `biproduct.total : ∑ j : J, biproduct.π f j ≫ biproduct.ι f j = 𝟙 (⨁ f)`
    and `biproduct.lift_desc : biproduct.lift g ≫ biproduct.desc h = ∑ j, g j ≫ h j`
    (preadditive; `biprod.lift_desc` binary analogue);
  - `biproduct.whiskerEquiv (e : J ≃ K) (w : ∀ j, g (e j) ≅ f j) : ⨁ f ≅ ⨁ g`;
  - `biproductUniqueIso [Unique J] (f) : ⨁ f ≅ f default`;
  - `biprod.uniqueUpToIso (X Y) [HasBinaryBiproduct X Y] {b : BinaryBicone X Y}
    (hb : b.IsBilimit) : b.pt ≅ X ⊞ Y` with `hom = biprod.lift b.fst b.snd`;
  - `isBinaryBilimitOfTotal (b) (total : b.fst ≫ b.inl + b.snd ≫ b.inr = 𝟙 b.pt) : b.IsBilimit`
    — EXACTLY the `inlHom_fstHom_add_inrHom_sndHom` total already proven in
    `Additive.lean`;
  - `biprod.mapIso (f : W ≅ Y) (g : X ≅ Z) : W ⊞ X ≅ Y ⊞ Z`;
  - `instance hasBiproductsOfShape_finite [HasFiniteBiproducts C] [Finite J]`
    — so `⨁` exists over `Fin k` AND `Fin k₁ ⊕ Fin k₂` (Abelian →
    `HasFiniteBiproducts`).
  - **ABSENT from the pin**: any `⨁ (Sum.elim S₁ S₂) ≅ ⨁ S₁ ⊞ ⨁ S₂` iso; any
    `IsZero (⨁ S)` for empty index. (`Limits/Shapes/CombinedProducts.lean`
    has the product-side combination only.) Both are §4-L7 deliverables,
    upstream candidates.
* Sum/Fin bookkeeping: `Fintype.sum_sum_type (f : α₁ ⊕ α₂ → M) : ∑ x, f x =
  (∑ a₁, f (.inl a₁)) + ∑ a₂, f (.inr a₂)` (simp, `Data/Fintype/BigOperators`);
  `finSumFinEquiv : Fin m ⊕ Fin n ≃ Fin (m + n)`; `Sum.elim` computes
  DEFINITIONALLY on constructors (unlike `Fin.append`, which needs
  propositional `Fin.append_left/right` — this is WHY the design merges over
  `⊕` and reindexes once with `whiskerEquiv`, never touching `Fin.append`).
* Linear algebra: `Submodule.finrank_lt [FiniteDimensional K V] (h : s ≠ ⊤) :
  finrank K ↥s < finrank K V` (`FiniteDimensional/Lemmas.lean:46`);
  `LinearMap.finrank_range_of_inj (hf : Injective f) : finrank R ↥(range f) = finrank R M`;
  `Submodule.nontrivial_iff_ne_bot`; `LinearMap.range_eq_bot : range f = ⊥ ↔ f = 0`;
  `LinearMap.range_eq_top`; `LinearMap.surjective_rangeRestrict`;
  `LinearMap.injective_rangeRestrict_iff` (simp); `LinearMap.ker_rangeRestrict`;
  `not_nontrivial_iff_subsingleton`; `disjoint_top : Disjoint a ⊤ ↔ a = ⊥`;
  `Nat.find/find_spec/find_min'`; `Nat.strong_induction_on` (eliminator use
  precedent: `Mathlib/Algebra/Lie/LieTheorem.lean:129`).

## 2. Repo interfaces reused (read this run)

* `Semisimple.lean`: `SubHodge` (+`proj_stable`), `QHodgeStructure.sub`,
  `SubHodge.incl`, `SubHodge.ofImage` (toSubmodule = `range f.toLinearMap`,
  `rfl`), `Polarization.orthoComplement`, `Polarization.isCompl_orthogonal`,
  `Polarization.restrict`, `Polarization.restrictOrtho`,
  `Polarization.sumHom` (= `incl∘fst + incl'∘snd`), `Polarization.splitIso`
  (target `HodgeStructCat.of V h`; `hom = sumHom` by `rfl` through
  `isoOfBijective`).
* `AbelianInstance.lean`: `isoOfBijective` (hom := f, `rfl`),
  `isIso_of_bijective`, `kernelObj/kernelι/kernelι_comp`, `abelian` instance.
* `Additive.lean`: `binaryBicone X Y` (pt = `of (X.carrier × Y.carrier)
  (X.str.prod Y.str)`), `inlHom_fstHom_add_inrHom_sndHom` (the bicone total),
  `fstHom_comp_inlHom = HodgeHom.id` (categorically `inlHom ≫ fstHom = 𝟙`),
  preadditive, `zero_toLinearMap'`.
* `CategoryInstance.lean`: `Hom X Y := HodgeHom X.str Y.str` (defeq!),
  `hom_ext`/`hodgeHom_ext`, `comp_toLinearMap`/`id_toLinearMap` (`rfl`).
* Key defeqs relied on: `(of V h).str ≡ h`, `(of V h).carrier ≡ V`, and
  **structure eta**: `of X.carrier X.str ≡ X` — so `P.splitIso N` typechecks
  against `≅ X` (precedent: the `weightCast` collapse of the monoidal layer).

## 3. The design decision

Predicate = "every mono into `X` splits", named `IsSemisimpleObject`, stated
for an arbitrary category (upstream-proposal style, like `Tannakian.lean`'s
`NeutralTannakianCategory`). Justification of the NAME: in an abelian category
where every object has finite length, "every mono into X splits" is equivalent
to "X is a finite biproduct of simples" — and we PROVE the forward
decomposition for polarized objects (stretch B), so the name is entitled where
we instantiate it. Docstring says explicitly: upstream proposal, not
Mathlib-accepted; and quantifies the Hodge instantiation over polarized
objects only.

Rejected alternatives: (i) `ComplementedLattice (Subobject X)` — zero pin
precedent, needs the mono↔`SubHodge` subobject dictionary through Mathlib's
`Subobject` quotient (a full module of its own) for no additional
mathematical content; (ii) any class on the CATEGORY — forbidden by
calibration (non-polarizable objects exist; even classically the full weight-n
category is not semisimple); (iii) "every short exact sequence splits" —
equivalent but heavier to instantiate (`ShortComplex.Splitting` API).

## 4. Worked plans, in layer order (compile after every layer; cut from the bottom)

**L1 — mono ↔ injective** (`HodgeStructCat` namespace).
`mono_toLinearMap_injective (f : Y ⟶ X) [Mono f] : Injective f.toLinearMap`:
`kernelι f ≫ f = 0 = 0 ≫ f` (`kernelι_comp`, `zero_comp`), `(cancel_mono f).mp`
gives `kernelι f = 0`; then `Submodule.eq_bot_iff` (ledger: never rw a
submodule equality under `↥`) + `congrArg HodgeHom.toLinearMap`; conclude via
`LinearMap.ker_eq_bot`. Converse `mono_of_injective` (constructor;
`hom_ext`, `LinearMap.congr_fun`), `mono_iff_injective`.

**L2 — image factorization.**
`HodgeHom.corestrictImage (f : HodgeHom hV hW) : HodgeHom hV (hW.sub (SubHodge.ofImage f))`
with `toLinearMap := f.toLinearMap.rangeRestrict`; `maps_pieces` mirrors
`kernelLift` verbatim: `rintro - ⟨u, hu, rfl⟩`, membership in the comap piece
is `subtype.baseChange (rangeRestrict.baseChange u) ∈ hW.H pq`, rewrite along
`LinearMap.baseChange_comp` applied to `subtype.comp rangeRestrict = f`
(**this composite equality is a term-mode `LinearMap.ext fun _ => rfl`** —
rangeRestrict is a codRestrict, application is defeq), then `f.maps_pieces`.
Category level: `imageObj (f : Y ⟶ X) := of ↥(range f.toLinearMap)
(X.str.sub (SubHodge.ofImage f))`, `imageCorestrict : Y ⟶ imageObj f`,
`imageι : imageObj f ⟶ X := (SubHodge.ofImage f).incl`, factorization
`imageCorestrict f ≫ imageι f = f` (`hom_ext` + the same `rfl` ext), and
`imageCorestrict_bijective` from `injective_rangeRestrict_iff` +
`surjective_rangeRestrict` given `Injective f.toLinearMap`.

**L3 — the split-mono theorem** (the core payoff).
```lean
theorem Polarization.isSplitMono_of_mono {X Y : HodgeStructCat.{u} n}
    (P : Polarization X.str) (f : Y ⟶ X) [Mono f] : IsSplitMono f
```
With `N := SubHodge.ofImage f`, `e := isoOfBijective (imageCorestrict f) …`,
`A := imageObj f`, `Bc := (binaryBicone-point) = splitIso source`:
retraction `r := (P.splitIso N).inv ≫ π₁ ≫ e.inv` where
`π₁ := (X.str.sub N).fstHom (X.str.sub (P.orthoComplement N))`.
Zigzag `f ≫ r = 𝟙 Y` from three lemmas, all `hom_ext`-level:
(a) `f = e.hom ≫ imageι f` (`e.hom = imageCorestrict f` by `rfl`;
factorization L2); (b) `imageι f = ι₁ ≫ (P.splitIso N).hom` where
`ι₁ := inlHom` — RHS linear map is `sumHom ∘ inl = subtype + subtype' 0`;
`LinearMap.ext fun x => by simp [map_zero, add_zero]` — write it as an
explicit pointwise computation (sumHom's toLinearMap is an `instAdd`
pointwise sum, `rfl`-transparent); (c) `ι₁ ≫ π₁ = 𝟙` (categorical form of
`fstHom_comp_inlHom`, `hom_ext rfl`). Then
`f ≫ r = e.hom ≫ ι₁ ≫ splitIso.hom ≫ splitIso.inv ≫ π₁ ≫ e.inv`
→ `Iso.hom_inv_id_assoc` → (c) → `e.hom_inv_id`. Assemble with
`IsSplitMono.mk' ⟨r, _⟩`.

**L4 — the class + quantified instantiation.**
`IsSemisimpleObject` as in §0; `theorem Polarization.isSemisimpleObject
(P : Polarization X.str) : IsSemisimpleObject X := ⟨fun f _ =>
P.isSplitMono_of_mono f⟩`; `def Polarizable (X : HodgeStructCat n) : Prop :=
Nonempty (Polarization X.str)`; `theorem isSemisimpleObject_of_polarizable
(h : Polarizable X) : IsSemisimpleObject X` (Nonempty-elim into Prop ✓).
Smoke: `IsSemisimpleObject (of ℚ (tate 0))`, `IsSemisimpleObject (of V2 weightOne)`
via `tatePolarization`/`weightOnePolarization`; `Polarizable (of V2
(weightOne.prod weightOne))` via `Polarization.prod` (Semisimple.lean).

**L5 — Simple criterion.**
`simple_of_subHodge_trivial (hnt : Nontrivial X.carrier)
(htriv : ∀ N : SubHodge X.str, N.toSubmodule = ⊥ ∨ N.toSubmodule = ⊤) : Simple X`:
constructor; forward: `IsIso f` + `f = 0` ⇒ `𝟙 X = 0` (`IsIso.inv_hom_id`,
`comp_zero`... careful chirality: use `inv f ≫ f = 𝟙 X`, rewrite `f = 0`,
`comp_zero`) ⇒ `LinearMap.id = 0` ⇒ kills `Nontrivial`. Backward: `f ≠ 0`,
`Mono f` ⇒ `Injective` (L1); `htriv (SubHodge.ofImage f)`:
`⊥` ⇒ `f = 0` (`LinearMap.range_eq_bot` — membership is defeq at the
`ofImage` spelling) contradiction; `⊤` ⇒ surjective ⇒ `isIso_of_bijective`.
Converse (cheap, optional): `Simple X → ∀ N, ⊥ ∨ ⊤` via `mono_of_injective`
on `N.incl` — include only if free.

**L6 — Stretch A: existence of a simple sub.**
`SubHodge.top : SubHodge h` (`⊤`, proj_stable by `Submodule.baseChange_top`).
`Polarization.exists_simple_sub (P) (hnt : Nontrivial X.carrier) :
∃ N : SubHodge X.str, N.toSubmodule ≠ ⊥ ∧ Simple (of ↥N.toSubmodule (X.str.sub N))`:
`classical`; `Nat.find` on `s := {d | ∃ N, N.toSubmodule ≠ ⊥ ∧ finrank ℚ ↥N.toSubmodule = d}`
(nonempty via `SubHodge.top`; `⊤ ≠ ⊥` from `hnt`). For the found minimal `N`:
`simple_of_subHodge_trivial`; nontriviality from `Submodule.nontrivial_iff_ne_bot`;
triviality of `M : SubHodge (X.str.sub N)`: if `M ≠ ⊥`, push forward as
`SubHodge.ofImage (N.incl.comp M.incl)` (proj_stable ALREADY PROVED by
`ofImage` — zero new σ/projection mathematics, the decisive trick of this
design), nonzero (composite of subtypes is injective), so
`Nat.find_min'` gives `d₀ ≤ finrank ↥(range composite) =
finrank ↥M.toSubmodule` (`LinearMap.finrank_range_of_inj`); if `M ≠ ⊤` then
`Submodule.finrank_lt` (ambient `↥N.toSubmodule`) gives `< d₀` — absurd.

**L7 — generic biproduct glue** (root-namespace `_root_` lemmas, upstream
candidates; both verified ABSENT from the pin):
```lean
theorem isZero_biproduct_of_isEmpty [HasZeroMorphisms C] {ι} [IsEmpty ι]
    (S : ι → C) [HasBiproduct S] : IsZero (⨁ S)
-- Unique-to via biproduct.hom_ext' + isEmptyElim; unique-from via hom_ext.
def biproductSumElimIso [Preadditive C] {ι₁ ι₂} [Fintype ι₁] [Fintype ι₂]
    [DecidableEq ι₁] [DecidableEq ι₂] (S₁ : ι₁ → C) (S₂ : ι₂ → C)
    [HasBiproduct S₁] [HasBiproduct S₂] [HasBiproduct (Sum.elim S₁ S₂)]
    [HasBinaryBiproduct (⨁ S₁) (⨁ S₂)] :
    ⨁ (Sum.elim S₁ S₂) ≅ (⨁ S₁) ⊞ (⨁ S₂)
```
hom = `biprod.lift (biproduct.lift fun i => biproduct.π _ (.inl i)) (…inr…)`
(components typecheck DEFINITIONALLY: `Sum.elim S₁ S₂ (.inl i) ≡ S₁ i`);
inv = `biprod.desc (biproduct.desc fun i => biproduct.ι _ (.inl i)) (…)`.
`hom_inv_id`: `biprod.lift_desc` + `biproduct.lift_desc` twice +
`← Fintype.sum_sum_type` + `biproduct.total`. `inv_hom_id`: `biprod.hom_ext'`
/`biprod.hom_ext`, then per-block `biproduct.hom_ext'`/`hom_ext` reduce to
`ι_π` matrix identities: `ι (.inl j) ≫ π (.inl j')` (`by_cases j = j'`;
`ι_π_self`/`ι_π_ne` with `Sum.inl.inj`/`Sum.inl_ne_inr`).
Plus `HodgeStructCat.prodIsoBiprod (X Y) : of (X.carrier × Y.carrier)
(X.str.prod Y.str) ≅ X ⊞ Y := biprod.uniqueUpToIso X Y
(isBinaryBilimitOfTotal (binaryBicone X Y) (inlHom_fstHom_add_inrHom_sndHom …))`.
And `isZero_of_subsingleton (h : Subsingleton X.carrier) : IsZero X`
(copy `isZero_zeroObj`'s proof shape from `Additive.lean`).

**L8 — Stretch B: the decomposition.**
```lean
theorem Polarization.exists_simple_biproduct_decomposition
    {X : HodgeStructCat.{u} n} (P : Polarization X.str) :
    ∃ (k : ℕ) (S : Fin k → HodgeStructCat.{u} n),
      (∀ i, Simple (S i)) ∧ Nonempty ((⨁ S) ≅ X)
```
Aux over `d` with `Nat.strong_induction_on`, `∀ X P, finrank ℚ X.carrier = d → …`.
Case ¬`Nontrivial X.carrier`: `k = 0`, `Fin.elim0`,
`(isZero_biproduct_of_isEmpty _).iso (isZero_of_subsingleton …)`.
Case no proper nonzero `SubHodge` (push_neg from `by_cases`): `Simple X` (L5);
`k = 1`, `S = fun _ => X`, `(biproductUniqueIso _)` (`Unique (Fin 1)`,
`S default ≡ X`). Case proper `N` (`≠ ⊥`, `≠ ⊤`): recurse on
`A := of ↥N.toSubmodule (X.str.sub N)` with `P.restrict N` and
`B := of ↥(P.orthoComplement N).toSubmodule (X.str.sub (P.orthoComplement N))`
with `P.restrictOrtho N`; strict finrank drops: `Submodule.finrank_lt` with
`N ≠ ⊤` resp. `orthogonal ≠ ⊤` (else `IsCompl N ⊤` + `disjoint_top` forces
`N = ⊥`). Merge: family `Sum.elim S₁ S₂ ∘ finSumFinEquiv.symm : Fin (k₁+k₂) → C`
(Simple per index by cases on `finSumFinEquiv.symm i`); iso chain
`⨁ merged ≅ ⨁ Sum.elim S₁ S₂` (`biproduct.whiskerEquiv finSumFinEquiv.symm
(fun _ => Iso.refl _)`) `≅ ⨁S₁ ⊞ ⨁S₂` (L7) `≅ A ⊞ B` (`biprod.mapIso e₁ e₂`)
`≅ bicone-pt` (`(prodIsoBiprod A B).symm`; the pt is DEFEQ to the splitIso
source) `≅ X` (`P.splitIso N`).
Wrap-up corollary: restate with `IsSemisimpleObject` + decomposition as the
headline pair.

## 5. Risk register / cut lines

* L1–L4 are the CORE (the task's non-stretch content); each is low risk —
  every categorical equality is `hom_ext` at a `rfl`-transparent linear map.
  Highest core risk: elaboration across `of X.carrier X.str ≡ X` eta in L3's
  zigzag — mitigation: keep every intermediate object in `of …` spelling and
  let the final statement mention `X` only at the type ascription; fallback:
  state `isSplitMono` over raw `(V, h)` and wrap.
* L5 low. L6 medium (Nat.find bookkeeping; subtype-of-subtype elements).
* L7 medium (dite/eqToHom shuffling in `inv_hom_id`) — pure component algebra,
  no Hodge content; if it stalls, CUT L7+L8 as a block and ship L1–L6.
* L8 medium-high (induction generalization discipline; instance resolution for
  `⨁` over `⊕`-types). L8 depends on L6+L7 only. Cut order: L8, then L7+L6,
  then (never, barring disaster) L5.

## 7. OUTCOME (post-build, 2026-07-08)

ALL LAYERS LANDED, ZERO CUTS: L1–L8 including both stretch items, in
`HodgePilot/SemisimplePack.lean` (~620 lines). 34 public declarations,
kernel-audited: 33 on exactly [propext, Classical.choice, Quot.sound], the
class `IsSemisimpleObject` axiom-free. Zero sorries, zero warnings. Notable
deviation from the plan: `exists_simple_sub` needs NO polarization (minimal
finrank works for every nonzero object) — moved to `HodgeStructCat`
namespace, strictly stronger statement. Confirmed gotchas below (§8 = §6
confirmed + build-discovered).

## 8. Gotchas CONFIRMED in the build (ledger candidates)

1. **Semireducible aliases poison categorical rewriting twice over**: a `def`
   alias for an object (`splitObj`) breaks not only rewrite MOTIVES but also
   the post-`rw` `rfl` — the implicit object arguments of `≫` end up mixing
   the alias with its unfolding, and `rfl` at reducible transparency cannot
   cross it. Make object aliases `abbrev`.
2. **`of X.carrier X.str ≡ X` (structure eta) is invisible to rewrite
   matching**: `Polarization.splitIso`'s target `of X.carrier X.str` blocks
   any `rw` whose pattern mentions `X`. Fix: a retyped wrapper
   (`splitIso' : P.splitObj N ≅ X`) — the wrapper typechecks by eta, and all
   rewriting happens at the `X`-typed wrapper.
3. **`Sum.elim` is match-based and semireducible**: `Sum.elim S₁ S₂ (.inl i)`
   does NOT reduce to `S₁ i` in rewrite motives. State sum-type biproduct
   lemmas over ONE family `S : ι₁ ⊕ ι₂ → C` with beta-reducible restrictions
   `fun i => S (Sum.inl i)`; convert to `Sum.elim` components at the very end
   with `biproduct.whiskerEquiv (Equiv.refl _) (fun _ => Iso.refl _)`
   (elaborator-level defeq, no rewriting).
4. **The pin's preadditive biproduct calculus is `Type 0`-indexed**:
   `biproduct.lift_desc`, `biproduct.total` live in a `variable {J : Type}`
   section — a `Type*` index makes their `rw` patterns silently unmatchable.
   Constrain index types to `Type`.
5. **`HasFiniteBiproducts` is NOT instance-derivable from `Abelian` in this
   pin**: `HasFiniteBiproducts.of_hasFiniteProducts` is only a `local
   instance` inside `Abelian/Basic.lean`. Register it yourself (we now have
   `HodgeStructCat.hasFiniteBiproducts`).
6. **Never `rw [h0]` (`h0 : f = 0`) into a term containing `inv f`** — the
   `IsIso f` instance argument makes the motive ill-typed; `subst h0` instead
   (rewrites hypotheses consistently).
7. `rw [← hfac]` where `hfac : … = f` abstracts EVERY `f` in the goal —
   including occurrences inside `SubHodge.ofImage f` — and dies. Restructure
   with `Iso.comp_inv_eq` so the rewrite happens on composite patterns, or
   `calc` with explicit `(Category.assoc …).symm` steps.
8. `biprod.uniqueUpToIso` + `isBinaryBilimitOfTotal` turn `Additive.lean`'s
   `inlHom_fstHom_add_inrHom_sndHom` into the `prod ≅ ⊞` dictionary with
   zero new mathematics (`prodIsoBiprod`).
9. `push_neg` is deprecated in this pin (warns; suggests `push Not`) — a
   manual `by_cases`/`by_contra` split is warning-clean.
10. When unifying against `prodIsoBiprod ?A ?B`, the source
    `of (?A.carrier × ?B.carrier) …` cannot solve `?A` (projection of
    metavariable) — always pass the two objects explicitly.

## 6. New-gotcha candidates (to confirm in the build)

* `Sum.elim` computes definitionally on constructors; `Fin.append` does NOT —
  merge indexed families over `⊕` and reindex ONCE via
  `biproduct.whiskerEquiv` + `finSumFinEquiv`.
* `biprod.uniqueUpToIso` + `isBinaryBilimitOfTotal` turn `Additive.lean`'s
  existing `inlHom_fstHom_add_inrHom_sndHom` total into the
  `prod ≅ ⊞` dictionary with zero new mathematics.
* `SubHodge.ofImage` of a COMPOSITE inclusion is the free pushforward of
  sub-Hodge-structures (no σ/projection commutation ever needed).
* `(range f).subtype.comp f.rangeRestrict = f` is `LinearMap.ext fun _ => rfl`
  (rangeRestrict is a codRestrict; application defeq) — never hunt for a name.
