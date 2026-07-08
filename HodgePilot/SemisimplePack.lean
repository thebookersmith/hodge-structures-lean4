import HodgePilot.Semisimple
import Mathlib.CategoryTheory.Simple

/-! # Semisimple-object packaging for polarized Hodge structures

The pinned Mathlib has **no semisimple-category or semisimple-object API**
(survey: `semisimplepack_design_memo.md` §1; the only occurrence of
"semisimple" under `Mathlib/CategoryTheory/` is a docstring). This file
proposes the object-level packaging in Mathlib house style and instantiates
it from the polarization splitting theorem of `Semisimple.lean`:

* `IsSemisimpleObject X` — **upstream-proposal class** (not Mathlib-accepted):
  every monomorphism into `X` splits. This is the categorical mirror of
  Mathlib's own module-side idiom (`IsSemisimpleModule` = every submodule
  complemented).
* `mono_iff_injective` — monomorphisms in `HodgeStructCat n` are exactly the
  morphisms with injective underlying linear map.
* `Polarization.isSplitMono_of_mono` / `Polarization.isSemisimpleObject` —
  **every polarized object of `HodgeStructCat n` is a semisimple object**:
  a monomorphism is split by projecting onto its image along the
  polarization-orthogonal complement (`Polarization.splitIso`).
* `HodgeStructCat.simple_of_subHodge_trivial` — an object with no proper
  nonzero sub-Hodge-structure is `CategoryTheory.Simple`.
* `HodgeStructCat.exists_simple_sub` — every nonzero object contains a
  nonzero sub-Hodge-structure whose induced object is simple (minimal
  `finrank` argument; no polarization needed for existence).
* `Polarization.exists_simple_biproduct_decomposition` — **decomposition into
  simples**: a polarized object is isomorphic to a finite biproduct `⨁ S` of
  simple objects, by strong induction on `Module.finrank` using the splitting
  theorem on both (again polarized) factors.

CALIBRATION: all claims quantify over **polarized** (or polarizable) objects
only. The category `HodgeStructCat n` contains non-polarizable objects, and
no category-level semisimplicity is asserted anywhere. -/

open scoped TensorProduct

open CategoryTheory Limits

noncomputable section

namespace HodgePilot

/-! ## The semisimple-object class (upstream proposal) -/

universe v u

/-- **Upstream-proposal class** (the pinned Mathlib has no semisimple-object
or semisimple-category API): an object `X` of a category is a *semisimple
object* if every monomorphism into it splits. In an abelian category in which
every object has finite length this is equivalent to `X` being a finite
biproduct of simple objects — the forward decomposition is proved below for
polarized objects of `HodgeStructCat n`. -/
class IsSemisimpleObject {C : Type u} [Category.{v} C] (X : C) : Prop where
  /-- Every monomorphism into a semisimple object splits. -/
  isSplitMono_of_mono : ∀ {Y : C} (f : Y ⟶ X) [Mono f], IsSplitMono f

/-! ## Monomorphisms in `HodgeStructCat n` are the injective morphisms -/

namespace HodgeStructCat

variable {n : ℤ}

/-- A monomorphism of `HodgeStructCat n` has injective underlying linear map:
its concrete kernel inclusion is cancelled against the zero morphism. -/
theorem mono_toLinearMap_injective {X Y : HodgeStructCat.{u} n} (f : Y ⟶ X)
    [Mono f] : Function.Injective f.toLinearMap := by
  rw [← LinearMap.ker_eq_bot]
  have hk : kernelι f = 0 :=
    (cancel_mono f).mp ((kernelι_comp f).trans zero_comp.symm)
  have h0 : (kernelι f).toLinearMap = 0 := congrArg HodgeHom.toLinearMap hk
  rw [Submodule.eq_bot_iff]
  intro x hx
  have hx0 : (kernelι f).toLinearMap ⟨x, hx⟩ = 0 := by rw [h0]; rfl
  exact hx0

/-- A morphism of `HodgeStructCat n` with injective underlying linear map is
a monomorphism. -/
theorem mono_of_injective {X Y : HodgeStructCat.{u} n} (f : Y ⟶ X)
    (hf : Function.Injective f.toLinearMap) : Mono f where
  right_cancellation g h w := by
    apply hom_ext
    refine LinearMap.ext fun z => hf ?_
    exact LinearMap.congr_fun (congrArg HodgeHom.toLinearMap w) z

/-- Monomorphisms in `HodgeStructCat n` are exactly the morphisms with
injective underlying linear map (the analogue of
`ModuleCat.mono_iff_injective`). -/
theorem mono_iff_injective {X Y : HodgeStructCat.{u} n} (f : Y ⟶ X) :
    Mono f ↔ Function.Injective f.toLinearMap :=
  ⟨fun _ => mono_toLinearMap_injective f, mono_of_injective f⟩

end HodgeStructCat

/-! ## The image factorization of a morphism

A morphism `f` factors through the sub-Hodge-structure `SubHodge.ofImage f`
(from `Semisimple.lean`) via the corestriction `rangeRestrict`; when `f` is
injective the corestriction is an isomorphism. -/

section ImageFactorization

variable {n : ℤ} {V W : Type*}
  [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V]
  [AddCommGroup W] [Module ℚ W] [Module.Finite ℚ W]
  {hV : QHodgeStructure n V} {hW : QHodgeStructure n W}

omit [Module.Finite ℚ V] [Module.Finite ℚ W] in
/-- Including the range back into the codomain undoes the corestriction
(definitional; stated once so nobody re-derives it). -/
theorem subtype_comp_rangeRestrict (g : V →ₗ[ℚ] W) :
    (LinearMap.range g).subtype.comp g.rangeRestrict = g :=
  LinearMap.ext fun _ => rfl

/-- **The corestriction of a Hodge morphism onto its image**: the
`rangeRestrict` of the underlying map is a morphism of Hodge structures into
the induced structure on `SubHodge.ofImage f`. -/
def HodgeHom.corestrictImage (f : HodgeHom hV hW) :
    HodgeHom hV (hW.sub (SubHodge.ofImage f)) where
  toLinearMap := f.toLinearMap.rangeRestrict
  maps_pieces pq := by
    rintro - ⟨u, hu, rfl⟩
    have h : (((LinearMap.range f.toLinearMap).subtype.comp
        f.toLinearMap.rangeRestrict).baseChange ℂ) u
        = f.toLinearMap.baseChange ℂ u := by
      rw [subtype_comp_rangeRestrict]
    rw [LinearMap.baseChange_comp, LinearMap.comp_apply] at h
    exact Submodule.mem_comap.mpr
      (h.symm ▸ f.maps_pieces pq (Submodule.mem_map_of_mem hu))

@[simp] theorem HodgeHom.corestrictImage_toLinearMap (f : HodgeHom hV hW) :
    f.corestrictImage.toLinearMap = f.toLinearMap.rangeRestrict := rfl

end ImageFactorization

/-! ### Category-level image factorization -/

/-- The inclusion of a sub-Hodge-structure, as a morphism of
`HodgeStructCat n` out of the bundled induced object. -/
def SubHodge.inclHom {n : ℤ} {X : HodgeStructCat.{u} n} (N : SubHodge X.str) :
    HodgeStructCat.of ↥N.toSubmodule (X.str.sub N) ⟶ X :=
  N.incl

@[simp] theorem SubHodge.inclHom_toLinearMap {n : ℤ}
    {X : HodgeStructCat.{u} n} (N : SubHodge X.str) :
    N.inclHom.toLinearMap = N.toSubmodule.subtype := rfl

namespace HodgeStructCat

variable {n : ℤ}

/-- The corestriction onto the bundled image object (the induced structure on
`SubHodge.ofImage f`). The target is spelled as an `of`-object so that it is
syntactically the source of `(SubHodge.ofImage f).inclHom` and of the
splitting morphisms — mixed spellings poison rewrite motives. -/
def imageCorestrict {X Y : HodgeStructCat.{u} n} (f : Y ⟶ X) :
    Y ⟶ HodgeStructCat.of ↥(SubHodge.ofImage f).toSubmodule
      (X.str.sub (SubHodge.ofImage f)) :=
  HodgeHom.corestrictImage f

@[simp] theorem imageCorestrict_toLinearMap {X Y : HodgeStructCat.{u} n}
    (f : Y ⟶ X) :
    (imageCorestrict f).toLinearMap = f.toLinearMap.rangeRestrict := rfl

/-- The image factorization: corestriction followed by inclusion is `f`. -/
theorem imageCorestrict_comp_inclHom {X Y : HodgeStructCat.{u} n}
    (f : Y ⟶ X) :
    imageCorestrict f ≫ (SubHodge.ofImage f).inclHom = f :=
  hom_ext (LinearMap.ext fun _ => rfl)

/-- The corestriction of an injective morphism onto its image object is
bijective. -/
theorem imageCorestrict_bijective {X Y : HodgeStructCat.{u} n} (f : Y ⟶ X)
    (hf : Function.Injective f.toLinearMap) :
    Function.Bijective (imageCorestrict f).toLinearMap := by
  have hs : Function.Surjective f.toLinearMap.rangeRestrict :=
    LinearMap.surjective_rangeRestrict f.toLinearMap
  exact ⟨fun a b hab => hf (congrArg Subtype.val hab), hs⟩

end HodgeStructCat

/-! ## The split-mono theorem for polarized objects -/

section SplitMonoTheorem

variable {n : ℤ}

/-- The direct-sum object of the polarization splitting of `X` along a
sub-Hodge-structure `N` (the source of `Polarization.splitIso`). An `abbrev`:
a semireducible alias here poisons rewrite motives and `rfl`-closing at
reducible transparency (implicit object arguments of `≫` mix spellings). -/
abbrev Polarization.splitObj {X : HodgeStructCat.{u} n} (P : Polarization X.str)
    (N : SubHodge X.str) : HodgeStructCat.{u} n :=
  HodgeStructCat.of
    (↥N.toSubmodule × ↥(P.orthoComplement N).toSubmodule)
    ((X.str.sub N).prod (X.str.sub (P.orthoComplement N)))

/-- First inclusion into the splitting object. -/
def Polarization.splitInl {X : HodgeStructCat.{u} n} (P : Polarization X.str)
    (N : SubHodge X.str) :
    HodgeStructCat.of ↥N.toSubmodule (X.str.sub N) ⟶ P.splitObj N :=
  (X.str.sub N).inlHom (X.str.sub (P.orthoComplement N))

/-- First projection out of the splitting object. -/
def Polarization.splitFst {X : HodgeStructCat.{u} n} (P : Polarization X.str)
    (N : SubHodge X.str) :
    P.splitObj N ⟶ HodgeStructCat.of ↥N.toSubmodule (X.str.sub N) :=
  (X.str.sub N).fstHom (X.str.sub (P.orthoComplement N))

theorem Polarization.splitInl_comp_splitFst {X : HodgeStructCat.{u} n}
    (P : Polarization X.str) (N : SubHodge X.str) :
    P.splitInl N ≫ P.splitFst N = 𝟙 _ :=
  HodgeStructCat.hom_ext rfl

/-- The splitting isomorphism of `Semisimple.lean`, retyped at the bundled
object `X` itself (the original target `of X.carrier X.str` is only
eta-definitionally equal to `X`, which rewrite-matching does not see). -/
def Polarization.splitIso' {X : HodgeStructCat.{u} n} (P : Polarization X.str)
    (N : SubHodge X.str) : P.splitObj N ≅ X :=
  P.splitIso N

/-- Through the splitting isomorphism, the first inclusion is the inclusion
of the sub-Hodge-structure. -/
theorem Polarization.splitInl_comp_splitIso_hom {X : HodgeStructCat.{u} n}
    (P : Polarization X.str) (N : SubHodge X.str) :
    N.inclHom = P.splitInl N ≫ (P.splitIso' N).hom := by
  refine HodgeStructCat.hom_ext (LinearMap.ext fun x => ?_)
  show N.toSubmodule.subtype x
      = N.toSubmodule.subtype x + (P.orthoComplement N).toSubmodule.subtype 0
  rw [map_zero, add_zero]

/-- **Every monomorphism into a polarized object splits**: the retraction is
projection onto the image along its polarization-orthogonal complement. -/
theorem Polarization.isSplitMono_of_mono {X Y : HodgeStructCat.{u} n}
    (P : Polarization X.str) (f : Y ⟶ X) [Mono f] : IsSplitMono f := by
  have hinj : Function.Injective f.toLinearMap :=
    HodgeStructCat.mono_toLinearMap_injective f
  refine IsSplitMono.mk'
    ⟨(P.splitIso' (SubHodge.ofImage f)).inv ≫ P.splitFst (SubHodge.ofImage f)
        ≫ (HodgeStructCat.isoOfBijective (HodgeStructCat.imageCorestrict f)
            (HodgeStructCat.imageCorestrict_bijective f hinj)).inv, ?_⟩
  have key : f ≫ (P.splitIso' (SubHodge.ofImage f)).inv
      = HodgeStructCat.imageCorestrict f ≫ P.splitInl (SubHodge.ofImage f) := by
    rw [Iso.comp_inv_eq, Category.assoc, ← P.splitInl_comp_splitIso_hom]
    exact (HodgeStructCat.imageCorestrict_comp_inclHom f).symm
  calc f ≫ (P.splitIso' (SubHodge.ofImage f)).inv
          ≫ P.splitFst (SubHodge.ofImage f)
          ≫ (HodgeStructCat.isoOfBijective (HodgeStructCat.imageCorestrict f)
              (HodgeStructCat.imageCorestrict_bijective f hinj)).inv
      = (f ≫ (P.splitIso' (SubHodge.ofImage f)).inv)
          ≫ P.splitFst (SubHodge.ofImage f)
          ≫ (HodgeStructCat.isoOfBijective (HodgeStructCat.imageCorestrict f)
              (HodgeStructCat.imageCorestrict_bijective f hinj)).inv :=
        (Category.assoc _ _ _).symm
    _ = (HodgeStructCat.imageCorestrict f ≫ P.splitInl (SubHodge.ofImage f))
          ≫ P.splitFst (SubHodge.ofImage f)
          ≫ (HodgeStructCat.isoOfBijective (HodgeStructCat.imageCorestrict f)
              (HodgeStructCat.imageCorestrict_bijective f hinj)).inv := by
        rw [key]
    _ = HodgeStructCat.imageCorestrict f
          ≫ (P.splitInl (SubHodge.ofImage f) ≫ P.splitFst (SubHodge.ofImage f))
          ≫ (HodgeStructCat.isoOfBijective (HodgeStructCat.imageCorestrict f)
              (HodgeStructCat.imageCorestrict_bijective f hinj)).inv := by
        simp only [Category.assoc]
    _ = HodgeStructCat.imageCorestrict f
          ≫ (HodgeStructCat.isoOfBijective (HodgeStructCat.imageCorestrict f)
              (HodgeStructCat.imageCorestrict_bijective f hinj)).inv := by
        rw [Polarization.splitInl_comp_splitFst, Category.id_comp]
    _ = 𝟙 Y :=
        (HodgeStructCat.isoOfBijective (HodgeStructCat.imageCorestrict f)
          (HodgeStructCat.imageCorestrict_bijective f hinj)).hom_inv_id

/-- **Every polarized object of `HodgeStructCat n` is a semisimple object**
(in the mono-splitting sense of the proposed class). The quantifier is over
polarized objects only — no category-level claim. -/
theorem Polarization.isSemisimpleObject {X : HodgeStructCat.{u} n}
    (P : Polarization X.str) : IsSemisimpleObject X where
  isSplitMono_of_mono f := P.isSplitMono_of_mono f

/-- An object of `HodgeStructCat n` is *polarizable* if its Hodge structure
admits a polarization. -/
def HodgeStructCat.Polarizable (X : HodgeStructCat.{u} n) : Prop :=
  Nonempty (Polarization X.str)

/-- Every polarizable object of `HodgeStructCat n` is a semisimple object. -/
theorem HodgeStructCat.isSemisimpleObject_of_polarizable
    {X : HodgeStructCat.{u} n} (h : X.Polarizable) : IsSemisimpleObject X :=
  h.elim fun P => P.isSemisimpleObject

end SplitMonoTheorem

/-! ## Simple objects from trivial sub-Hodge-structure lattices -/

section SimpleCriterion

variable {n : ℤ}

/-- An object of `HodgeStructCat n` whose only sub-Hodge-structures are `⊥`
and `⊤` (and whose carrier is nonzero) is a simple object of the category. -/
theorem HodgeStructCat.simple_of_subHodge_trivial {X : HodgeStructCat.{u} n}
    (hnt : Nontrivial X.carrier)
    (htriv : ∀ N : SubHodge X.str, N.toSubmodule = ⊥ ∨ N.toSubmodule = ⊤) :
    Simple X := by
  constructor
  intro Y f hm
  constructor
  · intro hiso h0
    subst h0
    have h1 : CategoryTheory.inv (0 : Y ⟶ X) ≫ (0 : Y ⟶ X) = 𝟙 X :=
      IsIso.inv_hom_id _
    rw [comp_zero] at h1
    have h2 : (𝟙 X : X ⟶ X).toLinearMap = 0 := by rw [← h1]; rfl
    obtain ⟨x, y, hxy⟩ := hnt
    apply hxy
    have hx : x = 0 := by simpa using LinearMap.congr_fun h2 x
    have hy : y = 0 := by simpa using LinearMap.congr_fun h2 y
    rw [hx, hy]
  · intro hne
    have hinj : Function.Injective f.toLinearMap :=
      mono_toLinearMap_injective f
    rcases htriv (SubHodge.ofImage f) with hbot | htop
    · exfalso
      apply hne
      apply hom_ext
      have h0 : LinearMap.range f.toLinearMap = ⊥ := hbot
      rw [LinearMap.range_eq_bot] at h0
      rw [h0]
      rfl
    · refine isIso_of_bijective f ⟨hinj, ?_⟩
      have h1 : LinearMap.range f.toLinearMap = ⊤ := htop
      rw [LinearMap.range_eq_top] at h1
      exact h1

end SimpleCriterion

/-! ## Every nonzero polarized object has a simple sub-Hodge-structure

A nonzero sub-Hodge-structure of minimal `finrank` induces a simple object:
a proper nonzero sub-Hodge-structure of the induced structure would push
forward (via `SubHodge.ofImage` of the composed inclusions — no new
projection-stability argument needed) to a nonzero sub-Hodge-structure of
strictly smaller `finrank`. -/

section SimpleSub

variable {n : ℤ}

/-- The full submodule as a sub-Hodge-structure. -/
def SubHodge.top {V : Type*} [AddCommGroup V] [Module ℚ V]
    [Module.Finite ℚ V] (h : QHodgeStructure n V) : SubHodge h where
  toSubmodule := ⊤
  proj_stable pq x hx := by
    rw [Submodule.baseChange_top]
    exact Submodule.mem_top

@[simp] theorem SubHodge.top_toSubmodule {V : Type*} [AddCommGroup V]
    [Module ℚ V] [Module.Finite ℚ V] (h : QHodgeStructure n V) :
    (SubHodge.top h).toSubmodule = ⊤ := rfl

/-- **Existence of a simple sub-Hodge-structure**: every object of
`HodgeStructCat n` with nonzero carrier contains a nonzero
sub-Hodge-structure whose induced object is simple. (No polarization is
needed for existence — a nonzero sub-Hodge-structure of minimal `finrank`
works; the polarization enters only when complementing.) -/
theorem HodgeStructCat.exists_simple_sub {X : HodgeStructCat.{u} n}
    (hnt : Nontrivial X.carrier) :
    ∃ N : SubHodge X.str, N.toSubmodule ≠ ⊥ ∧
      Simple (HodgeStructCat.of ↥N.toSubmodule (X.str.sub N)) := by
  classical
  have hex : ∃ d : ℕ, ∃ N : SubHodge X.str, N.toSubmodule ≠ ⊥
      ∧ Module.finrank ℚ ↥N.toSubmodule = d := by
    refine ⟨_, SubHodge.top X.str, ?_, rfl⟩
    intro hbot
    obtain ⟨x, y, hxy⟩ := hnt
    have hx := (Submodule.eq_bot_iff _).mp hbot x Submodule.mem_top
    have hy := (Submodule.eq_bot_iff _).mp hbot y Submodule.mem_top
    exact hxy (hx.trans hy.symm)
  obtain ⟨N, hNne, hNrank⟩ := Nat.find_spec hex
  refine ⟨N, hNne, HodgeStructCat.simple_of_subHodge_trivial
    (Submodule.nontrivial_iff_ne_bot.mpr hNne) ?_⟩
  intro M
  by_cases hMbot : M.toSubmodule = ⊥
  · exact Or.inl hMbot
  refine Or.inr ?_
  by_contra hMtop
  -- push `M` forward to a sub-Hodge-structure of `X.str`
  have hinj : Function.Injective (N.incl.comp M.incl).toLinearMap := by
    rw [HodgeHom.comp_toLinearMap, LinearMap.coe_comp]
    exact (Submodule.injective_subtype _).comp (Submodule.injective_subtype _)
  have hne' : (SubHodge.ofImage (N.incl.comp M.incl)).toSubmodule ≠ ⊥ := by
    intro hbot'
    apply hMbot
    have h0 : (N.incl.comp M.incl).toLinearMap = 0 :=
      LinearMap.range_eq_bot.mp hbot'
    rw [Submodule.eq_bot_iff]
    intro m hm
    have hval := LinearMap.congr_fun h0 ⟨m, hm⟩
    have hcoe : N.toSubmodule.subtype m = 0 := hval
    exact Subtype.ext hcoe
  have hle : Nat.find hex
      ≤ Module.finrank ℚ ↥(SubHodge.ofImage (N.incl.comp M.incl)).toSubmodule :=
    Nat.find_min' hex ⟨SubHodge.ofImage (N.incl.comp M.incl), hne', rfl⟩
  have heq : Module.finrank ℚ
        ↥(SubHodge.ofImage (N.incl.comp M.incl)).toSubmodule
      = Module.finrank ℚ ↥M.toSubmodule :=
    LinearMap.finrank_range_of_inj hinj
  have hlt : Module.finrank ℚ ↥M.toSubmodule
      < Module.finrank ℚ ↥N.toSubmodule :=
    Submodule.finrank_lt hMtop
  rw [heq] at hle
  rw [hNrank] at hlt
  exact absurd (lt_of_le_of_lt hle hlt) (lt_irrefl _)

end SimpleSub

/-! ## Generic biproduct glue (verified absent from the pinned Mathlib)

Two upstream candidates: the biproduct over an empty index is a zero object,
and a biproduct over a sum type is the binary biproduct of the two
biproducts. The sum-type family is `Sum.elim`, which computes definitionally
on constructors (`Fin.append` does not — reindex once with
`biproduct.whiskerEquiv` instead). -/

section BiproductGlue

/-- The biproduct over an empty index type is a zero object. -/
theorem _root_.CategoryTheory.Limits.isZero_biproduct_of_isEmpty
    {C : Type u} [Category.{v} C] [HasZeroMorphisms C] {ι : Type*}
    [IsEmpty ι] (S : ι → C) [HasBiproduct S] : IsZero (⨁ S) := by
  constructor
  · intro Y
    refine ⟨⟨0⟩, fun g => ?_⟩
    exact biproduct.hom_ext' _ _ fun j => isEmptyElim j
  · intro Y
    refine ⟨⟨0⟩, fun g => ?_⟩
    exact biproduct.hom_ext _ _ fun j => isEmptyElim j

/-- A biproduct over a sum type is the binary biproduct of the biproducts of
the two restrictions. (Stated over one family `S : ι₁ ⊕ ι₂ → C` with
beta-reducible restrictions `fun i => S (Sum.inl i)` — a `Sum.elim`-shaped
statement mixes definitionally-but-not-reducibly equal component families
into every rewrite motive. Index types live in `Type 0`: the pin's
preadditive biproduct calculus — `biproduct.lift_desc`, `biproduct.total` —
is `Type`-indexed.) -/
def _root_.CategoryTheory.Limits.biproductSumIso
    {C : Type u} [Category.{v} C] [Preadditive C] {ι₁ ι₂ : Type}
    [Fintype ι₁] [Fintype ι₂] (S : ι₁ ⊕ ι₂ → C) [HasBiproduct S]
    [HasBiproduct fun i => S (Sum.inl i)] [HasBiproduct fun i => S (Sum.inr i)]
    [HasBinaryBiproduct (⨁ fun i => S (Sum.inl i)) (⨁ fun i => S (Sum.inr i))] :
    (⨁ S) ≅ (⨁ fun i => S (Sum.inl i)) ⊞ (⨁ fun i => S (Sum.inr i)) where
  hom := biprod.lift
    (biproduct.lift fun i => biproduct.π S (Sum.inl i))
    (biproduct.lift fun i => biproduct.π S (Sum.inr i))
  inv := biprod.desc
    (biproduct.desc fun i => biproduct.ι S (Sum.inl i))
    (biproduct.desc fun i => biproduct.ι S (Sum.inr i))
  hom_inv_id := by
    rw [biprod.lift_desc, biproduct.lift_desc, biproduct.lift_desc,
      ← Fintype.sum_sum_type (f := fun j => biproduct.π S j ≫ biproduct.ι S j)]
    exact biproduct.total
  inv_hom_id := by
    classical
    refine biprod.hom_ext' _ _ ?_ ?_ <;>
      rw [← Category.assoc, Category.comp_id] <;>
      refine biprod.hom_ext _ _ ?_ ?_
    · rw [biprod.inl_desc, Category.assoc, biprod.lift_fst, biprod.inl_fst]
      refine biproduct.hom_ext' _ _ fun j => ?_
      rw [← Category.assoc, biproduct.ι_desc, Category.comp_id]
      refine biproduct.hom_ext _ _ fun j' => ?_
      rw [Category.assoc, biproduct.lift_π]
      by_cases h : j = j'
      · subst h
        rw [biproduct.ι_π_self, biproduct.ι_π_self]
      · rw [biproduct.ι_π_ne _ (fun hc => h (Sum.inl_injective hc)),
          biproduct.ι_π_ne _ h]
    · rw [biprod.inl_desc, Category.assoc, biprod.lift_snd, biprod.inl_snd]
      refine biproduct.hom_ext' _ _ fun j => ?_
      rw [← Category.assoc, biproduct.ι_desc, comp_zero]
      refine biproduct.hom_ext _ _ fun j' => ?_
      rw [Category.assoc, biproduct.lift_π, zero_comp,
        biproduct.ι_π_ne _ Sum.inl_ne_inr]
    · rw [biprod.inr_desc, Category.assoc, biprod.lift_fst, biprod.inr_fst]
      refine biproduct.hom_ext' _ _ fun j => ?_
      rw [← Category.assoc, biproduct.ι_desc, comp_zero]
      refine biproduct.hom_ext _ _ fun j' => ?_
      rw [Category.assoc, biproduct.lift_π, zero_comp,
        biproduct.ι_π_ne _ Sum.inr_ne_inl]
    · rw [biprod.inr_desc, Category.assoc, biprod.lift_snd, biprod.inr_snd]
      refine biproduct.hom_ext' _ _ fun j => ?_
      rw [← Category.assoc, biproduct.ι_desc, Category.comp_id]
      refine biproduct.hom_ext _ _ fun j' => ?_
      rw [Category.assoc, biproduct.lift_π]
      by_cases h : j = j'
      · subst h
        rw [biproduct.ι_π_self, biproduct.ι_π_self]
      · rw [biproduct.ι_π_ne _ (fun hc => h (Sum.inr_injective hc)),
          biproduct.ι_π_ne _ h]

end BiproductGlue

/-! ### The concrete direct sum is the categorical binary biproduct -/

section ProdBiprod

variable {n : ℤ}

/-- `HodgeStructCat n` has all finite biproducts. (In the pinned Mathlib this
does not follow from `Abelian` by instance search — the bridge
`HasFiniteBiproducts.of_hasFiniteProducts` is only a local instance there.) -/
instance HodgeStructCat.hasFiniteBiproducts :
    HasFiniteBiproducts (HodgeStructCat.{u} n) :=
  HasFiniteBiproducts.of_hasFiniteProducts

/-- The zero object criterion for `HodgeStructCat n`: a subsingleton carrier
makes the object a zero object. -/
theorem HodgeStructCat.isZero_of_subsingleton {X : HodgeStructCat.{u} n}
    (h : Subsingleton X.carrier) : IsZero X := by
  constructor
  · intro Y
    refine ⟨⟨0⟩, fun f => ?_⟩
    apply hom_ext
    refine LinearMap.ext fun x => ?_
    rw [Subsingleton.elim x 0]
    simp
  · intro Y
    refine ⟨⟨0⟩, fun f => ?_⟩
    apply hom_ext
    exact LinearMap.ext fun x => Subsingleton.elim _ _

/-- The concrete direct sum `X.str.prod Y.str` of `Additive.lean` is
isomorphic to the categorical binary biproduct `X ⊞ Y`. -/
def HodgeStructCat.prodIsoBiprod (X Y : HodgeStructCat.{u} n) :
    HodgeStructCat.of (X.carrier × Y.carrier) (X.str.prod Y.str) ≅ X ⊞ Y :=
  biprod.uniqueUpToIso X Y (isBinaryBilimitOfTotal (binaryBicone X Y)
    (X.str.inlHom_fstHom_add_inrHom_sndHom Y.str))

end ProdBiprod

/-! ## Decomposition of a polarized object into simple objects -/

section Decomposition

variable {n : ℤ}

/-- Strong-induction workhorse for the decomposition theorem, on
`Module.finrank ℚ X.carrier`. -/
theorem Polarization.exists_simple_biproduct_decomposition_of_finrank
    (d : ℕ) :
    ∀ (X : HodgeStructCat.{u} n) (_ : Polarization X.str),
      Module.finrank ℚ X.carrier = d →
      ∃ (k : ℕ) (S : Fin k → HodgeStructCat.{u} n),
        (∀ i, Simple (S i)) ∧ Nonempty ((⨁ S) ≅ X) := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro X P hd
    by_cases hnt : Nontrivial X.carrier
    · by_cases hex : ∃ N : SubHodge X.str,
          N.toSubmodule ≠ ⊥ ∧ N.toSubmodule ≠ ⊤
      · -- proper nonzero sub-Hodge-structure: split and recurse
        obtain ⟨N, hNbot, hNtop⟩ := hex
        have hcompl := P.isCompl_orthogonal N
        have hOtop : (P.orthoComplement N).toSubmodule ≠ ⊤ := by
          rw [Polarization.orthoComplement_toSubmodule]
          intro htop
          have hdisj := hcompl.disjoint
          rw [htop] at hdisj
          exact hNbot (disjoint_top.mp hdisj)
        have hdA : Module.finrank ℚ ↥N.toSubmodule < d := by
          rw [← hd]
          exact Submodule.finrank_lt hNtop
        have hdB : Module.finrank ℚ ↥(P.orthoComplement N).toSubmodule < d := by
          rw [← hd]
          exact Submodule.finrank_lt hOtop
        obtain ⟨k₁, S₁, hS₁, ⟨e₁⟩⟩ := ih _ hdA
          (HodgeStructCat.of ↥N.toSubmodule (X.str.sub N)) (P.restrict N) rfl
        obtain ⟨k₂, S₂, hS₂, ⟨e₂⟩⟩ := ih _ hdB
          (HodgeStructCat.of ↥(P.orthoComplement N).toSubmodule
            (X.str.sub (P.orthoComplement N)))
          (P.restrictOrtho N) rfl
        refine ⟨k₁ + k₂, Sum.elim S₁ S₂ ∘ ⇑finSumFinEquiv.symm, ?_, ⟨?_⟩⟩
        · intro i
          rcases hcase : finSumFinEquiv.symm i with j | j
          · show Simple (Sum.elim S₁ S₂ (finSumFinEquiv.symm i))
            rw [hcase]
            exact hS₁ j
          · show Simple (Sum.elim S₁ S₂ (finSumFinEquiv.symm i))
            rw [hcase]
            exact hS₂ j
        · exact (biproduct.whiskerEquiv finSumFinEquiv.symm
              fun _ => Iso.refl _)
            ≪≫ CategoryTheory.Limits.biproductSumIso (Sum.elim S₁ S₂)
            ≪≫ biprod.mapIso
              (biproduct.whiskerEquiv (Equiv.refl _) fun _ => Iso.refl _)
              (biproduct.whiskerEquiv (Equiv.refl _) fun _ => Iso.refl _)
            ≪≫ biprod.mapIso e₁ e₂
            ≪≫ (HodgeStructCat.prodIsoBiprod
                  (HodgeStructCat.of ↥N.toSubmodule (X.str.sub N))
                  (HodgeStructCat.of ↥(P.orthoComplement N).toSubmodule
                    (X.str.sub (P.orthoComplement N)))).symm
            ≪≫ P.splitIso' N
      · -- no proper nonzero sub-Hodge-structure: `X` itself is simple
        have htriv : ∀ N : SubHodge X.str,
            N.toSubmodule = ⊥ ∨ N.toSubmodule = ⊤ := by
          intro N
          by_cases hb : N.toSubmodule = ⊥
          · exact Or.inl hb
          · exact Or.inr (by_contra fun ht => hex ⟨N, hb, ht⟩)
        have hsimple : Simple X :=
          HodgeStructCat.simple_of_subHodge_trivial hnt htriv
        exact ⟨1, fun _ => X, fun _ => hsimple,
          ⟨biproductUniqueIso (fun _ : Fin 1 => X)⟩⟩
    · -- zero carrier: the empty biproduct
      refine ⟨0, Fin.elim0, fun i => i.elim0, ⟨?_⟩⟩
      exact (CategoryTheory.Limits.isZero_biproduct_of_isEmpty _).iso
        (HodgeStructCat.isZero_of_subsingleton
          (not_nontrivial_iff_subsingleton.mp hnt))

/-- **Decomposition into simples**: every polarized object of
`HodgeStructCat n` is isomorphic to a finite biproduct of simple objects.
(The quantifier is over polarized objects; no category-level semisimplicity
is claimed.) -/
theorem Polarization.exists_simple_biproduct_decomposition
    {X : HodgeStructCat.{u} n} (P : Polarization X.str) :
    ∃ (k : ℕ) (S : Fin k → HodgeStructCat.{u} n),
      (∀ i, Simple (S i)) ∧ Nonempty ((⨁ S) ≅ X) :=
  Polarization.exists_simple_biproduct_decomposition_of_finrank
    (Module.finrank ℚ X.carrier) X P rfl

end Decomposition

/-! ## Smoke tests: the worked polarized examples are semisimple objects -/

section Smoke

example : IsSemisimpleObject (HodgeStructCat.of ℚ (tate 0)) :=
  (tatePolarization 0).isSemisimpleObject

example : IsSemisimpleObject (HodgeStructCat.of V2 weightOne) :=
  weightOnePolarization.isSemisimpleObject

example : HodgeStructCat.Polarizable
    (HodgeStructCat.of (V2 × V2) (weightOne.prod weightOne)) :=
  ⟨weightOnePolarization.prod weightOnePolarization⟩

end Smoke

end HodgePilot
