import HodgePilot.Symmetric
import HodgePilot.GradedFin
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.CategoryTheory.Monoidal.Rigid.Braided

/-! # A neutral Tannakian category class, instantiated at weight `0`

Mathlib (pinned) has **no Tannakian-category class**: the only Tannaka-related
material is Tannaka duality for finite groups
(`Mathlib.RepresentationTheory.Tannaka`) and Tannaka reconstruction for modules
(`Mathlib.Algebra.Category.ModuleCat.Tannaka`); neither defines the *notion*.
This file proposes such a class in Mathlib house style — modelled on the Galois
category pair `PreGaloisCategory`/`FiberFunctor` of
`Mathlib.CategoryTheory.Galois.Basic` — and instantiates it at
`HodgeStructCat 0`, the category of pure rational Hodge structures of weight
`0`. Design rationale and the survey of the existing Mathlib class landscape
are in the accompanying memo (`tannakian_class_design_memo.md`).

**The proposed classes** (upstream proposal; final home would be the
`CategoryTheory` namespace):

* `FiberFunctor F` — for `F : C ⥤ ModuleCat k` with `C` a `k`-linear braided
  monoidal category: `F` is faithful, additive, `k`-linear, exact (preserves
  finite limits and colimits) and braided monoidal. All fields are instances
  with `infer_instance` defaults, following
  `CategoryTheory.PreGaloisCategory.FiberFunctor`.
* `NeutralTannakianCategory k C` — a `Prop`-valued class over a field `k`,
  taking the established Mathlib vocabulary as instance *parameters*
  (`Abelian`, `Linear k`, `MonoidalCategory`, `SymmetricCategory`,
  `MonoidalPreadditive`, `MonoidalLinear k`, `RigidCategory`) and adding the
  two conditions Mathlib has no vocabulary for: `End (𝟙_ C) = k` (as
  bijectivity of the algebra map, Deligne–Milne Def. 2.19) and the existence
  of a fiber functor (as `∃ F, Nonempty (FiberFunctor F)`, following
  `GaloisCategory`).

**The instantiation at weight `0`** — every ingredient is a bundled instance
on `HodgeStructCat.{0} 0` in this file or its imports:

* `HodgeHom.instModule` / `HodgeStructCat.linear` — the `ℚ`-module structure
  on Hodge morphisms and the bundled `CategoryTheory.Linear ℚ` instance, at
  every weight and universe; `toModuleCat_linear` makes the forgetful functor
  `ℚ`-linear;
* `HodgeStructCat.monoidalPreadditive` / `monoidalLinear` — the tensor product
  of weight-0 Hodge structures is `ℚ`-bilinear;
* `HodgeStructCat.bijective_algebraMap_end_unit` / `endUnitAlgEquiv` — the
  endomorphisms of the unit object `ℚ(0)` are exactly the scalars `ℚ`;
* `HodgeStructCat.dualObj`/`dualEval`/`dualCoeval`/`exactPairing`/
  `rigidCategory` — at weight `0` the dual of `Dual.lean` stays at weight `0`
  (`-0 = 0`), so evaluation and coevaluation of `Rigidity.lean` make every
  object dualizable: a bundled `RigidCategory (HodgeStructCat 0)` instance;
* `HodgeStructCat.instFiberFunctor` — the weight-0 fiber functor of
  `Symmetric.lean` satisfies the proposed `FiberFunctor` class (all fields by
  `infer_instance`);
* `HodgeStructCat.neutralTannakian` — the resulting instance of the proposed
  class at `HodgeStructCat.{0} 0`.

**Design notes.**

* Everything already expressible as an independent Mathlib class enters the
  proposed class as a *parameter*, never a field — the `RigidCategory` /
  `SymmetricCategory` precedent. Only the genuinely new content (End of the
  unit, existence of a fiber functor) appears as fields, keeping the class a
  `Prop` exactly as `GaloisCategory` is.
* The fiber functor lands in `ModuleCat k` rather than a finite-dimensional
  subcategory: rigidity of `C` forces every image object to be dualizable,
  hence finite-dimensional, so nothing is lost — and `ModuleCat k` is where
  Mathlib's monoidal/linear instances live. The memo discusses the
  `FGModuleCat k` alternative.
* The weight-0 rigidity data is the cast-free recipe of `Graded.lean`
  restricted to the fixed-weight category: `weightCast` stacks collapse
  definitionally, so evaluation/coevaluation are structure literals reusing
  the `maps_pieces` proofs of `Rigidity.lean` verbatim, and the two triangle
  identities are Mathlib's `contractLeft_assoc_coevaluation`(`'`). -/

open scoped TensorProduct

open CategoryTheory MonoidalCategory Limits

noncomputable section

namespace HodgePilot

/-! ## The proposed classes -/

section TannakianClass

universe v u w

/-- **Proposed for Mathlib** (final home: the `CategoryTheory` namespace).

A **fiber functor** on a `k`-linear braided monoidal category `C`, in the
sense of Tannakian formalism: a functor to `k`-modules that is faithful,
additive, `k`-linear, exact and (braided) monoidal. Fields default by
instance search, following `CategoryTheory.PreGaloisCategory.FiberFunctor`.

Stated over any field `k` with target `ModuleCat.{w} k` at the universe of
`k` itself (where Mathlib's monoidal structure on `ModuleCat` lives); on a
rigid source every image object is dualizable, hence a finite-dimensional
`k`-vector space. -/
class FiberFunctor {k : Type w} [Field k] {C : Type u} [Category.{v} C]
    [Preadditive C] [CategoryTheory.Linear k C] [MonoidalCategory C]
    [BraidedCategory C] (F : C ⥤ ModuleCat.{w} k) where
  /-- A fiber functor is braided monoidal (hence in particular monoidal). -/
  braided : F.Braided := by infer_instance
  /-- A fiber functor is faithful. -/
  faithful : F.Faithful := by infer_instance
  /-- A fiber functor is additive. -/
  additive : F.Additive := by infer_instance
  /-- A fiber functor is `k`-linear. -/
  linear : F.Linear k := by infer_instance
  /-- A fiber functor is left exact: it preserves finite limits. -/
  preservesFiniteLimits : PreservesFiniteLimits F := by infer_instance
  /-- A fiber functor is right exact: it preserves finite colimits. -/
  preservesFiniteColimits : PreservesFiniteColimits F := by infer_instance

attribute [instance_reducible, instance] FiberFunctor.braided

attribute [instance] FiberFunctor.faithful FiberFunctor.additive
  FiberFunctor.linear FiberFunctor.preservesFiniteLimits
  FiberFunctor.preservesFiniteColimits

/-- **Proposed for Mathlib** (final home: the `CategoryTheory` namespace).

A **neutral Tannakian category** over a field `k` (Deligne–Milne,
*Tannakian Categories*, Def. 2.19): a rigid abelian `k`-linear symmetric
monoidal category, with `k`-bilinear tensor product, in which the
endomorphisms of the unit object are exactly the scalars `k`, admitting a
fiber functor to `k`-modules.

All previously-existing category-theoretic structure enters as instance
parameters (the `RigidCategory`/`SymmetricCategory` convention); the class
itself is a `Prop` packaging only the two conditions Mathlib has no
vocabulary for, with the fiber functor existential following
`CategoryTheory.GaloisCategory`. To work with a *chosen* fiber functor, use
`[NeutralTannakianCategory k C] (F : C ⥤ ModuleCat k) [FiberFunctor F]`. -/
class NeutralTannakianCategory (k : Type w) [Field k] (C : Type u)
    [Category.{v} C] [Abelian C] [CategoryTheory.Linear k C]
    [MonoidalCategory C] [SymmetricCategory C] [MonoidalPreadditive C]
    [MonoidalLinear k C] [RigidCategory C] : Prop where
  /-- The endomorphism algebra of the unit object is exactly `k`: the
  structural algebra map `k →+* End (𝟙_ C)` is bijective. -/
  bijective_algebraMap_end_unit :
    Function.Bijective (algebraMap k (End (𝟙_ C)))
  /-- There exists a fiber functor to `k`-modules. -/
  hasFiberFunctor : ∃ F : C ⥤ ModuleCat.{w} k, Nonempty (FiberFunctor F)

end TannakianClass

/-! ## The `ℚ`-module structure on Hodge morphisms

Scalar multiples of a morphism of Hodge structures again respect the
`(p,q)`-decomposition (each piece is a submodule, hence closed under the
`ℚ`-action through `ℂ`), so `HodgeHom hV hW` is a `ℚ`-vector space and
`HodgeStructCat n` is a `ℚ`-linear category — at every weight and universe. -/

section HomModule

variable {n : ℤ} {V W : Type*}
  [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V]
  [AddCommGroup W] [Module ℚ W] [Module.Finite ℚ W]

namespace HodgeHom

variable {hV : QHodgeStructure n V} {hW : QHodgeStructure n W}

/-- Pointwise scalar multiplication of morphisms of Hodge structures: each
piece is a submodule, hence closed under the `ℚ`-action on the
complexification. -/
instance instSMul : SMul ℚ (HodgeHom hV hW) :=
  ⟨fun c f =>
    { toLinearMap := c • f.toLinearMap
      maps_pieces := fun pq => by
        rw [LinearMap.baseChange_smul]
        rintro - ⟨x, hx, rfl⟩
        exact Submodule.smul_of_tower_mem _ c
          (f.maps_pieces pq (Submodule.mem_map_of_mem hx)) }⟩

@[simp] theorem smul_toLinearMap (c : ℚ) (f : HodgeHom hV hW) :
    (c • f).toLinearMap = c • f.toLinearMap := rfl

/-- Morphisms of Hodge structures between two fixed weight-`n` structures form
a `ℚ`-vector space, by transport along the (injective, additive, smul-
preserving) map to the underlying linear maps. -/
instance instModule : Module ℚ (HodgeHom hV hW) :=
  Function.Injective.module ℚ
    { toFun := toLinearMap
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
    (fun _ _ h => ext h)
    (fun _ _ => rfl)

end HodgeHom

end HomModule

section LinearInstance

universe u

variable {n : ℤ}

namespace HodgeStructCat

/-- **The category of pure rational Hodge structures of weight `n` is
`ℚ`-linear**, at every weight and universe: hom-sets are `ℚ`-vector spaces and
composition is `ℚ`-bilinear. -/
instance linear : CategoryTheory.Linear ℚ (HodgeStructCat.{u} n) where
  homModule X Y := inferInstanceAs (Module ℚ (HodgeHom X.str Y.str))
  smul_comp _ _ _ c f g :=
    hodgeHom_ext (LinearMap.ext fun v =>
      g.toLinearMap.map_smul c (f.toLinearMap v))
  comp_smul _ _ _ _ _ _ := hodgeHom_ext (LinearMap.ext fun _ => rfl)

/-- **The forgetful functor is `ℚ`-linear**, at every weight and universe. -/
instance toModuleCat_linear :
    (toModuleCat : HodgeStructCat.{u} n ⥤ ModuleCat.{u} ℚ).Linear ℚ where
  map_smul := fun {_ _} _ _ => ModuleCat.hom_ext rfl

end HodgeStructCat

end LinearInstance

/-! ## `ℚ`-bilinearity of the tensor product at weight `0`

The whiskerings of the weight-0 monoidal structure are tensor products with
identity maps, so additivity and `ℚ`-linearity in each variable reduce, after
`hodgeHom_ext`, to the bilinearity of `⊗ₜ` on elementary tensors. -/

section MonoidalLinearInstance

namespace HodgeStructCat

/-- **The tensor product of weight-0 Hodge structures is additive in each
variable** (bundled `MonoidalPreadditive` instance). -/
instance monoidalPreadditive : MonoidalPreadditive (HodgeStructCat.{0} 0) where
  whiskerLeft_zero := by
    intro X Y Z
    apply hodgeHom_ext
    exact TensorProduct.ext' fun v _ => TensorProduct.tmul_zero _ v
  zero_whiskerRight := by
    intro X Y Z
    apply hodgeHom_ext
    exact TensorProduct.ext' fun _ w => TensorProduct.zero_tmul _ w
  whiskerLeft_add := by
    intro X Y Z f g
    apply hodgeHom_ext
    exact TensorProduct.ext' fun v w =>
      TensorProduct.tmul_add v (f.toLinearMap w) (g.toLinearMap w)
  add_whiskerRight := by
    intro X Y Z f g
    apply hodgeHom_ext
    exact TensorProduct.ext' fun v w =>
      TensorProduct.add_tmul (f.toLinearMap v) (g.toLinearMap v) w

/-- **The tensor product of weight-0 Hodge structures is `ℚ`-linear in each
variable** (bundled `MonoidalLinear` instance). -/
instance monoidalLinear : MonoidalLinear ℚ (HodgeStructCat.{0} 0) where
  whiskerLeft_smul := by
    intro X Y Z c f
    apply hodgeHom_ext
    exact TensorProduct.ext' fun v w =>
      TensorProduct.tmul_smul c v (f.toLinearMap w)
  smul_whiskerRight := by
    intro c Y Z f X
    apply hodgeHom_ext
    exact TensorProduct.ext' fun v w =>
      (TensorProduct.smul_tmul' c (f.toLinearMap v) w).symm

end HodgeStructCat

end MonoidalLinearInstance

/-! ## The endomorphisms of the unit object are the scalars

The unit of the weight-0 monoidal structure is `ℚ(0)`, with carrier `ℚ`; a
`ℚ`-linear endomorphism of `ℚ` is multiplication by its value at `1`, and
every scalar multiple of the identity respects the Hodge decomposition. So
`algebraMap ℚ (End (𝟙_ (HodgeStructCat 0)))` is bijective. -/

section EndUnit

namespace HodgeStructCat

/-- The scalar attached to an endomorphism of the unit object: the value of
its underlying linear map `ℚ →ₗ[ℚ] ℚ` at `1`. This definition crosses the
`ℚ`-versus-`(𝟙_ _).carrier` boundary once, with both Hodge structures pinned
to `hodgeUnit` by exact typing; downstream reasoning is then plain `ℚ`-linear
algebra. -/
def endUnitScalar (f : End (𝟙_ (HodgeStructCat.{0} 0))) : ℚ :=
  HodgeHom.toLinearMap (hV := hodgeUnit) (hW := hodgeUnit) f (1 : ℚ)

/-- The algebra map followed by `endUnitScalar` is the identity of `ℚ`. -/
@[simp] theorem endUnitScalar_algebraMap (c : ℚ) :
    endUnitScalar (algebraMap ℚ (End (𝟙_ (HodgeStructCat.{0} 0))) c) = c := by
  rw [Algebra.algebraMap_eq_smul_one]
  exact (smul_eq_mul c 1).trans (mul_one c)

/-- **The endomorphism algebra of the unit object `ℚ(0)` is exactly `ℚ`**: the
structural algebra map `ℚ →+* End (𝟙_ (HodgeStructCat 0))` is bijective. -/
theorem bijective_algebraMap_end_unit :
    Function.Bijective (algebraMap ℚ (End (𝟙_ (HodgeStructCat.{0} 0)))) := by
  constructor
  · intro c d h
    rw [← endUnitScalar_algebraMap c, ← endUnitScalar_algebraMap d, h]
  · intro f
    refine ⟨endUnitScalar f, ?_⟩
    rw [Algebra.algebraMap_eq_smul_one]
    apply hodgeHom_ext (hV := hodgeUnit) (hW := hodgeUnit)
    refine LinearMap.ext_ring ?_
    exact (smul_eq_mul (endUnitScalar f) 1).trans (mul_one (endUnitScalar f))

/-- **`End (𝟙_ (HodgeStructCat 0)) ≃ₐ[ℚ] ℚ`**, packaged: the algebra
isomorphism between `ℚ` and the endomorphisms of the unit object. -/
noncomputable def endUnitAlgEquiv :
    ℚ ≃ₐ[ℚ] End (𝟙_ (HodgeStructCat.{0} 0)) :=
  AlgEquiv.ofBijective (Algebra.ofId ℚ _) bijective_algebraMap_end_unit

end HodgeStructCat

end EndUnit

/-! ## Rigidity at weight `0`

At weight `0` the dual Hodge structure of `Dual.lean` (weight `-n`) stays at
weight `0`, so evaluation and coevaluation of `Rigidity.lean` are morphisms of
the weight-0 category, cast-free up to the definitional collapse of
`weightCast` stacks. The two triangle identities of `ExactPairing` are
Mathlib's `contractLeft_assoc_coevaluation`(`'`), exactly as for the graded
total category (`Graded.lean`); the braiding upgrades right rigidity to a full
`RigidCategory` instance. -/

section Rigid

namespace HodgeStructCat

/-- The dual object in the weight-0 category: the dual Hodge structure of
`Dual.lean` on the dual space, transported along `-0 = 0`. -/
noncomputable def dualObj (X : HodgeStructCat.{0} 0) : HodgeStructCat.{0} 0 :=
  of (Module.Dual ℚ X.carrier) (X.str.dual.weightCast neg_zero)

/-- **Evaluation** `X^* ⊗ X ⟶ ℚ(0)` in the weight-0 category: the contraction
of `Rigidity.lean`, whose `maps_pieces` proof transfers verbatim (the
`weightCast` stacks leave the pieces untouched). -/
noncomputable def dualEval (X : HodgeStructCat.{0} 0) :
    dualObj X ⊗ X ⟶ 𝟙_ (HodgeStructCat.{0} 0) where
  toLinearMap := contractLeft ℚ X.carrier
  maps_pieces := X.str.evalHom.maps_pieces

/-- **Coevaluation** `ℚ(0) ⟶ X ⊗ X^*` in the weight-0 category. -/
noncomputable def dualCoeval (X : HodgeStructCat.{0} 0) :
    𝟙_ (HodgeStructCat.{0} 0) ⟶ X ⊗ dualObj X where
  toLinearMap := coevaluation ℚ X.carrier
  maps_pieces := X.str.coevalHom.maps_pieces

/-- **Every weight-0 Hodge structure is paired exactly with its dual**:
evaluation and coevaluation satisfy the two triangle identities, which are
Mathlib's `contractLeft_assoc_coevaluation`(`'`). -/
noncomputable instance exactPairing (X : HodgeStructCat.{0} 0) :
    ExactPairing X (dualObj X) where
  coevaluation' := dualCoeval X
  evaluation' := dualEval X
  coevaluation_evaluation' := by
    apply hodgeHom_ext
    exact contractLeft_assoc_coevaluation ℚ X.carrier
  evaluation_coevaluation' := by
    apply hodgeHom_ext
    exact contractLeft_assoc_coevaluation' ℚ X.carrier

/-- Every weight-0 Hodge structure has a right dual. -/
noncomputable instance hasRightDual (X : HodgeStructCat.{0} 0) :
    HasRightDual X :=
  ⟨dualObj X⟩

/-- **The weight-0 category is right rigid.** -/
noncomputable instance rightRigidCategory :
    RightRigidCategory (HodgeStructCat.{0} 0) where

/-- **The category of pure rational Hodge structures of weight `0` is
rigid**: every object is dualizable, as a bundled Mathlib instance (left
duals from right duals through the braiding). -/
noncomputable instance rigidCategory : RigidCategory (HodgeStructCat.{0} 0) :=
  BraidedCategory.rigidCategoryOfRightRigidCategory

end HodgeStructCat

end Rigid

/-! ## The instance at weight `0` -/

section Instantiation

namespace HodgeStructCat

/-- **The weight-0 fiber functor satisfies the proposed `FiberFunctor`
class**: faithful, additive, `ℚ`-linear, exact and braided monoidal — every
field is found by instance search among the bundled instances of
`Symmetric.lean` and this file. -/
noncomputable instance instFiberFunctor : FiberFunctor fiberFunctor where

/-- **The category of pure rational Hodge structures of weight `0`, with its
abelian, `ℚ`-linear, rigid symmetric monoidal structure and its fiber functor
to `ℚ`-vector spaces, satisfies the proposed `NeutralTannakianCategory` class
over `ℚ`.** -/
instance neutralTannakian :
    NeutralTannakianCategory ℚ (HodgeStructCat.{0} 0) where
  bijective_algebraMap_end_unit := bijective_algebraMap_end_unit
  hasFiberFunctor := ⟨fiberFunctor, ⟨inferInstance⟩⟩

end HodgeStructCat

end Instantiation

/-! ## Towards the family category

`GradedFin.lean` / `GradedFinTensor.lean` make the category `HodgeFamily` of
finitely-supported weight families simultaneously abelian and symmetric
monoidal — the natural shape for the proposed class over *all* weights. Here
we contribute its `ℚ`-linear layer (hom-sets are products of the
componentwise hom-spaces); the remaining ingredients (monoidal bilinearity,
End of the unit, rigidity, monoidal fiber functor on the total space) are
scoped follow-ups — see the design memo for the precise gap list. -/

section FamilyLinear

universe u

namespace HodgeFamily

/-- **The category of finitely-supported weight families of pure rational
Hodge structures is `ℚ`-linear**, at every universe: hom-sets are products of
the componentwise hom-spaces, with componentwise action and bilinear
composition. -/
instance linear : CategoryTheory.Linear ℚ (HodgeFamily.{u}) where
  homModule X Y := inferInstanceAs
    (Module ℚ (∀ n : ℤ, (X.component n ⟶ Y.component n)))
  smul_comp _ _ _ c f g :=
    funext fun n => Linear.smul_comp _ _ _ c (f n) (g n)
  comp_smul _ _ _ f c g :=
    funext fun n => Linear.comp_smul _ _ _ (f n) c (g n)

/-- The weight-`n` evaluation functor is `ℚ`-linear. -/
instance eval_linear (n : ℤ) : (eval.{u} n).Linear ℚ where
  map_smul := fun _ _ => rfl

end HodgeFamily

end FamilyLinear

#check @FiberFunctor
#check @NeutralTannakianCategory
#check @HodgeHom.instModule
#check @HodgeStructCat.linear
#check @HodgeStructCat.toModuleCat_linear
#check @HodgeStructCat.monoidalPreadditive
#check @HodgeStructCat.monoidalLinear
#check @HodgeStructCat.bijective_algebraMap_end_unit
#check @HodgeStructCat.endUnitAlgEquiv
#check @HodgeStructCat.rigidCategory
#check @HodgeStructCat.instFiberFunctor
#check @HodgeStructCat.neutralTannakian
#check @HodgeFamily.linear
#check @HodgeFamily.eval_linear

end HodgePilot
