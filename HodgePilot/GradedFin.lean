import HodgePilot.AbelianInstance
import HodgePilot.Graded

/-! # Finitely-supported weight families of pure Hodge structures (design B)

This file implements design (B) of the graded design memo (§6): the category
`HodgeFamily` of finitely-supported assignments from the integers to bundled
weight-`n` pure rational Hodge structures. An object assigns to every
`n : ℤ` an object of `HodgeStructCat n`, with all but finitely many
components trivial (subsingleton carrier); a morphism is a family of
componentwise `HodgeHom`s — weight-diagonal *by definition*, so no cast
layer can reappear.

This is the shape that is simultaneously abelian and monoidal: unlike the
fixed-weight categories `HodgeStructCat n` (abelian but monoidal only via
weight bookkeeping) and the total category `HodgeStruct` of `Graded.lean`
(symmetric monoidal rigid but not additive), `HodgeFamily` supports both a
componentwise abelian structure (this file) and a convolution tensor
product (a follow-up module builds it on top of this file).

Main results:

* `HodgeFamily` / `HodgeFamily.category` — the bundled category, at every
  universe, with morphisms the componentwise Hodge morphisms;
* `HodgeFamily.preadditive`, `HodgeFamily.hasZeroObject`,
  `HodgeFamily.hasBinaryBiproducts` — the additive layer, componentwise
  from `Additive.lean`;
* `HodgeFamily.abelian : CategoryTheory.Abelian (HodgeFamily.{u})` — the
  bundled abelian instance, componentwise from `AbelianInstance.lean`
  (kernels and cokernels are computed weight by weight);
* `HodgeFamily.single n : HodgeStructCat n ⥤ HodgeFamily` — the faithful
  embedding of the fixed-weight category as families concentrated in one
  weight, and `HodgeFamily.eval n` — the weight-`n` component functor
  splitting it;
* `HodgeFamily.ofTotal : HodgeStruct ⥤ HodgeFamily` — the faithful
  embedding of the design-(A) total category (each object concentrated in
  its own weight), with `single_eq_incl_comp_ofTotal` relating the two
  embeddings;
* `HodgeFamily.toModuleCat : HodgeFamily ⥤ ModuleCat ℚ` — the fiber
  functor sending a family to the direct sum of its components, faithful.
-/

open scoped TensorProduct DirectSum

open CategoryTheory Limits

noncomputable section

universe u

namespace HodgePilot

/-! ## Objects and morphisms -/

/-- A finitely-supported weight family of pure rational Hodge structures:
an object of `HodgeStructCat n` for every weight `n : ℤ`, with all but
finitely many components trivial (subsingleton carrier). -/
structure HodgeFamily : Type (u + 1) where
  /-- The weight-`n` component, a bundled pure Hodge structure of weight `n`. -/
  component : ∀ n : ℤ, HodgeStructCat.{u} n
  /-- All but finitely many components are trivial. -/
  finite_support : {n : ℤ | ¬ Subsingleton (component n).carrier}.Finite

namespace HodgeFamily

/-- Build a family from a componentwise assignment and a support bound. -/
def of (V : ∀ n : ℤ, HodgeStructCat.{u} n)
    (h : {n : ℤ | ¬ Subsingleton (V n).carrier}.Finite) : HodgeFamily.{u} :=
  ⟨V, h⟩

@[simp] theorem of_component (V : ∀ n : ℤ, HodgeStructCat.{u} n)
    (h : {n : ℤ | ¬ Subsingleton (V n).carrier}.Finite) :
    (of V h).component = V := rfl

/-- Families with equal component assignments are equal (the support bound
is a proposition). -/
theorem ext_component {X Y : HodgeFamily.{u}}
    (h : X.component = Y.component) : X = Y := by
  cases X; cases Y; cases h; rfl

/-- **The category of finitely-supported weight families of pure rational
Hodge structures**, at every universe. Morphisms are componentwise
morphisms of Hodge structures — weight-diagonal by definition. -/
instance category : Category (HodgeFamily.{u}) where
  Hom X Y := ∀ n : ℤ, (X.component n ⟶ Y.component n)
  id X := fun n => 𝟙 (X.component n)
  comp f g := fun n => f n ≫ g n
  id_comp f := funext fun n => Category.id_comp (f n)
  comp_id f := funext fun n => Category.comp_id (f n)
  assoc f g h := funext fun n => Category.assoc (f n) (g n) (h n)

/-- Morphisms of families are equal when all their components agree. -/
@[ext]
theorem hom_ext {X Y : HodgeFamily.{u}} {f g : X ⟶ Y}
    (h : ∀ n, f n = g n) : f = g :=
  funext h

@[simp] theorem id_apply (X : HodgeFamily.{u}) (n : ℤ) :
    (𝟙 X : X ⟶ X) n = 𝟙 (X.component n) := rfl

@[simp] theorem comp_apply {X Y Z : HodgeFamily.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (n : ℤ) : (f ≫ g) n = f n ≫ g n := rfl

/-- The weight-`n` component functor (evaluation at `n`). -/
def eval (n : ℤ) : HodgeFamily.{u} ⥤ HodgeStructCat.{u} n where
  obj X := X.component n
  map f := f n
  map_id _ := rfl
  map_comp _ _ := rfl

@[simp] theorem eval_obj (n : ℤ) (X : HodgeFamily.{u}) :
    (eval n).obj X = X.component n := rfl

@[simp] theorem eval_map (n : ℤ) {X Y : HodgeFamily.{u}} (f : X ⟶ Y) :
    (eval n).map f = f n := rfl

/-! ## The preadditive structure -/

/-- `HodgeFamily` is preadditive: hom-sets are products of the componentwise
hom-groups, and composition is bilinear componentwise. -/
instance preadditive : Preadditive (HodgeFamily.{u}) where
  homGroup X Y :=
    inferInstanceAs (AddCommGroup (∀ n : ℤ, (X.component n ⟶ Y.component n)))
  add_comp _ _ _ f f' g :=
    funext fun n => Preadditive.add_comp _ _ _ (f n) (f' n) (g n)
  comp_add _ _ _ f g g' :=
    funext fun n => Preadditive.comp_add _ _ _ (f n) (g n) (g' n)

@[simp] theorem add_apply {X Y : HodgeFamily.{u}} (f g : X ⟶ Y) (n : ℤ) :
    (f + g) n = f n + g n := rfl

@[simp] theorem zero_apply (X Y : HodgeFamily.{u}) (n : ℤ) :
    (0 : X ⟶ Y) n = 0 := rfl

@[simp] theorem neg_apply {X Y : HodgeFamily.{u}} (f : X ⟶ Y) (n : ℤ) :
    (-f) n = -f n := rfl

/-! ## The zero object -/

/-- The zero family: the zero Hodge structure in every weight. -/
def zeroObj : HodgeFamily.{u} where
  component n := HodgeStructCat.zeroObj n
  finite_support := Set.finite_empty.subset fun _ hn =>
    (hn (inferInstanceAs (Subsingleton PUnit))).elim

theorem isZero_zeroObj : IsZero (zeroObj.{u}) := by
  constructor
  · intro Y
    refine ⟨⟨0⟩, fun f => ?_⟩
    exact funext fun n =>
      (HodgeStructCat.isZero_zeroObj n).eq_of_src (f n) _
  · intro Y
    refine ⟨⟨0⟩, fun f => ?_⟩
    exact funext fun n =>
      (HodgeStructCat.isZero_zeroObj n).eq_of_tgt (f n) _

instance hasZeroObject : HasZeroObject (HodgeFamily.{u}) :=
  ⟨zeroObj, isZero_zeroObj⟩

/-! ## Binary biproducts -/

/-- The componentwise binary direct sum of two families: in each weight, the
direct sum `QHodgeStructure.prod` of `Additive.lean`. -/
def biprodObj (X Y : HodgeFamily.{u}) : HodgeFamily.{u} where
  component n := HodgeStructCat.of
    ((X.component n).carrier × (Y.component n).carrier)
    ((X.component n).str.prod (Y.component n).str)
  finite_support := (X.finite_support.union Y.finite_support).subset (by
    intro n hn
    by_contra hc
    rw [Set.mem_union, not_or] at hc
    obtain ⟨h1, h2⟩ := hc
    rw [Set.mem_setOf_eq, not_not] at h1 h2
    exact hn ⟨fun a b =>
      Prod.ext (@Subsingleton.elim _ h1 _ _) (@Subsingleton.elim _ h2 _ _)⟩)

/-- The componentwise binary bicone on two families. -/
def binaryBicone (X Y : HodgeFamily.{u}) : BinaryBicone X Y where
  pt := biprodObj X Y
  fst := fun n => (X.component n).str.fstHom (Y.component n).str
  snd := fun n => (X.component n).str.sndHom (Y.component n).str
  inl := fun n => (X.component n).str.inlHom (Y.component n).str
  inr := fun n => (X.component n).str.inrHom (Y.component n).str
  inl_fst := funext fun n =>
    (X.component n).str.fstHom_comp_inlHom (Y.component n).str
  inl_snd := funext fun n =>
    (X.component n).str.sndHom_comp_inlHom (Y.component n).str
  inr_fst := funext fun n =>
    (X.component n).str.fstHom_comp_inrHom (Y.component n).str
  inr_snd := funext fun n =>
    (X.component n).str.sndHom_comp_inrHom (Y.component n).str

/-- `HodgeFamily` has binary biproducts, computed weight by weight. -/
instance hasBinaryBiproducts : HasBinaryBiproducts (HodgeFamily.{u}) where
  has_binary_biproduct X Y :=
    hasBinaryBiproduct_of_total (binaryBicone X Y)
      (funext fun n =>
        (X.component n).str.inlHom_fstHom_add_inrHom_sndHom (Y.component n).str)

/-! ## Kernels and cokernels, componentwise -/

/-- Transport an equality of componentwise morphisms to the underlying
linear maps of a component (elaboration-friendly wrapper). -/
theorem toLinearMap_congr_apply {X Y : HodgeFamily.{u}} {f g : X ⟶ Y}
    (h : f = g) (n : ℤ) : (f n).toLinearMap = (g n).toLinearMap := by rw [h]

/-- The kernel family of a morphism: the kernel Hodge structure of each
component. The support is contained in the support of the source. -/
def kernelObj {X Y : HodgeFamily.{u}} (f : X ⟶ Y) : HodgeFamily.{u} where
  component n := HodgeStructCat.kernelObj (f n)
  finite_support := X.finite_support.subset (by
    intro n hn
    rw [Set.mem_setOf_eq]
    intro hs
    exact hn ⟨fun a b => Subtype.ext (@Subsingleton.elim _ hs _ _)⟩)

/-- The componentwise kernel inclusion. -/
def kernelι {X Y : HodgeFamily.{u}} (f : X ⟶ Y) : kernelObj f ⟶ X :=
  fun n => HodgeStructCat.kernelι (f n)

theorem kernelι_comp {X Y : HodgeFamily.{u}} (f : X ⟶ Y) :
    kernelι f ≫ f = 0 :=
  funext fun n => HodgeStructCat.kernelι_comp (f n)

/-- The concrete kernel fork on `kernelObj f`. -/
def kernelFork {X Y : HodgeFamily.{u}} (f : X ⟶ Y) : KernelFork f :=
  KernelFork.ofι (kernelι f) (kernelι_comp f)

/-- The concrete kernel fork is limiting: lifts and uniqueness are computed
weight by weight from `AbelianInstance.lean`. -/
def kernelForkIsLimit {X Y : HodgeFamily.{u}} (f : X ⟶ Y) :
    IsLimit (kernelFork f) :=
  KernelFork.IsLimit.ofι (kernelι f) (kernelι_comp f)
    (fun {_} g' hg' => fun n =>
      (f n).kernelLift (g' n)
        (congrArg HodgeHom.toLinearMap (congrFun hg' n)))
    (fun {_} g' _ => funext fun n =>
      (f n).kernelIncl_comp_kernelLift (g' n) _)
    (fun {_} g' _ m hm => funext fun n =>
      (f n).kernelLift_unique (g' n) _ (m n)
        (congrFun hm n))

instance hasKernels : HasKernels (HodgeFamily.{u}) where
  has_limit f := HasLimit.mk ⟨kernelFork f, kernelForkIsLimit f⟩

/-- The cokernel family of a morphism: the cokernel Hodge structure of each
component. The support is contained in the support of the target. -/
def cokernelObj {X Y : HodgeFamily.{u}} (f : X ⟶ Y) : HodgeFamily.{u} where
  component n := HodgeStructCat.cokernelObj (f n)
  finite_support := Y.finite_support.subset (by
    intro n hn
    rw [Set.mem_setOf_eq]
    intro hs
    exact hn (haveI := hs; (Submodule.mkQ_surjective _).subsingleton))

/-- The componentwise cokernel projection. -/
def cokernelπ {X Y : HodgeFamily.{u}} (f : X ⟶ Y) : Y ⟶ cokernelObj f :=
  fun n => HodgeStructCat.cokernelπ (f n)

theorem comp_cokernelπ {X Y : HodgeFamily.{u}} (f : X ⟶ Y) :
    f ≫ cokernelπ f = 0 :=
  funext fun n => HodgeStructCat.comp_cokernelπ (f n)

/-- The concrete cokernel cofork on `cokernelObj f`. -/
def cokernelCofork {X Y : HodgeFamily.{u}} (f : X ⟶ Y) : CokernelCofork f :=
  CokernelCofork.ofπ (cokernelπ f) (comp_cokernelπ f)

/-- The concrete cokernel cofork is colimiting, weight by weight. -/
def cokernelCoforkIsColimit {X Y : HodgeFamily.{u}} (f : X ⟶ Y) :
    IsColimit (cokernelCofork f) :=
  CokernelCofork.IsColimit.ofπ (cokernelπ f) (comp_cokernelπ f)
    (fun {_} g' hg' => fun n =>
      (f n).cokernelDesc (g' n)
        (congrArg HodgeHom.toLinearMap (congrFun hg' n)))
    (fun {_} g' _ => funext fun n =>
      (f n).cokernelDesc_comp_cokernelProj (g' n) _)
    (fun {_} g' _ m hm => funext fun n =>
      (f n).cokernelDesc_unique (g' n) _ (m n)
        (congrFun hm n))

instance hasCokernels : HasCokernels (HodgeFamily.{u}) where
  has_colimit f := HasColimit.mk ⟨cokernelCofork f, cokernelCoforkIsColimit f⟩

instance hasFiniteProducts : HasFiniteProducts (HodgeFamily.{u}) :=
  hasFiniteProducts_of_has_binary_and_terminal

/-! ## Isomorphisms are componentwise bijections -/

/-- The weight-`n` component of an isomorphism of families is an
isomorphism of `HodgeStructCat n`. -/
def componentIso {X Y : HodgeFamily.{u}} (I : X ≅ Y) (n : ℤ) :
    X.component n ≅ Y.component n where
  hom := I.hom n
  inv := I.inv n
  hom_inv_id := congrFun I.hom_inv_id n
  inv_hom_id := congrFun I.inv_hom_id n

theorem iso_hom_component_bijective {X Y : HodgeFamily.{u}} (I : X ≅ Y)
    (n : ℤ) : Function.Bijective (I.hom n).toLinearMap :=
  HodgeStructCat.iso_hom_toLinearMap_bijective (componentIso I n)

theorem iso_inv_component_bijective {X Y : HodgeFamily.{u}} (I : X ≅ Y)
    (n : ℤ) : Function.Bijective (I.inv n).toLinearMap :=
  HodgeStructCat.iso_inv_toLinearMap_bijective (componentIso I n)

/-- A morphism of families whose components are all bijective on underlying
linear maps is an isomorphism (the componentwise inverses are morphisms of
Hodge structures by strictness). -/
def isoOfBijective {X Y : HodgeFamily.{u}} (f : X ⟶ Y)
    (hf : ∀ n, Function.Bijective (f n).toLinearMap) : X ≅ Y where
  hom := f
  inv := fun n => (HodgeStructCat.isoOfBijective (f n) (hf n)).inv
  hom_inv_id := funext fun n =>
    (HodgeStructCat.isoOfBijective (f n) (hf n)).hom_inv_id
  inv_hom_id := funext fun n =>
    (HodgeStructCat.isoOfBijective (f n) (hf n)).inv_hom_id

theorem isIso_of_bijective {X Y : HodgeFamily.{u}} (f : X ⟶ Y)
    (hf : ∀ n, Function.Bijective (f n).toLinearMap) : IsIso f :=
  (isoOfBijective f hf).isIso_hom

/-! ## The chosen kernel and cokernel, componentwise -/

/-- Mathlib's chosen kernel is isomorphic to the concrete componentwise
kernel family. -/
def kernelIso {X Y : HodgeFamily.{u}} (f : X ⟶ Y) :
    kernel f ≅ kernelObj f :=
  limit.isoLimitCone ⟨kernelFork f, kernelForkIsLimit f⟩

theorem kernelIso_hom_comp_kernelι {X Y : HodgeFamily.{u}} (f : X ⟶ Y) :
    (kernelIso f).hom ≫ kernelι f = kernel.ι f :=
  limit.isoLimitCone_hom_π ⟨kernelFork f, kernelForkIsLimit f⟩
    WalkingParallelPair.zero

theorem kernel_ι_component_injective {X Y : HodgeFamily.{u}} (f : X ⟶ Y)
    (n : ℤ) : Function.Injective ((kernel.ι f) n).toLinearMap := by
  have h : (HodgeStructCat.kernelι (f n)).toLinearMap.comp
      ((kernelIso f).hom n).toLinearMap = ((kernel.ι f) n).toLinearMap :=
    congrArg HodgeHom.toLinearMap (congrFun (kernelIso_hom_comp_kernelι f) n)
  rw [← h, LinearMap.coe_comp]
  exact (HodgeStructCat.kernelι_toLinearMap_injective (f n)).comp
    (iso_hom_component_bijective (kernelIso f) n).injective

/-- The weight-`n` component of the chosen `kernel.ι f` has the expected
range: `ker (f n)_ℚ`. -/
theorem range_kernel_ι_component {X Y : HodgeFamily.{u}} (f : X ⟶ Y)
    (n : ℤ) : LinearMap.range ((kernel.ι f) n).toLinearMap
      = LinearMap.ker (f n).toLinearMap := by
  have h : ((kernelι f) n).toLinearMap.comp
      ((kernelIso f).hom n).toLinearMap = ((kernel.ι f) n).toLinearMap :=
    congrArg HodgeHom.toLinearMap (congrFun (kernelIso_hom_comp_kernelι f) n)
  calc LinearMap.range ((kernel.ι f) n).toLinearMap
      = LinearMap.range (((kernelι f) n).toLinearMap.comp
          ((kernelIso f).hom n).toLinearMap) :=
        congrArg (fun t => LinearMap.range t) h.symm
    _ = LinearMap.range ((kernelι f) n).toLinearMap :=
        LinearMap.range_comp_of_range_eq_top _
          (LinearMap.range_eq_top.mpr
            (iso_hom_component_bijective (kernelIso f) n).surjective)
    _ = LinearMap.ker (f n).toLinearMap :=
        HodgeStructCat.range_kernelι_toLinearMap (f n)

/-- Mathlib's chosen cokernel is isomorphic to the concrete componentwise
cokernel family. -/
def cokernelIso {X Y : HodgeFamily.{u}} (f : X ⟶ Y) :
    cokernel f ≅ cokernelObj f :=
  colimit.isoColimitCocone ⟨cokernelCofork f, cokernelCoforkIsColimit f⟩

theorem cokernelπ_comp_cokernelIso_inv {X Y : HodgeFamily.{u}} (f : X ⟶ Y) :
    cokernelπ f ≫ (cokernelIso f).inv = cokernel.π f :=
  colimit.isoColimitCocone_ι_inv ⟨cokernelCofork f, cokernelCoforkIsColimit f⟩
    WalkingParallelPair.one

theorem cokernel_π_component_surjective {X Y : HodgeFamily.{u}} (f : X ⟶ Y)
    (n : ℤ) : Function.Surjective ((cokernel.π f) n).toLinearMap := by
  have h : ((cokernelIso f).inv n).toLinearMap.comp
      (HodgeStructCat.cokernelπ (f n)).toLinearMap
        = ((cokernel.π f) n).toLinearMap :=
    congrArg HodgeHom.toLinearMap
      (congrFun (cokernelπ_comp_cokernelIso_inv f) n)
  rw [← h, LinearMap.coe_comp]
  exact (iso_inv_component_bijective (cokernelIso f) n).surjective.comp
    (HodgeStructCat.cokernelπ_toLinearMap_surjective (f n))

/-- The weight-`n` component of the chosen `cokernel.π f` has the expected
kernel: `range (f n)_ℚ`. -/
theorem ker_cokernel_π_component {X Y : HodgeFamily.{u}} (f : X ⟶ Y)
    (n : ℤ) : LinearMap.ker ((cokernel.π f) n).toLinearMap
      = LinearMap.range (f n).toLinearMap := by
  have h : ((cokernelIso f).inv n).toLinearMap.comp
      (HodgeStructCat.cokernelπ (f n)).toLinearMap
        = ((cokernel.π f) n).toLinearMap :=
    congrArg HodgeHom.toLinearMap
      (congrFun (cokernelπ_comp_cokernelIso_inv f) n)
  rw [← h, LinearMap.ker_comp,
    LinearMap.ker_eq_bot.mpr
      (iso_inv_component_bijective (cokernelIso f) n).injective,
    Submodule.comap_bot]
  exact HodgeStructCat.ker_cokernelπ_toLinearMap (f n)

/-! ## The abelian instance -/

/-- **The coimage–image comparison is bijective in every weight.** Each
component of Mathlib's abstract comparison factors the component of `f`
through a surjection with kernel `ker (f n)_ℚ` and an injection with range
`range (f n)_ℚ`, so `bijective_of_factorization` applies weight by
weight. -/
theorem coimageImageComparison_component_bijective
    {X Y : HodgeFamily.{u}} (f : X ⟶ Y) (n : ℤ) :
    Function.Bijective ((Abelian.coimageImageComparison f) n).toLinearMap :=
  bijective_of_factorization
    (π := ((Abelian.coimage.π f) n).toLinearMap)
    (φ := ((Abelian.coimageImageComparison f) n).toLinearMap)
    (ι := ((Abelian.image.ι f) n).toLinearMap)
    (g := (f n).toLinearMap)
    (congrArg HodgeHom.toLinearMap
      (congrFun (Abelian.coimage_image_factorisation f) n))
    (cokernel_π_component_surjective (kernel.ι f) n)
    (kernel_ι_component_injective (cokernel.π f) n)
    ((ker_cokernel_π_component (kernel.ι f) n).trans
      (range_kernel_ι_component f n))
    ((range_kernel_ι_component (cokernel.π f) n).trans
      (ker_cokernel_π_component f n))

instance coimageImageComparison_isIso {X Y : HodgeFamily.{u}}
    (f : X ⟶ Y) : IsIso (Abelian.coimageImageComparison f) :=
  isIso_of_bijective _ (coimageImageComparison_component_bijective f)

/-- **The category of finitely-supported weight families of pure rational
Hodge structures is abelian**, at every universe: kernels, cokernels and
biproducts are all computed weight by weight. -/
instance abelian : CategoryTheory.Abelian (HodgeFamily.{u}) :=
  Abelian.ofCoimageImageComparisonIsIso

-- Finite limits and colimits follow from Mathlib's instances on any
-- abelian category:
example : HasFiniteLimits (HodgeFamily.{u}) := inferInstance
example : HasFiniteColimits (HodgeFamily.{u}) := inferInstance

end HodgeFamily

/-! ## Transport of fixed-weight morphisms along weight equalities

`QHodgeStructure.weightCast` (Dual.lean) leaves the piece family `H`
untouched, so a `HodgeHom` transports along an equality of weights with the
*same* underlying linear map and the *same* piece proof — no `Eq.rec`. -/

section WeightCastHom

variable {n m : ℤ} {V W U : Type*}
  [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V]
  [AddCommGroup W] [Module ℚ W] [Module.Finite ℚ W]
  [AddCommGroup U] [Module ℚ U] [Module.Finite ℚ U]

/-- Transport a morphism of weight-`n` Hodge structures along an equality of
weights: both fields are unchanged. -/
def HodgeHom.weightCastHom (e : n = m) {hV : QHodgeStructure n V}
    {hW : QHodgeStructure n W} (f : HodgeHom hV hW) :
    HodgeHom (hV.weightCast e) (hW.weightCast e) where
  toLinearMap := f.toLinearMap
  maps_pieces := f.maps_pieces

@[simp] theorem HodgeHom.weightCastHom_toLinearMap (e : n = m)
    {hV : QHodgeStructure n V} {hW : QHodgeStructure n W}
    (f : HodgeHom hV hW) :
    (f.weightCastHom e).toLinearMap = f.toLinearMap := rfl

end WeightCastHom

namespace HodgeFamily

/-! ## The concentrated-family embedding of a fixed-weight category -/

section Single

universe v

variable {n : ℤ}

/-- The family concentrated in weight `n`: the given weight-`n` object
(transported along `weightCast`), and the zero object in every other
weight. -/
def singleObj (n : ℤ) (X : HodgeStructCat.{u} n) : HodgeFamily.{u} where
  component m :=
    if h : m = n then HodgeStructCat.of X.carrier (X.str.weightCast h.symm)
    else HodgeStructCat.zeroObj m
  finite_support := (Set.finite_singleton n).subset (by
    intro m hm
    rw [Set.mem_singleton_iff]
    by_contra hmn
    exact hm (by
      rw [dif_neg hmn]
      exact inferInstanceAs (Subsingleton PUnit)))

/-- In weight `n`, the concentrated family recovers the original object (the
`weightCast rfl` collapses definitionally by structure eta). -/
theorem singleObj_component_self (X : HodgeStructCat.{u} n) :
    (singleObj n X).component n = X :=
  dif_pos rfl

theorem singleObj_component_of_ne {m : ℤ} (X : HodgeStructCat.{u} n)
    (h : m ≠ n) : (singleObj n X).component m = HodgeStructCat.zeroObj m :=
  dif_neg h

theorem isZero_singleObj_component {m : ℤ} (X : HodgeStructCat.{u} n)
    (h : m ≠ n) : IsZero ((singleObj n X).component m) :=
  (HodgeStructCat.isZero_zeroObj m).of_iso
    (eqToIso (singleObj_component_of_ne X h))

/-- `weightCastHom` of an identity is an identity (category form). -/
theorem weightCastHom_id {n m : ℤ} (e : n = m) (X : HodgeStructCat.{u} n) :
    HodgeHom.weightCastHom e (𝟙 X)
      = 𝟙 (HodgeStructCat.of X.carrier (X.str.weightCast e)) :=
  HodgeHom.ext rfl

/-- The componentwise morphism of concentrated families induced by a
fixed-weight morphism. -/
def singleMap {X Y : HodgeStructCat.{u} n} (f : X ⟶ Y) :
    singleObj n X ⟶ singleObj n Y := fun m =>
  if h : m = n then
    eqToHom (dif_pos h) ≫ HodgeHom.weightCastHom h.symm f
      ≫ eqToHom (dif_pos h).symm
  else 0

/-- The weight-`n` component of `singleMap` is the conjugate of the original
morphism by the component identifications (`weightCastHom rfl.symm f`
collapses to `f` by structure eta and proof irrelevance). -/
theorem singleMap_apply_self {X Y : HodgeStructCat.{u} n} (f : X ⟶ Y) :
    singleMap f n
      = eqToHom (singleObj_component_self X) ≫ f
          ≫ eqToHom (singleObj_component_self Y).symm :=
  dif_pos rfl

theorem singleMap_apply_of_ne {X Y : HodgeStructCat.{u} n} (f : X ⟶ Y)
    {m : ℤ} (h : m ≠ n) : singleMap f m = 0 :=
  dif_neg h

/-- **The concentrated-family embedding**: the fixed-weight category
`HodgeStructCat n` embeds into `HodgeFamily` as families concentrated in
weight `n`. -/
def single (n : ℤ) : HodgeStructCat.{u} n ⥤ HodgeFamily.{u} where
  obj X := singleObj n X
  map f := singleMap f
  map_id X := by
    funext m
    by_cases h : m = n
    · subst h
      rw [singleMap_apply_self]
      simp
    · rw [singleMap_apply_of_ne _ h]
      exact (isZero_singleObj_component X h).eq_of_src _ _
  map_comp {X Y Z} f g := by
    funext m
    by_cases h : m = n
    · subst h
      rw [comp_apply, singleMap_apply_self, singleMap_apply_self,
        singleMap_apply_self]
      simp
    · rw [comp_apply, singleMap_apply_of_ne _ h, singleMap_apply_of_ne _ h,
        singleMap_apply_of_ne _ h]
      simp

/-- The concentrated-family embedding is faithful. -/
instance single_faithful (n : ℤ) : (single.{u} n).Faithful where
  map_injective {X Y f g} h := by
    have h1 : singleMap f n = singleMap g n := congrFun h n
    rw [singleMap_apply_self f, singleMap_apply_self g] at h1
    have h2 := congrArg
      (fun t => eqToHom (singleObj_component_self X).symm ≫ t
        ≫ eqToHom (singleObj_component_self Y)) h1
    simpa using h2

/-- The component functor at weight `n` splits the concentrated-family
embedding on objects. -/
theorem eval_obj_single (n : ℤ) (X : HodgeStructCat.{u} n) :
    (eval n).obj ((single n).obj X) = X :=
  singleObj_component_self X

/-- General-position form of the component identification: at any weight
`m = n`, the concentrated family is the `weightCast` transport of the
original object. -/
theorem singleObj_component_pos (X : HodgeStructCat.{u} n) {m : ℤ}
    (h : m = n) : (singleObj n X).component m
      = HodgeStructCat.of X.carrier (X.str.weightCast h.symm) :=
  dif_pos h

/-- General-position form of `singleMap_apply_self`. -/
theorem singleMap_apply_pos {X Y : HodgeStructCat.{u} n} (f : X ⟶ Y)
    {m : ℤ} (h : m = n) :
    singleMap f m
      = eqToHom (singleObj_component_pos X h)
          ≫ HodgeHom.weightCastHom h.symm f
          ≫ eqToHom (singleObj_component_pos Y h).symm :=
  dif_pos h

end Single

end HodgeFamily

/-! ## Recasting total-category morphisms at a fixed weight

A morphism of `HodgeStruct` (design A, `Graded.lean`) between objects whose
weights agree with a common `m` recasts to a fixed-weight morphism in
`HodgeStructCat m` with both fields unchanged. -/

namespace HodgeStruct.Hom

/-- Recast a total-category morphism as a fixed-weight morphism at a common
weight `m`. -/
def toFixed {X Y : HodgeStruct.{u}} (f : X ⟶ Y) {m : ℤ}
    (hx : m = X.weight) (hy : m = Y.weight) :
    HodgeHom (X.str.weightCast hx.symm) (Y.str.weightCast hy.symm) where
  toLinearMap := f.toLinearMap
  maps_pieces := f.maps_pieces

@[simp] theorem toFixed_toLinearMap {X Y : HodgeStruct.{u}} (f : X ⟶ Y)
    {m : ℤ} (hx : m = X.weight) (hy : m = Y.weight) :
    (f.toFixed hx hy).toLinearMap = f.toLinearMap := rfl

/-- Recasting is compatible with composition. -/
theorem toFixed_comp {X Y Z : HodgeStruct.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    {m : ℤ} (hx : m = X.weight) (hy : m = Y.weight) (hz : m = Z.weight) :
    @Eq (HodgeStructCat.of X.carrier (X.str.weightCast hx.symm) ⟶
          HodgeStructCat.of Z.carrier (Z.str.weightCast hz.symm))
      (HodgeStruct.Hom.toFixed (f ≫ g) hx hz)
      (@CategoryStruct.comp (HodgeStructCat.{u} m) _
        (HodgeStructCat.of X.carrier (X.str.weightCast hx.symm))
        (HodgeStructCat.of Y.carrier (Y.str.weightCast hy.symm))
        (HodgeStructCat.of Z.carrier (Z.str.weightCast hz.symm))
        (HodgeStruct.Hom.toFixed f hx hy)
        (HodgeStruct.Hom.toFixed g hy hz)) :=
  HodgeHom.ext rfl

/-- The recast of a composite through a weight the middle object misses is
zero (the first factor is already zero by automatic vanishing). -/
theorem toFixed_comp_eq_zero {X Y Z : HodgeStruct.{u}} (f : X ⟶ Y)
    (g : Y ⟶ Z) {m : ℤ} (hx : m = X.weight) (hz : m = Z.weight)
    (hy : m ≠ Y.weight) :
    HodgeStruct.Hom.toFixed (f ≫ g) hx hz
      = (0 : HodgeStructCat.of X.carrier (X.str.weightCast hx.symm) ⟶
            HodgeStructCat.of Z.carrier (Z.str.weightCast hz.symm)) :=
  HodgeHom.ext (by
    show g.toLinearMap.comp f.toLinearMap = 0
    rw [HodgeStruct.toLinearMap_eq_zero_of_weight_ne f
      (fun hEq => hy (hx.trans hEq)), LinearMap.comp_zero])

end HodgeStruct.Hom

namespace HodgeFamily

/-! ## The embedding of the total category (design A → design B) -/

section OfTotal

/-- The family concentrated in the weight of a total-category object. -/
def ofTotalObj (X : HodgeStruct.{u}) : HodgeFamily.{u} where
  component m :=
    if h : m = X.weight then
      HodgeStructCat.of X.carrier (X.str.weightCast h.symm)
    else HodgeStructCat.zeroObj m
  finite_support := (Set.finite_singleton X.weight).subset (by
    intro m hm
    rw [Set.mem_singleton_iff]
    by_contra hmn
    exact hm (by
      rw [dif_neg hmn]
      exact inferInstanceAs (Subsingleton PUnit)))

/-- At any weight `m = X.weight`, the concentrated family is the recast of
the original object. -/
theorem ofTotalObj_component_pos (X : HodgeStruct.{u}) {m : ℤ}
    (h : m = X.weight) : (ofTotalObj X).component m
      = HodgeStructCat.of X.carrier (X.str.weightCast h.symm) :=
  dif_pos h

/-- In its own weight, the concentrated family recovers the bundled object
(the `weightCast rfl` collapses by structure eta). -/
theorem ofTotalObj_component_self (X : HodgeStruct.{u}) :
    (ofTotalObj X).component X.weight
      = HodgeStructCat.of X.carrier X.str :=
  dif_pos rfl

theorem ofTotalObj_component_of_ne (X : HodgeStruct.{u}) {m : ℤ}
    (h : m ≠ X.weight) :
    (ofTotalObj X).component m = HodgeStructCat.zeroObj m :=
  dif_neg h

theorem isZero_ofTotalObj_component (X : HodgeStruct.{u}) {m : ℤ}
    (h : m ≠ X.weight) : IsZero ((ofTotalObj X).component m) :=
  (HodgeStructCat.isZero_zeroObj m).of_iso
    (eqToIso (ofTotalObj_component_of_ne X h))

/-- The componentwise morphism of concentrated families induced by a
total-category morphism: the recast morphism where both weights match the
component, zero everywhere else. -/
def ofTotalMap {X Y : HodgeStruct.{u}} (f : X ⟶ Y) :
    ofTotalObj X ⟶ ofTotalObj Y := fun m =>
  if hx : m = X.weight then
    if hy : m = Y.weight then
      eqToHom (dif_pos hx) ≫ HodgeStruct.Hom.toFixed f hx hy
        ≫ eqToHom (dif_pos hy).symm
    else 0
  else 0

theorem ofTotalMap_apply_pos {X Y : HodgeStruct.{u}} (f : X ⟶ Y) {m : ℤ}
    (hx : m = X.weight) (hy : m = Y.weight) :
    ofTotalMap f m
      = eqToHom (ofTotalObj_component_pos X hx)
          ≫ HodgeStruct.Hom.toFixed f hx hy
          ≫ eqToHom (ofTotalObj_component_pos Y hy).symm :=
  (dif_pos hx).trans (dif_pos hy)

theorem ofTotalMap_apply_of_ne_left {X Y : HodgeStruct.{u}} (f : X ⟶ Y)
    {m : ℤ} (hx : m ≠ X.weight) : ofTotalMap f m = 0 :=
  dif_neg hx

theorem ofTotalMap_apply_of_ne_right {X Y : HodgeStruct.{u}} (f : X ⟶ Y)
    {m : ℤ} (hx : m = X.weight) (hy : m ≠ Y.weight) : ofTotalMap f m = 0 :=
  (dif_pos hx).trans (dif_neg hy)

/-- **The embedding of the total category**: `HodgeStruct` (design A)
embeds into `HodgeFamily` (design B), each object concentrated in its own
weight. -/
def ofTotal : HodgeStruct.{u} ⥤ HodgeFamily.{u} where
  obj X := ofTotalObj X
  map f := ofTotalMap f
  map_id X := by
    funext m
    by_cases h : m = X.weight
    · rw [ofTotalMap_apply_pos (𝟙 X) h h,
        show HodgeStruct.Hom.toFixed (𝟙 X) h h
            = 𝟙 (HodgeStructCat.of X.carrier (X.str.weightCast h.symm))
          from HodgeHom.ext rfl]
      simp
    · rw [ofTotalMap_apply_of_ne_left _ h]
      exact (isZero_ofTotalObj_component X h).eq_of_src _ _
  map_comp {X Y Z} f g := by
    funext m
    rw [comp_apply]
    by_cases hx : m = X.weight
    · by_cases hz : m = Z.weight
      · by_cases hy : m = Y.weight
        · rw [ofTotalMap_apply_pos (f ≫ g) hx hz,
            ofTotalMap_apply_pos f hx hy, ofTotalMap_apply_pos g hy hz,
            HodgeStruct.Hom.toFixed_comp f g hx hy hz]
          simp
        · rw [ofTotalMap_apply_pos (f ≫ g) hx hz,
            ofTotalMap_apply_of_ne_right f hx hy,
            HodgeStruct.Hom.toFixed_comp_eq_zero f g hx hz hy]
          simp
      · by_cases hy : m = Y.weight
        · rw [ofTotalMap_apply_of_ne_right (f ≫ g) hx hz,
            ofTotalMap_apply_of_ne_right g hy hz]
          simp
        · rw [ofTotalMap_apply_of_ne_right (f ≫ g) hx hz,
            ofTotalMap_apply_of_ne_right f hx hy]
          simp
    · rw [ofTotalMap_apply_of_ne_left (f ≫ g) hx,
        ofTotalMap_apply_of_ne_left f hx]
      simp

/-- The embedding of the total category is faithful. -/
instance ofTotal_faithful : (ofTotal.{u}).Faithful where
  map_injective {X Y f g} h := by
    by_cases hw : X.weight = Y.weight
    · have h1 : ofTotalMap f X.weight = ofTotalMap g X.weight :=
        congrFun h X.weight
      rw [ofTotalMap_apply_pos f rfl hw, ofTotalMap_apply_pos g rfl hw] at h1
      have h2 := (cancel_epi
        (eqToHom (ofTotalObj_component_pos X (rfl : X.weight = X.weight)))).mp h1
      have h3 := (cancel_mono
        (eqToHom (ofTotalObj_component_pos Y hw).symm)).mp h2
      exact HodgeStruct.hom_ext (congrArg HodgeHom.toLinearMap h3)
    · rw [HodgeStruct.eq_zero_of_weight_ne f hw,
        HodgeStruct.eq_zero_of_weight_ne g hw]

/-- The two embeddings agree on objects: concentrating a fixed-weight
object directly is the same as bundling it into the total category first. -/
theorem single_obj_eq_ofTotal_obj (n : ℤ) (X : HodgeStructCat.{u} n) :
    (single n).obj X = ofTotal.obj ((HodgeStruct.incl n).obj X) := by
  refine ext_component (funext fun m => ?_)
  show (singleObj n X).component m
    = (ofTotalObj ((HodgeStruct.incl n).obj X)).component m
  by_cases h : m = n
  · rw [singleObj_component_pos X h,
      ofTotalObj_component_pos ((HodgeStruct.incl n).obj X) h]
    rfl
  · rw [singleObj_component_of_ne X h,
      ofTotalObj_component_of_ne ((HodgeStruct.incl n).obj X) h]

/-- The two embeddings agree on morphisms. -/
theorem single_map_eq_ofTotal_map (n : ℤ) {X Y : HodgeStructCat.{u} n}
    (f : X ⟶ Y) :
    (singleMap f : singleObj n X ⟶ singleObj n Y)
      = ofTotalMap ((HodgeStruct.incl n).map f) := by
  funext m
  by_cases h : m = n
  · rw [singleMap_apply_pos f h,
      ofTotalMap_apply_pos ((HodgeStruct.incl n).map f) h h]
    rfl
  · rw [singleMap_apply_of_ne f h,
      ofTotalMap_apply_of_ne_left ((HodgeStruct.incl n).map f) h]
    exact HodgeHom.ext rfl

/-- The two embeddings agree as functors: concentrating a fixed-weight
object directly is the composite of the design-A inclusion with the
design-A → design-B embedding. -/
theorem single_eq_incl_comp_ofTotal (n : ℤ) :
    single.{u} n = HodgeStruct.incl n ⋙ ofTotal := by
  refine CategoryTheory.Functor.ext (fun X => rfl) (fun X Y f => ?_)
  show singleMap f
    = eqToHom rfl ≫ ofTotalMap ((HodgeStruct.incl n).map f) ≫ eqToHom rfl
  rw [eqToHom_refl, eqToHom_refl, Category.comp_id, Category.id_comp]
  exact single_map_eq_ofTotal_map n f

end OfTotal

/-! ## The fiber functor -/

section Fiber

/-- **The fiber functor**: a finitely-supported weight family is sent to
the direct sum of its components, a `ℚ`-vector space; a componentwise
morphism is sent to the direct sum of the underlying linear maps
(`DirectSum.lmap`). -/
def toModuleCat : HodgeFamily.{u} ⥤ ModuleCat.{u} ℚ where
  obj X := ModuleCat.of ℚ (⨁ n : ℤ, (X.component n).carrier)
  map f := ModuleCat.ofHom (DirectSum.lmap fun n => (f n).toLinearMap)
  map_id X := by
    show ModuleCat.ofHom
        (DirectSum.lmap fun n : ℤ => (LinearMap.id (M := (X.component n).carrier)))
      = 𝟙 (ModuleCat.of ℚ (⨁ n : ℤ, (X.component n).carrier))
    rw [DirectSum.lmap_id, ModuleCat.ofHom_id]
  map_comp {X Y Z} f g := by
    show ModuleCat.ofHom
        (DirectSum.lmap fun n : ℤ => (g n).toLinearMap ∘ₗ (f n).toLinearMap)
      = _
    rw [DirectSum.lmap_comp, ModuleCat.ofHom_comp]

@[simp] theorem toModuleCat_obj (X : HodgeFamily.{u}) :
    toModuleCat.obj X = ModuleCat.of ℚ (⨁ n : ℤ, (X.component n).carrier) :=
  rfl

@[simp] theorem toModuleCat_map {X Y : HodgeFamily.{u}} (f : X ⟶ Y) :
    toModuleCat.map f
      = ModuleCat.ofHom (DirectSum.lmap fun n => (f n).toLinearMap) := rfl

/-- **The fiber functor is faithful**: a morphism of families is recovered
from its direct sum on the canonical inclusions. -/
instance toModuleCat_faithful : (toModuleCat.{u}).Faithful where
  map_injective {X Y f g} h := by
    have h1 : DirectSum.lmap (fun k => (f k).toLinearMap)
        = DirectSum.lmap (fun k => (g k).toLinearMap) :=
      congrArg ModuleCat.Hom.hom h
    funext n
    refine HodgeStructCat.hom_ext (LinearMap.ext fun v => ?_)
    have h2 := congrArg (fun t : (⨁ k : ℤ, (X.component k).carrier) →ₗ[ℚ]
        (⨁ k : ℤ, (Y.component k).carrier) =>
      t (DirectSum.lof ℚ ℤ (fun k => (X.component k).carrier) n v)) h1
    rw [DirectSum.lmap_lof, DirectSum.lmap_lof] at h2
    have h3 := congrArg
      (fun t : ⨁ k : ℤ, (Y.component k).carrier => t n) h2
    simpa using h3

end Fiber

end HodgeFamily

#check @HodgeFamily.category
#check @HodgeFamily.preadditive
#check @HodgeFamily.hasZeroObject
#check @HodgeFamily.hasBinaryBiproducts
#check @HodgeFamily.hasKernels
#check @HodgeFamily.hasCokernels
#check @HodgeFamily.abelian
#check @HodgeFamily.single
#check @HodgeFamily.single_faithful
#check @HodgeFamily.ofTotal
#check @HodgeFamily.ofTotal_faithful
#check @HodgeFamily.single_eq_incl_comp_ofTotal
#check @HodgeFamily.toModuleCat
#check @HodgeFamily.toModuleCat_faithful

end HodgePilot
