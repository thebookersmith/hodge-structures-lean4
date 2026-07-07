import HodgePilot.Coherence
import HodgePilot.Forget
import HodgePilot.AbelianInstance
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.CategoryTheory.Preadditive.LeftExact

/-! # The symmetric structure and the fiber functor at weight zero

This file completes the Tannakian *data* at weight `0`: the bundled braided and
symmetric structures on the monoidal category of `Coherence.lean`, and the
forgetful functor of `Forget.lean` upgraded to a monoidal (indeed braided)
functor to `ℚ`-vector spaces, which is moreover exact.

* `HodgeStructCat.braidingIso` — the braiding `X ⊗ Y ≅ Y ⊗ X` in
  `HodgeStructCat 0`, from `Braiding.lean`'s `braidHom` (weight `0 + 0`
  collapsing to `0` by the cast-placement recipe of the coherence layer);
* `HodgeStructCat.braidedCategory` — the bundled Mathlib
  `CategoryTheory.BraidedCategory (HodgeStructCat.{0} 0)` instance (both
  hexagons reduce, after `hodgeHom_ext`, to `rfl` on elementary tensors);
* `HodgeStructCat.symmetricCategory` — the bundled
  `CategoryTheory.SymmetricCategory (HodgeStructCat.{0} 0)` instance
  (the symmetry axiom is the involutivity of `Braiding.lean`);
* `HodgeStructCat.fiberFunctor` — the forgetful functor
  `HodgeStructCat.{0} 0 ⥤ ModuleCat.{0} ℚ` at weight `0`, with
  `fiberFunctorCoreMonoidal`/`fiberFunctorMonoidal` (the current Mathlib
  monoidal-functor API is the `Functor.Monoidal` class, built here through
  `Functor.CoreMonoidal`; both structure maps `ε` and `μ` are identities,
  because the fiber functor sends the Hodge tensor product literally to the
  module tensor product), `fiberFunctorBraided` (it intertwines the two
  braidings) and `fiberFunctor_faithful` (from `Forget.lean`);
* exactness, at *every* weight and universe: `toModuleCat` is additive
  (`toModuleCat_additive`) and preserves kernels and cokernels
  (`toModuleCat_preservesKernels`/`toModuleCat_preservesCokernels` — nearly
  definitional, since `AbelianInstance.lean` realizes kernels *on* the kernel
  structures, whose underlying forks map to the concrete (co)kernel forks of
  `ModuleCat`), hence all finite limits and colimits
  (`toModuleCat_preservesFiniteLimits`/`toModuleCat_preservesFiniteColimits`
  via `Functor.preservesFiniteLimits_of_preservesKernels`).

**Design notes.**

* All weight-0 instance data follows the coherence memo's recipe: every data
  field is placed at *syntactic* weight `0` by a single collapsing
  `castWeight (zero_add 0)`; the inner `weightCast` stacks collapse
  definitionally (proof irrelevance + structure eta), so every law field is a
  two-liner `hodgeHom_ext` + `TensorProduct.ext…, fun _ … => rfl`
  (`comm_tmul`, `assoc_tmul`, `assoc_symm_tmul`, `map_tmul` are all
  definitional in this pin).
* Mathlib (pinned) has **no Tannakian-category class to instantiate**: the
  only Tannaka-related material is Tannaka duality for finite groups
  (`Mathlib.RepresentationTheory.Tannaka`) and Tannaka reconstruction for
  modules (`Mathlib.Algebra.Category.ModuleCat.Tannaka`). This file therefore
  assembles the *ingredients* of a neutral Tannakian category — abelian +
  rigid + symmetric monoidal + faithful exact monoidal fiber functor — as
  separate bundled instances; no stronger claim is made. -/

open scoped TensorProduct

open CategoryTheory MonoidalCategory Limits

noncomputable section

namespace HodgePilot

namespace HodgeStructCat

/-! ## The braiding in `HodgeStructCat 0`

The braiding morphism of `Braiding.lean` lives at weight `m + n`; at weight
`0` the single collapsing cast `castWeight (zero_add 0)` places both legs at
syntactic weight `0`, matching the tensor product of the weight-0 monoidal
instance. -/

/-- **The braiding isomorphism** in the monoidal category of pure rational
Hodge structures of weight `0`: `X ⊗ Y ≅ Y ⊗ X`, with underlying linear map
`TensorProduct.comm`. Inverse is the reverse braiding; both composites are the
identity on elementary tensors by definitional reduction. -/
noncomputable def braidingIso (X Y : HodgeStructCat.{0} 0) :
    X ⊗ Y ≅ Y ⊗ X where
  hom := (X.str.braidHom Y.str).castWeight (zero_add 0)
  inv := (Y.str.braidHom X.str).castWeight (zero_add 0)
  hom_inv_id := by
    apply hodgeHom_ext
    exact TensorProduct.ext' fun _ _ => rfl
  inv_hom_id := by
    apply hodgeHom_ext
    exact TensorProduct.ext' fun _ _ => rfl

@[simp] theorem braidingIso_hom_toLinearMap (X Y : HodgeStructCat.{0} 0) :
    (braidingIso X Y).hom.toLinearMap =
      (TensorProduct.comm ℚ X.carrier Y.carrier).toLinearMap := rfl

/-- **The braided category of pure rational Hodge structures of weight `0`.**
Naturality and both hexagon identities reduce, after `hodgeHom_ext`, to
identities of linear maps that hold by `rfl` on elementary tensors. -/
noncomputable instance braidedCategory : BraidedCategory (HodgeStructCat.{0} 0) where
  braiding := braidingIso
  braiding_naturality_right := by
    intro X Y Z f
    apply hodgeHom_ext
    exact TensorProduct.ext' fun _ _ => rfl
  braiding_naturality_left := by
    intro X Y f Z
    apply hodgeHom_ext
    exact TensorProduct.ext' fun _ _ => rfl
  hexagon_forward := by
    intro X Y Z
    apply hodgeHom_ext
    exact TensorProduct.ext_threefold fun _ _ _ => rfl
  hexagon_reverse := by
    intro X Y Z
    apply hodgeHom_ext
    exact TensorProduct.ext_threefold' fun _ _ _ => rfl

/-! ## The symmetric structure -/

/-- **The symmetric monoidal category of pure rational Hodge structures of
weight `0`.** The symmetry axiom `β ≫ β = 𝟙` is the involutivity of the
braiding (`Braiding.lean`'s `braidHom_braidHom`, here re-proved by `rfl` on
elementary tensors through the bundled instance). -/
noncomputable instance symmetricCategory :
    SymmetricCategory (HodgeStructCat.{0} 0) where
  symmetry := by
    intro X Y
    apply hodgeHom_ext
    exact TensorProduct.ext' fun _ _ => rfl

/-! ## The fiber functor at weight zero

The forgetful functor of `Forget.lean`, at weight `0` and universe `0`, lands
in the symmetric monoidal category `ModuleCat ℚ`. It sends the Hodge tensor
product *literally* to the module tensor product (both are
`ModuleCat.of ℚ (V ⊗[ℚ] W)` on carriers), and the Hodge unit `ℚ(0)` literally
to the monoidal unit `ModuleCat.of ℚ ℚ`, so the structure isomorphisms `ε` and
`μ` of the monoidal-functor structure are identities. -/

/-- **The fiber functor**: the forgetful functor from pure rational Hodge
structures of weight `0` to `ℚ`-vector spaces. -/
noncomputable abbrev fiberFunctor : HodgeStructCat.{0} 0 ⥤ ModuleCat.{0} ℚ :=
  toModuleCat

/-- The core monoidal structure on the fiber functor: `ε` and `μ` are
identity isomorphisms, and all five coherence conditions reduce to `rfl` on
elementary tensors. -/
noncomputable def fiberFunctorCoreMonoidal : fiberFunctor.CoreMonoidal where
  εIso := Iso.refl _
  μIso X Y := Iso.refl _
  μIso_hom_natural_left := by
    intro X Y f X'
    apply ModuleCat.hom_ext
    exact TensorProduct.ext' fun _ _ => rfl
  μIso_hom_natural_right := by
    intro X Y X' f
    apply ModuleCat.hom_ext
    exact TensorProduct.ext' fun _ _ => rfl
  associativity := by
    intro X Y Z
    apply ModuleCat.hom_ext
    exact TensorProduct.ext_threefold fun _ _ _ => rfl
  left_unitality := by
    intro X
    apply ModuleCat.hom_ext
    exact TensorProduct.ext' fun _ _ => rfl
  right_unitality := by
    intro X
    apply ModuleCat.hom_ext
    exact TensorProduct.ext' fun _ _ => rfl

/-- **The fiber functor is monoidal** (in the current Mathlib API: the
`Functor.Monoidal` class, induced from the core structure). -/
noncomputable instance fiberFunctorMonoidal : fiberFunctor.Monoidal :=
  fiberFunctorCoreMonoidal.toMonoidal

/-- **The fiber functor is braided**: it intertwines the braiding of Hodge
structures with the braiding of `ℚ`-vector spaces (both are induced by
`TensorProduct.comm`, so the compatibility square is `rfl` on elementary
tensors). Since both categories are symmetric, this says the fiber functor is
a symmetric monoidal functor. -/
noncomputable instance fiberFunctorBraided : fiberFunctor.Braided where
  braided := by
    intro X Y
    apply ModuleCat.hom_ext
    exact TensorProduct.ext' fun _ _ => rfl

/-- **The fiber functor is faithful** (restatement at weight `0` of the
instance of `Forget.lean`). -/
theorem fiberFunctor_faithful : fiberFunctor.Faithful := inferInstance

/-! ## Exactness of the forgetful functor, at every weight

`AbelianInstance.lean` realizes the kernel and cokernel of a morphism of
Hodge structures *on* the kernel and cokernel structures, whose carriers are
`↥(ker f_ℚ)` and `W ⧸ range f_ℚ`. The forgetful functor therefore maps the
concrete (co)kernel (co)forks to the concrete (co)kernel (co)forks of
`ModuleCat ℚ`, which are (co)limiting; preservation of all finite limits and
colimits follows from the preadditive machinery
(`Functor.preservesFiniteLimits_of_preservesKernels` and its dual). Everything
here is universe-polymorphic and holds at every weight. -/

section Exactness

universe u

variable {n : ℤ}

/-- The forgetful functor is additive: it is literally additive on underlying
linear maps. -/
instance toModuleCat_additive :
    (toModuleCat : HodgeStructCat.{u} n ⥤ ModuleCat.{u} ℚ).Additive where
  map_add := ModuleCat.hom_ext rfl

/-- The image of the concrete kernel fork composes to zero. -/
theorem map_kernelι_comp {X Y : HodgeStructCat.{u} n} (f : X ⟶ Y) :
    toModuleCat.map (kernelι f) ≫ toModuleCat.map f = 0 :=
  ModuleCat.hom_ext (HodgeHom.toLinearMap_comp_kernelIncl f)

/-- The image under the forgetful functor of the concrete kernel fork of
`AbelianInstance.lean` is a limit kernel fork in `ModuleCat ℚ`: its point is
(the module of) `ker f_ℚ` and its `ι` is the submodule inclusion, so the
universal property is the corestriction to the kernel. -/
noncomputable def mapKernelForkIsLimit {X Y : HodgeStructCat.{u} n}
    (f : X ⟶ Y) :
    IsLimit (KernelFork.ofι (toModuleCat.map (kernelι f))
      (map_kernelι_comp f) : KernelFork (toModuleCat.map f)) :=
  KernelFork.IsLimit.ofι _ _
    (fun {W'} g' hg' =>
      ModuleCat.ofHom (LinearMap.codRestrict (LinearMap.ker f.toLinearMap)
        g'.hom (fun p => LinearMap.mem_ker.mpr (LinearMap.congr_fun
          (congrArg ModuleCat.Hom.hom hg' :
            f.toLinearMap.comp g'.hom = 0) p))))
    (fun {W'} g' _ =>
      ModuleCat.hom_ext (LinearMap.subtype_comp_codRestrict _ _ _))
    (fun {W'} g' _ m hm => by
      have h1 : (LinearMap.ker f.toLinearMap).subtype.comp m.hom = g'.hom :=
        congrArg ModuleCat.Hom.hom hm
      apply ModuleCat.hom_ext
      refine LinearMap.ext fun p => Subtype.ext ?_
      exact LinearMap.congr_fun h1 p)

/-- **The forgetful functor preserves kernels**: the concrete kernel fork is
limiting in `HodgeStructCat n` and its image is limiting in `ModuleCat ℚ`. -/
instance toModuleCat_preservesKernels {X Y : HodgeStructCat.{u} n}
    (f : X ⟶ Y) :
    PreservesLimit (parallelPair f 0)
      (toModuleCat : HodgeStructCat.{u} n ⥤ ModuleCat.{u} ℚ) :=
  preservesLimit_of_preserves_limit_cone (kernelForkIsLimit f)
    ((isLimitMapConeForkEquiv' toModuleCat (kernelι_comp f)).symm
      (mapKernelForkIsLimit f))

/-- The image of the concrete cokernel cofork composes to zero. -/
theorem map_comp_cokernelπ {X Y : HodgeStructCat.{u} n} (f : X ⟶ Y) :
    toModuleCat.map f ≫ toModuleCat.map (cokernelπ f) = 0 :=
  ModuleCat.hom_ext (HodgeHom.cokernelProj_comp_toLinearMap f)

/-- The image under the forgetful functor of the concrete cokernel cofork of
`AbelianInstance.lean` is a colimit cokernel cofork in `ModuleCat ℚ`: its
point is (the module of) `W ⧸ range f_ℚ` and its `π` is the quotient
projection, so the universal property is descent along the quotient. -/
noncomputable def mapCokernelCoforkIsColimit {X Y : HodgeStructCat.{u} n}
    (f : X ⟶ Y) :
    IsColimit (CokernelCofork.ofπ (toModuleCat.map (cokernelπ f))
      (map_comp_cokernelπ f) : CokernelCofork (toModuleCat.map f)) :=
  CokernelCofork.IsColimit.ofπ _ _
    (fun {Z'} g' hg' =>
      ModuleCat.ofHom ((LinearMap.range f.toLinearMap).liftQ g'.hom
        (LinearMap.range_le_ker_iff.mpr
          (congrArg ModuleCat.Hom.hom hg' :
            g'.hom.comp f.toLinearMap = 0))))
    (fun {Z'} g' _ => ModuleCat.hom_ext (Submodule.liftQ_mkQ _ _ _))
    (fun {Z'} g' _ m hm => by
      have h1 : m.hom.comp (LinearMap.range f.toLinearMap).mkQ = g'.hom :=
        congrArg ModuleCat.Hom.hom hm
      apply ModuleCat.hom_ext
      refine Submodule.linearMap_qext _ ?_
      exact h1.trans (Submodule.liftQ_mkQ _ _ _).symm)

/-- **The forgetful functor preserves cokernels.** -/
instance toModuleCat_preservesCokernels {X Y : HodgeStructCat.{u} n}
    (f : X ⟶ Y) :
    PreservesColimit (parallelPair f 0)
      (toModuleCat : HodgeStructCat.{u} n ⥤ ModuleCat.{u} ℚ) :=
  preservesColimit_of_preserves_colimit_cocone (cokernelCoforkIsColimit f)
    ((isColimitMapCoconeCoforkEquiv' toModuleCat (comp_cokernelπ f)).symm
      (mapCokernelCoforkIsColimit f))

/-- **The forgetful functor is left exact**: it preserves all finite
limits, at every weight and universe. -/
instance toModuleCat_preservesFiniteLimits :
    PreservesFiniteLimits
      (toModuleCat : HodgeStructCat.{u} n ⥤ ModuleCat.{u} ℚ) :=
  Functor.preservesFiniteLimits_of_preservesKernels toModuleCat

/-- **The forgetful functor is right exact**: it preserves all finite
colimits, at every weight and universe. Together with left exactness, the
forgetful functor (in particular the weight-0 fiber functor) is exact. -/
instance toModuleCat_preservesFiniteColimits :
    PreservesFiniteColimits
      (toModuleCat : HodgeStructCat.{u} n ⥤ ModuleCat.{u} ℚ) :=
  Functor.preservesFiniteColimits_of_preservesCokernels toModuleCat

end Exactness

end HodgeStructCat

#check @HodgeStructCat.braidingIso
#check @HodgeStructCat.braidedCategory
#check @HodgeStructCat.symmetricCategory
#check @HodgeStructCat.fiberFunctorCoreMonoidal
#check @HodgeStructCat.fiberFunctorMonoidal
#check @HodgeStructCat.fiberFunctorBraided
#check @HodgeStructCat.fiberFunctor_faithful
#check @HodgeStructCat.toModuleCat_preservesFiniteLimits
#check @HodgeStructCat.toModuleCat_preservesFiniteColimits

end HodgePilot
