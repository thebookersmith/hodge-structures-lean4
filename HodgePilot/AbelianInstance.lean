import HodgePilot.Abelian
import HodgePilot.Additive

/-! # The bundled abelian instance: `CategoryTheory.Abelian (HodgeStructCat n)`

`Abelian.lean` proved the mathematics (strictness; kernel/cokernel/image/
coimage Hodge structures; bijectivity of the coimage→image comparison) and
`Additive.lean` the additive packaging (preadditivity, zero object, binary
biproducts). This file supplies the remaining categorical bookkeeping:

* universal property of the kernel: `HodgeHom.kernelLift` with factorization
  (`kernelIncl_comp_kernelLift`) and uniqueness (`kernelLift_unique`), packaged
  as `Limits.HasKernels (HodgeStructCat n)`;
* dually `HodgeHom.cokernelDesc` → `Limits.HasCokernels (HodgeStructCat n)`;
* a bijective morphism of `HodgeStructCat n` is an isomorphism
  (`isoOfBijective`, `isIso_of_bijective`, `isIso_iff_bijective`) — via
  Rigidity's `HodgeHom.inverse`;
* `Limits.HasFiniteProducts` from the biproducts and the zero object;
* the abstract coimage–image comparison of Mathlib is bijective on underlying
  maps (`coimageImageComparison_toLinearMap_bijective`), hence an isomorphism,
  and `CategoryTheory.Abelian (HodgeStructCat n)` follows by
  `Abelian.ofCoimageImageComparisonIsIso`.

The comparison is *not* identified term-by-term with our concrete
`HodgeHom.coimageToImage`; instead we prove bijectivity abstractly. The
cone-point isomorphisms `kernelIso`/`cokernelIso` identify Mathlib's chosen
`kernel f`/`cokernel f` with our concrete objects, which pins down the range
of `kernel.ι f` (it is `ker f_ℚ`) and the kernel of `cokernel.π f` (it is
`range f_ℚ`); a four-object linear factorization lemma
(`bijective_of_factorization`, an upstream candidate) then forces the
comparison to be bijective. Everything is universe-polymorphic: the instance
holds for `HodgeStructCat.{u} n` at every universe `u` and every weight `n`
(no analogue of the weight/universe constraint of the monoidal instance). -/

open scoped TensorProduct

open CategoryTheory Limits

noncomputable section

namespace HodgePilot

/-! ## Universal property of the kernel, at the `HodgeHom` level -/

section KernelUniversal

variable {n : ℤ} {V W P : Type*}
  [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V]
  [AddCommGroup W] [Module ℚ W] [Module.Finite ℚ W]
  [AddCommGroup P] [Module ℚ P] [Module.Finite ℚ P]
  {hV : QHodgeStructure n V} {hW : QHodgeStructure n W}
  {hP : QHodgeStructure n P}

/-- **Universal lift into the kernel.** A morphism `g` of Hodge structures
with `f ∘ g = 0` factors through the kernel Hodge structure of `f`: the
corestriction of `g` to `ker f` maps pieces into pieces because including a
piece of the kernel back into the ambient space computes `g_ℂ`. -/
def HodgeHom.kernelLift (f : HodgeHom hV hW) (g : HodgeHom hP hV)
    (hg : f.toLinearMap.comp g.toLinearMap = 0) : HodgeHom hP f.kernel where
  toLinearMap := LinearMap.codRestrict (LinearMap.ker f.toLinearMap)
    g.toLinearMap (fun p => LinearMap.mem_ker.mpr (LinearMap.congr_fun hg p))
  maps_pieces pq := by
    rintro - ⟨u, hu, rfl⟩
    rw [HodgeHom.kernel_H, Submodule.mem_comap]
    have h : (((LinearMap.ker f.toLinearMap).subtype.comp
        (LinearMap.codRestrict (LinearMap.ker f.toLinearMap) g.toLinearMap
          fun p => LinearMap.mem_ker.mpr
            (LinearMap.congr_fun hg p))).baseChange ℂ) u
        = g.toLinearMap.baseChange ℂ u := by
      rw [LinearMap.subtype_comp_codRestrict]
    rw [LinearMap.baseChange_comp, LinearMap.comp_apply] at h
    rw [h]
    exact g.maps_pieces pq (Submodule.mem_map_of_mem hu)

@[simp] theorem HodgeHom.kernelLift_toLinearMap (f : HodgeHom hV hW)
    (g : HodgeHom hP hV) (hg : f.toLinearMap.comp g.toLinearMap = 0) :
    (f.kernelLift g hg).toLinearMap
      = LinearMap.codRestrict (LinearMap.ker f.toLinearMap) g.toLinearMap
          (fun p => LinearMap.mem_ker.mpr (LinearMap.congr_fun hg p)) := rfl

/-- The kernel lift factors `g` through the kernel inclusion. -/
theorem HodgeHom.kernelIncl_comp_kernelLift (f : HodgeHom hV hW)
    (g : HodgeHom hP hV) (hg : f.toLinearMap.comp g.toLinearMap = 0) :
    f.kernelIncl.comp (f.kernelLift g hg) = g :=
  HodgeHom.ext (LinearMap.subtype_comp_codRestrict _ _ _)

/-- The kernel lift is the unique factorization through the kernel
inclusion. -/
theorem HodgeHom.kernelLift_unique (f : HodgeHom hV hW) (g : HodgeHom hP hV)
    (hg : f.toLinearMap.comp g.toLinearMap = 0) (m : HodgeHom hP f.kernel)
    (hm : f.kernelIncl.comp m = g) : m = f.kernelLift g hg := by
  have h1 : (LinearMap.ker f.toLinearMap).subtype.comp m.toLinearMap
      = g.toLinearMap := congrArg HodgeHom.toLinearMap hm
  apply HodgeHom.ext
  refine LinearMap.ext fun p => Subtype.ext ?_
  rw [HodgeHom.kernelLift_toLinearMap, LinearMap.codRestrict_apply]
  exact LinearMap.congr_fun h1 p

end KernelUniversal

/-! ## Universal property of the cokernel, at the `HodgeHom` level -/

section CokernelUniversal

variable {n : ℤ} {V W P : Type*}
  [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V]
  [AddCommGroup W] [Module ℚ W] [Module.Finite ℚ W]
  [AddCommGroup P] [Module ℚ P] [Module.Finite ℚ P]
  {hV : QHodgeStructure n V} {hW : QHodgeStructure n W}
  {hP : QHodgeStructure n P}

/-- **Universal descent from the cokernel.** A morphism `g` of Hodge
structures with `g ∘ f = 0` descends to the cokernel Hodge structure of `f`:
the descent of `g` along the quotient by `range f` maps pieces into pieces
because precomposing with the projection computes `g_ℂ`. -/
def HodgeHom.cokernelDesc (f : HodgeHom hV hW) (g : HodgeHom hW hP)
    (hg : g.toLinearMap.comp f.toLinearMap = 0) : HodgeHom f.cokernel hP where
  toLinearMap := (LinearMap.range f.toLinearMap).liftQ g.toLinearMap
    (LinearMap.range_le_ker_iff.mpr hg)
  maps_pieces pq := by
    rw [HodgeHom.cokernel_H]
    rintro - ⟨-, ⟨w, hw, rfl⟩, rfl⟩
    have h : ((((LinearMap.range f.toLinearMap).liftQ g.toLinearMap
        (LinearMap.range_le_ker_iff.mpr hg)).comp
          (LinearMap.range f.toLinearMap).mkQ).baseChange ℂ) w
        = g.toLinearMap.baseChange ℂ w := by
      rw [Submodule.liftQ_mkQ]
    rw [LinearMap.baseChange_comp, LinearMap.comp_apply] at h
    rw [h]
    exact g.maps_pieces pq (Submodule.mem_map_of_mem hw)

@[simp] theorem HodgeHom.cokernelDesc_toLinearMap (f : HodgeHom hV hW)
    (g : HodgeHom hW hP) (hg : g.toLinearMap.comp f.toLinearMap = 0) :
    (f.cokernelDesc g hg).toLinearMap
      = (LinearMap.range f.toLinearMap).liftQ g.toLinearMap
          (LinearMap.range_le_ker_iff.mpr hg) := rfl

/-- The cokernel descent factors `g` through the cokernel projection. -/
theorem HodgeHom.cokernelDesc_comp_cokernelProj (f : HodgeHom hV hW)
    (g : HodgeHom hW hP) (hg : g.toLinearMap.comp f.toLinearMap = 0) :
    (f.cokernelDesc g hg).comp f.cokernelProj = g :=
  HodgeHom.ext
    (Submodule.liftQ_mkQ _ g.toLinearMap (LinearMap.range_le_ker_iff.mpr hg))

/-- The cokernel descent is the unique factorization through the cokernel
projection. -/
theorem HodgeHom.cokernelDesc_unique (f : HodgeHom hV hW) (g : HodgeHom hW hP)
    (hg : g.toLinearMap.comp f.toLinearMap = 0) (m : HodgeHom f.cokernel hP)
    (hm : m.comp f.cokernelProj = g) : m = f.cokernelDesc g hg := by
  have h1 : m.toLinearMap.comp (LinearMap.range f.toLinearMap).mkQ
      = g.toLinearMap := congrArg HodgeHom.toLinearMap hm
  apply HodgeHom.ext
  refine Submodule.linearMap_qext _ ?_
  rw [h1, HodgeHom.cokernelDesc_toLinearMap, Submodule.liftQ_mkQ]

end CokernelUniversal

/-! ## A four-object factorization lemma

General-purpose (upstream candidate): if `g` factors as `ι ∘ φ ∘ π` with `π`
surjective onto the middle, `ι` injective from the middle, `ker π = ker g`
and `range ι = range g`, then the middle map `φ` is bijective. This is
exactly the shape of the abelian coimage–image comparison. -/

section Factorization

variable {R : Type*} [Ring R] {M₀ M₁ M₂ M₃ : Type*}
  [AddCommGroup M₀] [Module R M₀] [AddCommGroup M₁] [Module R M₁]
  [AddCommGroup M₂] [Module R M₂] [AddCommGroup M₃] [Module R M₃]

/-- If `g = ι ∘ φ ∘ π` with `π` surjective, `ι` injective, `ker π = ker g`
and `range ι = range g`, then `φ` is bijective. -/
theorem bijective_of_factorization {π : M₀ →ₗ[R] M₁} {φ : M₁ →ₗ[R] M₂}
    {ι : M₂ →ₗ[R] M₃} {g : M₀ →ₗ[R] M₃} (hfac : (ι.comp φ).comp π = g)
    (hπ : Function.Surjective π) (hι : Function.Injective ι)
    (hker : LinearMap.ker π = LinearMap.ker g)
    (hrange : LinearMap.range ι = LinearMap.range g) :
    Function.Bijective φ := by
  have hfac' : ∀ a, ι (φ (π a)) = g a := fun a => LinearMap.congr_fun hfac a
  constructor
  · intro b b' hb
    obtain ⟨a, rfl⟩ := hπ b
    obtain ⟨a', rfl⟩ := hπ b'
    have hg0 : g (a - a') = 0 := by
      rw [map_sub, ← hfac' a, ← hfac' a', hb, sub_self]
    have hmem : a - a' ∈ LinearMap.ker π := by
      rw [hker]
      exact LinearMap.mem_ker.mpr hg0
    rw [LinearMap.mem_ker, map_sub, sub_eq_zero] at hmem
    exact hmem
  · intro c
    have hc : ι c ∈ LinearMap.range g := by
      rw [← hrange]
      exact LinearMap.mem_range_self ι c
    obtain ⟨a, ha⟩ := LinearMap.mem_range.mp hc
    refine ⟨π a, hι ?_⟩
    rw [hfac' a]
    exact ha

end Factorization

/-! ## Kernels and cokernels in `HodgeStructCat n` -/

universe u

namespace HodgeStructCat

variable {n : ℤ}

/-- Transport an equality of morphisms of `HodgeStructCat n` to the
underlying linear maps (elaboration-friendly wrapper around `congrArg`). -/
theorem toLinearMap_congr {X Y : HodgeStructCat.{u} n} {f g : X ⟶ Y}
    (h : f = g) : f.toLinearMap = g.toLinearMap := by rw [h]

/-- The kernel object of a morphism of `HodgeStructCat n`: the kernel Hodge
structure of `Abelian.lean`, bundled. -/
def kernelObj {X Y : HodgeStructCat.{u} n} (f : X ⟶ Y) :
    HodgeStructCat.{u} n :=
  HodgeStructCat.of ↥(LinearMap.ker f.toLinearMap) f.kernel

/-- The kernel inclusion, as a morphism of `HodgeStructCat n`. -/
def kernelι {X Y : HodgeStructCat.{u} n} (f : X ⟶ Y) : kernelObj f ⟶ X :=
  f.kernelIncl

theorem kernelι_comp {X Y : HodgeStructCat.{u} n} (f : X ⟶ Y) :
    kernelι f ≫ f = 0 :=
  hodgeHom_ext f.toLinearMap_comp_kernelIncl

/-- The concrete kernel fork on `kernelObj f`. -/
def kernelFork {X Y : HodgeStructCat.{u} n} (f : X ⟶ Y) : KernelFork f :=
  KernelFork.ofι (kernelι f) (kernelι_comp f)

/-- The concrete kernel fork is limiting: morphisms with vanishing composite
factor uniquely through the kernel inclusion. -/
def kernelForkIsLimit {X Y : HodgeStructCat.{u} n} (f : X ⟶ Y) :
    IsLimit (kernelFork f) :=
  KernelFork.IsLimit.ofι (kernelι f) (kernelι_comp f)
    (fun {_} g' hg' => f.kernelLift g' (toLinearMap_congr hg'))
    (fun {_} g' _ => f.kernelIncl_comp_kernelLift g' _)
    (fun {_} g' _ m hm => f.kernelLift_unique g' _ m hm)

instance hasKernels : HasKernels (HodgeStructCat.{u} n) where
  has_limit f := HasLimit.mk ⟨kernelFork f, kernelForkIsLimit f⟩

/-- The cokernel object of a morphism of `HodgeStructCat n`: the cokernel
Hodge structure of `Abelian.lean`, bundled. -/
def cokernelObj {X Y : HodgeStructCat.{u} n} (f : X ⟶ Y) :
    HodgeStructCat.{u} n :=
  HodgeStructCat.of (Y.carrier ⧸ LinearMap.range f.toLinearMap) f.cokernel

/-- The cokernel projection, as a morphism of `HodgeStructCat n`. -/
def cokernelπ {X Y : HodgeStructCat.{u} n} (f : X ⟶ Y) : Y ⟶ cokernelObj f :=
  f.cokernelProj

theorem comp_cokernelπ {X Y : HodgeStructCat.{u} n} (f : X ⟶ Y) :
    f ≫ cokernelπ f = 0 :=
  hodgeHom_ext f.cokernelProj_comp_toLinearMap

/-- The concrete cokernel cofork on `cokernelObj f`. -/
def cokernelCofork {X Y : HodgeStructCat.{u} n} (f : X ⟶ Y) :
    CokernelCofork f :=
  CokernelCofork.ofπ (cokernelπ f) (comp_cokernelπ f)

/-- The concrete cokernel cofork is colimiting: morphisms annihilating the
image descend uniquely along the cokernel projection. -/
def cokernelCoforkIsColimit {X Y : HodgeStructCat.{u} n} (f : X ⟶ Y) :
    IsColimit (cokernelCofork f) :=
  CokernelCofork.IsColimit.ofπ (cokernelπ f) (comp_cokernelπ f)
    (fun {_} g' hg' => f.cokernelDesc g' (toLinearMap_congr hg'))
    (fun {_} g' _ => f.cokernelDesc_comp_cokernelProj g' _)
    (fun {_} g' _ m hm => f.cokernelDesc_unique g' _ m hm)

instance hasCokernels : HasCokernels (HodgeStructCat.{u} n) where
  has_colimit f := HasColimit.mk ⟨cokernelCofork f, cokernelCoforkIsColimit f⟩

instance hasFiniteProducts : HasFiniteProducts (HodgeStructCat.{u} n) :=
  hasFiniteProducts_of_has_binary_and_terminal

/-! ## Bijective morphisms are isomorphisms -/

/-- The underlying linear map of (the `hom` of) an isomorphism of
`HodgeStructCat n` is bijective. -/
theorem iso_hom_toLinearMap_bijective {X Y : HodgeStructCat.{u} n}
    (I : X ≅ Y) : Function.Bijective I.hom.toLinearMap := by
  have h1 : I.inv.toLinearMap.comp I.hom.toLinearMap = LinearMap.id :=
    congrArg HodgeHom.toLinearMap I.hom_inv_id
  have h2 : I.hom.toLinearMap.comp I.inv.toLinearMap = LinearMap.id :=
    congrArg HodgeHom.toLinearMap I.inv_hom_id
  exact Function.bijective_iff_has_inverse.mpr
    ⟨⇑I.inv.toLinearMap, fun x => LinearMap.congr_fun h1 x,
      fun x => LinearMap.congr_fun h2 x⟩

/-- The underlying linear map of the `inv` of an isomorphism of
`HodgeStructCat n` is bijective. -/
theorem iso_inv_toLinearMap_bijective {X Y : HodgeStructCat.{u} n}
    (I : X ≅ Y) : Function.Bijective I.inv.toLinearMap :=
  iso_hom_toLinearMap_bijective I.symm

/-- A morphism of `HodgeStructCat n` with bijective underlying linear map is
an isomorphism: the linear inverse is again a morphism of Hodge structures
by strictness (`HodgeHom.inverse`). -/
def isoOfBijective {X Y : HodgeStructCat.{u} n} (f : X ⟶ Y)
    (hf : Function.Bijective f.toLinearMap) : X ≅ Y where
  hom := f
  inv := f.inverse (LinearEquiv.ofBijective f.toLinearMap hf)
    (LinearMap.ext fun _ => rfl)
  hom_inv_id := by
    apply hodgeHom_ext
    refine LinearMap.ext fun v => ?_
    exact (LinearEquiv.ofBijective f.toLinearMap hf).symm_apply_apply v
  inv_hom_id := by
    apply hodgeHom_ext
    refine LinearMap.ext fun w => ?_
    exact (LinearEquiv.ofBijective f.toLinearMap hf).apply_symm_apply w

theorem isIso_of_bijective {X Y : HodgeStructCat.{u} n} (f : X ⟶ Y)
    (hf : Function.Bijective f.toLinearMap) : IsIso f :=
  (isoOfBijective f hf).isIso_hom

/-- A morphism of `HodgeStructCat n` is an isomorphism iff its underlying
linear map is bijective. -/
theorem isIso_iff_bijective {X Y : HodgeStructCat.{u} n} (f : X ⟶ Y) :
    IsIso f ↔ Function.Bijective f.toLinearMap :=
  ⟨fun _ => iso_hom_toLinearMap_bijective (asIso f),
    fun hf => isIso_of_bijective f hf⟩

/-! ## The chosen kernel and cokernel, concretely

Mathlib's `kernel f` and `cokernel f` are chosen by choice among all limit
cones; the cone-point isomorphisms identify them with our concrete objects,
which pins down the underlying linear maps of `kernel.ι f` and
`cokernel.π f` up to composition with a bijection. -/

/-- The concrete kernel inclusion is injective on underlying maps (it *is*
the submodule inclusion, up to the bundled instances). -/
theorem kernelι_toLinearMap_injective {X Y : HodgeStructCat.{u} n}
    (f : X ⟶ Y) : Function.Injective (kernelι f).toLinearMap :=
  Submodule.injective_subtype _

/-- The concrete kernel inclusion has range `ker f_ℚ`. -/
theorem range_kernelι_toLinearMap {X Y : HodgeStructCat.{u} n} (f : X ⟶ Y) :
    LinearMap.range (kernelι f).toLinearMap = LinearMap.ker f.toLinearMap :=
  Submodule.range_subtype _

/-- Mathlib's chosen kernel is isomorphic to the concrete kernel object. -/
def kernelIso {X Y : HodgeStructCat.{u} n} (f : X ⟶ Y) :
    kernel f ≅ kernelObj f :=
  limit.isoLimitCone ⟨kernelFork f, kernelForkIsLimit f⟩

theorem kernelIso_hom_comp_kernelι {X Y : HodgeStructCat.{u} n} (f : X ⟶ Y) :
    (kernelIso f).hom ≫ kernelι f = kernel.ι f :=
  limit.isoLimitCone_hom_π ⟨kernelFork f, kernelForkIsLimit f⟩
    WalkingParallelPair.zero

theorem kernel_ι_toLinearMap_injective {X Y : HodgeStructCat.{u} n}
    (f : X ⟶ Y) : Function.Injective (kernel.ι f).toLinearMap := by
  have h : (kernelι f).toLinearMap.comp (kernelIso f).hom.toLinearMap
      = (kernel.ι f).toLinearMap :=
    congrArg HodgeHom.toLinearMap (kernelIso_hom_comp_kernelι f)
  rw [← h, LinearMap.coe_comp]
  exact (kernelι_toLinearMap_injective f).comp
    (iso_hom_toLinearMap_bijective (kernelIso f)).injective

/-- The chosen `kernel.ι f` has the expected range: `ker f_ℚ`. -/
theorem range_kernel_ι_toLinearMap {X Y : HodgeStructCat.{u} n} (f : X ⟶ Y) :
    LinearMap.range (kernel.ι f).toLinearMap = LinearMap.ker f.toLinearMap := by
  have h : (kernelι f).toLinearMap.comp (kernelIso f).hom.toLinearMap
      = (kernel.ι f).toLinearMap :=
    congrArg HodgeHom.toLinearMap (kernelIso_hom_comp_kernelι f)
  rw [← h, LinearMap.range_comp_of_range_eq_top _
    (LinearMap.range_eq_top.mpr
      (iso_hom_toLinearMap_bijective (kernelIso f)).surjective)]
  exact range_kernelι_toLinearMap f

/-- The concrete cokernel projection is surjective on underlying maps (it
*is* the quotient projection, up to the bundled instances). -/
theorem cokernelπ_toLinearMap_surjective {X Y : HodgeStructCat.{u} n}
    (f : X ⟶ Y) : Function.Surjective (cokernelπ f).toLinearMap :=
  Submodule.mkQ_surjective _

/-- The concrete cokernel projection has kernel `range f_ℚ`. -/
theorem ker_cokernelπ_toLinearMap {X Y : HodgeStructCat.{u} n} (f : X ⟶ Y) :
    LinearMap.ker (cokernelπ f).toLinearMap = LinearMap.range f.toLinearMap :=
  Submodule.ker_mkQ _

/-- Mathlib's chosen cokernel is isomorphic to the concrete cokernel
object. -/
def cokernelIso {X Y : HodgeStructCat.{u} n} (f : X ⟶ Y) :
    cokernel f ≅ cokernelObj f :=
  colimit.isoColimitCocone ⟨cokernelCofork f, cokernelCoforkIsColimit f⟩

theorem cokernelπ_comp_cokernelIso_inv {X Y : HodgeStructCat.{u} n}
    (f : X ⟶ Y) : cokernelπ f ≫ (cokernelIso f).inv = cokernel.π f :=
  colimit.isoColimitCocone_ι_inv ⟨cokernelCofork f, cokernelCoforkIsColimit f⟩
    WalkingParallelPair.one

theorem cokernel_π_toLinearMap_surjective {X Y : HodgeStructCat.{u} n}
    (f : X ⟶ Y) : Function.Surjective (cokernel.π f).toLinearMap := by
  have h : (cokernelIso f).inv.toLinearMap.comp (cokernelπ f).toLinearMap
      = (cokernel.π f).toLinearMap :=
    congrArg HodgeHom.toLinearMap (cokernelπ_comp_cokernelIso_inv f)
  rw [← h, LinearMap.coe_comp]
  exact (iso_inv_toLinearMap_bijective (cokernelIso f)).surjective.comp
    (cokernelπ_toLinearMap_surjective f)

/-- The chosen `cokernel.π f` has the expected kernel: `range f_ℚ`. -/
theorem ker_cokernel_π_toLinearMap {X Y : HodgeStructCat.{u} n} (f : X ⟶ Y) :
    LinearMap.ker (cokernel.π f).toLinearMap
      = LinearMap.range f.toLinearMap := by
  have h : (cokernelIso f).inv.toLinearMap.comp (cokernelπ f).toLinearMap
      = (cokernel.π f).toLinearMap :=
    congrArg HodgeHom.toLinearMap (cokernelπ_comp_cokernelIso_inv f)
  rw [← h, LinearMap.ker_comp,
    LinearMap.ker_eq_bot.mpr
      (iso_inv_toLinearMap_bijective (cokernelIso f)).injective,
    Submodule.comap_bot]
  exact ker_cokernelπ_toLinearMap f

/-! ## The abelian instance -/

/-- **The abstract coimage–image comparison is bijective on underlying
linear maps.** Its factorization `coimage.π f ≫ comparison ≫ image.ι f = f`
has surjective left leg with kernel `ker f_ℚ` and injective right leg with
range `range f_ℚ`, so the middle is bijective by
`bijective_of_factorization`. This is the abelian-category axiom for pure
Hodge structures, now at Mathlib's chosen (co)kernels. -/
theorem coimageImageComparison_toLinearMap_bijective
    {X Y : HodgeStructCat.{u} n} (f : X ⟶ Y) :
    Function.Bijective (Abelian.coimageImageComparison f).toLinearMap :=
  bijective_of_factorization
    (π := (Abelian.coimage.π f).toLinearMap)
    (φ := (Abelian.coimageImageComparison f).toLinearMap)
    (ι := (Abelian.image.ι f).toLinearMap)
    (g := f.toLinearMap)
    (congrArg HodgeHom.toLinearMap (Abelian.coimage_image_factorisation f))
    (cokernel_π_toLinearMap_surjective (kernel.ι f))
    (kernel_ι_toLinearMap_injective (cokernel.π f))
    ((ker_cokernel_π_toLinearMap (kernel.ι f)).trans
      (range_kernel_ι_toLinearMap f))
    ((range_kernel_ι_toLinearMap (cokernel.π f)).trans
      (ker_cokernel_π_toLinearMap f))

instance coimageImageComparison_isIso {X Y : HodgeStructCat.{u} n}
    (f : X ⟶ Y) : IsIso (Abelian.coimageImageComparison f) :=
  isIso_of_bijective _ (coimageImageComparison_toLinearMap_bijective f)

/-- **The category of pure rational Hodge structures of weight `n` is
abelian**, at every universe and every weight. -/
instance abelian : CategoryTheory.Abelian (HodgeStructCat.{u} n) :=
  Abelian.ofCoimageImageComparisonIsIso

-- Finite limits and colimits follow from Mathlib's instances on any
-- abelian category:
example : HasFiniteLimits (HodgeStructCat.{u} n) := inferInstance
example : HasFiniteColimits (HodgeStructCat.{u} n) := inferInstance

end HodgeStructCat

#check @HodgePilot.HodgeHom.kernelLift
#check @HodgePilot.HodgeHom.cokernelDesc
#check @HodgePilot.HodgeStructCat.hasKernels
#check @HodgePilot.HodgeStructCat.hasCokernels
#check @HodgePilot.HodgeStructCat.isIso_iff_bijective
#check @HodgePilot.HodgeStructCat.abelian

end HodgePilot
