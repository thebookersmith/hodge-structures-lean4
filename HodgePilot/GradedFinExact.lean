import HodgePilot.GradedFin
import Mathlib.CategoryTheory.Preadditive.LeftExact
import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology

/-! # Exactness of the `HodgeFamily` fiber functor

`GradedFin.lean` built the fiber functor `HodgeFamily.toModuleCat` (a
finitely-supported weight family goes to the direct sum of its components)
and proved it faithful; `GradedFinRigid.lean` upgraded it to a monoidal,
indeed braided, functor. This file supplies the one property of the
neutral-Tannakian ingredient list that was still deferred on `HodgeFamily`:
**exactness**.

The route is the `Symmetric.lean` recipe lifted from a fixed weight to the
direct sum: `GradedFin.lean` realizes kernels and cokernels *componentwise*
(the component of `kernelObj f` at weight `n` is the kernel Hodge structure
of `f n`, whose carrier is `ker (f n)_ℚ`, and dually for cokernels), and the
fiber functor sends a componentwise morphism to `DirectSum.lmap` of the
underlying linear maps. The image of the concrete kernel fork is therefore
the fork on `⨁ n, ker (f n)_ℚ` whose `ι` is the direct sum of the submodule
inclusions — a limit fork in `ModuleCat ℚ` (`mapKernelForkIsLimit`), the
lift being a corestriction pulled back along the linear equivalence of an
injective map onto its range. Dually, the image of the concrete cokernel
cofork is the cofork on `⨁ n, (Y_n ⧸ range (f n)_ℚ)` whose `π` is the
direct sum of the quotient projections — a colimit cofork
(`mapCokernelCoforkIsColimit`), the descent being assembled by the universal
property `DirectSum.toModule` from componentwise `Submodule.liftQ`s.

Main results (all bundled Mathlib instances on the fiber functor
`toModuleCat : HodgeFamily ⥤ ModuleCat ℚ`, at every universe):

* `HodgeFamily.toModuleCat_additive` — the fiber functor is additive;
* `HodgeFamily.toModuleCat_preservesKernels` /
  `HodgeFamily.toModuleCat_preservesCokernels` — it preserves kernels and
  cokernels;
* `HodgeFamily.toModuleCat_preservesFiniteLimits` /
  `HodgeFamily.toModuleCat_preservesFiniteColimits` — **the fiber functor
  is exact**: it preserves all finite limits and all finite colimits (via
  `Functor.preservesFiniteLimits_of_preservesKernels` and its dual);
* `HodgeFamily.toModuleCat_preservesHomology` — consequently it preserves
  homology of short complexes.

**Design note (instance-transparency discipline).** The carrier
`↑(toModuleCat.obj X)` elaborates with `ModuleCat`-bundled instances
(`(toModuleCat.obj X).isModule`, and even `ℚ`'s semiring through the normed
field), while the direct sum `⨁ n, (X.component n).carrier` carries
`Rat.semiring` and `DirectSum.instModule`. The two are definitionally equal
but *not* at instance transparency, so any tactic rewrite (`rw`/`simp`) on a
goal mixing the two spellings fails its motive check — the re-elaborated
coercion ledger gotcha. Every computation here therefore happens in
standalone lemmas stated purely at the direct-sum types, and each
`ModuleCat`-level fact is concluded in term mode (`ModuleCat.hom_ext`,
`congrArg`, `Eq.trans`, `exact`), where definitional equality is checked at
default transparency and always succeeds.

No claim beyond preservation of finite (co)limits is made; in particular
this file asserts nothing about reconstruction, and "Tannakian" appears
only in the sense of assembling the *ingredients* of a neutral Tannakian
category as separate bundled instances. -/

open scoped DirectSum

open CategoryTheory Limits

noncomputable section

universe u

namespace HodgePilot

namespace HodgeFamily

/-! ## The bridge lemma and additivity -/

/-- The underlying linear map of the image of a componentwise morphism under
the fiber functor is the direct sum of the componentwise linear maps (the
statement crosses the `toModuleCat.obj`/direct-sum boundary; the proof is
`rfl`). -/
theorem toModuleCat_map_hom {X Y : HodgeFamily.{u}} (f : X ⟶ Y) :
    (toModuleCat.map f).hom
      = DirectSum.lmap fun n => (f n).toLinearMap := rfl

/-- The direct sum of the componentwise linear maps of a sum of morphisms is
the sum of the direct sums (pure direct-sum statement). -/
theorem lmap_add_toLinearMap {X Y : HodgeFamily.{u}} (f g : X ⟶ Y) :
    (DirectSum.lmap fun n => ((f + g) n).toLinearMap)
      = (DirectSum.lmap fun n => (f n).toLinearMap)
        + (DirectSum.lmap fun n => (g n).toLinearMap) := by
  refine DirectSum.linearMap_ext _ fun n => LinearMap.ext fun v => ?_
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.add_apply,
    DirectSum.lmap_lof, add_apply, HodgeStructCat.add_toLinearMap, map_add]

/-- **The fiber functor is additive**: it sends sums of componentwise
morphisms to sums of linear maps. -/
instance toModuleCat_additive :
    (toModuleCat : HodgeFamily.{u} ⥤ ModuleCat.{u} ℚ).Additive where
  map_add := by
    intro X Y f g
    exact ModuleCat.hom_ext (lmap_add_toLinearMap f g)

/-! ## Preservation of kernels

The concrete kernel fork of `GradedFin.lean` has point `kernelObj f`, the
componentwise kernel family. Its image under the fiber functor is the fork
on `⨁ n, ker (f n)_ℚ` with `ι` the direct sum of the kernel inclusions. -/

section Kernels

variable {X Y : HodgeFamily.{u}} (f : X ⟶ Y)

/-- The weight-`n` kernel inclusion of a componentwise morphism is injective
(family-spelled restatement of `AbelianInstance.lean`). -/
theorem kernelι_component_injective (n : ℤ) :
    Function.Injective ((kernelι f) n).toLinearMap :=
  HodgeStructCat.kernelι_toLinearMap_injective (f n)

/-- The direct sum of the componentwise kernel inclusions is injective. -/
theorem lmap_kernelι_injective :
    Function.Injective (DirectSum.lmap fun n => ((kernelι f) n).toLinearMap) :=
  (DirectSum.lmap_injective _).mpr (kernelι_component_injective f)

/-- The composite of the direct sums of the kernel inclusions and of the
componentwise maps vanishes (pure direct-sum statement). -/
theorem lmap_comp_lmap_kernelι :
    (DirectSum.lmap fun n => (f n).toLinearMap).comp
      (DirectSum.lmap fun n => ((kernelι f) n).toLinearMap) = 0 := by
  refine DirectSum.linearMap_ext _ fun n => LinearMap.ext fun v => ?_
  simp only [LinearMap.coe_comp, Function.comp_apply, DirectSum.lmap_lof,
    LinearMap.zero_apply]
  have h0 : (f n).toLinearMap (((kernelι f) n).toLinearMap v) = 0 :=
    LinearMap.congr_fun (HodgeHom.toLinearMap_comp_kernelIncl (f n)) v
  exact (congrArg
    (DirectSum.lof ℚ ℤ (fun k => (Y.component k).carrier) n) h0).trans
    (map_zero _)

/-- The image of the concrete kernel fork composes to zero. -/
theorem map_kernelι_comp :
    toModuleCat.map (kernelι f) ≫ toModuleCat.map f = 0 :=
  ModuleCat.hom_ext (lmap_comp_lmap_kernelι f)

/-- A component killed by `f n` lies in the range of the weight-`n` kernel
inclusion. -/
theorem mem_range_kernelι_component {n : ℤ} {v : (X.component n).carrier}
    (hv : (f n).toLinearMap v = 0) :
    v ∈ LinearMap.range ((kernelι f) n).toLinearMap := by
  have h : LinearMap.range ((kernelι f) n).toLinearMap
      = LinearMap.ker (f n).toLinearMap :=
    HodgeStructCat.range_kernelι_toLinearMap (f n)
  rw [h]
  exact LinearMap.mem_ker.mpr hv

/-- An element of the direct sum killed by the direct sum of the
componentwise maps lies in the range of the direct sum of the kernel
inclusions (pure direct-sum statement). -/
theorem mem_range_lmap_kernelι (x : ⨁ n : ℤ, (X.component n).carrier)
    (hx : (DirectSum.lmap fun n => (f n).toLinearMap) x = 0) :
    x ∈ LinearMap.range
      (DirectSum.lmap fun n => ((kernelι f) n).toLinearMap) := by
  rw [DirectSum.range_lmap, Submodule.mem_comap, Submodule.mem_pi]
  intro n _
  refine mem_range_kernelι_component f ?_
  have h3 := congrArg
    (fun t : ⨁ k : ℤ, (Y.component k).carrier => t n) hx
  simpa using h3

/-- The corestriction of a test morphism vanishing against
`toModuleCat.map f` to the range of the direct sum of the kernel
inclusions. -/
def kernelCorestrict {W' : ModuleCat.{u} ℚ} (g' : W' ⟶ toModuleCat.obj X)
    (hg' : g' ≫ toModuleCat.map f = 0) :
    W' →ₗ[ℚ] LinearMap.range
      (DirectSum.lmap fun n => ((kernelι f) n).toLinearMap) :=
  LinearMap.codRestrict _ g'.hom fun w =>
    mem_range_lmap_kernelι f (g'.hom w)
      (LinearMap.congr_fun
        (congrArg ModuleCat.Hom.hom hg' :
          (DirectSum.lmap fun n => (f n).toLinearMap).comp g'.hom = 0) w)

/-- The universal lift into the image of the concrete kernel fork: the
corestriction of the test morphism, pulled back along the linear equivalence
of the (injective) direct sum of the kernel inclusions onto its range. -/
def kernelMapLift {W' : ModuleCat.{u} ℚ} (g' : W' ⟶ toModuleCat.obj X)
    (hg' : g' ≫ toModuleCat.map f = 0) :
    W' ⟶ toModuleCat.obj (kernelObj f) :=
  ModuleCat.ofHom
    ((LinearEquiv.ofInjective _ (lmap_kernelι_injective f)).symm.toLinearMap
      ∘ₗ kernelCorestrict f g' hg')

/-- The universal lift factors the test morphism through the image of the
kernel inclusion. -/
theorem kernelMapLift_comp {W' : ModuleCat.{u} ℚ}
    (g' : W' ⟶ toModuleCat.obj X) (hg' : g' ≫ toModuleCat.map f = 0) :
    kernelMapLift f g' hg' ≫ toModuleCat.map (kernelι f) = g' := by
  apply ModuleCat.hom_ext
  refine LinearMap.ext fun w => ?_
  exact (LinearEquiv.ofInjective_symm_apply _
      (h := lmap_kernelι_injective f) (kernelCorestrict f g' hg' w)).trans
    (LinearMap.codRestrict_apply _ g'.hom w)

/-- The universal lift is unique, by injectivity of the direct sum of the
kernel inclusions. -/
theorem kernelMapLift_unique {W' : ModuleCat.{u} ℚ}
    (g' : W' ⟶ toModuleCat.obj X) (hg' : g' ≫ toModuleCat.map f = 0)
    (m : W' ⟶ toModuleCat.obj (kernelObj f))
    (hm : m ≫ toModuleCat.map (kernelι f) = g') :
    m = kernelMapLift f g' hg' := by
  apply ModuleCat.hom_ext
  refine LinearMap.ext fun w => ?_
  apply lmap_kernelι_injective f
  have h1 : (DirectSum.lmap fun n => ((kernelι f) n).toLinearMap) (m.hom w)
      = g'.hom w :=
    LinearMap.congr_fun
      (congrArg ModuleCat.Hom.hom hm :
        (DirectSum.lmap fun n => ((kernelι f) n).toLinearMap).comp m.hom
          = g'.hom) w
  have h2 : (DirectSum.lmap fun n => ((kernelι f) n).toLinearMap)
        ((kernelMapLift f g' hg').hom w) = g'.hom w :=
    LinearMap.congr_fun
      (congrArg ModuleCat.Hom.hom (kernelMapLift_comp f g' hg') :
        (DirectSum.lmap fun n => ((kernelι f) n).toLinearMap).comp
          (kernelMapLift f g' hg').hom = g'.hom) w
  exact h1.trans h2.symm

/-- The image under the fiber functor of the concrete kernel fork of
`GradedFin.lean` is a limit kernel fork in `ModuleCat ℚ`. -/
def mapKernelForkIsLimit :
    IsLimit (KernelFork.ofι (toModuleCat.map (kernelι f))
      (map_kernelι_comp f) : KernelFork (toModuleCat.map f)) :=
  KernelFork.IsLimit.ofι _ _
    (fun g' hg' => kernelMapLift f g' hg')
    (fun g' hg' => kernelMapLift_comp f g' hg')
    (fun g' hg' m hm => kernelMapLift_unique f g' hg' m hm)

/-- **The fiber functor preserves kernels**: the concrete kernel fork is
limiting in `HodgeFamily` (`GradedFin.lean`) and its image is limiting in
`ModuleCat ℚ`. -/
instance toModuleCat_preservesKernels :
    PreservesLimit (parallelPair f 0)
      (toModuleCat : HodgeFamily.{u} ⥤ ModuleCat.{u} ℚ) :=
  preservesLimit_of_preserves_limit_cone (kernelForkIsLimit f)
    ((isLimitMapConeForkEquiv' toModuleCat (kernelι_comp f)).symm
      (mapKernelForkIsLimit f))

end Kernels

/-! ## Preservation of cokernels

Dually, the image of the concrete cokernel cofork is the cofork on
`⨁ n, (Y_n ⧸ range (f n)_ℚ)` with `π` the direct sum of the quotient
projections. -/

section Cokernels

variable {X Y : HodgeFamily.{u}} (f : X ⟶ Y)

/-- The weight-`n` cokernel projection of a componentwise morphism is
surjective (family-spelled restatement of `AbelianInstance.lean`). -/
theorem cokernelπ_component_surjective (n : ℤ) :
    Function.Surjective ((cokernelπ f) n).toLinearMap :=
  HodgeStructCat.cokernelπ_toLinearMap_surjective (f n)

/-- The direct sum of the componentwise cokernel projections is
surjective. -/
theorem lmap_cokernelπ_surjective :
    Function.Surjective
      (DirectSum.lmap fun n => ((cokernelπ f) n).toLinearMap) :=
  (DirectSum.lmap_surjective _).mpr (cokernelπ_component_surjective f)

/-- The composite of the direct sums of the componentwise maps and of the
cokernel projections vanishes (pure direct-sum statement). -/
theorem lmap_cokernelπ_comp_lmap :
    (DirectSum.lmap fun n => ((cokernelπ f) n).toLinearMap).comp
      (DirectSum.lmap fun n => (f n).toLinearMap) = 0 := by
  refine DirectSum.linearMap_ext _ fun n => LinearMap.ext fun v => ?_
  simp only [LinearMap.coe_comp, Function.comp_apply, DirectSum.lmap_lof,
    LinearMap.zero_apply]
  have h0 : ((cokernelπ f) n).toLinearMap ((f n).toLinearMap v) = 0 :=
    LinearMap.congr_fun (HodgeHom.cokernelProj_comp_toLinearMap (f n)) v
  exact (congrArg
    (DirectSum.lof ℚ ℤ (fun k => ((cokernelObj f).component k).carrier) n)
      h0).trans (map_zero _)

/-- The image of the concrete cokernel cofork composes to zero. -/
theorem map_comp_cokernelπ :
    toModuleCat.map f ≫ toModuleCat.map (cokernelπ f) = 0 :=
  ModuleCat.hom_ext (lmap_cokernelπ_comp_lmap f)

/-- The weight-`n` component of the universal descent before descending:
the test morphism precomposed with the weight-`n` inclusion into the direct
sum. -/
def cokernelDescComponent {Z' : ModuleCat.{u} ℚ}
    (g' : toModuleCat.obj Y ⟶ Z') (n : ℤ) :
    (Y.component n).carrier →ₗ[ℚ] Z' :=
  g'.hom ∘ₗ DirectSum.lof ℚ ℤ (fun k => (Y.component k).carrier) n

/-- A test morphism vanishing against `toModuleCat.map f` kills, on each
weight-`n` component, the range of `(f n)_ℚ` — the hypothesis for descending
along the componentwise quotient. -/
theorem range_le_ker_descComponent {Z' : ModuleCat.{u} ℚ}
    (g' : toModuleCat.obj Y ⟶ Z') (hg' : toModuleCat.map f ≫ g' = 0)
    (n : ℤ) :
    LinearMap.range (f n).toLinearMap
      ≤ LinearMap.ker (cokernelDescComponent g' n) := by
  rintro y ⟨v, rfl⟩
  have h1 : g'.hom.comp (DirectSum.lmap fun k => (f k).toLinearMap) = 0 :=
    congrArg ModuleCat.Hom.hom hg'
  have h2 : DirectSum.lof ℚ ℤ (fun k => (Y.component k).carrier) n
        ((f n).toLinearMap v)
      = (DirectSum.lmap fun k => (f k).toLinearMap)
          (DirectSum.lof ℚ ℤ (fun k => (X.component k).carrier) n v) :=
    (DirectSum.lmap_lof (fun k => (f k).toLinearMap) n v).symm
  have h3 : cokernelDescComponent g' n ((f n).toLinearMap v)
      = g'.hom ((DirectSum.lmap fun k => (f k).toLinearMap)
          (DirectSum.lof ℚ ℤ (fun k => (X.component k).carrier) n v)) :=
    congrArg g'.hom h2
  exact LinearMap.mem_ker.mpr
    (h3.trans (LinearMap.congr_fun h1
      (DirectSum.lof ℚ ℤ (fun k => (X.component k).carrier) n v)))

/-- The universal descent from the image of the concrete cokernel cofork:
assemble the componentwise `Submodule.liftQ` descents by the universal
property of the direct sum. -/
def cokernelMapDesc {Z' : ModuleCat.{u} ℚ} (g' : toModuleCat.obj Y ⟶ Z')
    (hg' : toModuleCat.map f ≫ g' = 0) :
    toModuleCat.obj (cokernelObj f) ⟶ Z' :=
  ModuleCat.ofHom
    (DirectSum.toModule
      (M := fun n => ((cokernelObj f).component n).carrier) ℚ ℤ Z'
      fun n => (LinearMap.range (f n).toLinearMap).liftQ
        (cokernelDescComponent g' n) (range_le_ker_descComponent f g' hg' n))

/-- The universal descent computes on weight-`n` generators by the
componentwise `Submodule.liftQ` (restatement of `DirectSum.toModule_lof`). -/
theorem cokernelMapDesc_hom_lof {Z' : ModuleCat.{u} ℚ}
    (g' : toModuleCat.obj Y ⟶ Z') (hg' : toModuleCat.map f ≫ g' = 0)
    (n : ℤ) (q : ((cokernelObj f).component n).carrier) :
    (cokernelMapDesc f g' hg').hom
        (DirectSum.lof ℚ ℤ (fun k => ((cokernelObj f).component k).carrier)
          n q)
      = (LinearMap.range (f n).toLinearMap).liftQ
          (cokernelDescComponent g' n)
          (range_le_ker_descComponent f g' hg' n) q :=
  DirectSum.toModule_lof ℚ
    (M := fun k => ((cokernelObj f).component k).carrier) (N := Z')
    (φ := fun k => (LinearMap.range (f k).toLinearMap).liftQ
      (cokernelDescComponent g' k) (range_le_ker_descComponent f g' hg' k))
    n q

/-- The universal descent factors the test morphism through the image of the
cokernel projection. -/
theorem map_cokernelπ_comp_cokernelMapDesc {Z' : ModuleCat.{u} ℚ}
    (g' : toModuleCat.obj Y ⟶ Z') (hg' : toModuleCat.map f ≫ g' = 0) :
    toModuleCat.map (cokernelπ f) ≫ cokernelMapDesc f g' hg' = g' := by
  apply ModuleCat.hom_ext
  refine DirectSum.linearMap_ext _ fun n => LinearMap.ext fun y => ?_
  have h2 : (DirectSum.lmap fun k => ((cokernelπ f) k).toLinearMap)
        (DirectSum.lof ℚ ℤ (fun j => (Y.component j).carrier) n y)
      = DirectSum.lof ℚ ℤ
          (fun k => ((cokernelObj f).component k).carrier) n
          (((cokernelπ f) n).toLinearMap y) :=
    DirectSum.lmap_lof (fun k => ((cokernelπ f) k).toLinearMap) n y
  exact (congrArg (cokernelMapDesc f g' hg').hom h2).trans
    ((cokernelMapDesc_hom_lof f g' hg' n
        (((cokernelπ f) n).toLinearMap y)).trans
      (LinearMap.congr_fun
        (Submodule.liftQ_mkQ (LinearMap.range (f n).toLinearMap)
          (cokernelDescComponent g' n)
          (range_le_ker_descComponent f g' hg' n)) y))

/-- The universal descent is unique, by surjectivity of the direct sum of
the cokernel projections. -/
theorem cokernelMapDesc_unique {Z' : ModuleCat.{u} ℚ}
    (g' : toModuleCat.obj Y ⟶ Z') (hg' : toModuleCat.map f ≫ g' = 0)
    (m : toModuleCat.obj (cokernelObj f) ⟶ Z')
    (hm : toModuleCat.map (cokernelπ f) ≫ m = g') :
    m = cokernelMapDesc f g' hg' := by
  apply ModuleCat.hom_ext
  refine LinearMap.ext fun z => ?_
  obtain ⟨y, rfl⟩ := lmap_cokernelπ_surjective f z
  have h1 : m.hom
        ((DirectSum.lmap fun n => ((cokernelπ f) n).toLinearMap) y)
      = g'.hom y :=
    LinearMap.congr_fun
      (congrArg ModuleCat.Hom.hom hm :
        m.hom.comp (DirectSum.lmap fun n => ((cokernelπ f) n).toLinearMap)
          = g'.hom) y
  have h2 : (cokernelMapDesc f g' hg').hom
        ((DirectSum.lmap fun n => ((cokernelπ f) n).toLinearMap) y)
      = g'.hom y :=
    LinearMap.congr_fun
      (congrArg ModuleCat.Hom.hom
        (map_cokernelπ_comp_cokernelMapDesc f g' hg') :
        (cokernelMapDesc f g' hg').hom.comp
          (DirectSum.lmap fun n => ((cokernelπ f) n).toLinearMap)
          = g'.hom) y
  exact h1.trans h2.symm

/-- The image under the fiber functor of the concrete cokernel cofork of
`GradedFin.lean` is a colimit cokernel cofork in `ModuleCat ℚ`. -/
def mapCokernelCoforkIsColimit :
    IsColimit (CokernelCofork.ofπ (toModuleCat.map (cokernelπ f))
      (map_comp_cokernelπ f) : CokernelCofork (toModuleCat.map f)) :=
  CokernelCofork.IsColimit.ofπ _ _
    (fun g' hg' => cokernelMapDesc f g' hg')
    (fun g' hg' => map_cokernelπ_comp_cokernelMapDesc f g' hg')
    (fun g' hg' m hm => cokernelMapDesc_unique f g' hg' m hm)

/-- **The fiber functor preserves cokernels.** -/
instance toModuleCat_preservesCokernels :
    PreservesColimit (parallelPair f 0)
      (toModuleCat : HodgeFamily.{u} ⥤ ModuleCat.{u} ℚ) :=
  preservesColimit_of_preserves_colimit_cocone (cokernelCoforkIsColimit f)
    ((isColimitMapCoconeCoforkEquiv' toModuleCat (comp_cokernelπ f)).symm
      (mapCokernelCoforkIsColimit f))

end Cokernels

/-! ## Exactness -/

/-- **The fiber functor is left exact**: it preserves all finite limits, at
every universe. -/
instance toModuleCat_preservesFiniteLimits :
    PreservesFiniteLimits
      (toModuleCat : HodgeFamily.{u} ⥤ ModuleCat.{u} ℚ) :=
  Functor.preservesFiniteLimits_of_preservesKernels toModuleCat

/-- **The fiber functor is right exact**: it preserves all finite colimits,
at every universe. Together with left exactness, the fiber functor of
`HodgeFamily` is exact. -/
instance toModuleCat_preservesFiniteColimits :
    PreservesFiniteColimits
      (toModuleCat : HodgeFamily.{u} ⥤ ModuleCat.{u} ℚ) :=
  Functor.preservesFiniteColimits_of_preservesCokernels toModuleCat

/-- The fiber functor preserves homology of short complexes (an exact
functor between abelian categories preserves homology). -/
instance toModuleCat_preservesHomology :
    (toModuleCat : HodgeFamily.{u} ⥤ ModuleCat.{u} ℚ).PreservesHomology where

end HodgeFamily

#check @HodgeFamily.toModuleCat_additive
#check @HodgeFamily.toModuleCat_preservesKernels
#check @HodgeFamily.toModuleCat_preservesCokernels
#check @HodgeFamily.toModuleCat_preservesFiniteLimits
#check @HodgeFamily.toModuleCat_preservesFiniteColimits
#check @HodgeFamily.toModuleCat_preservesHomology

end HodgePilot
