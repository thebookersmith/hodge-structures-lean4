import HodgePilot.CartierClass
import HodgePilot.DeRhamSpaceAgree
import HodgePilot.ExtSplice
import Mathlib.CategoryTheory.Sites.PreservesSheafification
import Mathlib.CategoryTheory.Sites.Monoidal
import Mathlib.Algebra.Homology.DerivedCategory.Ext.MapBijective

/-! # Carrier transports for the cycle-class track

Transport plumbing between the categories where the divisor-side objects of
this development natively live: sheaves of abelian groups (`AddCommGrpCat`,
the home of the Cartier short exact sequence and of Mathlib's sheaf
cohomology `Sheaf.H`) and sheaves of `ℤ`-modules (`ModuleCat ℤ`, the carrier
where the pinned Mathlib's monoidal/stalk machinery synthesizes), and between
the small Zariski site (`Opens X`) and the small affine Zariski site (the
home of the first Chern class map `CycleClassOne.chernOneF`).

**Generic layer** (any site, any value categories):

* `sheafComposeEquiv J e : Sheaf J A ≌ Sheaf J B` — an equivalence `e : A ≌ B`
  of value categories induces an equivalence of sheaf categories, with both
  directions spelled `sheafCompose` (the pinned Mathlib has `sheafCompose`
  and its `Full`/`Faithful` instances, but no essential surjectivity, no
  `IsEquivalence`, and no bundled equivalence — assembled here);
* `GrothendieckTopology.PreservesSheafification e.functor` — an equivalence
  of value categories preserves sheafification (unlocks the pinned
  `constantCommuteCompose` for the constant-sheaf compatibility below);
* `sheafCompose_additive` — `sheafCompose J F` is additive when `F` is;
* `Ext`-transport receipts along an exact functor (`Abelian.Ext.mapExactFunctor`):
  the Yoneda splice of `HodgePilot.ExtSplice` transports
  (`spliceClass_mapExactFunctor`), and re-anchoring devices
  `extReanchorLeft` / `extReanchorRight` (additive equivalences of `Ext`
  groups along isomorphisms of either endpoint).

**ℤ-carrier layer**: `zSheafCarrierEquiv J : Sheaf J (ModuleCat ℤ) ≌
Sheaf J AddCommGrpCat` from the pinned `ModuleCat.forget₂AddCommGroupIsEquivalence`
via `sheafComposeEquiv`; the Cartier short exact sequence, its connecting
class `cartierδ` and the divisor classes of `HodgePilot.CartierClass` moved
onto the `ModuleCat ℤ` carrier (`cartierSCMod`, `cartierδMod`,
`cartierδMod_eq`, `cdivMoveIn`, `cdivClass_moveIn`), and the degree-2 move
back out (`extCarrierOut`).

**Constant-sheaf/unit layer**: the `ℤ`-constant sheaf versus the monoidal
unit of `Sheaf J (ModuleCat ℤ)` (`Sheaf.monoidalCategory` is a `def`, not an
instance; the identification `tensorUnit_eq_constantSheaf` is definitional),
plus the `ULift ℤ` glue (`uliftZModuleIso`, `zConstModUnitIso`) and the
cross-carrier anchor (`carrierAnchorIso`).

**Site layer**: the small-Zariski-site versus small-affine-Zariski-site move
along the dense-subsite equivalence (`DeRhamSpaceAgree.siteToSpaceEquiv`),
packaged as additive equivalences of `Ext`/`Sheaf.H` groups
(`extTransportEquiv`, `extSiteMove`, `unitsHSiteEquiv`, `cdivSiteEquiv`),
the proof `cdivSiteAgreement` of the named `Prop`
`CartierClass.CDivSiteAgreement` (stated as deferred there; this module is
its proof), and the naturality receipts `cdivClass_siteMove` /
`cdivCycleClass_siteMove` aligning the divisor class maps on the two
sites.

## Claim discipline

Everything in this module is transport/equivalence plumbing between
categories and sites that present the same objects, and nothing stronger.
**NO pairing, no cup product, and no intersection product on any
(hyper)cohomology carrier is constructed, claimed, or implied anywhere in
this module** (the development's one pairing-shaped assignment lives in
`HodgePilot.CyclePairing`, with its own ceilings; it is not the cup
product and is not consumed here) — the maps here move classes between
carriers; they do not multiply them.  No comparison theorem with any other
cohomology theory is stated, implied, or approached; the site and carrier
moves are between two presentations of the same sheaf-theoretic data.  No
geometric hypothesis beyond those of the transported objects (`IsIntegral`
for the Cartier sequence) appears; nothing here makes the Hodge conjecture
statable.

## Credits

`sheafCompose` and its whiskering API, `PreservesSheafification`,
`constantCommuteCompose`, the `Ext` API with `mapExactFunctor` and
`mapExt_bijective_of_preservesInjectiveObjects`, and sheaf cohomology
`Sheaf.H` are Joël Riou's (and collaborators') Mathlib infrastructure;
`ModuleCat.forget₂AddCommGroupIsEquivalence` is Kim Morrison's; the small
affine Zariski site and its dense-subsite equivalence are Andrew Yang's.
The Cartier sequence and divisor classes are `HodgePilot.CartierClass`; the
dense-subsite constant-sheaf transport is `HodgePilot.DeRhamSpaceAgree`; the
splice devices are `HodgePilot.ExtSplice`.
-/

noncomputable section

open CategoryTheory Limits Opposite

namespace HodgePilot

namespace CycCarrier

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 1000000

/-! ## 1. An equivalence of value categories induces an equivalence of
sheaf categories

The pinned Mathlib has `sheafCompose J F : Sheaf J A ⥤ Sheaf J B` with
`Full`/`Faithful` instances (`CategoryTheory/Sites/Whiskering.lean`) and
`HasSheafCompose` synthesis for any limit-preserving `F` (in particular any
equivalence, via `isEquivalencePreservesLimits`), but **no** essential
surjectivity, no `IsEquivalence` instance, and no bundled equivalence of
sheaf categories from an equivalence of value categories (grep receipts:
zero hits for `IsEquivalence` on `sheafCompose`, and
`Sites/Equivalence.lean` treats site changes only).  This section assembles
the bundled equivalence with *both* directions spelled `sheafCompose`. -/

section SheafComposeEquiv

universe v₁ u₁ v₂ u₂ v₃ u₃

variable {C : Type u₁} [Category.{v₁} C] (J : GrothendieckTopology C)
  {A : Type u₂} [Category.{v₂} A] {B : Type u₃} [Category.{v₃} B]
  (e : A ≌ B) [J.HasSheafCompose e.functor] [J.HasSheafCompose e.inverse]

/-- The unit of the sheaf-level equivalence: whisker the unit of `e` on the
left with the underlying presheaf, componentwise. -/
def sheafComposeUnitIso :
    𝟭 (Sheaf J A) ≅ sheafCompose J e.functor ⋙ sheafCompose J e.inverse :=
  NatIso.ofComponents
    (fun F => (fullyFaithfulSheafToPresheaf J A).preimageIso
      (Functor.isoWhiskerLeft F.obj e.unitIso :
        F.obj ≅ (F.obj ⋙ e.functor) ⋙ e.inverse))
    (fun {F G} f => by
      apply Sheaf.hom_ext
      ext U
      simp
      exact e.unit.naturality (f.hom.app U))

/-- The counit of the sheaf-level equivalence: whisker the counit of `e` on
the left with the underlying presheaf, componentwise. -/
def sheafComposeCounitIso :
    sheafCompose J e.inverse ⋙ sheafCompose J e.functor ≅ 𝟭 (Sheaf J B) :=
  NatIso.ofComponents
    (fun G => (fullyFaithfulSheafToPresheaf J B).preimageIso
      (Functor.isoWhiskerLeft G.obj e.counitIso :
        (G.obj ⋙ e.inverse) ⋙ e.functor ≅ G.obj))
    (fun {F G} f => by
      apply Sheaf.hom_ext
      ext U
      simp
      exact e.counit.naturality (f.hom.app U))

/-- **An equivalence of value categories induces an equivalence of sheaf
categories**, with both directions spelled `sheafCompose`.  (Assembled here;
the pinned Mathlib has no such equivalence and no `IsEquivalence` instance
on `sheafCompose`.) -/
def sheafComposeEquiv : Sheaf J A ≌ Sheaf J B :=
  CategoryTheory.Equivalence.mk (sheafCompose J e.functor) (sheafCompose J e.inverse)
    (sheafComposeUnitIso J e) (sheafComposeCounitIso J e)

@[simp] theorem sheafComposeEquiv_functor :
    (sheafComposeEquiv J e).functor = sheafCompose J e.functor := rfl

@[simp] theorem sheafComposeEquiv_inverse :
    (sheafComposeEquiv J e).inverse = sheafCompose J e.inverse := rfl

instance sheafCompose_functor_isEquivalence :
    (sheafCompose J e.functor).IsEquivalence :=
  inferInstanceAs (sheafComposeEquiv J e).functor.IsEquivalence

instance sheafCompose_inverse_isEquivalence :
    (sheafCompose J e.inverse).IsEquivalence :=
  inferInstanceAs (sheafComposeEquiv J e).inverse.IsEquivalence

end SheafComposeEquiv

/-! ## 2. An equivalence of value categories preserves sheafification

`J.PreservesSheafification F` demands that whiskering with `F` maps `J.W`
(the presheaf morphisms inverted by sheafification) into `J.W`.  For the
functor of an equivalence this is a formal transfer of the local-bijectivity
characterization of `J.W` along the whiskering adjunction; the pinned
Mathlib has instances only for size-constrained concrete forgetful functors.
This instance unlocks the pinned `constantCommuteCompose` (constant sheaf
versus `sheafCompose`) at the carrier equivalence below. -/

section PreservesSheafification

universe v₁ u₁ v₂ u₂ v₃ u₃

variable {C : Type u₁} [Category.{v₁} C] (J : GrothendieckTopology C)
  {A : Type u₂} [Category.{v₂} A] {B : Type u₃} [Category.{v₃} B]

instance preservesSheafification_of_equivalence (e : A ≌ B)
    [J.HasSheafCompose e.inverse] :
    J.PreservesSheafification e.functor := by
  -- transfer of the local-bijectivity characterization of `J.W` along the
  -- whiskering adjunction of `e.congrRight`
  constructor
  intro P₁ P₂ f hf
  show J.W ((e.congrRight (E := Cᵒᵖ)).functor.map f)
  intro Q hQ
  have hQ' : Presheaf.IsSheaf J (Q ⋙ e.inverse) :=
    GrothendieckTopology.HasSheafCompose.isSheaf Q hQ
  letI adj := (e.congrRight (E := Cᵒᵖ)).toAdjunction
  have key : (fun (g : (e.congrRight (E := Cᵒᵖ)).functor.obj P₂ ⟶ Q) =>
        (e.congrRight (E := Cᵒᵖ)).functor.map f ≫ g) =
      (adj.homEquiv P₁ Q).symm ∘ (fun (g : P₂ ⟶ Q ⋙ e.inverse) => f ≫ g) ∘
        (adj.homEquiv P₂ Q) := by
    funext g
    exact (Equiv.eq_symm_apply _).mpr (adj.homEquiv_naturality_left f g)
  rw [key]
  exact ((adj.homEquiv P₁ Q).symm.bijective.comp (hf _ hQ')).comp
    (adj.homEquiv P₂ Q).bijective

/-- The inverse of an equivalence of value categories also preserves
sheafification (the mirror of `preservesSheafification_of_equivalence`,
via `e.symm`). -/
instance preservesSheafification_of_equivalence_inverse (e : A ≌ B)
    [J.HasSheafCompose e.functor] :
    J.PreservesSheafification e.inverse :=
  @preservesSheafification_of_equivalence _ _ J _ _ _ _ e.symm
    (inferInstanceAs (J.HasSheafCompose e.functor))

end PreservesSheafification

/-! ## 3. `sheafCompose` of an additive functor is additive -/

section Additive

universe v₁ u₁ v₂ u₂ v₃ u₃

variable {C : Type u₁} [Category.{v₁} C] (J : GrothendieckTopology C)
  {A : Type u₂} [Category.{v₂} A] {B : Type u₃} [Category.{v₃} B]
  [Preadditive A] [Preadditive B]

instance sheafCompose_additive (F : A ⥤ B) [F.Additive] [J.HasSheafCompose F] :
    (sheafCompose J F).Additive where
  map_add {X Y f g} := by
    apply Sheaf.hom_ext
    ext U
    simp
    rfl

end Additive

/-! ## 4. The ℤ-carrier equivalence

The pinned Mathlib ships `ModuleCat.forget₂AddCommGroupIsEquivalence`
(an `IsEquivalence` instance on `forget₂ (ModuleCat ℤ) AddCommGrpCat`,
`Algebra/Category/Grp/ZModuleEquivalence.lean`) but **no bundled equivalence
and no sheaf-level statement of any kind** (grep receipts: the only
`ZModuleEquivalence` occurrences in the pin are its three importers, none
sheaf-related).  The sheaf-level equivalence is assembled here from §1. -/

section ZCarrier

/- Small-site universe discipline: the consumers (the small Zariski site and
the small affine Zariski site of a `Scheme.{w}`, and the probe-verified
`Opens X` sites at `w = 0`) are all `w`-small sites with `w`-valued sheaves;
at fully independent universes the pinned `PreservesLimitsOfSize` instance
family for `ModuleCat` leaves stuck universe constraints in instance
search. -/

universe w

variable {C : Type w} [Category.{w} C] (J : GrothendieckTopology C)

/-- The pinned base equivalence between `ℤ`-modules and abelian groups,
bundled from the `IsEquivalence` instance on `forget₂`. -/
abbrev zModAbEquivalence : ModuleCat.{w} ℤ ≌ AddCommGrpCat.{w} :=
  (forget₂ (ModuleCat.{w} ℤ) AddCommGrpCat.{w}).asEquivalence

instance zModAbEquivalence_functor_additive :
    (zModAbEquivalence.{w}).functor.Additive :=
  inferInstanceAs (forget₂ (ModuleCat.{w} ℤ) AddCommGrpCat.{w}).Additive

instance zModAbEquivalence_inverse_additive :
    (zModAbEquivalence.{w}).inverse.Additive :=
  (zModAbEquivalence.{w}).toAdjunction.right_adjoint_additive

/-- **The carrier equivalence**: sheaves of abelian groups are equivalent to
sheaves of `ℤ`-modules, on any site, with both directions spelled
`sheafCompose`. -/
def zSheafCarrierEquiv :
    Sheaf J (ModuleCat.{w} ℤ) ≌ Sheaf J AddCommGrpCat.{w} :=
  sheafComposeEquiv J zModAbEquivalence.{w}

@[simp] theorem zSheafCarrierEquiv_functor :
    (zSheafCarrierEquiv.{w} J).functor =
      sheafCompose J (zModAbEquivalence.{w}).functor := rfl

theorem zSheafCarrierEquiv_inverse :
    (zSheafCarrierEquiv.{w} J).inverse =
      sheafCompose J (zModAbEquivalence.{w}).inverse := rfl

/-- The underlying presheaf of the image sheaf is the composition with the
forgetful functor, definitionally. -/
theorem zSheafCarrierEquiv_functor_obj_obj (F : Sheaf J (ModuleCat.{w} ℤ)) :
    ((zSheafCarrierEquiv.{w} J).functor.obj F).obj =
      F.obj ⋙ forget₂ (ModuleCat.{w} ℤ) AddCommGrpCat.{w} := rfl

noncomputable instance zSheafCarrierEquiv_functor_additive :
    (zSheafCarrierEquiv.{w} J).functor.Additive :=
  inferInstanceAs (sheafCompose J (zModAbEquivalence.{w}).functor).Additive

noncomputable instance zSheafCarrierEquiv_inverse_additive :
    (zSheafCarrierEquiv.{w} J).inverse.Additive :=
  inferInstanceAs (sheafCompose J (zModAbEquivalence.{w}).inverse).Additive

noncomputable instance zSheafCarrierEquiv_functor_preservesFiniteLimits :
    PreservesFiniteLimits (zSheafCarrierEquiv.{w} J).functor :=
  PreservesLimitsOfSize.preservesFiniteLimits.{0, 0} _

noncomputable instance zSheafCarrierEquiv_functor_preservesFiniteColimits :
    PreservesFiniteColimits (zSheafCarrierEquiv.{w} J).functor :=
  PreservesColimitsOfSize.preservesFiniteColimits.{0, 0} _

noncomputable instance zSheafCarrierEquiv_inverse_preservesFiniteLimits :
    PreservesFiniteLimits (zSheafCarrierEquiv.{w} J).inverse :=
  PreservesLimitsOfSize.preservesFiniteLimits.{0, 0} _

noncomputable instance zSheafCarrierEquiv_inverse_preservesFiniteColimits :
    PreservesFiniteColimits (zSheafCarrierEquiv.{w} J).inverse :=
  PreservesColimitsOfSize.preservesFiniteColimits.{0, 0} _

end ZCarrier

/-! ## 5. `Ext`-transport devices

Generic receipts along an exact functor of abelian categories, ported from
the A3 probe: the pinned `Ext.mapExactFunctor` commutes with `Ext.mk₀`
(`Ext.mapExactFunctor_mk₀`), with `Ext.comp` (`Ext.mapExactFunctor_comp`)
and with extension classes (`Ext.mapExactFunctor_extClass`); consequently
the Yoneda splice of `HodgePilot.ExtSplice` transports
(`spliceClass_mapExactFunctor`).  Re-anchoring devices move `Ext` groups
along isomorphisms of either endpoint, and `mapExtEquiv` upgrades the
transport along the functor of an equivalence to an additive equivalence
(bijectivity by the pinned
`Functor.mapExt_bijective_of_preservesInjectiveObjects`). -/

section ExtTransport

open Abelian

universe w w' v v' u u'

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
  [Abelian C] [Abelian D] [HasExt.{w} C] [HasExt.{w'} D]

/-- **The Yoneda splice transports along any exact functor**: the
`mapExactFunctor` image of the spliced class is the splice of the images —
the marriage of `HodgePilot.ExtSplice` (rung A3.1) with the carrier moves of
this module. -/
theorem spliceClass_mapExactFunctor (F : C ⥤ D) [F.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    {Z G : C} {T : ShortComplex C} (hT : T.ShortExact) (u : G ⟶ T.X₃)
    (e₂ : Ext Z G 1) :
    (ExtSplice.spliceClass hT u e₂).mapExactFunctor F =
      ExtSplice.spliceClass (hT.map_of_exact F) (F.map u)
        (e₂.mapExactFunctor F) := by
  unfold ExtSplice.spliceClass
  rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀,
    Ext.mapExactFunctor_extClass]
  rfl

/-- Re-anchoring an `Ext` group along an isomorphism of the source object
(Yoneda-precomposition with `Ext.mk₀`, an additive equivalence). -/
def extReanchorLeft {Z Z' Y : C} (α : Z ≅ Z') (n : ℕ) :
    Ext Z Y n ≃+ Ext Z' Y n where
  toFun y := (Ext.mk₀ α.inv).comp y (zero_add n)
  invFun y := (Ext.mk₀ α.hom).comp y (zero_add n)
  left_inv y := by
    show (Ext.mk₀ α.hom).comp ((Ext.mk₀ α.inv).comp y (zero_add n)) (zero_add n) = y
    rw [Ext.mk₀_comp_mk₀_assoc, α.hom_inv_id, Ext.mk₀_id_comp]
  right_inv y := by
    show (Ext.mk₀ α.inv).comp ((Ext.mk₀ α.hom).comp y (zero_add n)) (zero_add n) = y
    rw [Ext.mk₀_comp_mk₀_assoc, α.inv_hom_id, Ext.mk₀_id_comp]
  map_add' y y' := Ext.comp_add _ _ _ _

theorem extReanchorLeft_apply {Z Z' Y : C} (α : Z ≅ Z') (n : ℕ) (y : Ext Z Y n) :
    extReanchorLeft α n y = (Ext.mk₀ α.inv).comp y (zero_add n) := rfl

/-- Re-anchoring an `Ext` group along an isomorphism of the target object
(Yoneda-postcomposition with `Ext.mk₀`, an additive equivalence). -/
def extReanchorRight {Z Y Y' : C} (β : Y ≅ Y') (n : ℕ) :
    Ext Z Y n ≃+ Ext Z Y' n where
  toFun y := y.comp (Ext.mk₀ β.hom) (add_zero n)
  invFun y := y.comp (Ext.mk₀ β.inv) (add_zero n)
  left_inv y := by
    show (y.comp (Ext.mk₀ β.hom) (add_zero n)).comp (Ext.mk₀ β.inv) (add_zero n) = y
    rw [Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀, β.hom_inv_id,
      Ext.comp_mk₀_id]
  right_inv y := by
    show (y.comp (Ext.mk₀ β.inv) (add_zero n)).comp (Ext.mk₀ β.hom) (add_zero n) = y
    rw [Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀, β.inv_hom_id,
      Ext.comp_mk₀_id]
  map_add' y y' := Ext.add_comp _ _ _ _

theorem extReanchorRight_apply {Z Y Y' : C} (β : Y ≅ Y') (n : ℕ) (y : Ext Z Y n) :
    extReanchorRight β n y = y.comp (Ext.mk₀ β.hom) (add_zero n) := rfl

/-- `Ext`-transport along the functor of an equivalence of abelian
categories, as an **additive equivalence** (bijectivity by the pinned
`Functor.mapExt_bijective_of_preservesInjectiveObjects`; equivalences
preserve injective objects). -/
noncomputable def mapExtEquiv (E : C ≌ D) [E.functor.Additive]
    [PreservesFiniteLimits E.functor] [PreservesFiniteColimits E.functor]
    [EnoughInjectives C] (X Y : C) (n : ℕ) :
    Ext X Y n ≃+ Ext (E.functor.obj X) (E.functor.obj Y) n :=
  AddEquiv.ofBijective (E.functor.mapExtAddHom X Y n)
    (E.functor.mapExt_bijective_of_preservesInjectiveObjects X Y n)

theorem mapExtEquiv_apply (E : C ≌ D) [E.functor.Additive]
    [PreservesFiniteLimits E.functor] [PreservesFiniteColimits E.functor]
    [EnoughInjectives C] {X Y : C} {n : ℕ} (y : Ext X Y n) :
    mapExtEquiv E X Y n y = y.mapExactFunctor E.functor := rfl

/-- The composite transport: `Ext` along the functor of an equivalence,
re-anchored at a given isomorphism of the transported source object.  (This
is the shape both the carrier move and the site move consume.) -/
noncomputable def extTransportEquiv (E : C ≌ D) [E.functor.Additive]
    [PreservesFiniteLimits E.functor] [PreservesFiniteColimits E.functor]
    [EnoughInjectives C] {Z : C} {Z' : D} (α : E.functor.obj Z ≅ Z')
    (Y : C) (n : ℕ) :
    Ext Z Y n ≃+ Ext Z' (E.functor.obj Y) n :=
  (mapExtEquiv E Z Y n).trans (extReanchorLeft α n)

theorem extTransportEquiv_apply (E : C ≌ D) [E.functor.Additive]
    [PreservesFiniteLimits E.functor] [PreservesFiniteColimits E.functor]
    [EnoughInjectives C] {Z : C} {Z' : D} (α : E.functor.obj Z ≅ Z')
    {Y : C} {n : ℕ} (y : Ext Z Y n) :
    extTransportEquiv E α Y n y =
      (Ext.mk₀ α.inv).comp (y.mapExactFunctor E.functor) (zero_add n) := rfl

end ExtTransport

/-! ## 6. The Cartier sequence on the ℤ-module carrier
(divisor-side inputs in, `Ext`-squared outputs out) -/

section CartierMove

open AlgebraicGeometry CartierClass DLog Abelian

variable (X : AlgebraicGeometry.Scheme.{0})

/-- `Ext`-classes on the ℤ-module carrier — in particular the degree-2
outputs of the future A4 splice — move back out to the abelian-group
carrier along the equivalence functor. -/
def extCarrierOut (F G : Sheaf (Opens.grothendieckTopology X) (ModuleCat.{0} ℤ))
    (n : ℕ) :
    Abelian.Ext F G n →+
      Abelian.Ext ((zSheafCarrierEquiv.{0} (Opens.grothendieckTopology X)).functor.obj F)
        ((zSheafCarrierEquiv.{0} (Opens.grothendieckTopology X)).functor.obj G) n :=
  Functor.mapExtAddHom _ _ _ _

variable [IsIntegral X]

/-- The units sheaf `O_X^*` on the ℤ-module carrier. -/
def unitsMod : Sheaf (Opens.grothendieckTopology X) (ModuleCat.{0} ℤ) :=
  (zSheafCarrierEquiv.{0} (Opens.grothendieckTopology X)).inverse.obj (unitsAb X)

/-- The Cartier-divisor-data sheaf `K^*/O_X^*` on the ℤ-module carrier. -/
def divisorsMod : Sheaf (Opens.grothendieckTopology X) (ModuleCat.{0} ℤ) :=
  (zSheafCarrierEquiv.{0} (Opens.grothendieckTopology X)).inverse.obj (divisorsAb X)

/-- The Cartier short complex `O^* → K^* → K^*/O^*` moved onto the
ℤ-module carrier. -/
def cartierSCMod :
    ShortComplex (Sheaf (Opens.grothendieckTopology X) (ModuleCat.{0} ℤ)) :=
  (cartierSC X).map (zSheafCarrierEquiv.{0} (Opens.grothendieckTopology X)).inverse

@[simp] theorem cartierSCMod_X₁ : (cartierSCMod X).X₁ = unitsMod X := rfl

@[simp] theorem cartierSCMod_X₃ : (cartierSCMod X).X₃ = divisorsMod X := rfl

/-- The moved Cartier sequence is short exact (the carrier equivalence is
exact). -/
theorem cartierSCMod_shortExact : (cartierSCMod X).ShortExact :=
  (cartierSC_shortExact X).map_of_exact _

/-- The connecting `Ext`-class of the Cartier sequence on the ℤ-module
carrier, typed at the named endpoints (the `cartierδ` idiom). -/
def cartierδMod : Abelian.Ext (divisorsMod X) (unitsMod X) 1 :=
  (cartierSCMod_shortExact X).extClass

/-- **The in-move receipt for the connecting class**: transporting
`cartierδ` along the carrier equivalence gives the connecting class of the
transported sequence (`Ext.mapExactFunctor_extClass`). -/
theorem cartierδMod_eq :
    (cartierδ X).mapExactFunctor
        (zSheafCarrierEquiv.{0} (Opens.grothendieckTopology X)).inverse =
      cartierδMod X :=
  Ext.mapExactFunctor_extClass _ _

/-- Divisor data — `H⁰` classes of `K^*/O^*`, the source of `cdivClass` —
moved onto the ℤ-module carrier (at the transported `Sheaf.H` anchor). -/
def cdivMoveIn :
    CDiv X →+
      Abelian.Ext
        ((zSheafCarrierEquiv.{0} (Opens.grothendieckTopology X)).inverse.obj
          (Hyper.zConstSheaf (Opens.grothendieckTopology X)))
        (divisorsMod X) 0 :=
  Functor.mapExtAddHom _ _ _ _

theorem cdivMoveIn_apply (x : CDiv X) :
    cdivMoveIn X x =
      x.mapExactFunctor
        (zSheafCarrierEquiv.{0} (Opens.grothendieckTopology X)).inverse := rfl

/-- **cdivClass moves in**: transporting the divisor class map along the
carrier equivalence is composition of the moved divisor data with the moved
connecting class — the receipt that lets the future A4 splice consume
`cdivClass`-side inputs on the ℤ-module carrier. -/
theorem cdivClass_moveIn (x : CDiv X) :
    (cdivClass X x).mapExactFunctor
        (zSheafCarrierEquiv.{0} (Opens.grothendieckTopology X)).inverse =
      (cdivMoveIn X x).comp (cartierδMod X) (zero_add 1) := by
  rw [cdivClass_apply, Ext.mapExactFunctor_comp, cartierδMod_eq]
  rfl

end CartierMove

/-! ## 7. The ℤ-constant sheaf versus the monoidal unit (`ULift ℤ` glue)

The monoidal structure on `Sheaf J (ModuleCat ℤ)` is `Sheaf.monoidalCategory`
— a `def`, not an instance, at this pin (CYC-G2); it is localized from the
pointwise presheaf structure with the localized unit *instantiated at*
`presheafToSheaf` of the pointwise unit (`Iso.refl` in
`Sheaf.monoidalCategory`), so the identification with the constant sheaf at
`ℤ` is definitional.  Mathlib's `Sheaf.H` anchors at the constant sheaf at
`ULift ℤ` on the abelian-group carrier; the glue between the two anchors is
`ULift.moduleEquiv` plus the pinned `constantCommuteCompose` (unlocked by
§2).  Universe 0 throughout (CYC-G9: `ModuleCat.monoidalCategory` is
universe-uniform). -/

section UnitRetype

variable {C : Type} [SmallCategory C] (J : GrothendieckTopology C)

/-- The `ULift ℤ` glue at the module level. -/
def uliftZModuleIso : ModuleCat.of ℤ (ULift.{0} ℤ) ≅ ModuleCat.of ℤ ℤ :=
  ULift.moduleEquiv.toModuleIso

section Monoidal

open MonoidalCategory

attribute [local instance] Sheaf.monoidalCategory

variable [HasWeakSheafify J (ModuleCat.{0} ℤ)]

/-- **The monoidal unit of `Sheaf J (ModuleCat ℤ)` is the ℤ-constant sheaf,
definitionally**: the localized unit is `presheafToSheaf` of the pointwise
unit, which is the constant presheaf at `ModuleCat.of ℤ ℤ`. -/
theorem tensorUnit_eq_constantSheaf :
    (𝟙_ (Sheaf J (ModuleCat.{0} ℤ))) =
      (constantSheaf J (ModuleCat.{0} ℤ)).obj (ModuleCat.of ℤ ℤ) :=
  rfl

/-- The ℤ-constant sheaf at `ULift ℤ` (the `Sheaf.H`-anchor shape) is
isomorphic to the monoidal unit — the retype the future A4 landing
consumes. -/
def zConstModUnitIso :
    (constantSheaf J (ModuleCat.{0} ℤ)).obj (ModuleCat.of ℤ (ULift.{0} ℤ)) ≅
      𝟙_ (Sheaf J (ModuleCat.{0} ℤ)) :=
  (constantSheaf J (ModuleCat.{0} ℤ)).mapIso uliftZModuleIso ≪≫
    eqToIso (tensorUnit_eq_constantSheaf J).symm

variable [HasSheafify J AddCommGrpCat.{0}]

/-- The value glue: the chosen quasi-inverse of `forget₂` at `ULift ℤ`
lands, up to canonical isomorphism, on the `ℤ`-module `ULift ℤ`. -/
def uliftValueIso :
    (zModAbEquivalence.{0}).inverse.obj (AddCommGrpCat.of (ULift.{0} ℤ)) ≅
      ModuleCat.of ℤ (ULift.{0} ℤ) :=
  (zModAbEquivalence.{0}).fullyFaithfulFunctor.preimageIso
    ((zModAbEquivalence.{0}).counitIso.app (AddCommGrpCat.of (ULift.{0} ℤ)) ≪≫
      (Iso.refl _ : AddCommGrpCat.of (ULift.{0} ℤ) ≅
        (zModAbEquivalence.{0}).functor.obj (ModuleCat.of ℤ (ULift.{0} ℤ))))

/-- **The cross-carrier anchor**: the `Sheaf.H` anchor (the constant abelian
sheaf at `ULift ℤ`) transported onto the ℤ-module carrier is the ℤ-constant
sheaf at `ULift ℤ` — via the pinned `constantCommuteCompose`, whose
`PreservesSheafification` hypothesis is discharged by §2. -/
def carrierAnchorIso :
    (zSheafCarrierEquiv.{0} J).inverse.obj (Hyper.zConstSheaf J) ≅
      (constantSheaf J (ModuleCat.{0} ℤ)).obj (ModuleCat.of ℤ (ULift.{0} ℤ)) :=
  (constantCommuteCompose J (zModAbEquivalence.{0}).inverse).app
      (AddCommGrpCat.of (ULift.{0} ℤ)) ≪≫
    (constantSheaf J (ModuleCat.{0} ℤ)).mapIso uliftValueIso

/-- The combined anchor move: the transported `Sheaf.H` anchor is the
monoidal unit of the ℤ-module sheaf carrier. -/
def carrierAnchorUnitIso :
    (zSheafCarrierEquiv.{0} J).inverse.obj (Hyper.zConstSheaf J) ≅
      𝟙_ (Sheaf J (ModuleCat.{0} ℤ)) :=
  carrierAnchorIso J ≪≫ zConstModUnitIso J

end Monoidal

end UnitRetype

/-! ## 8. The small-Zariski-site versus small-affine-Zariski-site move

`chernOneF`'s home carrier is the small affine Zariski site
(`DLog.unitsAffine`, `unitsAffineH`); the Cartier divisor group and its
class map live natively on the small Zariski site (`Opens X`).  The move
between them is `Ext`-transport along the dense-subsite equivalence
(`DeRhamSpaceAgree.siteToSpaceEquiv`), with the anchor re-based through
`DeRhamSpaceAgree.zConstSheafSpaceIso` — the future A4 landing composes its
affine-site output against these equivalences.  As a corollary the named
`Prop` `CartierClass.CDivSiteAgreement` (recorded as deferred there) is
proved. -/

section SiteMove

open AlgebraicGeometry CartierClass DLog DeRhamSpaceAgree Abelian

universe v u

variable (X : AlgebraicGeometry.Scheme.{u})

instance siteToSpaceEquiv_symm_functor_additive :
    (siteToSpaceEquiv X).symm.functor.Additive :=
  inferInstanceAs (Scheme.AffineZariskiSite.sheafEquiv (X := X)
    (A := AddCommGrpCat.{u})).inverse.Additive

instance siteToSpaceEquiv_symm_functor_preservesFiniteLimits :
    PreservesFiniteLimits (siteToSpaceEquiv X).symm.functor :=
  PreservesLimitsOfSize.preservesFiniteLimits.{0, 0} _

instance siteToSpaceEquiv_symm_functor_preservesFiniteColimits :
    PreservesFiniteColimits (siteToSpaceEquiv X).symm.functor :=
  PreservesColimitsOfSize.preservesFiniteColimits.{0, 0} _

/-- The dense-subsite anchor move, in the space-to-affine direction: the
`Sheaf.H` anchor of the space site transported back to the affine site is
the affine-site anchor (from `DeRhamSpaceAgree.zConstSheafSpaceIso` and the
unit of the equivalence; no terminal object of the affine site is used). -/
def zConstSiteAnchorIso :
    (siteToSpaceEquiv X).symm.functor.obj
        (Hyper.zConstSheaf (Opens.grothendieckTopology (X : TopCat))) ≅
      Hyper.zConstSheaf (Scheme.AffineZariskiSite.grothendieckTopology X) :=
  (siteToSpaceEquiv X).inverse.mapIso (zConstSheafSpaceIso X).symm ≪≫
    ((siteToSpaceEquiv X).unitIso.app
      (Hyper.zConstSheaf (Scheme.AffineZariskiSite.grothendieckTopology X))).symm

/-- `Ext`-groups anchored at the `Sheaf.H` anchor move from the space site
to the affine site along the dense-subsite equivalence. -/
def extSiteMove
    (Y : Sheaf (Opens.grothendieckTopology (X : TopCat)) AddCommGrpCat.{u})
    (n : ℕ) :
    Abelian.Ext (Hyper.zConstSheaf (Opens.grothendieckTopology (X : TopCat))) Y n ≃+
      Abelian.Ext
        (Hyper.zConstSheaf (Scheme.AffineZariskiSite.grothendieckTopology X))
        ((siteToSpaceEquiv X).symm.functor.obj Y) n :=
  extTransportEquiv (siteToSpaceEquiv X).symm (zConstSiteAnchorIso X) Y n

/-- **The sheaf cohomology of the units sheaf agrees across the two sites**:
`H^n` on the small Zariski site is `H^n` on the small affine Zariski site
(`chernOneF`'s home), additively.  Two presentations of the same object;
no comparison with any other cohomology theory. -/
def unitsHSiteEquiv (n : ℕ) : unitsH X n ≃+ unitsAffineH X n :=
  extSiteMove X (unitsAb X) n

variable [IsIntegral X]

/-- **The Cartier divisor groups agree across the two sites.** -/
def cdivSiteEquiv : CDiv X ≃+ CDivAffine X :=
  extSiteMove X (divisorsAb X) 0

/-- **The named `Prop` `CartierClass.CDivSiteAgreement` holds.**  (The
`Prop` remains stated in `HodgePilot.CartierClass`, where its docstring —
written before this module — records it as deferred; this theorem is its
proof.) -/
theorem cdivSiteAgreement : CDivSiteAgreement X :=
  ⟨cdivSiteEquiv X⟩

/-- The moved connecting class: transporting `cartierδ` along the
dense-subsite equivalence gives `cartierδAffine`
(`Ext.mapExactFunctor_extClass`). -/
theorem cartierδAffine_eq_siteMove :
    (cartierδ X).mapExactFunctor (siteToSpaceEquiv X).symm.functor =
      cartierδAffine X :=
  Ext.mapExactFunctor_extClass _ _

/-- **The divisor class maps agree across the site move**: taking the class
of moved divisor data is moving the class — the alignment receipt for the
future A4 landing against `chernOneF`'s home carrier. -/
theorem cdivClass_siteMove (x : CDiv X) :
    cdivClassAffine X (cdivSiteEquiv X x) = unitsHSiteEquiv X 1 (cdivClass X x) := by
  show ((Ext.mk₀ (zConstSiteAnchorIso X).inv).comp
      (x.mapExactFunctor (siteToSpaceEquiv X).symm.functor) (zero_add 0)).comp
      (cartierδAffine X) (zero_add 1) =
    (Ext.mk₀ (zConstSiteAnchorIso X).inv).comp
      ((cdivClass X x).mapExactFunctor (siteToSpaceEquiv X).symm.functor)
      (zero_add 1)
  rw [cdivClass_apply, Ext.mapExactFunctor_comp, ← cartierδAffine_eq_siteMove]
  exact Ext.comp_assoc_of_second_deg_zero _ _ _ _

/-- **The full landing receipt**: the divisor-level cycle class (in
`F¹ ℍ²_dR`, `chernOneF`'s home) of small-site divisor data moved to the
affine site is the first Chern class of its moved divisor class.  Transport
bookkeeping only: no new class is constructed, and no pairing of any kind
appears. -/
theorem cdivCycleClass_siteMove {R : Type v} [CommRing R] (φ : R →+* Γ(X, ⊤))
    (x : CDiv X) :
    cdivCycleClass X φ (cdivSiteEquiv X x) =
      CycleClassOne.chernOneF φ (unitsHSiteEquiv X 1 (cdivClass X x)) := by
  rw [cdivCycleClass_apply, cdivClass_siteMove]

end SiteMove

end CycCarrier

end HodgePilot

end
