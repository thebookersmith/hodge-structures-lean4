import HodgePilot.ProjectiveLineDetection

/-! # The projective line: the graded edge identification PROVED
# (`GradedEdgeIdentification` retired, sign pinned to `ε = 1`), and the
# unconditional nonvanishing of the `σ≥1`-level representative

Golden-path named-`Prop`-retirement module.  `HodgePilot.ProjectiveLineDetection`
parked the identification of the truncation-bridge image of
`dinfCycleClassTrunc` with W3's edge class as the named unproved `Prop`
`GradedEdgeIdentification`, with the obstruction receipt in its docstring: a
two-variable `extClass` compatibility (the Mayer–Vietoris connecting map is
`Ext`-PREcomposition with the anchor-sequence class; `cdivClassAffine` is
`Ext`-POSTcomposition with the Cartier-sequence class), to be resolved by a
morphism of short exact sequences built from `dinf`'s explicit local lifts
plus the `fromBiprod` sign bookkeeping.  This module executes exactly that
plan and proves the `Prop` at its literal spelling — **with the sign unit
pinned to `ε = 1`** (the stronger equality form is
`truncationBridge_dinfCycleClassTrunc_eq_edgeClassH`).

**Part 0 (generic, any small site).**  The classified-morphism calculus of
W3's sections layer, extended: composition (`sheafHomOfSection_comp`),
restriction in sheaf-morphism form (`freeYonedaSheafMap_comp_sheafHomOfSection`),
the zero section (`sheafHomOfSection_zero`), identity/transport free maps
(`freeYonedaSheafMap_id`/`_eqToHom`), and — THE ANCHOR JOINT
(`hEquiv₀_symm_eq`) — the compatibility of Mathlib's terminal-section
identification `Sheaf.H.equiv₀` with W3's free-Yoneda anchor: the
`Sheaf.H`-class of a section over a terminal object is `Ext.mk₀` of the
anchor re-isomorphism followed by the classified morphism of the section
(computed once through `constantSheafAdj = constantPresheafAdj ∘
sheafificationAdjunction` at the `ULift ℤ` generator).

**Part 1 (the morphism of short exact sequences).**  `mvToCartier`, from
Riou's Mayer–Vietoris anchor sequence `ℤ[U0 ⊓ U1] → ℤ[U0] ⊞ ℤ[U1] → ℤ[U0 ⊔ U1]`
to the Cartier sequence `𝒪^* → K^* → K^*/𝒪^*`, built from `dinf`'s explicit
local lifts: `τ₁` classifies wave 1's literal `overlapUnitAb`, `τ₂ =
biprod.desc (zSectionK-classified) 0` (the `K^*`-lift `zElt` over the first
chart, the unit lift over the second), `τ₃` classifies wave 1's literal glue
datum `dinfGlued`.  **The `fromBiprod` sign bookkeeping resolves to `ε = 1`**:
the Mayer–Vietoris `-ℤ[f₁₃]` slot of the anchor sequence meets the ZERO lift
over `U1`, so no sign survives (`tau_comm₁₂`).  `extClass_naturality` at this
morphism turns the pre-composition into the post-composition
(`mv_extClass_natural`).

**Part 2 (the site-move collapse).**  The shipped receipt
`truncationBridge_dinfCycleClassTrunc` presents the bridge image as an
affine-site class transported to the space site; the transports collapse
(`bridge_collapse`): the round trip of the Cartier class along the
dense-subsite equivalence is counit conjugation (`extClass_naturality` at the
counit morphism of short exact sequences, `cartierCounit`), the anchor legs
cancel by the triangle identity (`anchor_legs`), and the transported affine
`dlogSheaf` is the space-side sheaf morphism `dlogSpace = ⟨dlogOpens ≫
secComparison⟩` (`functor_map_dlogSheaf`, componentwise via W3's
`secComparison_app_site`).

**Part 3 (the theorem and the payoff).**  The chase composes to
`truncationBridge dinfCycleClassTrunc = edgeClassH`
(`truncationBridge_dinfCycleClassTrunc_eq_edgeClassH`; the value computation
`τ₁ ≫ dlogSpace = (omegaSec-classified)` is wave 2's glue receipt
`overlapAlgHom_T` read through `DLog.map_dlog`: the `dlog` of the transition
unit IS W3's calibrated `dz/z`).  Then:

* `gradedEdgeIdentification : GradedEdgeIdentification` — **the parked
  `Prop` of `HodgePilot.ProjectiveLineDetection` HOLDS** (with `ε = 1`; the
  `Prop`'s docstring — "never proved" — predates this module, exactly the
  `GradedTruncationDetection`/`CDivSiteAgreement`/`HyperHdRSpaceAgreement`
  retirement pattern);
* `dinfCycleClassTrunc_ne_zero` — **UNCONDITIONAL: the canonical `σ≥1`-level
  representative of `dinfCycleClass` is nonzero** (the shipped conditional
  theorem `dinfCycleClassTrunc_ne_zero_of_identification`, discharged);
* `truncationBridge_dinfCycleClassTrunc_ne_zero` — the bridge-image form.

## Claim discipline (each clause load-bearing)

* The nonvanishing obtained here is at the **`σ≥1`-TRUNCATED level only**:
  `dinfCycleClassTrunc ≠ 0` in the degree-2 hypercohomology of the truncated
  complex.  **Nothing here proves `dinfCycleClass ≠ 0`** (as an element of
  `F¹ℍ²_dR(ℙ¹)` or of `ℍ²_dR(ℙ¹)`): the passage from the truncated level to
  the full hypercohomology stays gated on the separate named `Prop`
  `InterferenceExclusion` of `HodgePilot.ProjectiveLineGraded`, which this
  module does **not** touch, assume, or start.
* Every equivalence used is transport between two presentations of the same
  sheaf-theoretic data (site, carrier, and anchor bookkeeping); no comparison
  with any other cohomology theory — classical, analytic, Čech, or otherwise —
  is stated, implied, or approached, and no acyclicity statement of any kind
  appears anywhere in this module.
* The pinned sign `ε = 1` is an artifact of the exhibited choices (wave 1's
  `U0`-first glue orientation and W3's `T ↦ overlapUnit` calibration); no
  canonicity is claimed for those choices, and the retired `Prop` is the
  existential form.
* `H¹(X, 𝒪^*)` is *classically* the Picard group and `H¹(X, Ω¹)` is
  *classically* the home of the first Chern class of a point; **no such
  identification is constructed or claimed**.  Nothing here makes the Hodge
  conjecture statable.

## Credits

`Ext`, `extClass` and `extClass_naturality`, `Ext.mapExactFunctor`, the
Mayer–Vietoris square and its sheaf-cohomology sequence, `Sheaf.H`/`Sheaf.H'`
and `Sheaf.H.equiv₀` are Joël Riou's (and Nailin Guan's / Jingting Wang's)
Mathlib infrastructure; the dense subsite and its equivalence are Andrew
Yang's; the sections layer, the edge class and the calibration are
`HodgePilot.ProjectiveLineGraded` (W3) on `HodgePilot.TwoChartResidue`; the
Cartier sequence and divisor classes are `HodgePilot.CartierClass` /
`HodgePilot.CycCarrier`; the glue datum and its lifts are
`HodgePilot.ProjectiveLine` (wave 1) and `HodgePilot.ProjectiveLineUnits`
(wave 2); the truncation bridge and the conditional theorems are
`HodgePilot.ProjectiveLineDetection`. -/

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 1000000

noncomputable section

namespace HodgePilot

namespace GradedEdgeProof

open CategoryTheory CategoryTheory.Limits Opposite Abelian

/-! ## Part 0. Generic devices: the classified-morphism calculus and the
anchor joint -/

section Generic

open HodgePilot.ProjectiveLineGraded

universe u

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
variable [HasSheafify J AddCommGrpCat.{u}]

/-- Composing the classified presheaf morphism of a section with a further
presheaf morphism classifies the image of the section (presheaf level). -/
theorem freeYonedaHomOfSection_comp {P P' : Cᵒᵖ ⥤ AddCommGrpCat.{u}}
    (f : P ⟶ P') {U : C} (s : P.obj (op U)) :
    freeYonedaHomOfSection s ≫ f = freeYonedaHomOfSection (f.app (op U) s) := by
  ext V : 2
  apply AddCommGrpCat.hom_ext
  refine FreeAbelianGroup.lift_ext _ _ (fun g : V.unop ⟶ U => ?_)
  show ((freeYonedaHomOfSection s ≫ f).app V) (FreeAbelianGroup.of g) =
    (freeYonedaHomOfSection (f.app (op U) s)).app V (FreeAbelianGroup.of g)
  rw [NatTrans.comp_app, CategoryTheory.comp_apply,
    freeYonedaHomOfSection_app_of, freeYonedaHomOfSection_app_of]
  have hnat := congrArg
    (fun (h : P.obj (op U) ⟶ P'.obj V) => h s)
    (f.naturality (Quiver.Hom.op (g : V.unop ⟶ U) : op U ⟶ V))
  rw [CategoryTheory.comp_apply, CategoryTheory.comp_apply] at hnat
  exact hnat

set_option backward.isDefEq.respectTransparency false in
/-- Composing the classified sheaf morphism of a section with a sheaf
morphism classifies the image of the section. -/
theorem sheafHomOfSection_comp {F F' : Sheaf J AddCommGrpCat.{u}} (f : F ⟶ F')
    {U : C} (s : F.obj.obj (op U)) :
    sheafHomOfSection F U s ≫ f = sheafHomOfSection F' U (f.hom.app (op U) s) := by
  have h1 : freeYonedaHomOfSection (P := (sheafToPresheaf J AddCommGrpCat.{u}).obj F) s ≫
      (sheafToPresheaf J AddCommGrpCat.{u}).map f =
      freeYonedaHomOfSection (P := (sheafToPresheaf J AddCommGrpCat.{u}).obj F')
        (((sheafToPresheaf J AddCommGrpCat.{u}).map f).app (op U) s) :=
    freeYonedaHomOfSection_comp ((sheafToPresheaf J AddCommGrpCat.{u}).map f) s
  have h2 := Adjunction.homEquiv_naturality_right_symm
    (adj := sheafificationAdjunction J AddCommGrpCat.{u})
    (freeYonedaHomOfSection (P := (sheafToPresheaf J AddCommGrpCat.{u}).obj F) s) f
  rw [h1] at h2
  exact h2.symm

variable [HasExt.{u} (Sheaf J AddCommGrpCat.{u})]

/-- The classified sheaf morphism of the zero section is zero. -/
theorem sheafHomOfSection_zero (F : Sheaf J AddCommGrpCat.{u}) (U : C) :
    sheafHomOfSection F U (0 : F.obj.obj (op U)) = 0 := by
  have h := map_zero (h0SectionsEquiv F U).symm
  rw [h0SectionsEquiv_symm_apply] at h
  refine (Ext.mk₀_bijective (freeYonedaSheaf J U) F).injective ?_
  rw [h, Ext.mk₀_zero]

/-- Restriction naturality of the classified sheaf morphisms, in
sheaf-morphism form (W3's `mk₀_sheafHomOfSection_natural`, de-`Ext`-ed). -/
theorem freeYonedaSheafMap_comp_sheafHomOfSection (F : Sheaf J AddCommGrpCat.{u})
    {V U : C} (i : V ⟶ U) (s : F.obj.obj (op U)) :
    freeYonedaSheafMap (J := J) i ≫ sheafHomOfSection F U s =
      sheafHomOfSection F V (F.obj.map i.op s) := by
  have h := mk₀_sheafHomOfSection_natural (J := J) F i s
  rw [Ext.mk₀_comp_mk₀] at h
  exact ((Ext.mk₀_bijective (freeYonedaSheaf J V) F).injective h).symm

omit [HasExt.{u} (Sheaf J AddCommGrpCat.{u})] in
/-- The free-Yoneda sheaf map of an identity is the identity. -/
theorem freeYonedaSheafMap_id (U : C) :
    freeYonedaSheafMap (J := J) (𝟙 U) = 𝟙 (freeYonedaSheaf J U) := by
  show (presheafToSheaf J AddCommGrpCat.{u}).map
      (Functor.whiskerRight (yoneda.map (𝟙 U)) AddCommGrpCat.free) = _
  rw [CategoryTheory.Functor.map_id]
  have h : Functor.whiskerRight (𝟙 (yoneda.obj U)) AddCommGrpCat.free =
      𝟙 (freeYonedaPresheaf (C := C) U) := by
    ext V : 2
    show AddCommGrpCat.free.map (NatTrans.app (𝟙 (yoneda.obj U)) V) =
      NatTrans.app (𝟙 (freeYonedaPresheaf (C := C) U)) V
    rw [NatTrans.id_app, NatTrans.id_app, CategoryTheory.Functor.map_id]
    rfl
  rw [h, CategoryTheory.Functor.map_id]

omit [HasExt.{u} (Sheaf J AddCommGrpCat.{u})] in
/-- The free-Yoneda sheaf map along an equality of objects is the
transport. -/
theorem freeYonedaSheafMap_eqToHom {V U : C} (h : V = U) :
    freeYonedaSheafMap (J := J) (eqToHom h) =
      eqToHom (congrArg (freeYonedaSheaf J) h) := by
  subst h
  rw [eqToHom_refl, eqToHom_refl, freeYonedaSheafMap_id]

set_option backward.isDefEq.respectTransparency false in
/-- The value of Mathlib's `(of (ULift ℤ) ⟶ G) ≃+ G` at a morphism is its
value on the generator. -/
theorem uliftZMultiplesAddEquiv_up_one (G : AddCommGrpCat.{u})
    (h : AddCommGrpCat.of (ULift.{u} ℤ) ⟶ G) :
    AddCommGrpCat.uliftZMultiplesAddEquiv G h = h (ULift.up 1) := by
  have h1 : uliftZMultiplesHom (G : Type u)
        (AddCommGrpCat.uliftZMultiplesAddEquiv G h) =
      AddCommGrpCat.homAddEquiv h :=
    (uliftZMultiplesHom (G : Type u)).apply_symm_apply (AddCommGrpCat.homAddEquiv h)
  have h2 := congrArg (fun (t : ULift.{u} ℤ →+ (G : Type u)) => t (ULift.up (1 : ℤ))) h1
  rw [uliftZMultiplesHom_apply_apply] at h2
  rw [show (AddEquiv.ulift (ULift.up (1 : ℤ)) : ℤ) = 1 from rfl, one_smul] at h2
  exact h2

set_option backward.isDefEq.respectTransparency false in
/-- **The anchor joint, value form**: `Sheaf.H.equiv₀` evaluates the
`Ext.mk₀`-class of the anchor re-isomorphism followed by the classified
morphism of a section back to the section. -/
theorem hEquiv₀_mk₀_anchor (F : Sheaf J AddCommGrpCat.{u}) {T : C}
    (hT : IsTerminal T) (s : F.obj.obj (op T)) :
    Sheaf.H.equiv₀ F hT
      (Ext.mk₀ ((freeYonedaTopSheafIso (J := J) T hT).inv ≫
        sheafHomOfSection F T s)) = s := by
  set g : (constantSheaf J AddCommGrpCat.{u}).obj (AddCommGrpCat.of (ULift.{u} ℤ)) ⟶ F :=
    (freeYonedaTopSheafIso (J := J) T hT).inv ≫ sheafHomOfSection F T s with hg
  have h1 : Sheaf.H.equiv₀ F hT (Ext.mk₀ g) =
      AddCommGrpCat.uliftZMultiplesAddEquiv _
        ((constantSheafAdj J AddCommGrpCat.{u} hT).homEquiv _ F g) := by
    show AddCommGrpCat.uliftZMultiplesAddEquiv _
        ((constantSheafAdj J AddCommGrpCat.{u} hT).homAddEquiv _ F
          (Ext.addEquiv₀ (Ext.mk₀ g))) = _
    rw [addEquiv₀_mk₀]
    rfl
  rw [h1]
  have h2 : (constantSheafAdj J AddCommGrpCat.{u} hT).homEquiv _ F g =
      (constantPresheafAdj AddCommGrpCat.{u} hT).homEquiv _ _
        ((sheafificationAdjunction J AddCommGrpCat.{u}).homEquiv _ _ g) := by
    show ((constantPresheafAdj AddCommGrpCat.{u} hT).comp
        (sheafificationAdjunction J AddCommGrpCat.{u})).homEquiv _ _ g = _
    rw [Adjunction.comp_homEquiv]
    rfl
  have h3 : (sheafificationAdjunction J AddCommGrpCat.{u}).homEquiv _ _ g =
      (freeYonedaTopIso T hT).inv ≫
        ((sheafificationAdjunction J AddCommGrpCat.{u}).homEquiv _ _
          (sheafHomOfSection F T s)) := by
    rw [hg]
    rw [show (freeYonedaTopSheafIso (J := J) T hT).inv =
        (presheafToSheaf J AddCommGrpCat.{u}).map (freeYonedaTopIso T hT).inv from rfl]
    exact Adjunction.homEquiv_naturality_left _ _ _
  have h4 : (sheafificationAdjunction J AddCommGrpCat.{u}).homEquiv _ _
      (sheafHomOfSection F T s) = freeYonedaHomOfSection s := by
    show (sheafificationAdjunction J AddCommGrpCat.{u}).homEquiv _ _
        (((sheafificationAdjunction J AddCommGrpCat.{u}).homEquiv
          (freeYonedaPresheaf T) F).symm (freeYonedaHomOfSection s)) = _
    exact Equiv.apply_symm_apply _ _
  rw [h2, h3, h4, Adjunction.homEquiv_unit, uliftZMultiplesAddEquiv_up_one]
  show (((freeYonedaTopIso T hT).inv ≫ freeYonedaHomOfSection s).app (op T))
      (((constantPresheafAdj AddCommGrpCat.{u} hT).unit.app
        (AddCommGrpCat.of (ULift.{u} ℤ))) (ULift.up (1 : ℤ))) = s
  rw [show ((constantPresheafAdj AddCommGrpCat.{u} hT).unit.app
      (AddCommGrpCat.of (ULift.{u} ℤ))) (ULift.up (1 : ℤ)) = ULift.up (1 : ℤ) from rfl]
  show ((freeYonedaHomOfSection s).app (op T))
      (((freeYonedaTopIso T hT).inv.app (op T)) (ULift.up (1 : ℤ))) = s
  have hι : ((freeYonedaTopIso T hT).inv.app (op T)) (ULift.up (1 : ℤ)) =
      FreeAbelianGroup.of (𝟙 T) := by
    have hcomp := freeYonedaTopComponent_hom_of T hT T (𝟙 T)
    have hback := congrArg (fun z => (freeYonedaTopComponent T hT T).inv z) hcomp
    rw [Iso.hom_inv_id_apply] at hback
    show ((freeYonedaTopComponent T hT T).inv) (ULift.up (1 : ℤ)) =
      FreeAbelianGroup.of (𝟙 T)
    exact hback.symm
  rw [hι, freeYonedaHomOfSection_app_of]
  show F.obj.map ((𝟙 T).op) s = s
  rw [op_id, CategoryTheory.Functor.map_id]
  rfl

/-- **THE ANCHOR JOINT**: the `Sheaf.H`-class of a section over a terminal
object is the `Ext.mk₀`-class of the anchor re-isomorphism followed by the
classified morphism of the section — the compatibility of Mathlib's
`Sheaf.H.equiv₀` anchor with W3's free-Yoneda anchor. -/
theorem hEquiv₀_symm_eq (F : Sheaf J AddCommGrpCat.{u}) {T : C}
    (hT : IsTerminal T) (s : F.obj.obj (op T)) :
    (Sheaf.H.equiv₀ F hT).symm s =
      Ext.mk₀ ((freeYonedaTopSheafIso (J := J) T hT).inv ≫
        sheafHomOfSection F T s) := by
  apply (Sheaf.H.equiv₀ F hT).injective
  rw [AddEquiv.apply_symm_apply, hEquiv₀_mk₀_anchor]

end Generic

/-! ## Part 1. The morphism of short exact sequences from the local lifts -/

section SESMorphism

open AlgebraicGeometry TopologicalSpace
open HodgePilot.DLog HodgePilot.CartierClass
open HodgePilot.ProjectiveLine HodgePilot.ProjectiveLineUnits
open HodgePilot.ProjectiveLineGraded

attribute [local instance] MvPolynomial.gradedAlgebra

/-- **τ₁ of the SES morphism**: the sheaf morphism `ℤ[U0 ⊓ U1] ⟶ 𝒪^*`
classified by wave 1's literal overlap unit (the transition unit of `dinf`'s
Mayer–Vietoris glue datum). -/
def tauOne : freeYonedaSheaf JP1 (U0 ⊓ U1) ⟶ unitsAb p1 :=
  sheafHomOfSection (unitsAb p1) (U0 ⊓ U1) overlapUnitAb

/-- **τ₂ of the SES morphism**: the `K^*`-lifts of `dinf`'s glue data — the
rational function `zElt` (as `zSectionK`) over the first chart, the unit
lift (zero, additively) over the second.  The Mayer–Vietoris `-ℤ[f₁₃]` sign
slot meets THIS zero: that is where the sign bookkeeping resolves to
`ε = 1`. -/
def tauTwo : (freeYonedaSheaf JP1 U0 ⊞ freeYonedaSheaf JP1 U1) ⟶ KUnitsAb p1 :=
  biprod.desc (sheafHomOfSection (KUnitsAb p1) U0 (zSectionK genericPoint_mem_U0)) 0

/-- **τ₃ of the SES morphism**: the sheaf morphism `ℤ[U0 ⊔ U1] ⟶ K^*/𝒪^*`
classified by wave 1's literal glued datum. -/
def tauThree : freeYonedaSheaf JP1 (U0 ⊔ U1) ⟶ divisorsAb p1 :=
  sheafHomOfSection (divisorsAb p1) (U0 ⊔ U1)
    (dinfGlued : (divisorsAb p1).obj.obj (op (U0 ⊔ U1)))

set_option backward.isDefEq.respectTransparency false in
/-- The restriction of the `U0`-lift to the overlap (wave 2's `kSec`
transport at wave 1's rational function). -/
theorem zSectionK_res_f₁₂ :
    (KUnitsAb p1).obj.map (homOfLE (inf_le_left : U0 ⊓ U1 ≤ U0)).op
        (zSectionK genericPoint_mem_U0) =
      zSectionK genericPoint_mem_U01 := by
  rw [← kSec_zElt genericPoint_mem_U0, ← kSec_zElt genericPoint_mem_U01]
  exact kSec_restrict zeltK _ genericPoint_mem_U0 genericPoint_mem_U01

set_option backward.isDefEq.respectTransparency false in
/-- The inclusion `𝒪^* ⟶ K^*` carries the overlap unit to `zSectionK` at the
overlap (wave 1's `zElt` is BY DEFINITION the germ of the overlap unit). -/
theorem unitsToK_overlapUnitAb :
    (unitsToK p1).hom.app (op (U0 ⊓ U1)) overlapUnitAb =
      zSectionK genericPoint_mem_U01 := by
  rw [unitsToK_app_of_mem p1 (U := op (U0 ⊓ U1)) genericPoint_mem_U01]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The left commuting square of the SES morphism.  The `-ℤ[f₁₃]` slot of
the anchor sequence composes with the ZERO lift: no sign survives. -/
theorem tau_comm₁₂ :
    tauOne ≫ (cartierSC p1).f =
      (Opens.mayerVietorisSquare U0 U1).shortComplex.f ≫ tauTwo := by
  show sheafHomOfSection (unitsAb p1) (U0 ⊓ U1) overlapUnitAb ≫ unitsToK p1 =
    biprod.lift
        (freeYonedaSheafMap (J := JP1) (homOfLE (inf_le_left : U0 ⊓ U1 ≤ U0)))
        (-(freeYonedaSheafMap (J := JP1) (homOfLE (inf_le_right : U0 ⊓ U1 ≤ U1)))) ≫
      biprod.desc (sheafHomOfSection (KUnitsAb p1) U0 (zSectionK genericPoint_mem_U0)) 0
  rw [biprod.lift_desc, Limits.comp_zero, add_zero]
  rw [freeYonedaSheafMap_comp_sheafHomOfSection, zSectionK_res_f₁₂]
  rw [sheafHomOfSection_comp, unitsToK_overlapUnitAb]

set_option backward.isDefEq.respectTransparency false in
/-- The right commuting square of the SES morphism (via the glue receipts of
wave 1: the glued datum restricts to the classes of the lifts). -/
theorem tau_comm₂₃ :
    tauTwo ≫ (cartierSC p1).g =
      (Opens.mayerVietorisSquare U0 U1).shortComplex.g ≫ tauThree := by
  apply biprod.hom_ext'
  · show biprod.inl ≫
        (biprod.desc (sheafHomOfSection (KUnitsAb p1) U0
          (zSectionK genericPoint_mem_U0)) 0 ≫ divisorsπ p1) =
      biprod.inl ≫
        (biprod.desc
          (freeYonedaSheafMap (J := JP1) (homOfLE (le_sup_left : U0 ≤ U0 ⊔ U1)))
          (freeYonedaSheafMap (J := JP1) (homOfLE (le_sup_right : U1 ≤ U0 ⊔ U1))) ≫
        sheafHomOfSection (divisorsAb p1) (U0 ⊔ U1)
          (dinfGlued : (divisorsAb p1).obj.obj (op (U0 ⊔ U1))))
    rw [biprod.inl_desc_assoc, biprod.inl_desc_assoc]
    rw [freeYonedaSheafMap_comp_sheafHomOfSection, sheafHomOfSection_comp]
    have hL : (divisorsAb p1).obj.map
        (homOfLE (le_sup_left : U0 ≤ U0 ⊔ U1)).op
        (dinfGlued : (divisorsAb p1).obj.obj (op (U0 ⊔ U1))) =
        (divisorsπ p1).hom.app (op U0) (zSectionK genericPoint_mem_U0) :=
      dinfGlued_restrict_left
    exact congrArg (fun s => sheafHomOfSection (divisorsAb p1) U0 s) hL.symm
  · show biprod.inr ≫
        (biprod.desc (sheafHomOfSection (KUnitsAb p1) U0
          (zSectionK genericPoint_mem_U0)) 0 ≫ divisorsπ p1) =
      biprod.inr ≫
        (biprod.desc
          (freeYonedaSheafMap (J := JP1) (homOfLE (le_sup_left : U0 ≤ U0 ⊔ U1)))
          (freeYonedaSheafMap (J := JP1) (homOfLE (le_sup_right : U1 ≤ U0 ⊔ U1))) ≫
        sheafHomOfSection (divisorsAb p1) (U0 ⊔ U1)
          (dinfGlued : (divisorsAb p1).obj.obj (op (U0 ⊔ U1))))
    rw [biprod.inr_desc_assoc, biprod.inr_desc_assoc, Limits.zero_comp]
    rw [freeYonedaSheafMap_comp_sheafHomOfSection]
    have hR : (divisorsAb p1).obj.map
        (homOfLE (le_sup_right : U1 ≤ U0 ⊔ U1)).op
        (dinfGlued : (divisorsAb p1).obj.obj (op (U0 ⊔ U1))) =
        (0 : (divisorsAb p1).obj.obj (op U1)) :=
      dinfGlued_restrict_right
    rw [hR, sheafHomOfSection_zero]

/-- **The morphism of short exact sequences** from Riou's Mayer–Vietoris
anchor sequence to the Cartier sequence, built from `dinf`'s explicit local
lifts (the construction the obstruction receipt of the parked `Prop` asked
for). -/
def mvToCartier :
    (Opens.mayerVietorisSquare U0 U1).shortComplex ⟶ cartierSC p1 where
  τ₁ := tauOne
  τ₂ := tauTwo
  τ₃ := tauThree
  comm₁₂ := tau_comm₁₂
  comm₂₃ := tau_comm₂₃

/-- **Pre-composition becomes post-composition**: `extClass`-naturality at
the morphism of short exact sequences. -/
theorem mv_extClass_natural :
    ((Opens.mayerVietorisSquare U0 U1).shortComplex_shortExact.extClass).comp
        (Ext.mk₀ tauOne) (add_zero 1) =
      (Ext.mk₀ tauThree).comp (cartierδ p1) (zero_add 1) :=
  ShortComplex.ShortExact.extClass_naturality
    (Opens.mayerVietorisSquare U0 U1).shortComplex_shortExact
    (cartierSC_shortExact p1) mvToCartier

set_option backward.isDefEq.respectTransparency false in
/-- The connecting map of the Mayer–Vietoris sequence is `Ext`-precomposition
with the extension class of the anchor sequence (definitional receipt). -/
theorem mvδ_apply (F : Sheaf JP1 AddCommGrpCat.{0})
    (x : Ext (freeYonedaSheaf JP1 (U0 ⊓ U1)) F 0) :
    (Opens.mayerVietorisSquare U0 U1).δ F 0 1 rfl x =
      ((Opens.mayerVietorisSquare U0 U1).shortComplex_shortExact.extClass).comp x
        (add_zero 1) :=
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- **Wave 1's divisor datum, unpacked at the free-Yoneda anchor**: `dinf`
is the `Ext.mk₀`-class of the anchor re-isomorphism, the free map along
`⊤ ⟶ U0 ⊔ U1`, and `τ₃` (the classified glue datum). -/
theorem dinf_eq_mk₀ :
    dinf = Ext.mk₀
      ((freeYonedaTopSheafIso (J := JP1) (⊤ : p1.Opens) (opensTopIsTerminal p1)).inv ≫
        (freeYonedaSheafMap (J := JP1) (homOfLE U0_sup_U1.ge) ≫ tauThree)) := by
  show (cdivSectionsEquiv p1).symm dinfTopSection = _
  have h1 : freeYonedaSheafMap (J := JP1) (homOfLE U0_sup_U1.ge) ≫ tauThree =
      sheafHomOfSection (divisorsAb p1) (⊤ : p1.Opens) dinfTopSection := by
    show freeYonedaSheafMap (J := JP1) (homOfLE U0_sup_U1.ge) ≫
      sheafHomOfSection (divisorsAb p1) (U0 ⊔ U1)
        (dinfGlued : (divisorsAb p1).obj.obj (op (U0 ⊔ U1))) = _
    rw [freeYonedaSheafMap_comp_sheafHomOfSection]
    rfl
  rw [h1]
  exact hEquiv₀_symm_eq (divisorsAb p1) (opensTopIsTerminal p1) dinfTopSection

/-- The free map along `⊤ ⟶ U0 ⊔ U1` is the transport of the covering
equality (the arrow is unique, and equal opens transport). -/
theorem freeYonedaSheafMap_sup :
    freeYonedaSheafMap (J := JP1) (homOfLE U0_sup_U1.ge) =
      (eqToIso (congrArg (freeYonedaSheaf JP1) U0_sup_U1)).inv := by
  rw [show (homOfLE U0_sup_U1.ge : (⊤ : p1.Opens) ⟶ U0 ⊔ U1) =
      eqToHom U0_sup_U1.symm from Subsingleton.elim _ _]
  rw [freeYonedaSheafMap_eqToHom, eqToIso.inv]

end SESMorphism

/-! ## Part 2. The site-move collapse -/

section SiteCollapse

open AlgebraicGeometry TopologicalSpace
open HodgePilot.Hyper HodgePilot.DLog HodgePilot.DeRhamSheaf HodgePilot.DeRhamPresheaf
open HodgePilot.CycleClassOne HodgePilot.CartierClass HodgePilot.CycCarrier
open HodgePilot.ProjectiveLine HodgePilot.ProjectiveLineUnits
open HodgePilot.ProjectiveLineGraded

attribute [local instance] MvPolynomial.gradedAlgebra

/-- **The space-side dlog morphism of sheaves**: the presheaf-level `dlog`
over ALL opens, extended into the space-side Ω¹-sheaf along W3's sections
comparison.  (The affine-site `dlogSheaf` is its restriction —
`functor_map_dlogSheaf`.) -/
def dlogSpace : unitsAb p1 ⟶ ProjectiveLineGraded.omegaSheaf :=
  ⟨dlogOpens ProjectiveLineGraded.φC ≫ ProjectiveLineGraded.secComparison⟩

theorem dlogSpace_hom :
    dlogSpace.hom =
      dlogOpens ProjectiveLineGraded.φC ≫ ProjectiveLineGraded.secComparison :=
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The affine-side comparison: `dlogSheaf` followed by the unit of the
dense-subsite equivalence is the restriction of `dlogSpace` (componentwise:
`secComparison` restricts to the unit on the subsite,
`secComparison_app_site`). -/
theorem dlogSheaf_unit_eq :
    dlogSheaf ProjectiveLineGraded.φC ≫
        (DeRhamSpaceAgree.siteToSpaceEquiv p1).unitIso.hom.app
          (deRhamSheafAb ProjectiveLineGraded.φC 1) =
      (DeRhamSpaceAgree.siteToSpaceEquiv p1).inverse.map dlogSpace := by
  apply Sheaf.hom_ext
  refine NatTrans.ext (funext fun W => ?_)
  show (dlogSite ProjectiveLineGraded.φC).app W ≫
      ((DeRhamSpaceAgree.siteToSpaceEquiv p1).unitIso.hom.app
        (deRhamSheafAb ProjectiveLineGraded.φC 1)).hom.app W =
    (dlogOpens ProjectiveLineGraded.φC ≫ ProjectiveLineGraded.secComparison).app
      ((Scheme.AffineZariskiSite.toOpensFunctor p1).op.obj W)
  rw [NatTrans.comp_app]
  rw [show ProjectiveLineGraded.secComparison.app
      ((Scheme.AffineZariskiSite.toOpensFunctor p1).op.obj W) =
      ProjectiveLineGraded.unitRestrictionIso.hom.app W from
    secComparison_app_site W.unop]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- **The transported dlog is the space-side dlog**: the image of the
affine-site `dlogSheaf` under the dense-subsite equivalence is the counit
component followed by `dlogSpace`. -/
theorem functor_map_dlogSheaf :
    (DeRhamSpaceAgree.siteToSpaceEquiv p1).functor.map
        (dlogSheaf ProjectiveLineGraded.φC) =
      (DeRhamSpaceAgree.siteToSpaceEquiv p1).counitIso.hom.app (unitsAb p1) ≫
        dlogSpace := by
  apply (DeRhamSpaceAgree.siteToSpaceEquiv p1).inverse.map_injective
  rw [Functor.map_comp]
  haveI : IsIso ((DeRhamSpaceAgree.siteToSpaceEquiv p1).unitIso.hom.app
      (unitsAffine p1)) :=
    inferInstanceAs (IsIso
      (((DeRhamSpaceAgree.siteToSpaceEquiv p1).unitIso.app (unitsAffine p1)).hom))
  rw [← cancel_epi ((DeRhamSpaceAgree.siteToSpaceEquiv p1).unitIso.hom.app
    (unitsAffine p1))]
  have hL : (DeRhamSpaceAgree.siteToSpaceEquiv p1).unitIso.hom.app (unitsAffine p1) ≫
      (DeRhamSpaceAgree.siteToSpaceEquiv p1).inverse.map
        ((DeRhamSpaceAgree.siteToSpaceEquiv p1).functor.map
          (dlogSheaf ProjectiveLineGraded.φC)) =
      dlogSheaf ProjectiveLineGraded.φC ≫
        (DeRhamSpaceAgree.siteToSpaceEquiv p1).unitIso.hom.app
          (deRhamSheafAb ProjectiveLineGraded.φC 1) :=
    ((DeRhamSpaceAgree.siteToSpaceEquiv p1).unitIso.hom.naturality
      (dlogSheaf ProjectiveLineGraded.φC)).symm
  rw [hL, dlogSheaf_unit_eq, ← Category.assoc]
  rw [show (DeRhamSpaceAgree.siteToSpaceEquiv p1).unitIso.hom.app (unitsAffine p1) ≫
      (DeRhamSpaceAgree.siteToSpaceEquiv p1).inverse.map
        ((DeRhamSpaceAgree.siteToSpaceEquiv p1).counitIso.hom.app (unitsAb p1)) =
      𝟙 _ from (DeRhamSpaceAgree.siteToSpaceEquiv p1).unit_inverse_comp (unitsAb p1)]
  rw [Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
/-- The counit-inverse component absorbs into `dlogSpace`. -/
theorem counitInv_dlogSpace :
    (DeRhamSpaceAgree.siteToSpaceEquiv p1).counitIso.inv.app (unitsAb p1) ≫
      (DeRhamSpaceAgree.siteToSpaceEquiv p1).functor.map
        (dlogSheaf ProjectiveLineGraded.φC) = dlogSpace := by
  rw [functor_map_dlogSheaf, ← Category.assoc, Iso.inv_hom_id_app, Category.id_comp]

/-! ### The counit conjugation of the Cartier class -/

set_option backward.isDefEq.respectTransparency false in
/-- The counit morphism of short exact sequences: the double transport of
the Cartier sequence maps onto the Cartier sequence by the counit
components. -/
def cartierCounit :
    (cartierSCAffine p1).map (DeRhamSpaceAgree.siteToSpaceEquiv p1).functor ⟶
      cartierSC p1 where
  τ₁ := (DeRhamSpaceAgree.siteToSpaceEquiv p1).counitIso.hom.app (unitsAb p1)
  τ₂ := (DeRhamSpaceAgree.siteToSpaceEquiv p1).counitIso.hom.app (KUnitsAb p1)
  τ₃ := (DeRhamSpaceAgree.siteToSpaceEquiv p1).counitIso.hom.app (divisorsAb p1)
  comm₁₂ :=
    ((DeRhamSpaceAgree.siteToSpaceEquiv p1).counitIso.hom.naturality (unitsToK p1)).symm
  comm₂₃ :=
    ((DeRhamSpaceAgree.siteToSpaceEquiv p1).counitIso.hom.naturality (divisorsπ p1)).symm

set_option backward.isDefEq.respectTransparency false in
/-- **The round trip of the Cartier class is counit conjugation**:
transported to the affine site and back, `cartierδ` is the counit-component
conjugate of itself (`extClass`-naturality at `cartierCounit`). -/
theorem cartierδ_roundTrip :
    (cartierδAffine p1).mapExactFunctor (DeRhamSpaceAgree.siteToSpaceEquiv p1).functor =
      (Ext.mk₀ ((DeRhamSpaceAgree.siteToSpaceEquiv p1).counitIso.hom.app
          (divisorsAb p1))).comp
        ((cartierδ p1).comp
          (Ext.mk₀ ((DeRhamSpaceAgree.siteToSpaceEquiv p1).counitIso.inv.app
            (unitsAb p1)))
          (add_zero 1))
        (zero_add 1) := by
  have hmap : (cartierδAffine p1).mapExactFunctor
      (DeRhamSpaceAgree.siteToSpaceEquiv p1).functor =
      ((cartierSCAffine_shortExact p1).map_of_exact
        (DeRhamSpaceAgree.siteToSpaceEquiv p1).functor).extClass := by
    rw [show cartierδAffine p1 = (cartierSCAffine_shortExact p1).extClass from rfl]
    exact Ext.mapExactFunctor_extClass _ (cartierSCAffine_shortExact p1)
  have hnat := ShortComplex.ShortExact.extClass_naturality
    ((cartierSCAffine_shortExact p1).map_of_exact
      (DeRhamSpaceAgree.siteToSpaceEquiv p1).functor)
    (cartierSC_shortExact p1) cartierCounit
  have h2 := congrArg
    (fun t => t.comp
      (Ext.mk₀ ((DeRhamSpaceAgree.siteToSpaceEquiv p1).counitIso.inv.app (unitsAb p1)))
      (add_zero 1)) hnat
  beta_reduce at h2
  rw [Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀] at h2
  rw [show cartierCounit.τ₁ =
      (DeRhamSpaceAgree.siteToSpaceEquiv p1).counitIso.hom.app (unitsAb p1) from rfl,
    Iso.hom_inv_id_app] at h2
  rw [show (𝟙 (((DeRhamSpaceAgree.siteToSpaceEquiv p1).inverse ⋙
        (DeRhamSpaceAgree.siteToSpaceEquiv p1).functor).obj (unitsAb p1))) =
      (𝟙 (((cartierSCAffine p1).map
        (DeRhamSpaceAgree.siteToSpaceEquiv p1).functor).X₁)) from rfl,
    Ext.comp_mk₀_id, Ext.comp_assoc_of_third_deg_zero] at h2
  rw [hmap]
  exact h2

set_option backward.isDefEq.respectTransparency false in
/-- The anchor legs of the two transports cancel by the triangle identity. -/
theorem anchor_legs :
    (DeRhamSpaceAgree.zConstSheafSpaceIso p1).inv ≫
      (DeRhamSpaceAgree.siteToSpaceEquiv p1).functor.map (zConstSiteAnchorIso p1).inv ≫
        (DeRhamSpaceAgree.siteToSpaceEquiv p1).counitIso.hom.app
          (Hyper.zConstSheaf (Opens.grothendieckTopology (p1 : TopCat))) =
      𝟙 (Hyper.zConstSheaf (Opens.grothendieckTopology (p1 : TopCat))) := by
  have ha : (zConstSiteAnchorIso p1).inv =
      (DeRhamSpaceAgree.siteToSpaceEquiv p1).unitIso.hom.app
        (Hyper.zConstSheaf (Scheme.AffineZariskiSite.grothendieckTopology p1)) ≫
      (DeRhamSpaceAgree.siteToSpaceEquiv p1).inverse.map
        (DeRhamSpaceAgree.zConstSheafSpaceIso p1).hom := by
    show ((DeRhamSpaceAgree.siteToSpaceEquiv p1).inverse.mapIso
        (DeRhamSpaceAgree.zConstSheafSpaceIso p1).symm ≪≫
      ((DeRhamSpaceAgree.siteToSpaceEquiv p1).unitIso.app
        (Hyper.zConstSheaf
          (Scheme.AffineZariskiSite.grothendieckTopology p1))).symm).inv = _
    rw [Iso.trans_inv, Iso.symm_inv, Functor.mapIso_inv, Iso.symm_inv]
    rfl
  rw [ha, Functor.map_comp, Category.assoc]
  have hb : (DeRhamSpaceAgree.siteToSpaceEquiv p1).functor.map
      ((DeRhamSpaceAgree.siteToSpaceEquiv p1).inverse.map
        (DeRhamSpaceAgree.zConstSheafSpaceIso p1).hom) ≫
      (DeRhamSpaceAgree.siteToSpaceEquiv p1).counitIso.hom.app
        (Hyper.zConstSheaf (Opens.grothendieckTopology (p1 : TopCat))) =
      (DeRhamSpaceAgree.siteToSpaceEquiv p1).counitIso.hom.app
        ((DeRhamSpaceAgree.siteToSpaceEquiv p1).functor.obj
          (Hyper.zConstSheaf (Scheme.AffineZariskiSite.grothendieckTopology p1))) ≫
        (DeRhamSpaceAgree.zConstSheafSpaceIso p1).hom :=
    (DeRhamSpaceAgree.siteToSpaceEquiv p1).counitIso.hom.naturality
      (DeRhamSpaceAgree.zConstSheafSpaceIso p1).hom
  rw [hb]
  -- retype once (CYC-G15): the goal after `hb` is ill-typed at instances
  -- transparency, so prove the same equation freshly and bridge by `exact`.
  have hfin : (DeRhamSpaceAgree.zConstSheafSpaceIso p1).inv ≫
      (DeRhamSpaceAgree.siteToSpaceEquiv p1).functor.map
        ((DeRhamSpaceAgree.siteToSpaceEquiv p1).unitIso.hom.app
          (Hyper.zConstSheaf (Scheme.AffineZariskiSite.grothendieckTopology p1))) ≫
        (DeRhamSpaceAgree.siteToSpaceEquiv p1).counitIso.hom.app
          ((DeRhamSpaceAgree.siteToSpaceEquiv p1).functor.obj
            (Hyper.zConstSheaf (Scheme.AffineZariskiSite.grothendieckTopology p1))) ≫
        (DeRhamSpaceAgree.zConstSheafSpaceIso p1).hom =
      𝟙 (Hyper.zConstSheaf (Opens.grothendieckTopology (p1 : TopCat))) := by
    have htri := (DeRhamSpaceAgree.siteToSpaceEquiv p1).functor_unit_comp
      (Hyper.zConstSheaf (Scheme.AffineZariskiSite.grothendieckTopology p1))
    exact ((congrArg (fun t => (DeRhamSpaceAgree.zConstSheafSpaceIso p1).inv ≫ t)
        (Category.assoc
          ((DeRhamSpaceAgree.siteToSpaceEquiv p1).functor.map
            ((DeRhamSpaceAgree.siteToSpaceEquiv p1).unitIso.hom.app
              (Hyper.zConstSheaf (Scheme.AffineZariskiSite.grothendieckTopology p1))))
          ((DeRhamSpaceAgree.siteToSpaceEquiv p1).counitIso.hom.app
            ((DeRhamSpaceAgree.siteToSpaceEquiv p1).functor.obj
              (Hyper.zConstSheaf (Scheme.AffineZariskiSite.grothendieckTopology p1))))
          (DeRhamSpaceAgree.zConstSheafSpaceIso p1).hom)).symm).trans
      ((congrArg (fun t => (DeRhamSpaceAgree.zConstSheafSpaceIso p1).inv ≫ t ≫
          (DeRhamSpaceAgree.zConstSheafSpaceIso p1).hom) htri).trans
        ((congrArg (fun t => (DeRhamSpaceAgree.zConstSheafSpaceIso p1).inv ≫ t)
          (Category.id_comp (DeRhamSpaceAgree.zConstSheafSpaceIso p1).hom)).trans
          (DeRhamSpaceAgree.zConstSheafSpaceIso p1).inv_hom_id))
  exact hfin

/-! ### The collapse -/

/-- The forward transport, unfolded (definitional receipt). -/
theorem omegaSiteToSpace_apply (w : Sheaf.H (deRhamSheafAb ProjectiveLineGraded.φC 1) 1) :
    ProjectiveLineDetection.omegaSiteToSpace w =
      (Ext.mk₀ (DeRhamSpaceAgree.zConstSheafSpaceIso p1).inv).comp
        (w.mapExactFunctor (DeRhamSpaceAgree.siteToSpaceEquiv p1).functor)
        (zero_add 1) :=
  rfl

/-- The backward transport, unfolded (definitional receipt). -/
theorem unitsHSiteEquiv_apply (y : unitsH p1 1) :
    unitsHSiteEquiv p1 1 y =
      (Ext.mk₀ (zConstSiteAnchorIso p1).inv).comp
        (y.mapExactFunctor (DeRhamSpaceAgree.siteToSpaceEquiv p1).symm.functor)
        (zero_add 1) :=
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- **THE SITE-MOVE COLLAPSE**: the truncation-bridge image of the canonical
`σ≥1`-representative of `dinfCycleClass` is the space-side `dlog`-image of
wave 1's divisor class — every transport leg cancels; everything on the
space site from here on. -/
theorem bridge_collapse :
    ProjectiveLineDetection.truncationBridge ProjectiveLineDetection.dinfCycleClassTrunc =
      dinf.comp ((cartierδ p1).comp (Ext.mk₀ dlogSpace) (add_zero 1)) (zero_add 1) := by
  rw [ProjectiveLineDetection.truncationBridge_dinfCycleClassTrunc,
    omegaSiteToSpace_apply, Sheaf.H.map_apply, unitsHSiteEquiv_apply]
  -- expand `dinfClass` before the transports
  have h₀ : dinfClass = (Ext.mk₀ (Ext.addEquiv₀ dinf)).comp (cartierδ p1) (zero_add 1) := by
    rw [Ext.mk₀_addEquiv₀_apply]
    rfl
  rw [h₀]
  -- distribute both transports (outermost-first), then rewrite the site move
  rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_comp,
    Ext.mapExactFunctor_mk₀, Ext.mapExactFunctor_mk₀, Ext.mapExactFunctor_mk₀,
    cartierδAffine_eq_siteMove]
  -- the Cartier round trip is counit conjugation (one more distribution pair
  -- first: comp #3 above created a fresh comp-under-mapExactFunctor redex)
  rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀, cartierδ_roundTrip]
  -- the naturality of the counit at `dinf`'s underlying morphism
  have hw : (DeRhamSpaceAgree.siteToSpaceEquiv p1).functor.map
      ((DeRhamSpaceAgree.siteToSpaceEquiv p1).symm.functor.map (Ext.addEquiv₀ dinf)) =
      ((DeRhamSpaceAgree.siteToSpaceEquiv p1).counitIso.hom.app
          (Hyper.zConstSheaf (Opens.grothendieckTopology (p1 : TopCat))) ≫
        Ext.addEquiv₀ dinf) ≫
      (DeRhamSpaceAgree.siteToSpaceEquiv p1).counitIso.inv.app (divisorsAb p1) := by
    exact (Iso.eq_comp_inv
        ((DeRhamSpaceAgree.siteToSpaceEquiv p1).counitIso.app (divisorsAb p1))).mpr
      ((DeRhamSpaceAgree.siteToSpaceEquiv p1).counitIso.hom.naturality
        (Ext.addEquiv₀ dinf))
  rw [hw]
  -- fuse the `mk₀` legs
  simp only [Ext.mk₀_comp_mk₀_assoc]
  -- simplify the fused anchor morphism
  rw [show (DeRhamSpaceAgree.siteToSpaceEquiv p1).functor.map (zConstSiteAnchorIso p1).inv ≫
      (((DeRhamSpaceAgree.siteToSpaceEquiv p1).counitIso.hom.app
          (Hyper.zConstSheaf (Opens.grothendieckTopology (p1 : TopCat))) ≫
        Ext.addEquiv₀ dinf) ≫
        (DeRhamSpaceAgree.siteToSpaceEquiv p1).counitIso.inv.app (divisorsAb p1)) ≫
      (DeRhamSpaceAgree.siteToSpaceEquiv p1).counitIso.hom.app (divisorsAb p1) =
      (DeRhamSpaceAgree.siteToSpaceEquiv p1).functor.map (zConstSiteAnchorIso p1).inv ≫
        (DeRhamSpaceAgree.siteToSpaceEquiv p1).counitIso.hom.app
          (Hyper.zConstSheaf (Opens.grothendieckTopology (p1 : TopCat))) ≫
        Ext.addEquiv₀ dinf from
    congrArg (fun t => (DeRhamSpaceAgree.siteToSpaceEquiv p1).functor.map
        (zConstSiteAnchorIso p1).inv ≫ t)
      ((Category.assoc
          ((DeRhamSpaceAgree.siteToSpaceEquiv p1).counitIso.hom.app
              (Hyper.zConstSheaf (Opens.grothendieckTopology (p1 : TopCat))) ≫
            Ext.addEquiv₀ dinf)
          ((DeRhamSpaceAgree.siteToSpaceEquiv p1).counitIso.inv.app (divisorsAb p1))
          ((DeRhamSpaceAgree.siteToSpaceEquiv p1).counitIso.hom.app
            (divisorsAb p1))).trans
        ((congrArg (fun t =>
            ((DeRhamSpaceAgree.siteToSpaceEquiv p1).counitIso.hom.app
                (Hyper.zConstSheaf (Opens.grothendieckTopology (p1 : TopCat))) ≫
              Ext.addEquiv₀ dinf) ≫ t)
          (Iso.inv_hom_id_app (DeRhamSpaceAgree.siteToSpaceEquiv p1).counitIso
            (divisorsAb p1))).trans
          (Category.comp_id _)))]
  -- reassociate the dlog leg inward and absorb the counit inverse
  rw [Ext.comp_assoc_of_third_deg_zero, Ext.comp_assoc_of_second_deg_zero,
    Ext.mk₀_comp_mk₀, counitInv_dlogSpace]
  -- fuse the outer anchor leg and cancel by the triangle identity
  rw [Ext.mk₀_comp_mk₀_assoc]
  rw [show (DeRhamSpaceAgree.zConstSheafSpaceIso p1).inv ≫
      (DeRhamSpaceAgree.siteToSpaceEquiv p1).functor.map (zConstSiteAnchorIso p1).inv ≫
        (DeRhamSpaceAgree.siteToSpaceEquiv p1).counitIso.hom.app
          (Hyper.zConstSheaf (Opens.grothendieckTopology (p1 : TopCat))) ≫
        Ext.addEquiv₀ dinf = Ext.addEquiv₀ dinf from by
    rw [← Category.assoc, ← Category.assoc]
    rw [show ((DeRhamSpaceAgree.zConstSheafSpaceIso p1).inv ≫
        (DeRhamSpaceAgree.siteToSpaceEquiv p1).functor.map (zConstSiteAnchorIso p1).inv) ≫
        (DeRhamSpaceAgree.siteToSpaceEquiv p1).counitIso.hom.app
          (Hyper.zConstSheaf (Opens.grothendieckTopology (p1 : TopCat))) =
        𝟙 _ from by rw [Category.assoc]; exact anchor_legs]
    rw [Category.id_comp]
    rfl]
  exact congrArg
    (fun t => Ext.comp t ((cartierδ p1).comp (Ext.mk₀ dlogSpace) (add_zero 1)) (zero_add 1))
    (Ext.mk₀_addEquiv₀_apply dinf)

end SiteCollapse

/-! ## Part 3. The theorem: `ε = 1`, the retirement, and the payoff -/

section Payoff

open AlgebraicGeometry TopologicalSpace
open HodgePilot.DLog HodgePilot.CartierClass HodgePilot.CycCarrier
open HodgePilot.ProjectiveLine HodgePilot.ProjectiveLineUnits
open HodgePilot.ProjectiveLineGraded

attribute [local instance] MvPolynomial.gradedAlgebra

set_option backward.isDefEq.respectTransparency false in
/-- **The value computation (wave 2's glue receipt through `dlog`)**: the
space-side `dlog` of the classified overlap unit is the classified
`dz/z`-section — `τ₁ ≫ dlogSpace` classifies W3's literal `omegaSec`. -/
theorem tauOne_dlogSpace :
    tauOne ≫ dlogSpace =
      sheafHomOfSection ProjectiveLineGraded.omegaSheaf (U0 ⊓ U1)
        ProjectiveLineGraded.omegaSec := by
  show sheafHomOfSection (unitsAb p1) (U0 ⊓ U1) overlapUnitAb ≫ dlogSpace = _
  rw [sheafHomOfSection_comp]
  congr 1
  show (ProjectiveLineGraded.secComparison.app (op (U0 ⊓ U1)))
      ((dlogOpens ProjectiveLineGraded.φC).app (op (U0 ⊓ U1)) overlapUnitAb) =
    ProjectiveLineGraded.omegaSec
  have hval : (dlogOpens ProjectiveLineGraded.φC).app (op (U0 ⊓ U1)) overlapUnitAb =
      ProjectiveLineGraded.omegaRing := by
    show dlogHom ℂ (DeRhamPresheaf.Sec ProjectiveLineGraded.φC (U0 ⊓ U1)) overlapUnitAb =
      ProjectiveLineGraded.omegaRing
    rw [dlogHom_apply, ProjectiveLineGraded.omegaRing_receipt, DLog.map_dlog]
    have hunit : Units.map ((ProjectiveLineGraded.overlapAlgHom :
          LaurentPolynomial ℂ →ₐ[ℂ] DeRhamPresheaf.Sec ProjectiveLineGraded.φC (U0 ⊓ U1)) :
          LaurentPolynomial ℂ →* DeRhamPresheaf.Sec ProjectiveLineGraded.φC (U0 ⊓ U1))
        (ContentAnchor.tUnit ℂ) =
        Additive.toMul overlapUnitAb := by
      apply Units.ext
      show ProjectiveLineGraded.overlapAlgHom
        ((ContentAnchor.tUnit ℂ : (LaurentPolynomial ℂ)ˣ) : LaurentPolynomial ℂ) = _
      rw [ContentAnchor.tUnit_val]
      exact ProjectiveLineGraded.overlapAlgHom_T
    rw [hunit]
    rfl
  rw [hval]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- W3's degree-0 edge input, as a classified morphism (definitional
receipt). -/
theorem omegaH_receipt :
    ProjectiveLineGraded.omegaH =
      Ext.mk₀ (sheafHomOfSection ProjectiveLineGraded.omegaSheaf (U0 ⊓ U1)
        ProjectiveLineGraded.omegaSec) :=
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- W3's edge class, unpacked to the raw `Ext`-composite (the two left
re-anchors fused). -/
theorem edgeClassH_expand :
    ProjectiveLineGraded.edgeClassH =
      (Ext.mk₀
        ((freeYonedaTopSheafIso (J := JP1) (⊤ : p1.Opens)
            (CartierClass.opensTopIsTerminal p1)).inv ≫
          (eqToIso (congrArg (freeYonedaSheaf JP1) U0_sup_U1)).inv)).comp
        (((Opens.mayerVietorisSquare U0 U1).shortComplex_shortExact.extClass).comp
          ProjectiveLineGraded.omegaH (add_zero 1))
        (zero_add 1) := by
  show CycCarrier.extReanchorLeft
      (freeYonedaTopSheafIso (J := JP1) (⊤ : p1.Opens)
        (CartierClass.opensTopIsTerminal p1)) 1
      (CycCarrier.extReanchorLeft
        (eqToIso (congrArg (freeYonedaSheaf JP1) U0_sup_U1)) 1
        ProjectiveLineGraded.edgeClassGraded) = _
  rw [CycCarrier.extReanchorLeft_apply, CycCarrier.extReanchorLeft_apply,
    Ext.mk₀_comp_mk₀_assoc]
  rw [show ProjectiveLineGraded.edgeClassGraded =
      ((Opens.mayerVietorisSquare U0 U1).shortComplex_shortExact.extClass).comp
        ProjectiveLineGraded.omegaH (add_zero 1) from
    mvδ_apply ProjectiveLineGraded.omegaSheaf ProjectiveLineGraded.omegaH]

set_option backward.isDefEq.respectTransparency false in
/-- **THE IDENTIFICATION, WITH THE SIGN PINNED: `ε = 1`.**  The
truncation-bridge image of the canonical `σ≥1`-level representative of
`dinfCycleClass` IS W3's edge class `edgeClassH` — on the nose, no sign.
(The `σ≥1`-truncated level only; nothing about the full `ℍ²` class — see
the module docstring.) -/
theorem truncationBridge_dinfCycleClassTrunc_eq_edgeClassH :
    ProjectiveLineDetection.truncationBridge ProjectiveLineDetection.dinfCycleClassTrunc =
      ProjectiveLineGraded.edgeClassH := by
  rw [bridge_collapse, dinf_eq_mk₀, edgeClassH_expand]
  -- split the classified composite
  rw [show ((freeYonedaTopSheafIso (J := JP1) (⊤ : p1.Opens)
        (CartierClass.opensTopIsTerminal p1)).inv ≫
      (freeYonedaSheafMap (J := JP1) (homOfLE U0_sup_U1.ge) ≫ tauThree)) =
      (((freeYonedaTopSheafIso (J := JP1) (⊤ : p1.Opens)
        (CartierClass.opensTopIsTerminal p1)).inv ≫
        freeYonedaSheafMap (J := JP1) (homOfLE U0_sup_U1.ge)) ≫ tauThree) from by
    rw [Category.assoc]]
  rw [← Ext.mk₀_comp_mk₀]
  -- move `τ₃` against the Cartier class and apply the naturality
  rw [Ext.comp_assoc_of_second_deg_zero]
  rw [← Ext.comp_assoc_of_third_deg_zero, ← mv_extClass_natural,
    Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀, tauOne_dlogSpace,
    ← omegaH_receipt]
  -- align the anchor legs
  rw [freeYonedaSheafMap_sup]

end Payoff

/-! ## Part 4. The retirement and the unconditional theorems -/

section Retirement

open HodgePilot.ProjectiveLineDetection

/-- **The named `Prop` `GradedEdgeIdentification` of
`HodgePilot.ProjectiveLineDetection` HOLDS**, with the sign unit `ε = 1`.
(The `Prop` remains stated there, where its docstring — written before this
module — records it as parked; this theorem is its proof, exactly the
`GradedTruncationDetection` retirement pattern.) -/
theorem gradedEdgeIdentification : GradedEdgeIdentification :=
  ⟨1, by
    rw [Units.val_one, one_zsmul]
    exact truncationBridge_dinfCycleClassTrunc_eq_edgeClassH⟩

/-- Statement-drift guard (definitional receipt): the `Prop` proved above is
the literal parked spelling of `HodgePilot.ProjectiveLineDetection`. -/
theorem gradedEdgeIdentification_receipt :
    GradedEdgeIdentification =
      (∃ ε : ℤˣ, truncationBridge dinfCycleClassTrunc =
        (ε : ℤ) • ProjectiveLineGraded.edgeClassH) :=
  rfl

/-- **UNCONDITIONAL (the payoff): the canonical `σ≥1`-level representative
of `dinfCycleClass` is NONZERO** — the shipped conditional theorem of
`HodgePilot.ProjectiveLineDetection`, discharged by the identification.

This is a statement about the `σ≥1`-TRUNCATED carrier only: it does **not**
assert `dinfCycleClass ≠ 0` in `ℍ²_dR(ℙ¹)` — the passage from the truncated
level to the full hypercohomology stays gated on the separate named `Prop`
`InterferenceExclusion` of `HodgePilot.ProjectiveLineGraded`, untouched by
this module.  Nothing here makes the Hodge conjecture statable. -/
theorem dinfCycleClassTrunc_ne_zero : dinfCycleClassTrunc ≠ 0 :=
  dinfCycleClassTrunc_ne_zero_of_identification gradedEdgeIdentification

/-- The bridge-image form of the unconditional nonvanishing (same truncated-
level entitlement and the same `InterferenceExclusion` gate as
`dinfCycleClassTrunc_ne_zero`). -/
theorem truncationBridge_dinfCycleClassTrunc_ne_zero :
    truncationBridge dinfCycleClassTrunc ≠ 0 :=
  truncationBridge_dinfCycleClassTrunc_ne_zero_of_identification
    gradedEdgeIdentification

end Retirement

end GradedEdgeProof

end HodgePilot

end
