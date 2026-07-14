import HodgePilot.CycSplitEngine
import HodgePilot.CycCarrier
import HodgePilot.DeRhamWedgeChain

/-! # A constructed pairing-shaped assignment on divisor data, valued in
Ext-degree 2 and landed in `F²` of degree-4 algebraic de Rham hypercohomology

For an integral scheme `X` (universe 0) this module constructs, on the
ℤ-module sheaf carrier of the small Zariski site:

* `pairedClass X x e₂` — **a constructed bilinear-shaped assignment on
  divisor data**: for divisor data `x` arriving as a map
  `pairAnchor X ⟶ divisorsMod X` into the third object of the named Cartier
  short exact sequence `cartierSCMod X` (the pullback of that named sequence
  along `x` is a canonical representative, so no independence-of-representative
  question arises — `ExtSplice.pbExtClass_eq`), and a degree-1 class
  `e₂ : Ext (pairAnchor X) (unitsMod X) 1` in the second slot, the Yoneda
  splice of `e₂` with the extension class of the `tensorSheafify`-image of the
  pulled-back sequence — an element of `Ext (pairAnchor X) (pairedTarget X) 2`,
  the Ext-degree-2 group at the sheafified pointwise tensor of two copies of
  the units sheaf.  The short-exactness input `hT` of the splice is
  **discharged**, not hypothesized: the anchor is isomorphic to the monoidal
  unit (`CycCarrier.carrierAnchorUnitIso`), whose fibers are projective
  (`CycSplitEngine.projective_sheafFiber_unit`), so the stalkwise-split engine
  `CycSplitEngine.pbSES_map_tensorSheafify_shortExact` applies
  (`pairedSES_shortExact`);
* `pairedClassHom` / `pairedClass_add` / `pairedClass_zero_right` — the
  assignment is **additive in the second slot**;
* `pairedClass_principal_left` — **principal vanishing in the first slot**:
  divisor data factoring through the quotient map of the named Cartier
  sequence (through `K^*`) splits the pulled-back extension, splittings map
  along any additive functor, and split extensions have vanishing class;
* `pairedClassInto φ x` — **the landing**: the pairing's output moved to the
  small affine Zariski site (the home of `CycleClassOne.chernOneF`) along the
  dense-subsite restriction functor `toAffineSite X`, then pushed into
  hypercohomology by the degree-2 dlog-wedge chain map — the sheafified
  `dlog ⊗ dlog` composed with the termwise wedge
  `DeRhamWedgeChain.wedgePresheafZ` (`pairedTargetWedge`, a closed map by the
  graded Leibniz identity and `d ∘ dlog = 0`) — landing in
  **the `F²` step of the naive (brutal-truncation) filtration of the
  degree-4 hypercohomology of the de Rham complex of ℤ-module sheaves**
  (`affineZHodgeFiltration … 2 4`), with `F²`-membership holding **by
  construction**: the chain map factors through the brutal truncation `σ≥2`,
  exactly the factoring pattern of `CycleClassOne.chernOneF` one degree up;
* `PairingLeftAdditive X` — the **named gap**: additivity in the FIRST slot,
  stated as a `Prop` and deliberately not proved (see below).

## Claim discipline (the ceilings; each clause is load-bearing)

* What is constructed is **a** pairing-shaped assignment: additive in the
  second slot, with principal vanishing in each slot.  Additivity in the
  first slot is NOT proved anywhere in this development; it is recorded as
  the named `Prop` `PairingLeftAdditive` (stated, never proved, never
  consumed), whose expected discharge route is documented on that
  declaration.
* **This assignment is NOT claimed to be the cup product.**  No cup product
  on any carrier exists anywhere in this development, and none is implied.
* **It is NOT identified with any classical intersection pairing**, nor with
  any product structure on any cohomology theory; the word "intersection"
  occurs in this module only inside this negation.
* **No canonicity is claimed**: the construction depends on the exhibited
  choices (the named Cartier sequence, the unitor-built comparison `pairIn`,
  the dlog-wedge landing map, the brutal-truncation filtration), and nothing
  here states that these choices are canonical, unique, or agree with any
  classically constructed pairing.
* No comparison theorem of any kind is stated, implied, or approached; no
  singular or Betti carrier is touched (both slots and the landing live on
  algebraic de Rham / sheaf-cohomology carriers of the same scheme); there is
  no Hodge-theoretic content here — the "F²" is the *naive*
  (brutal-truncation) filtration of `HodgePilot.Hyper`, with no degeneration
  statement and no `H^{p,q}` decomposition.
* Nothing here makes the Hodge conjecture statable.

## Credits

The pullback/splice devices are `HodgePilot.ExtSplice`; the stalkwise-split
engine and the pointwise-monoidal-preadditive instance are
`HodgePilot.CycSplitEngine`; the carrier/anchor transports are
`HodgePilot.CycCarrier`; the Cartier sequence and divisor classes are
`HodgePilot.CartierClass`; the termwise wedge is
`HodgePilot.DeRhamWedgeChain`; dlog and the units sheaf are `HodgePilot.DLog`;
hypercohomology and the brutal truncation are `HodgePilot.Hyper`.  `Ext`,
`Sheaf.H`, the `mapExactFunctor` transport, sheafification, and the
dense-subsite machinery are Joël Riou's (and collaborators') Mathlib
infrastructure; the small affine Zariski site is Andrew Yang's.  The
dlog-splice route to a divisor-pair class is classical in spirit
(cf. Beilinson regulators, Deligne cohomology products); **no identification
with any such classical construction is claimed**.
-/

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace MonoidalCategory Abelian
  AlgebraicGeometry

namespace HodgePilot

namespace CyclePairing

open HodgePilot.CycCarrier HodgePilot.CycSplitEngine HodgePilot.CartierClass
  HodgePilot.DLog HodgePilot.DeRhamWedgeChain HodgePilot.DeRhamPresheaf
  HodgePilot.Hyper HomologicalComplex

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 1000000

universe w' w v u

/-! ## 1. Generic: splittings of the pulled-back sequence from factorizations

Divisor data factoring through the middle object of a short exact sequence
splits the pullback along it (the A3-probe's `pbSection` device, ported). -/

section PbFactors

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {S : ShortComplex C} {Zc : C}

/-- The section of the pulled-back quotient map induced by a factorization
`x = y ≫ S.g`, typed once at the clean pullback endpoints (CYC-G15). -/
def pbSection (y : Zc ⟶ S.X₂) : Zc ⟶ pullback S.g (y ≫ S.g) :=
  pullback.lift y (𝟙 Zc) (by rw [Category.id_comp])

theorem pbSection_snd (y : Zc ⟶ S.X₂) :
    pbSection y ≫ pullback.snd S.g (y ≫ S.g) = 𝟙 Zc :=
  pullback.lift_snd _ _ _

/-- A factorization of the pulled-back map through `S.X₂` splits the
pulled-back short exact sequence. -/
def pbSplittingOfFactors (hS : S.ShortExact) (y : Zc ⟶ S.X₂) :
    (ExtSplice.pbSES S (y ≫ S.g)).Splitting :=
  ShortComplex.Splitting.ofExactOfSection _
    (ExtSplice.pbSES_shortExact (y ≫ S.g) hS).exact
    (pbSection y) (pbSection_snd y)
    (ExtSplice.pbSES_shortExact (y ≫ S.g) hS).mono_f

variable [HasExt.{w} C]

/-- **Generic principal vanishing in the first slot**: if the divisor-type
data factors through `S.g`, the spliced class of the `Θ`-image of the
pulled-back sequence vanishes — the splitting maps along the additive functor
`Θ` and split sequences have zero extension class. -/
theorem spliceClass_pbSES_map_eq_zero_of_factors (hS : S.ShortExact)
    (Θ : C ⥤ C) [Θ.Additive] {G : C} (u : G ⟶ Θ.obj Zc) (y : Zc ⟶ S.X₂)
    (hT : ((ExtSplice.pbSES S (y ≫ S.g)).map Θ).ShortExact)
    (e₂ : Abelian.Ext Zc G 1) :
    ExtSplice.spliceClass hT u e₂ = 0 :=
  ExtSplice.spliceClass_eq_zero_of_splitting hT u
    ((pbSplittingOfFactors hS y).map Θ) e₂

end PbFactors

/-! ## 2. Generic: degree-2 single-to-truncation constructors

The degree-2 siblings of the degree-1 constructors of `HodgePilot.DLog`
(`singleToReindexZ`, `singleToBrutalTruncGE`): a map `f : M ⟶ K.X 2` with
`f ≫ K.d 2 3 = 0` induces chain maps from the single complex of `M` in
degree `2` into `reindexZ K` and into its brutal truncation `σ≥2`. -/

section SingleToTruncTwo

variable {C : Type u} [Category.{v} C] [Limits.HasZeroMorphisms C]
  [Limits.HasZeroObject C]

variable {M : C} {K : CochainComplex C ℕ}

/-- The differential of `reindexZ K` out of degree `2` kills `f`. -/
theorem comp_reindexZ_d_of_comp_d_eq_zero_two (f : M ⟶ K.X 2)
    (hf : f ≫ K.d 2 3 = 0) :
    (f ≫ (reindexZXIso K 2).inv) ≫ (reindexZ K).d 2 3 = 0 := by
  have hd : (reindexZ K).d (2 : ℤ) (3 : ℤ) =
      (reindexZXIso K 2).hom ≫ K.d 2 3 ≫ (reindexZXIso K 3).inv :=
    reindexZ_d_eq K 2 3
  rw [Category.assoc, hd, Iso.inv_hom_id_assoc, ← Category.assoc, hf,
    Limits.zero_comp]

/-- A map `f : M ⟶ K.X 2` with `f ≫ d = 0` as a chain map from the single
complex in degree `2` to the reindexed complex `reindexZ K`. -/
def singleToReindexZTwo (f : M ⟶ K.X 2) (hf : f ≫ K.d 2 3 = 0) :
    (single C (ComplexShape.up ℤ) 2).obj M ⟶ reindexZ K :=
  mkHomFromSingle (f ≫ (reindexZXIso K 2).inv) (fun k hk => by
    obtain rfl : k = 3 := by
      have h2 : (2 : ℤ) + 1 = k := hk
      lia
    exact comp_reindexZ_d_of_comp_d_eq_zero_two f hf)

/-- A map `f : M ⟶ K.X 2` with `f ≫ d = 0` as a chain map from the single
complex in degree `2` to the **brutal truncation** `σ≥2 (reindexZ K)`. -/
def singleToBrutalTruncGETwo (f : M ⟶ K.X 2) (hf : f ≫ K.d 2 3 = 0) :
    (single C (ComplexShape.up ℤ) 2).obj M ⟶ brutalTruncGE (reindexZ K) 2 :=
  mkHomFromSingle
    (f ≫ (reindexZXIso K 2).inv ≫
      (brutalTruncGEXIso (reindexZ K) 2 2 le_rfl).inv)
    (fun k hk => by
      obtain rfl : k = 3 := by
        have h2 : (2 : ℤ) + 1 = k := hk
        lia
      rw [DLog.brutalTruncGE_d_eq (reindexZ K) 2 2 3 le_rfl (by lia)]
      simp only [Category.assoc, Iso.inv_hom_id_assoc]
      rw [← Category.assoc, ← Category.assoc,
        comp_reindexZ_d_of_comp_d_eq_zero_two f hf, Limits.zero_comp])

@[simp] theorem singleToReindexZTwo_f_two (f : M ⟶ K.X 2)
    (hf : f ≫ K.d 2 3 = 0) :
    (singleToReindexZTwo f hf).f 2 =
      (singleObjXSelf (ComplexShape.up ℤ) 2 M).hom ≫ f ≫ (reindexZXIso K 2).inv :=
  mkHomFromSingle_f _ _

@[simp] theorem singleToBrutalTruncGETwo_f_two (f : M ⟶ K.X 2)
    (hf : f ≫ K.d 2 3 = 0) :
    (singleToBrutalTruncGETwo f hf).f 2 =
      (singleObjXSelf (ComplexShape.up ℤ) 2 M).hom ≫ f ≫ (reindexZXIso K 2).inv ≫
        (brutalTruncGEXIso (reindexZ K) 2 2 le_rfl).inv :=
  mkHomFromSingle_f _ _

/-- The chain map into the truncation, followed by the inclusion of the
truncation, is the chain map into the full complex — the factoring through
`σ≥2` that makes `F²`-membership definitional downstream. -/
theorem singleToBrutalTruncGETwo_ι (f : M ⟶ K.X 2) (hf : f ≫ K.d 2 3 = 0) :
    singleToBrutalTruncGETwo f hf ≫ ιBrutalTruncGE (reindexZ K) 2 =
      singleToReindexZTwo f hf := by
  apply from_single_hom_ext
  rw [HomologicalComplex.comp_f, singleToBrutalTruncGETwo_f_two f hf,
    singleToReindexZTwo_f_two f hf, DLog.ιBrutalTruncGE_f (reindexZ K) 2 2 le_rfl]
  simp

end SingleToTruncTwo

/-! ## 3. Generic: the degree-2 `Ext`-to-`ℍ⁴` bridge

The degree-2 sibling of `DLog.chernShape`: a chain map from the single
complex of `M` in degree `2` into `L` converts `Ext Z M 2` classes into
`ℍ⁴(Z, L)` classes. -/

section ChernShapeTwo

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]

/-- The canonical class in `ℍ²(M, M[at degree 2])`: the identity of `M` seen
through the identification of the single complex in degree 2 with the double
shift of the single complex in degree 0 (degree-2 sibling of
`DLog.singleShiftedHom`). -/
def singleShiftedHomTwo (M : C) :
    hyperH M ((CochainComplex.singleFunctor C 2).obj M) (2 : ℤ) :=
  ((DerivedCategory.singleFunctors C).shiftIso 2 0 2 (by lia)).symm.hom.app M

variable [HasExt.{w'} C]

/-- The degree-2 bridge `Ext Z M 2 →+ ℍ⁴(Z, L)` induced by a chain map `u`
from the single complex of `M` in degree 2 into `L` (degree-2 sibling of
`DLog.chernShape`).  For `Z` a constant-sheaf-type anchor the source is
definitionally an `Ext` group of sheaves; no product of any kind on any
carrier is constructed by this bookkeeping. -/
def chernShapeTwo (Z M : C) (L : CochainComplex C ℤ)
    (u : (CochainComplex.singleFunctor C 2).obj M ⟶ L) :
    Abelian.Ext Z M 2 →+ hyperH Z L 4 :=
  AddMonoidHom.mk'
    (fun x => x.hom.comp (hyperHMap M u 2 (singleShiftedHomTwo M)) (by lia))
    (fun x y => by
      rw [Abelian.Ext.add_hom]
      exact ShiftedHom.add_comp _ _ _ _)

theorem chernShapeTwo_apply (Z M : C) (L : CochainComplex C ℤ)
    (u : (CochainComplex.singleFunctor C 2).obj M ⟶ L)
    (x : Abelian.Ext Z M 2) :
    chernShapeTwo Z M L u x =
      x.hom.comp (hyperHMap M u 2 (singleShiftedHomTwo M)) (by lia) :=
  rfl

omit [HasDerivedCategory.{w} C] [HasExt.{w'} C] in
/-- The degree-2 single complex spelled through
`CochainComplex.singleFunctor` is definitionally the one the
`SingleToTruncTwo` constructors produce. -/
theorem singleFunctorTwo_obj_eq (M : C) :
    (CochainComplex.singleFunctor C 2).obj M =
      ((HomologicalComplex.single C (ComplexShape.up ℤ) 2).obj M :
        CochainComplex C ℤ) :=
  rfl

end ChernShapeTwo

/-! ## 4. Generic: the value isomorphism of the ℤ-carrier quasi-inverse

`CycCarrier.zModAbEquivalence.inverse` is the chosen quasi-inverse of
`forget₂ (ModuleCat ℤ) AddCommGrpCat`; its value on an abelian group is
canonically isomorphic to that group with its canonical ℤ-module structure
(`AddCommGroup.toIntModule`), naturally in the group.  (The
`CycCarrier.uliftValueIso` device, generalized from `ULift ℤ` to every
object.) -/

section ZModValue

/-- The chosen quasi-inverse of `forget₂ (ModuleCat ℤ) AddCommGrpCat`
evaluated at `A` is canonically the ℤ-module on the carrier of `A`. -/
def zModValueIso (A : AddCommGrpCat.{0}) :
    (zModAbEquivalence.{0}).inverse.obj A ≅ ModuleCat.of ℤ A :=
  (zModAbEquivalence.{0}).fullyFaithfulFunctor.preimageIso
    ((zModAbEquivalence.{0}).counitIso.app A ≪≫
      (Iso.refl _ : A ≅ (zModAbEquivalence.{0}).functor.obj (ModuleCat.of ℤ A)))

/-- Naturality of `zModValueIso`: the quasi-inverse's action corresponds to
the canonical ℤ-linear extension of the additive map. -/
theorem zModValueIso_naturality {A B : AddCommGrpCat.{0}} (f : A ⟶ B) :
    (zModAbEquivalence.{0}).inverse.map f ≫ (zModValueIso B).hom =
      (zModValueIso A).hom ≫ ModuleCat.ofHom f.hom.toIntLinearMap := by
  apply (zModAbEquivalence.{0}).functor.map_injective
  have h1 : (zModAbEquivalence.{0}).functor.map ((zModValueIso B).hom) =
      ((zModAbEquivalence.{0}).counitIso.app B).hom :=
    (zModAbEquivalence.{0}).fullyFaithfulFunctor.map_preimage _
  have h2 : (zModAbEquivalence.{0}).functor.map ((zModValueIso A).hom) =
      ((zModAbEquivalence.{0}).counitIso.app A).hom :=
    (zModAbEquivalence.{0}).fullyFaithfulFunctor.map_preimage _
  rw [Functor.map_comp, Functor.map_comp, h1, h2]
  have h3 : (zModAbEquivalence.{0}).functor.map
      (ModuleCat.ofHom f.hom.toIntLinearMap) = f := by
    ext x
    rfl
  rw [h3]
  exact (zModAbEquivalence.{0}).counit.naturality f

end ZModValue

/-! ## 4b. Generic: the degree-0 equivalence versus Yoneda composition -/

section AddEquivZeroComp

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]

/-- `Ext.addEquiv₀` converts Yoneda postcomposition with a degree-0 class
into composition of morphisms. -/
theorem addEquiv₀_comp_mk₀ {A B D : C} (α : Abelian.Ext A B 0) (f : B ⟶ D) :
    Ext.addEquiv₀ (α.comp (Ext.mk₀ f) (add_zero 0)) = Ext.addEquiv₀ α ≫ f := by
  apply (Ext.mk₀_bijective A D).injective
  rw [Ext.mk₀_addEquiv₀_apply, ← Ext.mk₀_comp_mk₀, Ext.mk₀_addEquiv₀_apply]

end AddEquivZeroComp

/-! ## 5. The pairing on divisor data (small Zariski site, ℤ-module carrier) -/

section Pairing

variable (X : Scheme.{0})

/-- The pairing anchor: the `Sheaf.H` anchor (the constant abelian sheaf at
`ULift ℤ`) moved onto the ℤ-module carrier — the source object of
`CycCarrier.cdivMoveIn`. -/
abbrev pairAnchor :
    Sheaf (Opens.grothendieckTopology (X : TopCat)) (ModuleCat.{0} ℤ) :=
  (zSheafCarrierEquiv.{0} (Opens.grothendieckTopology (X : TopCat))).inverse.obj
    (Hyper.zConstSheaf (Opens.grothendieckTopology (X : TopCat)))

section AnchorUnit

attribute [local instance] CategoryTheory.Sheaf.monoidalCategory

/-- The distinguished point of the anchor presheaf: the sheafification unit
at the pointwise monoidal unit, followed by the anchor-unit identification
of `CycCarrier.carrierAnchorUnitIso`.  (The localized monoidal structure on
sheaves is used only inside this section, as a local instance.) -/
def anchorPoint :
    (𝟙_ ((Opens (X : TopCat))ᵒᵖ ⥤ ModuleCat.{0} ℤ)) ⟶ (pairAnchor X).obj :=
  (sheafificationAdjunction (Opens.grothendieckTopology (X : TopCat))
      (ModuleCat.{0} ℤ)).unit.app (𝟙_ _) ≫
    (carrierAnchorUnitIso (Opens.grothendieckTopology (X : TopCat))).inv.hom

/-- **The unitor-built comparison `u` of the A3 probe**: a sheaf morphism
from `G` into the tensor-then-sheafify image of the anchor, assembled from
the pointwise left unitor, the anchor point, and the sheafification unit.
One exhibited choice; no canonicity is claimed. -/
def pairIn (G : Sheaf (Opens.grothendieckTopology (X : TopCat)) (ModuleCat.{0} ℤ)) :
    G ⟶ (tensorSheafify (X := (X : TopCat)) G.obj).obj (pairAnchor X) :=
  ⟨(λ_ G.obj).inv ≫ (anchorPoint X ▷ G.obj) ≫
    (sheafificationAdjunction (Opens.grothendieckTopology (X : TopCat))
      (ModuleCat.{0} ℤ)).unit.app ((pairAnchor X).obj ⊗ G.obj)⟩

/-- **The unit-fibered projectivity discharge**: the anchor's fiber at every
point of the site is projective, by transport along the anchor-unit
isomorphism from the projectivity of the fibers of the monoidal unit. -/
theorem projective_sheafFiber_pairAnchor (p : (X : TopCat)) :
    Projective
      (((Opens.pointGrothendieckTopology p).sheafFiber (A := AZ)).obj
        (pairAnchor X)) :=
  Projective.of_iso
    (((Opens.pointGrothendieckTopology p).sheafFiber (A := AZ)).mapIso
      (carrierAnchorUnitIso (Opens.grothendieckTopology (X : TopCat))).symm)
    (projective_sheafFiber_unit p)

end AnchorUnit

variable [IsIntegral X]

/-- The codomain object of the pairing: the sheafification of the pointwise
tensor of two copies of the units sheaf on the ℤ-module carrier.  An object
only; no product structure on it is constructed or claimed. -/
abbrev pairedTarget :
    Sheaf (Opens.grothendieckTopology (X : TopCat)) (ModuleCat.{0} ℤ) :=
  (tensorSheafify (X := (X : TopCat)) (unitsMod X).obj).obj (unitsMod X)

/-- **The discharged short-exactness input**: the `tensorSheafify`-image of
the pullback of the named Cartier sequence `cartierSCMod X` along divisor
data `x` is short exact — the engine
`CycSplitEngine.pbSES_map_tensorSheafify_shortExact` at the unit-fibered
anchor (`projective_sheafFiber_pairAnchor`). -/
theorem pairedSES_shortExact (x : pairAnchor X ⟶ divisorsMod X) :
    ((ExtSplice.pbSES (cartierSCMod X) x).map
      (tensorSheafify (X := (X : TopCat)) (unitsMod X).obj)).ShortExact :=
  pbSES_map_tensorSheafify_shortExact (cartierSCMod_shortExact X) x _
    (projective_sheafFiber_pairAnchor X)

/-- **The constructed pairing-shaped assignment on divisor data** (rung A4
core): for divisor data `x : pairAnchor X ⟶ divisorsMod X` (a map into the
third object of the named Cartier sequence; the pullback of that sequence
along `x` is a canonical representative) and a degree-1 class
`e₂ : Ext (pairAnchor X) (unitsMod X) 1`, the Yoneda splice of `e₂` — moved
along the unitor-built `pairIn` — with the extension class of the
`tensorSheafify`-image of the pulled-back sequence.

This is A constructed bilinear-shaped assignment (additive in the second
slot, `pairedClass_add`; principal vanishing in each slot,
`pairedClass_principal_left` / `pairedClass_zero_right`; first-slot
additivity is the named gap `PairingLeftAdditive`).  It is **not** claimed
to be the cup product; it is **not** identified with any classical
intersection pairing or product structure; **no canonicity is claimed** for
the exhibited choices. -/
def pairedClass (x : pairAnchor X ⟶ divisorsMod X)
    (e₂ : Abelian.Ext (pairAnchor X) (unitsMod X) 1) :
    Abelian.Ext (pairAnchor X) (pairedTarget X) 2 :=
  ExtSplice.spliceClass (pairedSES_shortExact X x) (pairIn X (unitsMod X)) e₂

/-- The pairing packaged as an additive map in the second slot
(`ExtSplice.spliceHom` at the discharged sequence). -/
def pairedClassHom (x : pairAnchor X ⟶ divisorsMod X) :
    Abelian.Ext (pairAnchor X) (unitsMod X) 1 →+
      Abelian.Ext (pairAnchor X) (pairedTarget X) 2 :=
  ExtSplice.spliceHom (pairedSES_shortExact X x) (pairIn X (unitsMod X))

theorem pairedClassHom_apply (x : pairAnchor X ⟶ divisorsMod X)
    (e₂ : Abelian.Ext (pairAnchor X) (unitsMod X) 1) :
    pairedClassHom X x e₂ = pairedClass X x e₂ :=
  rfl

/-- **Additivity in the second slot.** -/
theorem pairedClass_add (x : pairAnchor X ⟶ divisorsMod X)
    (e e' : Abelian.Ext (pairAnchor X) (unitsMod X) 1) :
    pairedClass X x (e + e') = pairedClass X x e + pairedClass X x e' :=
  ExtSplice.spliceClass_add _ _ e e'

/-- **Vanishing in the second slot at zero.** -/
theorem pairedClass_zero_right (x : pairAnchor X ⟶ divisorsMod X) :
    pairedClass X x (0 : Abelian.Ext (pairAnchor X) (unitsMod X) 1) = 0 :=
  ExtSplice.spliceClass_zero _ _

/-- **Principal vanishing in the first slot**: divisor data factoring
through the quotient map of the named Cartier sequence — through `K^*`, the
`cdivClassAffine_principal` mechanism — has vanishing paired class against
every second-slot input: the factorization splits the pulled-back sequence,
the splitting maps along the additive endofunctor, and split sequences have
zero extension class. -/
theorem pairedClass_principal_left (y : pairAnchor X ⟶ (cartierSCMod X).X₂)
    (e₂ : Abelian.Ext (pairAnchor X) (unitsMod X) 1) :
    pairedClass X (y ≫ (cartierSCMod X).g) e₂ = 0 :=
  spliceClass_pbSES_map_eq_zero_of_factors (cartierSCMod_shortExact X)
    (tensorSheafify (X := (X : TopCat)) (unitsMod X).obj)
    (pairIn X (unitsMod X)) y (pairedSES_shortExact X _) e₂

/-- Divisor data from the Cartier divisor group: `CDiv X` classes become
maps into the third object of the named Cartier sequence, via the ℤ-carrier
move `CycCarrier.cdivMoveIn` and the degree-0 identification
`Ext.addEquiv₀`.  (Bookkeeping only; the pairing consumes the map form.) -/
def pairData : CDiv X →+ (pairAnchor X ⟶ divisorsMod X) :=
  AddMonoidHom.comp (Ext.addEquiv₀.toAddMonoidHom) (cdivMoveIn X)

/-- **The named gap (stated, never proved, never consumed)** — additivity of
the pairing in the FIRST slot: for all divisor data `x, x'` and every
second-slot class, the paired class of `x + x'` is the sum of the paired
classes.  The expected discharge route is the mini-Baer step of the A3
probe: decompose the extension class of the pullback along `x + x'` through
the biproduct of the two pullbacks (the `Ext`-biproduct substrate at the
pinned `Mathlib/Algebra/Homology/DerivedCategory/Ext/Basic.lean:456-500`),
with the diagonal/codiagonal comparison maps handled by
`ShortComplex.ShortExact.extClass_naturality` — a genuinely new (priced,
unfunded) unit, deliberately recorded as a `Prop` rather than attempted
here.  Nothing in this development proves, assumes, or consumes this
statement. -/
def PairingLeftAdditive : Prop :=
  ∀ (x x' : pairAnchor X ⟶ divisorsMod X)
    (e₂ : Abelian.Ext (pairAnchor X) (unitsMod X) 1),
    pairedClass X (x + x') e₂ = pairedClass X x e₂ + pairedClass X x' e₂

end Pairing

/-! ## 5b. Receipts at genuine Cartier divisor classes

The pairing instantiated on `CDiv X` inputs, with principal vanishing at the
divisors of rational functions in each slot. -/

section DivisorReceipts

variable (X : Scheme.{0}) [IsIntegral X]

/-- The pairing evaluated on a pair of Cartier divisor classes: the first
slot through `pairData`, the second through the moved divisor class (the
`CycCarrier.cdivMoveIn`-then-`cartierδMod` composite, which by
`CycCarrier.cdivClass_moveIn` is exactly the moved `cdivClass`).  A
convenience instantiation of `pairedClass`; every ceiling of the module
docstring applies verbatim. -/
def pairedDivClass (d d' : CDiv X) :
    Abelian.Ext (pairAnchor X) (pairedTarget X) 2 :=
  pairedClass X (pairData X d)
    ((cdivMoveIn X d').comp (cartierδMod X) (zero_add 1))

/-- The second slot of `pairedDivClass` is the moved divisor class
(`CycCarrier.cdivClass_moveIn`). -/
theorem pairedDivClass_eq_moved (d d' : CDiv X) :
    pairedDivClass X d d' =
      pairedClass X (pairData X d)
        ((cdivClass X d').mapExactFunctor
          (zSheafCarrierEquiv.{0} (Opens.grothendieckTopology X)).inverse) := by
  rw [pairedDivClass, ← cdivClass_moveIn]

/-- **Right-slot principal vanishing at genuine principal divisors**: the
pairing against the class of the divisor of a rational function vanishes
(the divisor class of a principal divisor is already zero,
`CartierClass.cdivClass_divOf`). -/
theorem pairedDivClass_divOf_right (d : CDiv X)
    (f : Additive (X.functionField)ˣ) :
    pairedDivClass X d (divOf X f) = 0 := by
  have h2 : (cdivClass X (divOf X f)).mapExactFunctor
      (zSheafCarrierEquiv.{0} (Opens.grothendieckTopology X)).inverse =
      (0 : Abelian.Ext (pairAnchor X) (unitsMod X) 1) := by
    rw [cdivClass_divOf]
    exact Ext.mapExactFunctor_zero _ _ _ _
  rw [pairedDivClass_eq_moved, h2, pairedClass_zero_right]

/-- **The divisor data of a principal divisor factors through `K^*`** on the
moved carrier: the `pairData` of `divOf f` is a morphism into `K^*/O^*`
factoring through the quotient map of the named Cartier sequence. -/
theorem pairData_divOf_factors (f : Additive (X.functionField)ˣ) :
    pairData X (divOf X f) =
      Ext.addEquiv₀ (((kUnitsH0Equiv X).symm f).mapExactFunctor
          (zSheafCarrierEquiv.{0} (Opens.grothendieckTopology X)).inverse) ≫
        (cartierSCMod X).g := by
  have h1 : cdivMoveIn X (divOf X f) =
      (((kUnitsH0Equiv X).symm f).mapExactFunctor
          (zSheafCarrierEquiv.{0} (Opens.grothendieckTopology X)).inverse).comp
        (Ext.mk₀ ((cartierSCMod X).g)) (add_zero 0) := by
    rw [cdivMoveIn_apply, divOf_apply, Sheaf.H.map_apply,
      Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀]
    rfl
  show Ext.addEquiv₀ (cdivMoveIn X (divOf X f)) = _
  rw [h1]
  exact addEquiv₀_comp_mk₀
    (((kUnitsH0Equiv X).symm f).mapExactFunctor
      (zSheafCarrierEquiv.{0} (Opens.grothendieckTopology X)).inverse)
    ((cartierSCMod X).g)

/-- **Left-slot principal vanishing at genuine principal divisors**: the
divisor of a rational function, fed through `pairData`, has vanishing paired
class against every second-slot input. -/
theorem pairedClass_divOf_left (f : Additive (X.functionField)ˣ)
    (e₂ : Abelian.Ext (pairAnchor X) (unitsMod X) 1) :
    pairedClass X (pairData X (divOf X f)) e₂ = 0 := by
  rw [pairData_divOf_factors]
  exact pairedClass_principal_left X _ e₂

end DivisorReceipts

/-! ## 6. The landing: moving the pairing into `F²` of degree-4 de Rham
hypercohomology at the small affine Zariski site -/

section LandingSite

variable (X : Scheme.{0})

/-- The dense-subsite restriction functor from sheaves on the space to
sheaves on the small affine Zariski site, on the ℤ-module carrier — the
functor along which the pairing's output moves to `chernOneF`'s home site. -/
abbrev toAffineSite :
    Sheaf (Opens.grothendieckTopology (X : TopCat)) (ModuleCat.{0} ℤ) ⥤
      Sheaf (Scheme.AffineZariskiSite.grothendieckTopology X) (ModuleCat.{0} ℤ) :=
  (Scheme.AffineZariskiSite.toOpensFunctor X).sheafPushforwardContinuous
    (ModuleCat.{0} ℤ) (Scheme.AffineZariskiSite.grothendieckTopology X)
    (Opens.grothendieckTopology (X : TopCat))

noncomputable instance toAffineSite_preservesFiniteLimits :
    PreservesFiniteLimits (toAffineSite X) :=
  PreservesLimitsOfSize.preservesFiniteLimits.{0, 0} _

noncomputable instance toAffineSite_preservesFiniteColimits :
    PreservesFiniteColimits (toAffineSite X) :=
  PreservesColimitsOfSize.preservesFiniteColimits.{0, 0} _

/-- The pairing anchor moved to the affine site. -/
abbrev pairAnchorAffine :
    Sheaf (Scheme.AffineZariskiSite.grothendieckTopology X) (ModuleCat.{0} ℤ) :=
  (toAffineSite X).obj (pairAnchor X)

/-- The counit of the affine-site sheafification adjunction at a sheaf
(retype-once device, following `DeRhamWedgeChain`). -/
def counitAt
    (H : Sheaf (Scheme.AffineZariskiSite.grothendieckTopology X)
      (ModuleCat.{0} ℤ)) :
    (presheafToSheaf _ _).obj H.obj ⟶ H :=
  (sheafificationAdjunction _ _).counit.app H

theorem counitAt_comp
    {H H' : Sheaf (Scheme.AffineZariskiSite.grothendieckTopology X)
      (ModuleCat.{0} ℤ)} (g : H ⟶ H') :
    counitAt X H ≫ g = (presheafToSheaf _ _).map g.hom ≫ counitAt X H' :=
  ((sheafificationAdjunction _ _).counit.naturality g).symm

theorem map_comp_counit
    {P : (X.AffineZariskiSiteᵒᵖ) ⥤ ModuleCat.{0} ℤ}
    {H H' : Sheaf (Scheme.AffineZariskiSite.grothendieckTopology X)
      (ModuleCat.{0} ℤ)}
    (w : P ⟶ H.obj) (g : H ⟶ H') :
    ((presheafToSheaf _ _).map w ≫ counitAt X H) ≫ g =
      (presheafToSheaf _ _).map (w ≫ g.hom) ≫ counitAt X H' := by
  rw [Category.assoc, counitAt_comp, ← Category.assoc, ← Functor.map_comp]

/-- Hypercohomology of a complex of ℤ-module sheaves on the small affine
Zariski site (the `Hyper.sheafHyperH` pattern at the `ModuleCat ℤ` carrier;
standard derived category, one instantiation point). -/
noncomputable abbrev affineZHyperH
    (Z : Sheaf (Scheme.AffineZariskiSite.grothendieckTopology X) (ModuleCat.{0} ℤ))
    (K : CochainComplex
      (Sheaf (Scheme.AffineZariskiSite.grothendieckTopology X) (ModuleCat.{0} ℤ)) ℤ)
    (n : ℤ) : Type _ :=
  letI := HasDerivedCategory.standard
    (Sheaf (Scheme.AffineZariskiSite.grothendieckTopology X) (ModuleCat.{0} ℤ))
  hyperH Z K n

/-- Functoriality of `affineZHyperH` along chain maps. -/
noncomputable abbrev affineZHyperHMap
    (Z : Sheaf (Scheme.AffineZariskiSite.grothendieckTopology X) (ModuleCat.{0} ℤ))
    {K L : CochainComplex
      (Sheaf (Scheme.AffineZariskiSite.grothendieckTopology X) (ModuleCat.{0} ℤ)) ℤ}
    (f : K ⟶ L) (n : ℤ) :
    affineZHyperH X Z K n →+ affineZHyperH X Z L n :=
  letI := HasDerivedCategory.standard
    (Sheaf (Scheme.AffineZariskiSite.grothendieckTopology X) (ModuleCat.{0} ℤ))
  hyperHMap Z f n

/-- The naive (brutal-truncation) filtration of `affineZHyperH`. -/
noncomputable abbrev affineZHodgeFiltration
    (Z : Sheaf (Scheme.AffineZariskiSite.grothendieckTopology X) (ModuleCat.{0} ℤ))
    (K : CochainComplex
      (Sheaf (Scheme.AffineZariskiSite.grothendieckTopology X) (ModuleCat.{0} ℤ)) ℤ)
    (p n : ℤ) : AddSubgroup (affineZHyperH X Z K n) :=
  letI := HasDerivedCategory.standard
    (Sheaf (Scheme.AffineZariskiSite.grothendieckTopology X) (ModuleCat.{0} ℤ))
  hodgeFiltration Z K p n

variable [IsIntegral X]

/-- The pairing codomain moved to the affine site. -/
abbrev pairedTargetAffine :
    Sheaf (Scheme.AffineZariskiSite.grothendieckTopology X) (ModuleCat.{0} ℤ) :=
  (toAffineSite X).obj (pairedTarget X)

/-- The dense-subsite sheafification compatibility at the pairing codomain:
the affine-site sheafification of the restricted tensor presheaf is the
restriction of the space-site sheafification. -/
def pairedTargetCompat :
    (presheafToSheaf (Scheme.AffineZariskiSite.grothendieckTopology X)
        (ModuleCat.{0} ℤ)).obj
        ((Scheme.AffineZariskiSite.toOpensFunctor X).op ⋙
          ((unitsMod X).obj ⊗ (unitsMod X).obj)) ≅
      pairedTargetAffine X :=
  (Functor.IsDenseSubsite.sheafEquivSheafificationCompatibility
    (Scheme.AffineZariskiSite.grothendieckTopology X)
    (Opens.grothendieckTopology (X : TopCat))
    (Scheme.AffineZariskiSite.toOpensFunctor X) (ModuleCat.{0} ℤ)).app
    ((unitsMod X).obj ⊗ (unitsMod X).obj)

end LandingSite

section LandingMap

variable {R : Type} [CommRing R] {X : Scheme.{0}} (φ : R →+* Γ(X, ⊤))

/-! ### 6a. The de Rham complex of ℤ-module sheaves on the affine site -/

theorem dPresheafZ_comp_dPresheafZ (p : ℕ) :
    dPresheafZ φ p ≫ dPresheafZ φ (p + 1) = 0 := by
  ext U x
  exact DFunLike.congr_fun (DeRham.d_comp_d R (Sec φ U.unop.toOpens) p) x

theorem dSheafZ_comp_dSheafZ (p : ℕ) :
    dSheafZ φ p ≫ dSheafZ φ (p + 1) = 0 := by
  apply Sheaf.hom_ext
  exact dPresheafZ_comp_dPresheafZ φ p

/-- **The de Rham complex of ℤ-module sheaves** on the small affine Zariski
site (the complex whose terms are `DeRhamWedgeChain.deRhamSheafZ` and whose
differentials are `dSheafZ`). -/
def deRhamSheafZComplexN :
    CochainComplex
      (Sheaf (Scheme.AffineZariskiSite.grothendieckTopology X) (ModuleCat.{0} ℤ)) ℕ :=
  CochainComplex.of (fun p => deRhamSheafZ φ p) (fun p => dSheafZ φ p)
    (fun p => dSheafZ_comp_dSheafZ φ p)

@[simp] theorem deRhamSheafZComplexN_X (p : ℕ) :
    (deRhamSheafZComplexN φ).X p = deRhamSheafZ φ p := rfl

@[simp] theorem deRhamSheafZComplexN_d (p : ℕ) :
    (deRhamSheafZComplexN φ).d p (p + 1) = dSheafZ φ p :=
  CochainComplex.of_d (fun q => deRhamSheafZ φ q) (fun q => dSheafZ φ q) p

/-! ### 6b. dlog on the moved units presheaf, at the affine site -/

/-- The exterior differential of the abelian-group-valued de Rham presheaves
on the affine site, typed once at the `drAbSite` endpoints (retype-once
discipline, CYC-G15). -/
def dAbSite (p : ℕ) : drAbSite φ p ⟶ drAbSite φ (p + 1) :=
  Functor.whiskerRight (dSite φ p) (forget₂ (ModuleCat.{0} R) AddCommGrpCat.{0})

theorem dlogSite_comp_dAbSite : dlogSite φ ≫ dAbSite φ 1 = 0 := by
  have hδ : dAbSite φ 1 = (drComplexAbSite φ).d 1 2 := by
    rw [drComplexAbSite_d]
    rfl
  rw [hδ]
  exact dlogSite_comp_d φ

/-- The value comparison between the quasi-inverse-moved de Rham presheaf
and `DeRhamWedgeChain.presheafZ`, degreewise `zModValueIso`. -/
def drSiteValueIso (p : ℕ) :
    drAbSite φ p ⋙ (zModAbEquivalence.{0}).inverse ≅ presheafZ φ p :=
  NatIso.ofComponents
    (fun U => zModValueIso ((drAbSite φ p).obj U))
    (fun f => zModValueIso_naturality ((drAbSite φ p).map f))

/-- **dlog on the ℤ-module carrier at the affine site**, with source the
restricted underlying presheaf of the moved units sheaf `unitsMod X`: the
site-level dlog of `HodgePilot.DLog`, whiskered through the quasi-inverse
and identified with `presheafZ φ 1` by the value isomorphism. -/
def dlogMod :
    (unitsAffine X).obj ⋙ (zModAbEquivalence.{0}).inverse ⟶ presheafZ φ 1 :=
  Functor.whiskerRight (dlogSite φ) (zModAbEquivalence.{0}).inverse ≫
    (drSiteValueIso φ 1).hom

/-- The value-iso square against the exterior differential. -/
theorem drSiteValueIso_comp_d (p : ℕ) :
    (drSiteValueIso φ p).hom ≫ dPresheafZ φ p =
      Functor.whiskerRight (dAbSite φ p) (zModAbEquivalence.{0}).inverse ≫
        (drSiteValueIso φ (p + 1)).hom := by
  refine NatTrans.ext (funext fun U => ?_)
  exact (zModValueIso_naturality ((dAbSite φ p).app U)).symm

/-- **Closedness of the moved dlog**: `dlogMod ≫ d = 0`. -/
theorem dlogMod_comp_d : dlogMod φ ≫ dPresheafZ φ 1 = 0 := by
  rw [dlogMod, Category.assoc, drSiteValueIso_comp_d φ 1, ← Category.assoc]
  have hz : Functor.whiskerRight (dlogSite φ) (zModAbEquivalence.{0}).inverse ≫
      Functor.whiskerRight (dAbSite φ 1) (zModAbEquivalence.{0}).inverse = 0 := by
    refine NatTrans.ext (funext fun U => ?_)
    show (zModAbEquivalence.{0}).inverse.map ((dlogSite φ).app U) ≫
        (zModAbEquivalence.{0}).inverse.map ((dAbSite φ 1).app U) = 0
    rw [← Functor.map_comp, ← NatTrans.comp_app, dlogSite_comp_dAbSite φ]
    show (zModAbEquivalence.{0}).inverse.map 0 = 0
    exact Functor.map_zero _ _ _
  rw [hz, Limits.zero_comp]

/-! ### 6c. The dlog-wedge map and its closedness -/

/-- The presheaf-level dlog-wedge composite: `dlog ⊗ dlog` followed by the
termwise wedge of `HodgePilot.DeRhamWedgeChain` in bidegree `(1,1)`. -/
def dlogWedgePresheaf :
    (((unitsAffine X).obj ⋙ (zModAbEquivalence.{0}).inverse) ⊗
        ((unitsAffine X).obj ⋙ (zModAbEquivalence.{0}).inverse) ⟶
      presheafZ φ 2) :=
  (dlogMod φ ⊗ₘ dlogMod φ) ≫ wedgePresheafZ φ 1 1

/-- **Closedness of the dlog-wedge**: the graded Leibniz identity of
`wedgePresheafZ_d` plus `dlogMod_comp_d` kill both summands. -/
theorem dlogWedgePresheaf_comp_d :
    dlogWedgePresheaf φ ≫ dPresheafZ φ 2 = 0 := by
  show ((dlogMod φ ⊗ₘ dlogMod φ) ≫ wedgePresheafZ φ 1 1) ≫
    dPresheafZ φ (1 + 1) = 0
  rw [Category.assoc, wedgePresheafZ_d φ 1 1, Preadditive.comp_add,
    Preadditive.comp_zsmul]
  have h1 : (dlogMod φ ⊗ₘ dlogMod φ) ≫
      ((dPresheafZ φ 1 ⊗ₘ 𝟙 (presheafZ φ 1)) ≫ wedgePresheafZ φ (1 + 1) 1 ≫
        (presheafZCongr φ (Nat.add_right_comm 1 1 1)).hom) = 0 := by
    rw [← Category.assoc, tensorHom_comp_tensorHom, dlogMod_comp_d,
      Category.comp_id, MonoidalPreadditive.zero_tensor, Limits.zero_comp]
  have h2 : (dlogMod φ ⊗ₘ dlogMod φ) ≫
      ((𝟙 (presheafZ φ 1) ⊗ₘ dPresheafZ φ 1) ≫ wedgePresheafZ φ 1 (1 + 1)) = 0 := by
    rw [← Category.assoc, tensorHom_comp_tensorHom, dlogMod_comp_d,
      Category.comp_id, MonoidalPreadditive.tensor_zero, Limits.zero_comp]
  rw [h1, h2, smul_zero, add_zero]

/-! ### 6d. The landing chain map -/

/-- The dlog-wedge composite, retyped once at the restricted-tensor spelling
of the moved units presheaves (the restriction of the pointwise tensor is
definitionally the tensor of the restrictions; CYC-G15 retype-once
discipline so that every downstream rewrite is clean-typed). -/
def dlogWedgeRestricted :
    ((Scheme.AffineZariskiSite.toOpensFunctor X).op ⋙
        ((unitsMod X).obj ⊗ (unitsMod X).obj)) ⟶ presheafZ φ 2 :=
  dlogWedgePresheaf φ

theorem dlogWedgeRestricted_comp_d :
    dlogWedgeRestricted φ ≫ dPresheafZ φ 2 = 0 :=
  dlogWedgePresheaf_comp_d φ

/-- **The landing map**: from the moved pairing codomain into the degree-2
de Rham sheaf of ℤ-modules — the sheafification compatibility, the
sheafified restricted dlog-wedge, and the counit. -/
def pairedTargetWedge : pairedTargetAffine X ⟶ deRhamSheafZ φ 2 :=
  (pairedTargetCompat X).inv ≫
    (presheafToSheaf _ _).map (dlogWedgeRestricted φ) ≫
    counitAt X (deRhamSheafZ φ 2)

/-- Closedness of the landing map at the sheaf level. -/
theorem pairedTargetWedge_comp_d :
    pairedTargetWedge φ ≫ dSheafZ φ 2 = 0 := by
  rw [pairedTargetWedge, Category.assoc, Category.assoc, ← Category.assoc
    ((presheafToSheaf _ _).map (dlogWedgeRestricted φ)), map_comp_counit]
  have hw : dlogWedgeRestricted φ ≫ (dSheafZ φ 2).hom = 0 :=
    dlogWedgeRestricted_comp_d φ
  rw [hw, Functor.map_zero, Limits.zero_comp, Limits.comp_zero]

/-- Closedness against the differential of the complex. -/
theorem pairedTargetWedge_comp_complex_d :
    pairedTargetWedge φ ≫ (deRhamSheafZComplexN φ).d 2 3 = 0 := by
  have hd : (deRhamSheafZComplexN φ).d 2 3 = dSheafZ φ 2 :=
    deRhamSheafZComplexN_d φ 2
  rw [hd]
  exact pairedTargetWedge_comp_d φ

/-- **The landing chain map**: the single complex of the moved pairing
codomain in degree 2, into the brutal truncation `σ≥2` of the de Rham
complex of ℤ-module sheaves — the `chernOneF` factoring pattern one degree
up (`F²`-membership by construction). -/
def pairedSingleTwo :
    (single (Sheaf (Scheme.AffineZariskiSite.grothendieckTopology X)
        (ModuleCat.{0} ℤ)) (ComplexShape.up ℤ) 2).obj (pairedTargetAffine X) ⟶
      brutalTruncGE (reindexZ (deRhamSheafZComplexN φ)) 2 :=
  singleToBrutalTruncGETwo (K := deRhamSheafZComplexN φ)
    (pairedTargetWedge φ) (pairedTargetWedge_comp_complex_d φ)

/-! ### 6e. The landing -/

variable [IsIntegral X]

/-- The truncated landing: the pairing's output moved to the affine site
(`Functor.mapExtAddHom` along the dense-subsite restriction) and pushed by
the degree-2 dlog-wedge bridge into the hypercohomology of the truncation
`σ≥2` — additive in the second slot by construction. -/
def pairedIntoTrunc (x : pairAnchor X ⟶ divisorsMod X) :
    Abelian.Ext (pairAnchor X) (unitsMod X) 1 →+
      affineZHyperH X (pairAnchorAffine X)
        (brutalTruncGE (reindexZ (deRhamSheafZComplexN φ)) 2) 4 :=
  letI := HasDerivedCategory.standard
    (Sheaf (Scheme.AffineZariskiSite.grothendieckTopology X) (ModuleCat.{0} ℤ))
  AddMonoidHom.comp
    (chernShapeTwo (pairAnchorAffine X) (pairedTargetAffine X)
      (brutalTruncGE (reindexZ (deRhamSheafZComplexN φ)) 2) (pairedSingleTwo φ))
    (AddMonoidHom.comp
      ((toAffineSite X).mapExtAddHom (pairAnchor X) (pairedTarget X) 2)
      (pairedClassHom X x))

/-- The landed class in the full degree-4 hypercohomology (the truncated
landing followed by the inclusion of the truncation). -/
def pairedIntoFull (x : pairAnchor X ⟶ divisorsMod X) :
    Abelian.Ext (pairAnchor X) (unitsMod X) 1 →+
      affineZHyperH X (pairAnchorAffine X) (reindexZ (deRhamSheafZComplexN φ)) 4 :=
  letI := HasDerivedCategory.standard
    (Sheaf (Scheme.AffineZariskiSite.grothendieckTopology X) (ModuleCat.{0} ℤ))
  AddMonoidHom.comp
    (affineZHyperHMap X (pairAnchorAffine X)
      (ιBrutalTruncGE (reindexZ (deRhamSheafZComplexN φ)) 2) 4)
    (pairedIntoTrunc φ x)

theorem pairedIntoFull_apply (x : pairAnchor X ⟶ divisorsMod X)
    (e₂ : Abelian.Ext (pairAnchor X) (unitsMod X) 1) :
    pairedIntoFull φ x e₂ =
      affineZHyperHMap X (pairAnchorAffine X)
        (ιBrutalTruncGE (reindexZ (deRhamSheafZComplexN φ)) 2) 4
        (pairedIntoTrunc φ x e₂) :=
  rfl

/-- **`F²`-membership by construction**: every landed class lies in the
second step of the naive (brutal-truncation) filtration of the degree-4
hypercohomology — the witness is the truncated landing itself, exactly the
`chernOneF` factoring pattern one degree up. -/
theorem pairedIntoFull_mem (x : pairAnchor X ⟶ divisorsMod X)
    (e₂ : Abelian.Ext (pairAnchor X) (unitsMod X) 1) :
    pairedIntoFull φ x e₂ ∈
      affineZHodgeFiltration X (pairAnchorAffine X)
        (reindexZ (deRhamSheafZComplexN φ)) 2 4 :=
  AddMonoidHom.mem_range.mpr ⟨pairedIntoTrunc φ x e₂, rfl⟩

/-- **The landing** (rung A4): the pairing on divisor data, moved to the
small affine Zariski site (the home of `CycleClassOne.chernOneF`) and landed
in **the `F²` step of the degree-4 hypercohomology of the de Rham complex of
ℤ-module sheaves**, additively in the second slot.

Calibrations: the filtration is the *naive* (brutal-truncation) filtration;
the landing is one exhibited choice of postcomposition (the dlog-wedge at
the sheafified-pointwise spelling) with **no canonicity claimed**; this is
**not** the cup product, and it is **not** identified with any classical
intersection pairing; no comparison with any other cohomology theory is
stated or implied. -/
def pairedClassInto (x : pairAnchor X ⟶ divisorsMod X) :
    Abelian.Ext (pairAnchor X) (unitsMod X) 1 →+
      ↥(affineZHodgeFiltration X (pairAnchorAffine X)
        (reindexZ (deRhamSheafZComplexN φ)) 2 4) :=
  AddMonoidHom.codRestrict (pairedIntoFull φ x) _ (pairedIntoFull_mem φ x)

theorem pairedClassInto_coe (x : pairAnchor X ⟶ divisorsMod X)
    (e₂ : Abelian.Ext (pairAnchor X) (unitsMod X) 1) :
    (pairedClassInto φ x e₂ :
      affineZHyperH X (pairAnchorAffine X) (reindexZ (deRhamSheafZComplexN φ)) 4) =
      pairedIntoFull φ x e₂ :=
  rfl

/-- Vanishing of the landing in the second slot at zero. -/
theorem pairedClassInto_zero_right (x : pairAnchor X ⟶ divisorsMod X) :
    pairedClassInto φ x (0 : Abelian.Ext (pairAnchor X) (unitsMod X) 1) = 0 :=
  map_zero _

/-- **Principal vanishing of the landing in the first slot**: divisor data
factoring through the quotient map of the named Cartier sequence lands at
zero. -/
theorem pairedClassInto_principal_left (y : pairAnchor X ⟶ (cartierSCMod X).X₂)
    (e₂ : Abelian.Ext (pairAnchor X) (unitsMod X) 1) :
    pairedClassInto φ (y ≫ (cartierSCMod X).g) e₂ = 0 := by
  apply Subtype.ext
  rw [pairedClassInto_coe, pairedIntoFull_apply]
  have h0 : pairedIntoTrunc φ (y ≫ (cartierSCMod X).g) e₂ = 0 := by
    letI := HasDerivedCategory.standard
      (Sheaf (Scheme.AffineZariskiSite.grothendieckTopology X) (ModuleCat.{0} ℤ))
    show (chernShapeTwo (pairAnchorAffine X) (pairedTargetAffine X)
        (brutalTruncGE (reindexZ (deRhamSheafZComplexN φ)) 2) (pairedSingleTwo φ))
        (((toAffineSite X).mapExtAddHom (pairAnchor X) (pairedTarget X) 2)
          (pairedClassHom X (y ≫ (cartierSCMod X).g) e₂)) = 0
    rw [pairedClassHom_apply, pairedClass_principal_left X y e₂, map_zero,
      map_zero]
  rw [h0, map_zero, ZeroMemClass.coe_zero]

/-- **Left-slot principal vanishing of the landing at genuine principal
divisors**: the divisor of a rational function lands at zero. -/
theorem pairedClassInto_divOf_left (f : Additive (X.functionField)ˣ)
    (e₂ : Abelian.Ext (pairAnchor X) (unitsMod X) 1) :
    pairedClassInto φ (pairData X (divOf X f)) e₂ = 0 := by
  rw [pairData_divOf_factors]
  exact pairedClassInto_principal_left φ _ e₂

end LandingMap

end CyclePairing

end HodgePilot
