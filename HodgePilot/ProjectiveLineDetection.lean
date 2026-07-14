import HodgePilot.ProjectiveLineGraded
import HodgePilot.CalibrationDegreeFour
import HodgePilot.DeRhamSpaceAgree

/-! # The projective line: the `σ≥1`-truncation bridge, and the graded level of
# the point-divisor cycle class

Golden-path detection module.  `HodgePilot.ProjectiveLineGraded` (W3) parked
the truncation bridge as the named unproved `Prop`
`GradedTruncationDetection`; `HodgePilot.CalibrationDegreeFour` (the degree-4
negative calibration) subsequently proved that the presented de Rham terms of
`ℙ¹ = Proj ℂ[X₀, X₁]` die in every degree `≥ 2` on every affine open
(`subsingleton_DR_all`).  This module cashes that vanishing in:

**Part 0 (generic, any abelian category with a derived category).**  The
degree-1 companion of `Hyper.hyperHSingleEquiv`: for the single complex
concentrated in degree 1, degree-2 hypercohomology is `Ext^1`,
`singleOneHyperEquiv : Ext Z M 1 ≃+ ℍ²(Z, M[at degree 1])` — the additive
equivalence underlying the `chernShape` bridge of `HodgePilot.DLog`
(`singleShiftedHom` is an isomorphism in the derived category, so composition
with it is bijective), with naturality in `M`
(`singleOneToHyper_naturality`) and the decomposition receipt
`chernShape_eq_hyperHMap`: every `chernShape`-map factors as
`singleOneToHyper` followed by `hyperHMap` along the given chain map.

**Part 1 (the collapse and the bridge, affine site).**  On `ℙ¹`, the
degree-`≥ 2` de Rham sheaves of abelian groups are zero objects
(`isZero_deRhamSheafAb`, the `AddCommGrpCat`-carrier companion of
`CalibrationDegreeFour.isZero_deRhamSheafZ`), so the brutal truncation
`σ≥1 Ω•` of the reindexed de Rham complex is concentrated in degree 1 and is
isomorphic as a complex to the single complex of the Ω¹-sheaf
(`truncOneIso`).  Consequently
`truncationBridgeAff : ℍ²(σ≥1 Ω•) ≃+ H¹(Ω¹-sheaf)` on the small affine
Zariski site, and — THE KEY IDENTITY, `truncationBridgeAff_chernOneTrunc` —
under this identification **the `σ≥1`-level representative of the first
Chern class map is the `dlog`-induced map on `H¹`**:
`truncationBridgeAff (chernOneTrunc φC x) = Sheaf.H.map (dlogSheaf φC) 1 x`.

**Part 2 (the site move and THE PARKED `Prop`, proved).**  `Ext`-transport
along the dense-subsite equivalence (`CycCarrier.extTransportEquiv` at
`DeRhamSpaceAgree.zConstSheafSpaceIso`) moves `H¹` of the affine-site
Ω¹-sheaf to `H¹` of W3's space-side `omegaSheaf` (`omegaSiteToSpace`), and
the composite

`truncationBridge : ℍ²(σ≥1 Ω•) ≃+ Sheaf.H omegaSheaf 1`

is **a proof term for W3's named `Prop` `GradedTruncationDetection`**
(`gradedTruncationDetection`; the docstring of the `Prop` in
`HodgePilot.ProjectiveLineGraded` — "neither statement is proved" — predates
this module, exactly as `DeRhamSheaf.HyperHdRSpaceAgreement`'s did before
`HodgePilot.DeRhamSpaceAgree`).  With W3's `edgeClassH_ne_zero`, the
`σ≥1`-level degree-2 carrier is NONTRIVIAL (`nontrivial_hyperHTruncTwo`) —
the exact counterpart, one truncation step down, of
`CalibrationDegreeFour`'s triviality of the `σ≥2`-level carrier.

**Part 3 (the graded level of `dinfCycleClass`).**
`dinfCycleClassTrunc := chernOneTrunc φC (cdivClassAffine p1 dinfAffine)` is
**the canonical `σ≥1`-level representative of wave 1's `dinfCycleClass`**:
its image under the inclusion of the truncation is literally the underlying
`ℍ²`-class of `dinfCycleClass` (`dinfCycleClassTrunc_ι`, a `rfl` receipt —
the `F¹`-membership witness of `dinfCycleClass` IS this representative,
`dinfCycleClass_mem_witness`).  Its bridge image is computed unconditionally:
`truncationBridge dinfCycleClassTrunc = omegaSiteToSpace (Sheaf.H.map
(dlogSheaf φC) 1 (unitsHSiteEquiv p1 1 dinfClass))` — the `dlog`-image of
wave 2's literal `dinfClass`, moved across the sites
(`truncationBridge_dinfCycleClassTrunc`, through the shipped
`CycCarrier.cdivClass_siteMove`).  The **identification of this class with
W3's edge class `edgeClassH` is NOT proved**: it is parked as the named
unproved `Prop` `GradedEdgeIdentification` (registry style, with the
obstruction analysis in its docstring), and the payoff is shipped in the
named-`Prop`-hypothesis form (the house conditional pattern):
`dinfCycleClassTrunc_ne_zero_of_identification : GradedEdgeIdentification →
dinfCycleClassTrunc ≠ 0`.  A negative control rides along: the
`σ≥1`-representative of every principal-divisor class is zero
(`chernOneTrunc_principal`).

## Claim discipline (each clause load-bearing)

* The bridge `truncationBridge` identifies the degree-2 hypercohomology of
  the `σ≥1`-truncated de Rham complex with `H¹` of the Ω¹-sheaf **of this
  development** (`omegaSheaf`, on the underlying space of `p1`); no
  comparison with any other cohomology theory — classical, analytic, Čech,
  or otherwise — is stated, implied, or approached.
* **Nothing here proves `dinfCycleClass ≠ 0`** (as an element of
  `F¹ℍ²_dR(ℙ¹)`), conditionally or otherwise.  The `σ≥1`-level
  representative and the underlying class are separated by exactly the image
  of `H¹(𝒪) → H¹(Ω¹)` — the still-named, still-unproved
  `InterferenceExclusion` of `HodgePilot.ProjectiveLineGraded`, which this
  module does **not** touch, assume, or start: even given
  `GradedEdgeIdentification`, nonvanishing is obtained here only at the
  `σ≥1`-truncated level, and the full-`ℍ²` statement stays gated on
  `InterferenceExclusion`.
* `GradedEdgeIdentification` is stated with an explicit sign unit
  `ε : ℤˣ` because the two connecting-map conventions (the Mayer–Vietoris
  `fromBiprod` carries its minus sign in the second slot; the Cartier
  `extClass` orientation is fixed by `ShortComplex.ShortExact.extClass`)
  have not been reconciled; the `Prop` is never proved, never assumed, and
  consumed only as an explicit hypothesis of the conditional theorems.
* The filtration is the **naive** (brutal-truncation) filtration
  throughout; no degeneration statement, no `H^{p,q}`, no Hodge-theoretic
  content.  `H¹(X, 𝒪^*)` is *classically* the Picard group and `H¹(X, Ω¹)`
  is *classically* the home of the first Chern class of a point; **no such
  identification is constructed or claimed**.  Nothing here makes the Hodge
  conjecture statable.

## Credits

The Mayer–Vietoris square, `Sheaf.H`/`Sheaf.H'`, `Ext`, `ShiftedHom`, the
single functors and their shift compatibilities, and the derived-category
infrastructure are Joël Riou's Mathlib work; the dense-subsite equivalence
and the small affine Zariski site are Andrew Yang's; the edge class, the
sections layer and the residue detection are `HodgePilot.ProjectiveLineGraded`
(W3) on `HodgePilot.TwoChartResidue`; the degree-`≥ 2` vanishing is
`HodgePilot.CalibrationDegreeFour`; the `Ext`-transport and site-move devices
are `HodgePilot.CycCarrier` and `HodgePilot.DeRhamSpaceAgree`; the first
Chern class machinery is `HodgePilot.DLog`/`HodgePilot.CycleClassOne`/
`HodgePilot.CartierClass`; the object and its divisor datum are
`HodgePilot.ProjectiveLine`/`HodgePilot.ProjectiveLineUnits`.
-/

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 1000000

noncomputable section

namespace HodgePilot

namespace ProjectiveLineDetection

open CategoryTheory CategoryTheory.Limits Opposite

/-! ## Part 0.  Generic: the degree-1 single-complex bridge

For the single complex concentrated in degree 1, degree-2 hypercohomology is
`Ext^1`: the `chernShape`-shaped map `Ext Z M 1 →+ ℍ²(Z, M[at 1])` given by
composition with `DLog.singleShiftedHom M` is bijective, because
`singleShiftedHom M` is (the component of) an isomorphism in the derived
category.  Generic over any abelian category with a chosen derived category;
this is the degree-1 companion of `Hyper.hyperHSingleEquiv`. -/

section GenericSingleOne

open HodgePilot.Hyper HodgePilot.DLog

universe w' w v u

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]

set_option backward.isDefEq.respectTransparency false in
/-- Naturality of `DLog.singleShiftedHom` in its object: the defining
natural isomorphism `singleFunctor 0 ≅ singleFunctor 1 ⋙ shift 1` of the
derived category's single functors, read at a morphism `f`. -/
theorem singleShiftedHom_naturality {M N : C} (f : M ⟶ N) :
    (DerivedCategory.singleFunctor C 0).map f ≫ singleShiftedHom N =
      singleShiftedHom M ≫
        (shiftFunctor (DerivedCategory C) (1 : ℤ)).map
          (DerivedCategory.Q.map ((CochainComplex.singleFunctor C 1).map f)) :=
  (((DerivedCategory.singleFunctors C).shiftIso 1 0 1 (by lia)).symm.hom.naturality f : _)

/-- `DLog.singleShiftedHom M` is an isomorphism in the derived category: it
is the component at `M` of (the inverse of) `SingleFunctors.shiftIso`. -/
theorem isIso_singleShiftedHom (M : C) : IsIso (singleShiftedHom M) :=
  inferInstanceAs (IsIso
    (((DerivedCategory.singleFunctors C).shiftIso 1 0 1 (by lia)).symm.hom.app M))

variable [HasExt.{w'} C]

/-- **The degree-1 single-complex bridge, forward direction**:
`Ext Z M 1 →+ ℍ²(Z, M[at degree 1])`, the `chernShape` of `HodgePilot.DLog`
along the identity chain map. -/
def singleOneToHyper (Z M : C) :
    Abelian.Ext Z M 1 →+ hyperH Z ((CochainComplex.singleFunctor C 1).obj M) 2 :=
  chernShape Z M _ (𝟙 ((CochainComplex.singleFunctor C 1).obj M))

theorem singleOneToHyper_apply (Z M : C) (x : Abelian.Ext Z M 1) :
    singleOneToHyper Z M x = x.hom.comp (singleShiftedHom M) (by lia) := by
  rw [show singleOneToHyper Z M x =
      chernShape Z M _ (𝟙 ((CochainComplex.singleFunctor C 1).obj M)) x from rfl,
    chernShape_apply]
  exact congrArg (fun t => x.hom.comp t (by lia))
    (hyperHMap_id M ((CochainComplex.singleFunctor C 1).obj M) 1 (singleShiftedHom M))

/-- **The decomposition receipt**: every `chernShape`-map factors through the
degree-1 bridge, as `hyperHMap` along the given chain map. -/
theorem chernShape_eq_hyperHMap (Z M : C) (L : CochainComplex C ℤ)
    (u : (CochainComplex.singleFunctor C 1).obj M ⟶ L) (x : Abelian.Ext Z M 1) :
    chernShape Z M L u x = hyperHMap Z u 2 (singleOneToHyper Z M x) := by
  have h := CycleClassOne.chernShape_comp_hyperHMap Z M
    (𝟙 ((CochainComplex.singleFunctor C 1).obj M)) u x
  rw [Category.id_comp] at h
  exact h

set_option backward.isDefEq.respectTransparency false in
/-- The degree-1 bridge is bijective: composition with the isomorphism
`singleShiftedHom M` is bijective on shifted homs, and `Ext.homAddEquiv`
identifies `Ext` classes with shifted homs. -/
theorem singleOneToHyper_bijective (Z M : C) :
    Function.Bijective (singleOneToHyper Z M) := by
  haveI hIso : IsIso (singleShiftedHom M) := isIso_singleShiftedHom M
  haveI : IsIso ((shiftFunctor (DerivedCategory C) ((1 : ℕ) : ℤ)).map (singleShiftedHom M) ≫
      (shiftFunctorAdd' (DerivedCategory C) (1 : ℤ) ((1 : ℕ) : ℤ) (2 : ℤ)
        (by lia)).inv.app _) :=
    inferInstance
  have hcomp : ∀ x : Abelian.Ext Z M 1,
      singleOneToHyper Z M x =
        Abelian.Ext.homAddEquiv x ≫
          ((shiftFunctor (DerivedCategory C) ((1 : ℕ) : ℤ)).map (singleShiftedHom M) ≫
            (shiftFunctorAdd' (DerivedCategory C) (1 : ℤ) ((1 : ℕ) : ℤ) (2 : ℤ)
              (by lia)).inv.app _) := by
    intro x
    rw [singleOneToHyper_apply]
    rfl
  have hpost : Function.Bijective
      (fun (y : ShiftedHom ((DerivedCategory.singleFunctor C 0).obj Z)
          ((DerivedCategory.singleFunctor C 0).obj M) ((1 : ℕ) : ℤ)) =>
        y ≫ ((shiftFunctor (DerivedCategory C) ((1 : ℕ) : ℤ)).map (singleShiftedHom M) ≫
          (shiftFunctorAdd' (DerivedCategory C) (1 : ℤ) ((1 : ℕ) : ℤ) (2 : ℤ)
            (by lia)).inv.app _)) := by
    have hp : (1 : ℤ) + ((1 : ℕ) : ℤ) = (2 : ℤ) := by lia
    constructor
    · intro a b hab
      have hab' : a ≫ ((shiftFunctor (DerivedCategory C) ((1 : ℕ) : ℤ)).map
            (singleShiftedHom M) ≫
            (shiftFunctorAdd' (DerivedCategory C) (1 : ℤ) ((1 : ℕ) : ℤ) (2 : ℤ)
              hp).inv.app _) =
          b ≫ ((shiftFunctor (DerivedCategory C) ((1 : ℕ) : ℤ)).map
            (singleShiftedHom M) ≫
            (shiftFunctorAdd' (DerivedCategory C) (1 : ℤ) ((1 : ℕ) : ℤ) (2 : ℤ)
              hp).inv.app _) := hab
      rwa [cancel_mono] at hab'
    · intro z
      refine ⟨z ≫ inv ((shiftFunctor (DerivedCategory C) ((1 : ℕ) : ℤ)).map
        (singleShiftedHom M) ≫
        (shiftFunctorAdd' (DerivedCategory C) (1 : ℤ) ((1 : ℕ) : ℤ) (2 : ℤ)
          hp).inv.app _), ?_⟩
      show (z ≫ inv ((shiftFunctor (DerivedCategory C) ((1 : ℕ) : ℤ)).map
          (singleShiftedHom M) ≫
          (shiftFunctorAdd' (DerivedCategory C) (1 : ℤ) ((1 : ℕ) : ℤ) (2 : ℤ)
            hp).inv.app _)) ≫
          ((shiftFunctor (DerivedCategory C) ((1 : ℕ) : ℤ)).map (singleShiftedHom M) ≫
          (shiftFunctorAdd' (DerivedCategory C) (1 : ℤ) ((1 : ℕ) : ℤ) (2 : ℤ)
            hp).inv.app _) = z
      rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  have hfun : ⇑(singleOneToHyper Z M) =
      (fun (y : ShiftedHom ((DerivedCategory.singleFunctor C 0).obj Z)
          ((DerivedCategory.singleFunctor C 0).obj M) ((1 : ℕ) : ℤ)) =>
        y ≫ ((shiftFunctor (DerivedCategory C) ((1 : ℕ) : ℤ)).map (singleShiftedHom M) ≫
          (shiftFunctorAdd' (DerivedCategory C) (1 : ℤ) ((1 : ℕ) : ℤ) (2 : ℤ)
            (by lia)).inv.app _)) ∘ ⇑(Abelian.Ext.homAddEquiv) :=
    funext hcomp
  rw [hfun]
  exact hpost.comp (AddEquiv.bijective _)

/-- **The degree-1 single-complex bridge**: for the single complex
concentrated in degree 1, degree-2 hypercohomology is `Ext^1`, additively.
(For `Z` a constant sheaf the source is *definitionally* Mathlib's sheaf
cohomology `Sheaf.H M 1`.)  The degree-1 companion of
`Hyper.hyperHSingleEquiv`. -/
def singleOneHyperEquiv (Z M : C) :
    Abelian.Ext Z M 1 ≃+ hyperH Z ((CochainComplex.singleFunctor C 1).obj M) 2 :=
  AddEquiv.ofBijective (singleOneToHyper Z M) (singleOneToHyper_bijective Z M)

theorem singleOneHyperEquiv_apply (Z M : C) (x : Abelian.Ext Z M 1) :
    singleOneHyperEquiv Z M x = singleOneToHyper Z M x := rfl

set_option backward.isDefEq.respectTransparency false in
/-- **Naturality of the degree-1 bridge** in the object: `hyperHMap` along
the single complex of `f` corresponds to `Ext`-postcomposition with `f`
(i.e. to `Sheaf.H.map f` when `Z` is a constant sheaf). -/
theorem singleOneToHyper_naturality (Z : C) {M N : C} (f : M ⟶ N)
    (x : Abelian.Ext Z M 1) :
    hyperHMap Z ((CochainComplex.singleFunctor C 1).map f) 2
        (singleOneToHyper Z M x) =
      singleOneToHyper Z N (x.comp (Abelian.Ext.mk₀ f) (add_zero 1)) := by
  rw [← chernShape_eq_hyperHMap Z M _ ((CochainComplex.singleFunctor C 1).map f) x]
  rw [chernShape_apply, singleOneToHyper_apply]
  have hmid : hyperHMap M ((CochainComplex.singleFunctor C 1).map f) 1
      (singleShiftedHom M) =
      ((Abelian.Ext.mk₀ f).hom).comp (singleShiftedHom N) (by lia) := by
    rw [Abelian.Ext.mk₀_hom, ShiftedHom.mk₀_comp]
    rw [hyperHMap_apply]
    exact (singleShiftedHom_naturality f).symm
  rw [hmid, Abelian.Ext.comp_hom]
  exact (ShiftedHom.comp_assoc x.hom (Abelian.Ext.mk₀ f).hom (singleShiftedHom N)
    (by lia) (by lia) (by lia)).symm

end GenericSingleOne

/-! ## Part 1.  The projective line: the truncation collapses onto the
Ω¹-sheaf, and the affine-site bridge -/

section P1Bridge

open AlgebraicGeometry TopologicalSpace
open HodgePilot.Hyper HodgePilot.DLog HodgePilot.DeRhamSheaf HodgePilot.DeRhamPresheaf
open HodgePilot.CycleClassOne HodgePilot.CartierClass
open HodgePilot.ProjectiveLine HodgePilot.ProjectiveLineUnits
open HodgePilot.ProjectiveLineGraded

attribute [local instance] MvPolynomial.gradedAlgebra

/-- **The degree-`≥ 2` de Rham sheaves of abelian groups on `ℙ¹` are zero
objects** — the `AddCommGrpCat`-carrier companion of
`CalibrationDegreeFour.isZero_deRhamSheafZ`, from the same
`subsingleton_DR_all` (the chart section rings are singly generated
`ℂ`-algebras, and the vanishing propagates to every affine open). -/
theorem isZero_deRhamSheafAb {m : ℕ} (hm : 2 ≤ m) :
    IsZero (deRhamSheafAb φC m) := by
  rw [IsZero.iff_id_eq_zero]
  apply Sheaf.hom_ext
  refine NatTrans.ext (funext fun U => ?_)
  haveI : Subsingleton ((deRhamSheafAb φC m).obj.obj U) :=
    (CalibrationDegreeFour.subsingleton_DR_all U.unop hm)
  exact AddCommGrpCat.hom_ext (AddMonoidHom.ext fun x => Subsingleton.elim _ _)

/-- Away from degree 1, every term of the brutal truncation `σ≥1` of the
reindexed de Rham complex of `ℙ¹` is a zero object: degrees `< 1` are
truncated away, and degrees `≥ 2` die by `isZero_deRhamSheafAb`. -/
theorem isZero_truncOne_X (n : ℤ) (hn : n ≠ 1) :
    IsZero ((brutalTruncGE (deRhamSheafComplex φC) 1).X n) := by
  by_cases hlt : n < 1
  · exact isZero_brutalTruncGE_X _ 1 n hlt
  · rw [not_lt] at hlt
    have h2 : 2 ≤ n := by
      rcases lt_or_eq_of_le hlt with h | h
      · lia
      · exact absurd h.symm hn
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = (m : ℤ) :=
      ⟨n.toNat, (Int.toNat_of_nonneg (by lia)).symm⟩
    have hm : 2 ≤ m := by exact_mod_cast h2
    exact (isZero_deRhamSheafAb hm).of_iso
      ((brutalTruncGEXIso (deRhamSheafComplex φC) 1 (m : ℤ) (by lia)) ≪≫
        reindexZXIso (deRhamSheafComplexN φC) m)

/-- The degree-1 term of the truncation is the Ω¹-sheaf (the truncation and
reindexing identifications of `HodgePilot.Hyper`). -/
def truncOneXOneIso :
    (brutalTruncGE (deRhamSheafComplex φC) 1).X 1 ≅
      ((deRhamSheafAb φC 1 :
        Sheaf (Scheme.AffineZariskiSite.grothendieckTopology p1) AddCommGrpCat.{0})) :=
  (brutalTruncGEXIso (reindexZ (deRhamSheafComplexN φC)) 1 1 le_rfl) ≪≫
    reindexZXIso (deRhamSheafComplexN φC) 1

/-- The degreewise comparison between the truncation `σ≥1 Ω•` and the single
complex of the Ω¹-sheaf: the canonical identification in degree 1, the
zero-object isomorphism elsewhere. -/
def truncSingleXIso (n : ℤ) :
    (brutalTruncGE (deRhamSheafComplex φC) 1).X n ≅
      (((CochainComplex.singleFunctor
        (Sheaf (Scheme.AffineZariskiSite.grothendieckTopology p1) AddCommGrpCat.{0}) 1).obj
          (deRhamSheafAb φC 1)).X n) :=
  if h : n = 1 then
    eqToIso (congrArg (brutalTruncGE (deRhamSheafComplex φC) 1).X h) ≪≫
      truncOneXOneIso ≪≫
      (HomologicalComplex.singleObjXIsoOfEq (ComplexShape.up ℤ) 1
        (deRhamSheafAb φC 1) n h).symm
  else
    (isZero_truncOne_X n h).iso
      (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 1
        (deRhamSheafAb φC 1) n h)

theorem truncSingleXIso_one_hom :
    (truncSingleXIso 1).hom =
      truncOneXOneIso.hom ≫
        (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 1
          (deRhamSheafAb φC 1)).inv := by
  unfold truncSingleXIso
  rw [dif_pos rfl]
  rw [Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, eqToIso.hom]
  rw [show eqToHom (congrArg (brutalTruncGE (deRhamSheafComplex φC) 1).X
      (rfl : (1 : ℤ) = 1)) = 𝟙 ((brutalTruncGE (deRhamSheafComplex φC) 1).X 1) from rfl]
  rw [Category.id_comp]
  rfl

/-- **The truncation collapses**: on `ℙ¹`, the brutal truncation `σ≥1 Ω•` of
the reindexed de Rham complex of abelian sheaves is isomorphic, as a complex,
to the single complex of the Ω¹-sheaf in degree 1 — every other term is a
zero object (`isZero_truncOne_X`, from the degree-`≥ 2` vanishing of
`HodgePilot.CalibrationDegreeFour`). -/
def truncOneIso :
    brutalTruncGE (deRhamSheafComplex φC) 1 ≅
      (CochainComplex.singleFunctor
        (Sheaf (Scheme.AffineZariskiSite.grothendieckTopology p1) AddCommGrpCat.{0}) 1).obj
        (deRhamSheafAb φC 1) :=
  HomologicalComplex.Hom.isoOfComponents truncSingleXIso (fun i j hij => by
    by_cases hj : j = (1 : ℤ)
    · have hij' : i + 1 = j := hij
      have hi : i ≠ 1 := by
        intro h1
        rw [h1, hj] at hij'
        exact absurd hij' (by norm_num)
      exact (isZero_truncOne_X i hi).eq_of_src _ _
    · exact (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 1
        (deRhamSheafAb φC 1) j hj).eq_of_tgt _ _)

set_option backward.isDefEq.respectTransparency false in
/-- **The dlog chain map collapses to `dlog`**: composing `chernOneSingle`
(the dlog chain map into the truncation) with the collapse isomorphism gives
the single-complex functor applied to the sheaf-level `dlog` morphism. -/
theorem chernOneSingle_comp_truncOneIso :
    chernOneSingle φC ≫ truncOneIso.hom =
      (CochainComplex.singleFunctor
        (Sheaf (Scheme.AffineZariskiSite.grothendieckTopology p1) AddCommGrpCat.{0}) 1).map
        (dlogSheaf φC) := by
  apply HomologicalComplex.from_single_hom_ext
  rw [HomologicalComplex.comp_f]
  rw [show (chernOneSingle φC).f 1 =
      (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 1 (unitsAffine p1)).hom ≫
        dlogSheaf φC ≫ (reindexZXIso (deRhamSheafComplexN φC) 1).inv ≫
        (brutalTruncGEXIso (reindexZ (deRhamSheafComplexN φC)) 1 1 le_rfl).inv from
    DLog.singleToBrutalTruncGE_f_one _ _]
  rw [show truncOneIso.hom.f 1 = (truncSingleXIso 1).hom from rfl]
  rw [truncSingleXIso_one_hom]
  rw [show truncOneXOneIso.hom =
      (brutalTruncGEXIso (reindexZ (deRhamSheafComplexN φC)) 1 1 le_rfl).hom ≫
        (reindexZXIso (deRhamSheafComplexN φC) 1).hom from rfl]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [show ((CochainComplex.singleFunctor
      (Sheaf (Scheme.AffineZariskiSite.grothendieckTopology p1) AddCommGrpCat.{0}) 1).map
        (dlogSheaf φC)).f 1 =
      ((HomologicalComplex.single
        (Sheaf (Scheme.AffineZariskiSite.grothendieckTopology p1) AddCommGrpCat.{0})
        (ComplexShape.up ℤ) 1).map (dlogSheaf φC)).f 1 from rfl]
  rw [HomologicalComplex.single_map_f_self]

/-- **The truncation bridge on the small affine Zariski site**: the degree-2
hypercohomology of the `σ≥1`-truncated (reindexed) de Rham complex of `ℙ¹` is
`H¹` of the degree-1 de Rham sheaf.  (The collapse isomorphism conjugates
hypercohomology; the degree-1 single-complex bridge lands in `Ext^1`, which
is definitionally Mathlib's `Sheaf.H`.) -/
def truncationBridgeAff :
    sheafHyperH (Scheme.AffineZariskiSite.grothendieckTopology p1)
        (zConstSheaf (Scheme.AffineZariskiSite.grothendieckTopology p1))
        (brutalTruncGE (deRhamSheafComplex φC) 1) 2 ≃+
      Sheaf.H (deRhamSheafAb φC 1) 1 :=
  letI := HasDerivedCategory.standard
    (Sheaf (Scheme.AffineZariskiSite.grothendieckTopology p1) AddCommGrpCat.{0})
  (DeRhamSpaceAgree.hyperHCongr
      (Iso.refl (zConstSheaf (Scheme.AffineZariskiSite.grothendieckTopology p1)))
      truncOneIso 2).trans
    (singleOneHyperEquiv (zConstSheaf (Scheme.AffineZariskiSite.grothendieckTopology p1))
      (deRhamSheafAb φC 1)).symm

set_option backward.isDefEq.respectTransparency false in
/-- **THE KEY IDENTITY (LEG 2, site level)**: under the truncation bridge,
the `σ≥1`-level representative of the first Chern class map is the
`dlog`-induced map on `H¹` — for every class `x` of `H¹(ℙ¹, 𝒪^*)` on the
small affine Zariski site,
`truncationBridgeAff (chernOneTrunc φC x) = Sheaf.H.map (dlogSheaf φC) 1 x`. -/
theorem truncationBridgeAff_chernOneTrunc (x : unitsAffineH p1 1) :
    truncationBridgeAff (chernOneTrunc φC x) =
      Sheaf.H.map (dlogSheaf φC) 1 x := by
  letI := HasDerivedCategory.standard
    (Sheaf (Scheme.AffineZariskiSite.grothendieckTopology p1) AddCommGrpCat.{0})
  have h1 : DeRhamSpaceAgree.hyperHCongr
      (Iso.refl (zConstSheaf (Scheme.AffineZariskiSite.grothendieckTopology p1)))
      truncOneIso 2 (chernOneTrunc φC x) =
      singleOneToHyper (zConstSheaf (Scheme.AffineZariskiSite.grothendieckTopology p1))
        (deRhamSheafAb φC 1) (Sheaf.H.map (dlogSheaf φC) 1 x) := by
    have hstep1 : DeRhamSpaceAgree.hyperHCongr
        (Iso.refl (zConstSheaf (Scheme.AffineZariskiSite.grothendieckTopology p1)))
        truncOneIso 2 (chernOneTrunc φC x) =
        hyperHMap (zConstSheaf (Scheme.AffineZariskiSite.grothendieckTopology p1))
          truncOneIso.hom 2 (chernOneTrunc φC x) := by
      show (Iso.homCongr _ _) (chernOneTrunc φC x) = _
      rw [Iso.homCongr_apply, Functor.mapIso_refl, Iso.refl_inv, Category.id_comp,
        Functor.mapIso_hom, Functor.mapIso_hom]
      rfl
    rw [hstep1]
    have hstep2 : hyperHMap (zConstSheaf (Scheme.AffineZariskiSite.grothendieckTopology p1))
        truncOneIso.hom 2 (chernOneTrunc φC x) =
        chernShape (zConstSheaf (Scheme.AffineZariskiSite.grothendieckTopology p1))
          (unitsAffine p1) _ (chernOneSingle φC ≫ truncOneIso.hom) x :=
      (CycleClassOne.chernShape_comp_hyperHMap _ _ _ _ x).symm
    rw [hstep2, chernOneSingle_comp_truncOneIso, chernShape_eq_hyperHMap,
      singleOneToHyper_naturality]
    rfl
  show (singleOneHyperEquiv _ _).symm
    (DeRhamSpaceAgree.hyperHCongr _ truncOneIso 2 (chernOneTrunc φC x)) = _
  rw [h1, show singleOneToHyper (zConstSheaf _) (deRhamSheafAb φC 1)
      (Sheaf.H.map (dlogSheaf φC) 1 x) =
      singleOneHyperEquiv (zConstSheaf _) (deRhamSheafAb φC 1)
        (Sheaf.H.map (dlogSheaf φC) 1 x) from rfl]
  exact AddEquiv.symm_apply_apply _ _

end P1Bridge

/-! ## Part 2.  The site move, THE PARKED `Prop` (proved), and the
nontriviality of the `σ≥1`-level carrier -/

section SiteMove

open AlgebraicGeometry TopologicalSpace
open HodgePilot.Hyper HodgePilot.DLog HodgePilot.DeRhamSheaf
open HodgePilot.CycleClassOne HodgePilot.CartierClass
open HodgePilot.ProjectiveLine HodgePilot.ProjectiveLineUnits
open HodgePilot.ProjectiveLineGraded

attribute [local instance] MvPolynomial.gradedAlgebra

instance instPreservesFiniteLimitsSiteToSpaceFunctor :
    PreservesFiniteLimits (DeRhamSpaceAgree.siteToSpaceEquiv p1).functor :=
  PreservesLimitsOfSize.preservesFiniteLimits.{0, 0} _

instance instPreservesFiniteColimitsSiteToSpaceFunctor :
    PreservesFiniteColimits (DeRhamSpaceAgree.siteToSpaceEquiv p1).functor :=
  PreservesColimitsOfSize.preservesFiniteColimits.{0, 0} _

/-- `H¹` of the affine-site Ω¹-sheaf is `H¹` of the space-side Ω¹-sheaf of
W3 (`ProjectiveLineGraded.omegaSheaf`): `Ext`-transport along the
dense-subsite equivalence, re-anchored through the constant-sheaf
compatibility.  Two presentations of the same object; site bookkeeping, not
a comparison with any other cohomology theory. -/
def omegaSiteToSpace :
    Sheaf.H (deRhamSheafAb φC 1) 1 ≃+ Sheaf.H omegaSheaf 1 :=
  CycCarrier.extTransportEquiv (DeRhamSpaceAgree.siteToSpaceEquiv p1)
    (DeRhamSpaceAgree.zConstSheafSpaceIso p1) (deRhamSheafAb φC 1) 1

/-- **The truncation bridge on `ℙ¹`** — the equivalence whose existence is
W3's parked `Prop` `GradedTruncationDetection`: the degree-2 hypercohomology
of the `σ≥1`-truncated (reindexed) de Rham complex on the small affine
Zariski site is `H¹` of the space-side Ω¹-sheaf.  Nothing here makes the
Hodge conjecture statable. -/
def truncationBridge :
    sheafHyperH (Scheme.AffineZariskiSite.grothendieckTopology p1)
        (zConstSheaf (Scheme.AffineZariskiSite.grothendieckTopology p1))
        (brutalTruncGE (deRhamSheafComplex φC) 1) 2 ≃+
      Sheaf.H omegaSheaf 1 :=
  truncationBridgeAff.trans omegaSiteToSpace

/-- **W3's named `Prop` `GradedTruncationDetection` HOLDS.**  (The `Prop`
remains stated in `HodgePilot.ProjectiveLineGraded`, where its docstring —
written before this module — records it as parked; this theorem is its proof,
exactly the `HyperHdRSpaceAgreement`/`DeRhamSpaceAgree` pattern.) -/
theorem gradedTruncationDetection : GradedTruncationDetection :=
  ⟨truncationBridge⟩

/-- The pullback of W3's literal edge class along the bridge is nonzero (the
falsifier pin to `ProjectiveLineGraded.edgeClassH`). -/
theorem truncationBridge_symm_edgeClassH_ne_zero :
    truncationBridge.symm edgeClassH ≠ 0 := by
  intro h0
  have h1 := congrArg truncationBridge h0
  rw [AddEquiv.apply_symm_apply, map_zero] at h1
  exact edgeClassH_ne_zero h1

/-- **The `σ≥1`-level degree-2 carrier of `ℙ¹` is nontrivial** (via the
bridge and W3's `edgeClassH_ne_zero`) — the exact counterpart, one truncation
step down, of `CalibrationDegreeFour.subsingleton_affineZHyperH_trunc`'s
triviality of the `σ≥2`-level carrier. -/
theorem nontrivial_hyperHTruncTwo :
    Nontrivial (sheafHyperH (Scheme.AffineZariskiSite.grothendieckTopology p1)
      (zConstSheaf (Scheme.AffineZariskiSite.grothendieckTopology p1))
      (brutalTruncGE (deRhamSheafComplex φC) 1) 2) :=
  ⟨⟨truncationBridge.symm edgeClassH, 0, truncationBridge_symm_edgeClassH_ne_zero⟩⟩

end SiteMove

/-! ## Part 3.  The canonical `σ≥1`-level representative of `dinfCycleClass`,
its bridge image, and the parked identification -/

section Detection

open AlgebraicGeometry TopologicalSpace
open HodgePilot.Hyper HodgePilot.DLog HodgePilot.DeRhamSheaf HodgePilot.DeRhamPresheaf
open HodgePilot.CycleClassOne HodgePilot.CartierClass
open HodgePilot.ProjectiveLine HodgePilot.ProjectiveLineUnits
open HodgePilot.ProjectiveLineGraded

attribute [local instance] MvPolynomial.gradedAlgebra

/-- **The canonical `σ≥1`-level representative of `dinfCycleClass`**: the
value of `chernOneTrunc` (the first Chern class map *into the truncated
hypercohomology*, before the inclusion of the truncation) at the connecting
image of wave 1's point-divisor datum.  **Not claimed to be nonzero** —
see `GradedEdgeIdentification` below. -/
def dinfCycleClassTrunc :
    sheafHyperH (Scheme.AffineZariskiSite.grothendieckTopology p1)
      (zConstSheaf (Scheme.AffineZariskiSite.grothendieckTopology p1))
      (brutalTruncGE (deRhamSheafComplex φC) 1) 2 :=
  chernOneTrunc φC (cdivClassAffine p1 dinfAffine)

/-- Statement-drift guard (definitional receipt). -/
theorem dinfCycleClassTrunc_def :
    dinfCycleClassTrunc = chernOneTrunc φC (cdivClassAffine p1 dinfAffine) := rfl

/-- **The representative receipt (`rfl`, the pin to wave 1's literal
`dinfCycleClass`)**: the image of `dinfCycleClassTrunc` under the inclusion
of the truncation is the underlying `ℍ²`-class of `dinfCycleClass`. -/
theorem dinfCycleClassTrunc_ι :
    sheafHyperHMap (Scheme.AffineZariskiSite.grothendieckTopology p1)
        (zConstSheaf (Scheme.AffineZariskiSite.grothendieckTopology p1))
        (ιBrutalTruncGE (deRhamSheafComplex φC) 1) 2 dinfCycleClassTrunc =
      (dinfCycleClass : hyperHdR (cRingHom structMor) 2) := by
  have h1 : (dinfCycleClass : hyperHdR (cRingHom structMor) 2) =
      chernOne (cRingHom structMor) (cdivClassAffine p1 dinfAffine) :=
    cdivCycleClass_coe p1 (cRingHom structMor) dinfAffine
  rw [h1]
  exact (chernOne_apply (cRingHom structMor) (cdivClassAffine p1 dinfAffine)).symm

/-- The `F¹`-membership of `dinfCycleClass`, witnessed by the canonical
`σ≥1`-level representative (the same membership as wave 1's
`dinfCycleClass_mem`, with the witness exhibited). -/
theorem dinfCycleClass_mem_witness :
    (dinfCycleClass : hyperHdR (cRingHom structMor) 2) ∈
      hodgeFiltrationDR φC 1 2 :=
  (mem_hodgeFiltrationDR_iff φC 1 2 _).mpr ⟨dinfCycleClassTrunc, dinfCycleClassTrunc_ι⟩

/-- The key identity at the point-divisor datum: the affine-site bridge sends
the canonical `σ≥1`-representative of `dinfCycleClass` to the `dlog`-image of
the connecting class of `dinf`. -/
theorem truncationBridgeAff_dinfCycleClassTrunc :
    truncationBridgeAff dinfCycleClassTrunc =
      Sheaf.H.map (dlogSheaf φC) 1 (cdivClassAffine p1 dinfAffine) :=
  truncationBridgeAff_chernOneTrunc _

/-- **The bridge image of the canonical representative, in W2's terms (the
pin to wave 2's literal `dinfClass`)**: the full truncation bridge sends
`dinfCycleClassTrunc` to the site-moved `dlog`-image of `dinfClass` — the
`H¹(𝒪^*)`-class whose nonvanishing is wave 2's `dinfClass_ne_zero`.  (Its
identification with W3's `edgeClassH` is exactly the parked
`GradedEdgeIdentification` below; nothing here proves it.) -/
theorem truncationBridge_dinfCycleClassTrunc :
    truncationBridge dinfCycleClassTrunc =
      omegaSiteToSpace (Sheaf.H.map (dlogSheaf φC) 1
        (CycCarrier.unitsHSiteEquiv p1 1 dinfClass)) := by
  show omegaSiteToSpace (truncationBridgeAff dinfCycleClassTrunc) = _
  rw [truncationBridgeAff_dinfCycleClassTrunc]
  rw [show cdivClassAffine p1 dinfAffine = CycCarrier.unitsHSiteEquiv p1 1 dinfClass from
    CycCarrier.cdivClass_siteMove p1 dinf]

/-- **Negative control**: the `σ≥1`-level representative of every
principal-divisor class is zero — the connecting class of a principal
divisor already dies in `H¹(𝒪^*)` (`cdivClassAffine_principal`), so its
`chernOneTrunc`-image dies at the truncated level.  (A bridge that secretly
sent every divisor datum to a nonzero truncated class would collide with
this receipt.) -/
theorem chernOneTrunc_principal (y : Sheaf.H (KUnitsAffine p1) 0) :
    chernOneTrunc φC (cdivClassAffine p1 (Sheaf.H.map (divisorsπAffine p1) 0 y)) = 0 := by
  rw [cdivClassAffine_principal, map_zero]

/-- **Named unproved `Prop` — the graded edge identification (parked;
registry style: stated, never proved, never assumed; consumed only as an
explicit hypothesis of the conditional theorems below).**

The statement: the truncation-bridge image of the canonical `σ≥1`-level
representative of `dinfCycleClass` is, up to a sign unit `ε : ℤˣ`, W3's edge
class `edgeClassH` — `dz/z`'s Mayer–Vietoris class in `H¹(ℙ¹, Ω¹-sheaf)`.

**Why it is parked (the obstruction receipt).**  Both sides are `extClass`
composites, but in *different variables*: the Mayer–Vietoris connecting map
`δ` behind `edgeClassH` is `Ext`-**pre**composition with the extension class
of Riou's anchor sequence `ℤ[U0 ⊓ U1] → ℤ[U0] ⊞ ℤ[U1] → ℤ[U0 ⊔ U1]` (the
anchor variable), while `cdivClassAffine` is `Ext`-**post**composition with
the extension class of the Cartier sequence `𝒪^* → K^* → K^*/𝒪^*` (the
coefficient variable), followed by `Sheaf.H.map` along `dlog`.  Identifying
them requires a two-sequence compatibility — the pullback of the Cartier
sequence along the glued section `dinf` matched against the pushout of the
anchor sequence along the `dz/z`-section, through the explicit local lifts
(`zSectionK` over `U0`, `0` over `U1`) of wave 1's glue datum — for which
the pinned Mathlib provides no lemma; the natural construction is a morphism
of short exact sequences encoding those lifts, plus the sign bookkeeping of
`fromBiprod`'s negative slot (hence the explicit `ε`).  That construction is
genuinely new plumbing, out of this module's scope.

Until this `Prop` carries a proof term, **no nonvanishing of any graded
image of `dinfCycleClass` is claimed**; and even given it, the full-`ℍ²`
nonvanishing of `dinfCycleClass` stays gated on the separate named `Prop`
`InterferenceExclusion` (the image of `H¹(𝒪) → H¹(Ω¹)`), which this module
does not touch.  Nothing here makes the Hodge conjecture statable. -/
def GradedEdgeIdentification : Prop :=
  ∃ ε : ℤˣ, truncationBridge dinfCycleClassTrunc = (ε : ℤ) • edgeClassH

/-- **Conditional nonvanishing at the graded level, bridge form** (the house
named-`Prop`-hypothesis pattern): *if* the graded edge identification holds,
the bridge image of the canonical `σ≥1`-representative of `dinfCycleClass`
is nonzero — by W3's `edgeClassH_ne_zero`.  The hypothesis is exactly the
parked `GradedEdgeIdentification`; nothing is assumed silently. -/
theorem truncationBridge_dinfCycleClassTrunc_ne_zero_of_identification
    (h : GradedEdgeIdentification) :
    truncationBridge dinfCycleClassTrunc ≠ 0 := by
  obtain ⟨ε, hε⟩ := h
  rw [hε]
  rcases Int.units_eq_one_or ε with h1 | h1 <;> rw [h1]
  · rw [Units.val_one, one_zsmul]
    exact edgeClassH_ne_zero
  · rw [Units.val_neg, Units.val_one, neg_one_zsmul]
    exact fun h0 => edgeClassH_ne_zero (neg_eq_zero.mp h0)

/-- **Conditional nonvanishing at the graded level (LEG 3, conditional
form)**: *if* the graded edge identification holds, the canonical
`σ≥1`-level representative of `dinfCycleClass` is nonzero.

This is a statement about the `σ≥1`-TRUNCATED carrier only: it does **not**
assert `dinfCycleClass ≠ 0` in `ℍ²_dR(ℙ¹)` — the passage from the truncated
level to the full hypercohomology is gated on the separate named `Prop`
`InterferenceExclusion` of `HodgePilot.ProjectiveLineGraded`, untouched
here.  Nothing here makes the Hodge conjecture statable. -/
theorem dinfCycleClassTrunc_ne_zero_of_identification
    (h : GradedEdgeIdentification) : dinfCycleClassTrunc ≠ 0 := fun h0 =>
  truncationBridge_dinfCycleClassTrunc_ne_zero_of_identification h
    (by rw [h0, map_zero])

end Detection

end ProjectiveLineDetection

end HodgePilot

end
