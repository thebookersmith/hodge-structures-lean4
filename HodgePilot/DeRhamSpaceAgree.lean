import HodgePilot.DeRhamSheaf

/-! # Agreement of the site-level and space-level de Rham hypercohomology

`HodgePilot.DeRhamSheaf` defines the algebraic de Rham hypercohomology of a
scheme `X` twice: once on the small affine Zariski site
(`DeRhamSheaf.hyperHdR`, THE de Rham cohomology of this development — its
sections carry the sheaf-condition content), and once from the transport of
the same de Rham complex to the sheaves on the underlying topological space
along the dense-subsite equivalence (`DeRhamSheaf.hyperHdRSpace`, the
presentation on which the junction's continuous map `π` acts).  The
group-level agreement of the two presentations was recorded there as the
named documentation `Prop` `DeRhamSheaf.HyperHdRSpaceAgreement` (P3 of the
statement-assembly plan), stated and deliberately deferred.

**This file proves that `Prop`.**  The equivalence
`DeRhamSpaceAgree.hyperHdRSpaceEquiv φ n : hyperHdR φ n ≃+ hyperHdRSpace φ n`
is constructed for every degree, and
`DeRhamSpaceAgree.hyperHdRSpaceAgreement φ` is its packaging as a proof of
the shipped `Prop` (which stays where it is stated, in
`HodgePilot.DeRhamSheaf`; its docstring there — "never proved" — predates
this module).

## Scope discipline

This is **transport of one and the same sheaf-theoretic object along an
equivalence of sheaf categories** (cohomology along a dense subsite, SGA 4
III; Stacks Project, comparison-of-sites lemmas).  It involves no analytic
object, no Betti carrier, and no relation between distinct cohomology
theories: both sides are the *algebraic* de Rham hypercohomology of the same
scheme, presented on two sites with the same sheaves.  Nothing here is, or
implies, any Betti–de Rham statement, any analytic–algebraic statement, or
any Hodge-theoretic statement; the named `Prop`s P1/P2/P4/P5 of the
statement-assembly plan are untouched by this file.

## Main results

* `DeRhamSpaceAgree.mapDerivedCategory_isEquivalence` /
  `mapDerivedCategoryFullyFaithful` — an equivalence of abelian categories
  induces an equivalence (in particular a fully faithful functor) on derived
  categories, via the localizer-morphism machinery
  (`LocalizerMorphism.isLocalizedEquivalence_of_unit_of_unit`: the unit and
  counit of the induced equivalence on cochain complexes are isomorphisms,
  hence quasi-isomorphisms);
* `DeRhamSpaceAgree.hyperHEquiv` — hypercohomology transports additively
  along an equivalence of abelian categories:
  `ℍ^n(Z, K) ≃+ ℍ^n(e Z, e K)`;
* `DeRhamSpaceAgree.mapExtendIso` / `mapReindexZIso` — an additive functor
  commutes with `HomologicalComplex.extend` (in particular with the
  ℕ-to-ℤ reindexing `Hyper.reindexZ`), degreewise;
* `DeRhamSpaceAgree.zConstSheafSpaceIso` — the constant sheaf at `ULift ℤ`
  transports to the constant sheaf along the dense-subsite equivalence
  (`Functor.IsDenseSubsite.sheafEquivSheafificationCompatibility` applied to
  the constant presheaf);
* `DeRhamSpaceAgree.hyperHdRSpaceEquiv` — the agreement
  `hyperHdR φ n ≃+ hyperHdRSpace φ n`, assembled from the three items above;
* `DeRhamSpaceAgree.hyperHdRSpaceAgreement` — **the proof of the shipped
  `Prop` `DeRhamSheaf.HyperHdRSpaceAgreement φ`** (P3 retired: from named
  `Prop` to theorem).

## Method

`Hyper.hyperH Z K n` is the group of maps `Z[0] ⟶ K[n]` in the derived
category.  An equivalence `e` of abelian categories induces
`e.functor.mapDerivedCategory` (Mathlib, exact functors), which is an
equivalence of derived categories: the localizer morphism of
`e.functor.mapHomologicalComplex` is a localized equivalence because the
unit and counit of `e.mapHomologicalComplex` are isomorphisms, hence
quasi-isomorphisms.  Full faithfulness then transports the hom-groups, and
the compatibilities `mapDerivedCategorySingleFunctor` (single complexes),
`Functor.CommShift` (shifts) and `mapDerivedCategoryFactors` (`Q`-images)
match up the endpoints.  The remaining bookkeeping is that the transported
de Rham complex agrees with the space-side complex of `DeRhamSheaf`
(`mapReindexZIso`: transport commutes with `reindexZ`) and that the constant
sheaf transports to the constant sheaf (`zConstSheafSpaceIso`, by the
sheafification compatibility of the dense-subsite equivalence — no terminal
object of the affine site is used).

## Claim discipline

All isomorphisms constructed here are additive-group equivalences between
two *presentations of the same object*; calling either side "the" de Rham
cohomology is a naming convention (the site-level object remains primary,
per the policy of `HodgePilot.DeRhamSheaf` and `HodgePilot.HodgePredicate`).
No comparison with any other cohomology theory is stated, implied, or
approached; nothing here bears on the classical analytic comparison
statements, which remain the named unproved `Prop`s P1/P2/P5.  Nothing here
makes the Hodge conjecture statable.

## Credits

Derived categories, `Ext`, the exact-functor functoriality
(`Functor.mapDerivedCategory` and its compatibilities) and the
localizer-morphism machinery are Joël Riou's; the small affine Zariski site,
its dense-subsite instances and `sheafEquiv` are Andrew Yang's; the
sheafification compatibility of dense subsites
(`sheafEquivSheafificationCompatibility`) is from Mathlib's site machinery.
Hypercohomology and the reindexing are `HodgePilot.Hyper`.
-/

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 1000000

noncomputable section

open CategoryTheory CategoryTheory.Limits

universe w1 w2 v1 v2 u1 u2 v u

namespace HodgePilot

namespace DeRhamSpaceAgree

/-! ## 1. Additive hom-group equivalences from isomorphisms

Two small generic helpers, stated at plain hom-groups of a preadditive
category so that every later use is a definitional instance (retyping
discipline: the derived-category isomorphisms below are re-stated at plain
objects before they are consumed). -/

section HomAddEquiv

variable {C : Type u1} [Category.{v1} C] [Preadditive C]

/-- Conjugation of hom-groups by isomorphisms of the two endpoints, as an
additive equivalence: `f ↦ iX.inv ≫ f ≫ iY.hom`. -/
def homAddEquivOfIsos {X X' Y Y' : C} (iX : X ≅ X') (iY : Y ≅ Y') :
    (X ⟶ Y) ≃+ (X' ⟶ Y') :=
  AddEquiv.mk' (iX.homCongr iY)
    (fun f g => by
      simp only [Iso.homCongr_apply, Preadditive.add_comp, Preadditive.comp_add])

variable {D : Type u2} [Category.{v2} D] [Preadditive D]

/-- Transport of hom-groups along a fully faithful additive functor, followed
by conjugation by isomorphisms: `f ↦ iX.inv ≫ G.map f ≫ iY.hom`.  An additive
equivalence. -/
def homAddEquivOfFullyFaithful {G : C ⥤ D} (hG : G.FullyFaithful) [G.Additive]
    {X Y : C} {X' Y' : D} (iX : G.obj X ≅ X') (iY : G.obj Y ≅ Y') :
    (X ⟶ Y) ≃+ (X' ⟶ Y') :=
  AddEquiv.mk' (hG.homEquiv.trans (iX.homCongr iY))
    (fun f g => by
      simp only [Equiv.trans_apply, Functor.FullyFaithful.homEquiv_apply,
        Iso.homCongr_apply, Functor.map_add, Preadditive.add_comp,
        Preadditive.comp_add])

end HomAddEquiv

/-! ## 2. An equivalence of abelian categories induces an equivalence of
derived categories -/

section Transport

variable {C1 : Type u1} [Category.{v1} C1] [Abelian C1] [HasDerivedCategory.{w1} C1]
variable {C2 : Type u2} [Category.{v2} C2] [Abelian C2] [HasDerivedCategory.{w2} C2]
variable (e : C1 ≌ C2) [e.functor.Additive]

omit [HasDerivedCategory.{w1} C1] [HasDerivedCategory.{w2} C2] in
/-- The localizer morphism (with respect to quasi-isomorphisms) of the
prolongation of an equivalence of abelian categories to cochain complexes is
a localized equivalence: the unit and the counit of the induced equivalence
of complex categories are isomorphisms, hence quasi-isomorphisms. -/
theorem locMorphism_isLocalizedEquivalence :
    (e.functor.mapHomologicalComplexUpToQuasiIsoLocalizerMorphism
      (ComplexShape.up ℤ)).IsLocalizedEquivalence := by
  haveI : PreservesFiniteLimits e.functor :=
    PreservesLimitsOfSize.preservesFiniteLimits.{0, 0} _
  haveI : PreservesFiniteColimits e.functor :=
    PreservesColimitsOfSize.preservesFiniteColimits.{0, 0} _
  haveI : e.symm.inverse.Additive := inferInstanceAs e.functor.Additive
  haveI : e.inverse.Additive := e.symm.toAdjunction.left_adjoint_additive
  haveI : PreservesFiniteLimits e.inverse :=
    PreservesLimitsOfSize.preservesFiniteLimits.{0, 0} _
  haveI : PreservesFiniteColimits e.inverse :=
    PreservesColimitsOfSize.preservesFiniteColimits.{0, 0} _
  exact LocalizerMorphism.isLocalizedEquivalence_of_unit_of_unit
    (e.functor.mapHomologicalComplexUpToQuasiIsoLocalizerMorphism (ComplexShape.up ℤ))
    (e.inverse.mapHomologicalComplexUpToQuasiIsoLocalizerMorphism (ComplexShape.up ℤ))
    (e.mapHomologicalComplex (ComplexShape.up ℤ)).unitIso.hom
    (e.mapHomologicalComplex (ComplexShape.up ℤ)).counitIso.inv
    (fun K => by
      rw [HomologicalComplex.mem_quasiIso_iff]
      infer_instance)
    (fun K => by
      rw [HomologicalComplex.mem_quasiIso_iff]
      infer_instance)

/-- The functor induced on derived categories by an equivalence of abelian
categories is an equivalence of categories. -/
theorem mapDerivedCategory_isEquivalence
    [PreservesFiniteLimits e.functor] [PreservesFiniteColimits e.functor] :
    e.functor.mapDerivedCategory.IsEquivalence := by
  haveI := locMorphism_isLocalizedEquivalence e
  haveI : CatCommSq
      ((e.functor.mapHomologicalComplexUpToQuasiIsoLocalizerMorphism
        (ComplexShape.up ℤ)).functor)
      DerivedCategory.Q DerivedCategory.Q e.functor.mapDerivedCategory :=
    ⟨e.functor.mapDerivedCategoryFactors.symm⟩
  exact (e.functor.mapHomologicalComplexUpToQuasiIsoLocalizerMorphism
    (ComplexShape.up ℤ)).isEquivalence DerivedCategory.Q DerivedCategory.Q
    e.functor.mapDerivedCategory

/-- Fully faithful structure on the functor induced on derived categories by
an equivalence of abelian categories. -/
def mapDerivedCategoryFullyFaithful
    [PreservesFiniteLimits e.functor] [PreservesFiniteColimits e.functor] :
    e.functor.mapDerivedCategory.FullyFaithful := by
  haveI := mapDerivedCategory_isEquivalence e
  exact Functor.FullyFaithful.ofFullyFaithful _

/-- `Functor.mapDerivedCategorySingleFunctor`, retyped at plain objects
(retyping discipline: consumers need the endpoints in `obj`-applied form). -/
def mapDCSingleObjIso
    [PreservesFiniteLimits e.functor] [PreservesFiniteColimits e.functor]
    (Z : C1) :
    e.functor.mapDerivedCategory.obj ((DerivedCategory.singleFunctor C1 0).obj Z) ≅
      (DerivedCategory.singleFunctor C2 0).obj (e.functor.obj Z) :=
  (e.functor.mapDerivedCategorySingleFunctor 0).app Z

/-- Compatibility of `mapDerivedCategory` with shifts of `Q`-images (the
`CommShift` structure composed with `mapDerivedCategoryFactors`), retyped at
plain objects. -/
def mapDCShiftQIso
    [PreservesFiniteLimits e.functor] [PreservesFiniteColimits e.functor]
    (K : CochainComplex C1 ℤ) (n : ℤ) :
    e.functor.mapDerivedCategory.obj
        ((shiftFunctor (DerivedCategory C1) n).obj (DerivedCategory.Q.obj K)) ≅
      (shiftFunctor (DerivedCategory C2) n).obj
        (DerivedCategory.Q.obj
          ((e.functor.mapHomologicalComplex (ComplexShape.up ℤ)).obj K)) :=
  (e.functor.mapDerivedCategory.commShiftIso n).app (DerivedCategory.Q.obj K) ≪≫
    (shiftFunctor (DerivedCategory C2) n).mapIso
      (e.functor.mapDerivedCategoryFactors.app K)

/-- **Hypercohomology transports along an equivalence of abelian
categories**, additively: `ℍ^n(Z, K) ≃+ ℍ^n(e Z, e K)`, where the complex is
moved by the prolongation `e.functor.mapHomologicalComplex`.  Both sides are
hom-groups in the respective derived categories; the equivalence is
`f ↦ (single-compatibility)⁻¹ ≫ (mapDerivedCategory).map f ≫
(shift/Q-compatibility)`. -/
def hyperHEquiv
    [PreservesFiniteLimits e.functor] [PreservesFiniteColimits e.functor]
    (Z : C1) (K : CochainComplex C1 ℤ) (n : ℤ) :
    Hyper.hyperH Z K n ≃+
      Hyper.hyperH (e.functor.obj Z)
        ((e.functor.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) n :=
  homAddEquivOfFullyFaithful (mapDerivedCategoryFullyFaithful e)
    (mapDCSingleObjIso e Z) (mapDCShiftQIso e K n)

end Transport

/-! ## 3. Conjugating hypercohomology by isomorphisms of the arguments -/

section Congr

variable {C : Type u1} [Category.{v1} C] [Abelian C] [HasDerivedCategory.{w1} C]

/-- Hypercohomology only depends on the "unit" object and on the complex up
to isomorphism: conjugation by isomorphisms of the two arguments, as an
additive equivalence. -/
def hyperHCongr {Z Z' : C} {K L : CochainComplex C ℤ} (iZ : Z ≅ Z') (iK : K ≅ L)
    (n : ℤ) : Hyper.hyperH Z K n ≃+ Hyper.hyperH Z' L n :=
  homAddEquivOfIsos ((DerivedCategory.singleFunctor C 0).mapIso iZ)
    ((shiftFunctor (DerivedCategory C) n).mapIso (DerivedCategory.Q.mapIso iK))

end Congr

/-! ## 4. Additive functors commute with `extend` (hence with `reindexZ`) -/

section MapExtend

variable {C : Type u1} [Category.{v1} C] [Preadditive C] [HasZeroObject C]
  {D : Type u2} [Category.{v2} D] [Preadditive D] [HasZeroObject D]
  {ι ι' : Type*} {c : ComplexShape ι} {c' : ComplexShape ι'}

/-- Componentwise comparison for `mapExtendIso`: on `some`-degrees both sides
are `F.obj (K.X i)` on the nose; on `none`-degrees both sides are zero
objects. -/
def mapExtendXIso (F : C ⥤ D) [F.Additive] (K : HomologicalComplex C c) :
    ∀ o : Option ι,
      F.obj (HomologicalComplex.extend.X K o) ≅
        HomologicalComplex.extend.X ((F.mapHomologicalComplex c).obj K) o
  | some _ => Iso.refl _
  | none =>
      (F.map_isZero (HomologicalComplex.extend.isZero_X K rfl)).iso
        (HomologicalComplex.extend.isZero_X _ rfl)

/-- The comparison isomorphisms of `mapExtendXIso` commute with the
differentials of the extended complexes. -/
lemma mapExtendXIso_d (F : C ⥤ D) [F.Additive] (K : HomologicalComplex C c)
    (o₁ o₂ : Option ι) :
    (mapExtendXIso F K o₁).hom ≫
        HomologicalComplex.extend.d ((F.mapHomologicalComplex c).obj K) o₁ o₂ =
      F.map (HomologicalComplex.extend.d K o₁ o₂) ≫ (mapExtendXIso F K o₂).hom := by
  match o₁, o₂ with
  | none, o₂ =>
      rw [HomologicalComplex.extend.d_none_eq_zero _ _ _ rfl,
        HomologicalComplex.extend.d_none_eq_zero _ _ _ rfl, Limits.comp_zero,
        Functor.map_zero, Limits.zero_comp]
  | some a, none =>
      rw [HomologicalComplex.extend.d_none_eq_zero' _ _ _ rfl,
        HomologicalComplex.extend.d_none_eq_zero' _ _ _ rfl, Limits.comp_zero,
        Functor.map_zero, Limits.zero_comp]
  | some a, some b =>
      show (mapExtendXIso F K (some a)).hom ≫
          ((F.mapHomologicalComplex c).obj K).d a b =
        F.map (K.d a b) ≫ (mapExtendXIso F K (some b)).hom
      simp only [mapExtendXIso]
      exact (Category.id_comp _).trans (Category.comp_id _).symm

/-- **An additive functor commutes with `HomologicalComplex.extend`** along
any embedding of complex shapes, degreewise on the nose. -/
def mapExtendIso (F : C ⥤ D) [F.Additive] (K : HomologicalComplex C c)
    (em : c.Embedding c') :
    (F.mapHomologicalComplex c').obj (K.extend em) ≅
      ((F.mapHomologicalComplex c).obj K).extend em :=
  HomologicalComplex.Hom.isoOfComponents (fun i' => mapExtendXIso F K (em.r i'))
    (fun i' j' _ => mapExtendXIso_d F K (em.r i') (em.r j'))

end MapExtend

section ReindexZ

variable {C : Type u1} [Category.{v1} C] [Preadditive C] [HasZeroObject C]
  {D : Type u2} [Category.{v2} D] [Preadditive D] [HasZeroObject D]

/-- An additive functor commutes with the ℕ-to-ℤ reindexing `Hyper.reindexZ`
(the `extend` along `ComplexShape.embeddingUpIntGE 0`). -/
def mapReindexZIso (F : C ⥤ D) [F.Additive] (K : CochainComplex C ℕ) :
    (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj (Hyper.reindexZ K) ≅
      Hyper.reindexZ ((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj K) :=
  mapExtendIso F K (ComplexShape.embeddingUpIntGE 0)

end ReindexZ

/-! ## 5. The constant sheaf along the dense-subsite equivalence -/

section ZConst

open AlgebraicGeometry

variable (X : Scheme.{u})

/-- The dense-subsite equivalence of `HodgePilot.DeRhamSheaf`, retyped so
that its target is spelled `Sheaf (Opens.grothendieckTopology X)` (retyping
discipline: instance search does not unfold the `TopCat.Sheaf` definition,
so downstream abelian/derived-category instances need this spelling). -/
def siteToSpaceEquiv :
    Sheaf (Scheme.AffineZariskiSite.grothendieckTopology X) AddCommGrpCat.{u} ≌
      Sheaf (Opens.grothendieckTopology (X : TopCat)) AddCommGrpCat.{u} :=
  Scheme.AffineZariskiSite.sheafEquiv (X := X) (A := AddCommGrpCat.{u})

noncomputable instance siteToSpaceEquiv_functor_additive :
    (siteToSpaceEquiv X).functor.Additive :=
  inferInstanceAs (Scheme.AffineZariskiSite.sheafEquiv (X := X)
    (A := AddCommGrpCat.{u})).functor.Additive

/-- **The constant sheaf transports to the constant sheaf** along the
dense-subsite equivalence: the sheafification compatibility of the
equivalence (`sheafEquivSheafificationCompatibility`) applied to the constant
presheaf, using that the constant presheaf on the space restricts to the
constant presheaf on the affine site (`constCompWhiskeringLeftIso`).  No
terminal object of the affine site is used (a general scheme has none). -/
def zConstSheafSpaceIso :
    (siteToSpaceEquiv X).functor.obj
        (Hyper.zConstSheaf (Scheme.AffineZariskiSite.grothendieckTopology X)) ≅
      Hyper.zConstSheaf (Opens.grothendieckTopology (X : TopCat)) :=
  (siteToSpaceEquiv X).functor.mapIso
    ((presheafToSheaf (Scheme.AffineZariskiSite.grothendieckTopology X)
        AddCommGrpCat.{u}).mapIso
      ((Functor.constCompWhiskeringLeftIso (C := AddCommGrpCat.{u})
        (X.AffineZariskiSiteᵒᵖ)
        ((Scheme.AffineZariskiSite.toOpensFunctor X).op)).app
          (AddCommGrpCat.of (ULift.{u} ℤ))).symm ≪≫
      (Functor.IsDenseSubsite.sheafEquivSheafificationCompatibility
        (Scheme.AffineZariskiSite.grothendieckTopology X)
        (Opens.grothendieckTopology (X : TopCat))
        (Scheme.AffineZariskiSite.toOpensFunctor X) AddCommGrpCat.{u}).app
        ((Functor.const _).obj (AddCommGrpCat.of (ULift.{u} ℤ)))) ≪≫
  (siteToSpaceEquiv X).counitIso.app _

end ZConst

/-! ## 6. The agreement -/

section Main

open AlgebraicGeometry

variable {R : Type v} [CommRing R] {X : Scheme.{u}} (φ : R →+* Γ(X, ⊤))

/-- **The site-level and space-level de Rham hypercohomologies agree**:
for every degree `n`, an additive equivalence
`ℍ^n_dR(X) ≃+ ℍ^n_dR-space(X)` between the hypercohomology of the de Rham
complex on the small affine Zariski site and the hypercohomology of its
transport to the underlying space.  Assembled from `hyperHEquiv` (transport
along the dense-subsite equivalence), `zConstSheafSpaceIso` (the constant
sheaf transports to the constant sheaf) and `mapReindexZIso` (transport
commutes with the ℕ-to-ℤ reindexing).

Both sides present the same algebraic object; this is site bookkeeping, not
a comparison with any other cohomology theory. -/
def hyperHdRSpaceEquiv (n : ℤ) :
    DeRhamSheaf.hyperHdR φ n ≃+ DeRhamSheaf.hyperHdRSpace φ n :=
  letI := HasDerivedCategory.standard
    (Sheaf (Scheme.AffineZariskiSite.grothendieckTopology X) AddCommGrpCat.{u})
  letI := HasDerivedCategory.standard
    (Sheaf (Opens.grothendieckTopology (X : TopCat)) AddCommGrpCat.{u})
  haveI : PreservesFiniteLimits (siteToSpaceEquiv X).functor :=
    PreservesLimitsOfSize.preservesFiniteLimits.{0, 0} _
  haveI : PreservesFiniteColimits (siteToSpaceEquiv X).functor :=
    PreservesColimitsOfSize.preservesFiniteColimits.{0, 0} _
  ((hyperHEquiv (siteToSpaceEquiv X)
      (Hyper.zConstSheaf (Scheme.AffineZariskiSite.grothendieckTopology X))
      (DeRhamSheaf.deRhamSheafComplex φ) n).trans
    (hyperHCongr (zConstSheafSpaceIso X)
      (mapReindexZIso (siteToSpaceEquiv X).functor
        (DeRhamSheaf.deRhamSheafComplexN φ)) n))

/-- **P3 retired: the shipped named `Prop`
`DeRhamSheaf.HyperHdRSpaceAgreement` holds.**  (The `Prop` remains stated in
`HodgePilot.DeRhamSheaf`, where its docstring — written before this module —
records it as deferred; this theorem is its proof.) -/
theorem hyperHdRSpaceAgreement : DeRhamSheaf.HyperHdRSpaceAgreement φ :=
  fun n => ⟨hyperHdRSpaceEquiv φ n⟩

end Main

end DeRhamSpaceAgree

end HodgePilot

end
