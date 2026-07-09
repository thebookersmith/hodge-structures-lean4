import Mathlib.AlgebraicGeometry.Sites.SmallAffineZariski
import Mathlib.CategoryTheory.Limits.Shapes.ZeroMorphisms
import Mathlib.Data.Complex.Basic
import HodgePilot.DeRham

/-! # The de Rham presheaf on the small affine Zariski site of a scheme

For a scheme `X` and a ring hom `φ : R →+* Γ(X, ⊤)` (e.g. the structure ring
hom of a scheme over `Spec R`, see `structureRingHom`), this file constructs,
in each degree `p`, the presheaf on the small affine Zariski site
`X.AffineZariskiSite` (and on all of `X.Opens`) sending an open `U` to the
degree-`p` term `DR R Γ(X, U) p` of the algebraic de Rham complex of the
section ring (`HodgePilot.DeRham`), with restriction maps given by
`DeRham.map` along the ring-theoretic restriction of sections, together with
the exterior differential as a morphism of presheaves, and the assembly as a
cochain complex of presheaves (and, alternatively, as a presheaf of cochain
complexes — both assemblies are provided, related by definitional-equality
lemmas on components).

## Main definitions

* `HodgePilot.DeRhamPresheaf.Sec φ U` — the section ring `Γ(X, U)` as a type
  synonym carrying the `R`-algebra structure induced by `φ` and restriction;
* `HodgePilot.DeRhamPresheaf.res φ h : Sec φ V →ₐ[R] Sec φ U` — restriction
  of sections along `U ≤ V` as an `R`-algebra map (functor laws `res_id`,
  `res_comp`);
* `HodgePilot.DeRhamPresheaf.presheafOpens φ p : (X.Opens)ᵒᵖ ⥤ ModuleCat R`
  and `HodgePilot.DeRhamPresheaf.presheafSite φ p :
  (X.AffineZariskiSite)ᵒᵖ ⥤ ModuleCat R` — the degree-`p` de Rham presheaves,
  `U ↦ DR R (Sec φ U) p`;
* `HodgePilot.DeRhamPresheaf.dOpens`/`dSite` — the exterior differential as a
  morphism of presheaves, with `d ≫ d = 0`;
* `HodgePilot.DeRhamPresheaf.complexOpens φ`/`complexSite φ` — the de Rham
  complex of presheaves, a `CochainComplex` in the presheaf category;
* `HodgePilot.DeRhamPresheaf.complexFunctorOpens φ`/`complexFunctorSite φ` —
  the alternative assembly as a functor into `CochainComplex (ModuleCat R) ℕ`
  (degreewise agreement with the first assembly is definitional:
  `complexFunctorOpens_obj_X`, `complexFunctorOpens_map_f`,
  `complexFunctorOpens_obj_d`);
* `HodgePilot.DeRhamPresheaf.isLocalization_away`/`isLocalization_away_site`
  — for an affine open `U` and `f : Γ(X, U)`, the restriction map of the
  presheaf towards the basic open `D(f)` has as target a localization of
  `Sec φ U` away from `f` (interface for a localization theorem for `DR`);
* `HodgePilot.DeRhamPresheaf.structureRingHom`, `cRingHom`, `presheafSiteC`,
  `complexSiteC` — the ring hom `R →+* Γ(X, ⊤)` of a morphism `X ⟶ Spec R`,
  and the complex-valued (`R = ℂ`) de Rham presheaf and complex of a scheme
  over `Spec ℂ`.

## Design

The presheaves are built on `X.Opens` first and restricted to the site along
`Scheme.AffineZariskiSite.toOpensFunctor`, so both carriers are available
downstream. The `R`-algebra structure on sections is carried by the type
synonym `Sec φ U` (the instance is keyed on `φ`, so no instance clashes with
Mathlib are possible); the algebra map of an arrow of the site is
definitionally the map of the structure presheaf
(`res_apply`, `presheafSite_map`). Both assembly shapes of the brief were
elaboration-tested; both were friction-free, so both ship.

## Claim discipline

This file provides the de Rham PRESHEAF on the small affine Zariski site of a
scheme, with ring-theoretic restriction maps. The sheaf condition is NOT
proven and NOT claimed; no cohomology of the presheaf, no filtration, no
Hodge-theoretic content, no comparison with any other cohomology theory is
formalized or claimed at this stage.

## Credits

The small affine Zariski site, its `sheafEquiv`, and the
`algebra_section_section_basicOpen` localization interface are by Andrew Yang
(`Mathlib/AlgebraicGeometry/Sites/SmallAffineZariski.lean`); the affine de
Rham theory is `HodgePilot/DeRham.lean`, built on the Kähler-differential
presentation of A. Cavalleri and A. Yang and the homological framework of
J. Riou.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite

namespace HodgePilot

namespace DeRhamPresheaf

universe v u

variable {R : Type v} [CommRing R] {X : Scheme.{u}} (φ : R →+* Γ(X, ⊤))

/-- The ring of sections `Γ(X, U)`, as a type synonym carrying the `R`-algebra
structure induced by `φ : R →+* Γ(X, ⊤)` and restriction from `⊤` to `U`. -/
def Sec (_φ : R →+* Γ(X, ⊤)) (U : X.Opens) : Type u := Γ(X, U)

instance instCommRingSec (U : X.Opens) : CommRing (Sec φ U) :=
  inferInstanceAs (CommRing Γ(X, U))

instance instAlgebraSec (U : X.Opens) : Algebra R (Sec φ U) :=
  ((X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op).hom.comp φ).toAlgebra

theorem algebraMap_sec (U : X.Opens) (r : R) :
    algebraMap R (Sec φ U) r = X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op (φ r) := rfl

/-- Restriction of sections along `U ≤ V`, as an `R`-algebra map. -/
def res {U V : X.Opens} (h : U ≤ V) : Sec φ V →ₐ[R] Sec φ U where
  toRingHom := (X.presheaf.map (homOfLE h).op).hom
  commutes' r := by
    have key : X.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op ≫
        X.presheaf.map (homOfLE h).op =
        X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op := by
      rw [← Functor.map_comp, ← op_comp, homOfLE_comp]
    exact congrArg (fun g => g.hom (φ r)) key

theorem res_toRingHom {U V : X.Opens} (h : U ≤ V) :
    (res φ h).toRingHom = (X.presheaf.map (homOfLE h).op).hom := rfl

theorem res_apply {U V : X.Opens} (h : U ≤ V) (x : Sec φ V) :
    res φ h x = X.presheaf.map (homOfLE h).op x := rfl

theorem res_id {U : X.Opens} (h : U ≤ U) : res φ h = AlgHom.id R (Sec φ U) := by
  ext x
  have key : X.presheaf.map (homOfLE h).op = 𝟙 Γ(X, U) := by
    rw [show homOfLE h = 𝟙 U from rfl, op_id, X.presheaf.map_id]
  exact congrArg (fun g => g.hom x) key

theorem res_comp {U V W : X.Opens} (hUV : U ≤ V) (hVW : V ≤ W) (hUW : U ≤ W) :
    (res φ hUV).comp (res φ hVW) = res φ hUW := by
  ext x
  show X.presheaf.map (homOfLE hUV).op (X.presheaf.map (homOfLE hVW).op x) =
    X.presheaf.map (homOfLE hUW).op x
  rw [← CommRingCat.comp_apply, ← Functor.map_comp, ← op_comp, homOfLE_comp]

/-- The degree-`p` de Rham presheaf on all opens of `X`:
`U ↦ DR R Γ(X, U) p`, with restriction maps `DeRham.map` along `res`. -/
def presheafOpens (p : ℕ) : (X.Opens)ᵒᵖ ⥤ ModuleCat.{u} R where
  obj U := ModuleCat.of R (DeRham.DR R (Sec φ U.unop) p)
  map {U V} i := ModuleCat.ofHom (DeRham.map (res φ i.unop.le) p)
  map_id U := by
    rw [res_id, DeRham.map_id, ModuleCat.ofHom_id]
  map_comp {U V W} i j := by
    rw [← res_comp φ j.unop.le i.unop.le (i ≫ j).unop.le, DeRham.map_comp,
      ModuleCat.ofHom_comp]

@[simp] theorem presheafOpens_obj (p : ℕ) (U : (X.Opens)ᵒᵖ) :
    (presheafOpens φ p).obj U = ModuleCat.of R (DeRham.DR R (Sec φ U.unop) p) := rfl

@[simp] theorem presheafOpens_map (p : ℕ) {U V : (X.Opens)ᵒᵖ} (i : U ⟶ V) :
    (presheafOpens φ p).map i = ModuleCat.ofHom (DeRham.map (res φ i.unop.le) p) := rfl

theorem presheafOpens_map_homOfLE (p : ℕ) {U V : X.Opens} (h : U ≤ V) :
    (presheafOpens φ p).map (homOfLE h).op =
      ModuleCat.ofHom (DeRham.map (res φ h) p) := rfl

/-- The exterior differential as a morphism of de Rham presheaves on opens. -/
def dOpens (p : ℕ) : presheafOpens φ p ⟶ presheafOpens φ (p + 1) where
  app U := ModuleCat.ofHom (DeRham.d R (Sec φ U.unop) p)
  naturality {U V} i := by
    show ModuleCat.ofHom (DeRham.map (res φ i.unop.le) p) ≫
        ModuleCat.ofHom (DeRham.d R (Sec φ V.unop) p) =
      ModuleCat.ofHom (DeRham.d R (Sec φ U.unop) p) ≫
        ModuleCat.ofHom (DeRham.map (res φ i.unop.le) (p + 1))
    rw [← ModuleCat.ofHom_comp, ← ModuleCat.ofHom_comp, DeRham.d_comp_map]

@[simp] theorem dOpens_app (p : ℕ) (U : (X.Opens)ᵒᵖ) :
    (dOpens φ p).app U = ModuleCat.ofHom (DeRham.d R (Sec φ U.unop) p) := rfl

theorem dOpens_comp_dOpens (p : ℕ) : dOpens φ p ≫ dOpens φ (p + 1) = 0 := by
  ext U x
  exact DFunLike.congr_fun (DeRham.d_comp_d R (Sec φ U.unop) p) x

/-- The de Rham complex of presheaves on the opens of `X`, a cochain complex
in the presheaf category. -/
def complexOpens : CochainComplex ((X.Opens)ᵒᵖ ⥤ ModuleCat.{u} R) ℕ :=
  CochainComplex.of (fun p => presheafOpens φ p) (fun p => dOpens φ p)
    (fun p => dOpens_comp_dOpens φ p)

@[simp] theorem complexOpens_X (p : ℕ) : (complexOpens φ).X p = presheafOpens φ p := rfl

@[simp] theorem complexOpens_d (p : ℕ) :
    (complexOpens φ).d p (p + 1) = dOpens φ p :=
  CochainComplex.of_d (fun q => presheafOpens φ q) (fun q => dOpens φ q) p

/-- **The de Rham presheaf on the small affine Zariski site** in degree `p`:
the restriction of `presheafOpens` along the inclusion of the site into the
opens of `X`. On an affine open `U` its value is `DR R Γ(X, U) p`, and its
restriction maps are `DeRham.map` along the ring-theoretic restriction of
sections (`presheafSite_map`). No sheaf condition is claimed. -/
def presheafSite (p : ℕ) : (X.AffineZariskiSite)ᵒᵖ ⥤ ModuleCat.{u} R :=
  (Scheme.AffineZariskiSite.toOpensFunctor X).op ⋙ presheafOpens φ p

@[simp] theorem presheafSite_obj (p : ℕ) (U : X.AffineZariskiSite) :
    (presheafSite φ p).obj (op U) = ModuleCat.of R (DeRham.DR R (Sec φ U.toOpens) p) := rfl

theorem presheafSite_map (p : ℕ) {U V : X.AffineZariskiSite} (g : V ⟶ U)
    (h : V.toOpens ≤ U.toOpens) :
    (presheafSite φ p).map g.op = ModuleCat.ofHom (DeRham.map (res φ h) p) := rfl

theorem presheafSite_map_basicOpen (p : ℕ) (U : X.AffineZariskiSite)
    (f : Γ(X, U.toOpens)) :
    (presheafSite φ p).map (homOfLE (U.basicOpen_le f)).op =
      ModuleCat.ofHom (DeRham.map (res φ (X.basicOpen_le f)) p) := rfl

/-- The exterior differential of the site-level de Rham presheaves. -/
def dSite (p : ℕ) : presheafSite φ p ⟶ presheafSite φ (p + 1) :=
  Functor.whiskerLeft (Scheme.AffineZariskiSite.toOpensFunctor X).op (dOpens φ p)

@[simp] theorem dSite_app (p : ℕ) (U : X.AffineZariskiSite) :
    (dSite φ p).app (op U) = ModuleCat.ofHom (DeRham.d R (Sec φ U.toOpens) p) := rfl

theorem dSite_comp_dSite (p : ℕ) : dSite φ p ≫ dSite φ (p + 1) = 0 := by
  ext U x
  exact DFunLike.congr_fun (DeRham.d_comp_d R (Sec φ U.unop.toOpens) p) x

/-- **The de Rham complex of presheaves on the small affine Zariski site**,
a cochain complex in the presheaf category on `X.AffineZariskiSite`. -/
def complexSite : CochainComplex ((X.AffineZariskiSite)ᵒᵖ ⥤ ModuleCat.{u} R) ℕ :=
  CochainComplex.of (fun p => presheafSite φ p) (fun p => dSite φ p)
    (fun p => dSite_comp_dSite φ p)

@[simp] theorem complexSite_X (p : ℕ) : (complexSite φ).X p = presheafSite φ p := rfl

@[simp] theorem complexSite_d (p : ℕ) :
    (complexSite φ).d p (p + 1) = dSite φ p :=
  CochainComplex.of_d (fun q => presheafSite φ q) (fun q => dSite φ q) p

/-- Alternative assembly: the de Rham presheaf of cochain complexes on the
opens of `X`, `U ↦ deRhamComplex R Γ(X, U)` with `deRhamMap` restrictions. -/
def complexFunctorOpens : (X.Opens)ᵒᵖ ⥤ CochainComplex (ModuleCat.{u} R) ℕ where
  obj U := deRhamComplex R (Sec φ U.unop)
  map {U V} i := deRhamMap (res φ i.unop.le)
  map_id U := by rw [res_id, deRhamMap_id]
  map_comp {U V W} i j := by
    rw [← res_comp φ j.unop.le i.unop.le (i ≫ j).unop.le, deRhamMap_comp]

@[simp] theorem complexFunctorOpens_obj (U : (X.Opens)ᵒᵖ) :
    (complexFunctorOpens φ).obj U = deRhamComplex R (Sec φ U.unop) := rfl

@[simp] theorem complexFunctorOpens_map {U V : (X.Opens)ᵒᵖ} (i : U ⟶ V) :
    (complexFunctorOpens φ).map i = deRhamMap (res φ i.unop.le) := rfl

theorem complexFunctorOpens_obj_X (U : (X.Opens)ᵒᵖ) (p : ℕ) :
    ((complexFunctorOpens φ).obj U).X p = (presheafOpens φ p).obj U := rfl

theorem complexFunctorOpens_map_f {U V : (X.Opens)ᵒᵖ} (i : U ⟶ V) (p : ℕ) :
    ((complexFunctorOpens φ).map i).f p = (presheafOpens φ p).map i := rfl

theorem complexFunctorOpens_obj_d (U : (X.Opens)ᵒᵖ) (p : ℕ) :
    ((complexFunctorOpens φ).obj U).d p (p + 1) = (dOpens φ p).app U :=
  deRhamComplex_d R (Sec φ U.unop) p

/-- Alternative assembly, site level: the de Rham presheaf of cochain
complexes on the small affine Zariski site. -/
def complexFunctorSite : (X.AffineZariskiSite)ᵒᵖ ⥤ CochainComplex (ModuleCat.{u} R) ℕ :=
  (Scheme.AffineZariskiSite.toOpensFunctor X).op ⋙ complexFunctorOpens φ

@[simp] theorem complexFunctorSite_obj (U : X.AffineZariskiSite) :
    (complexFunctorSite φ).obj (op U) = deRhamComplex R (Sec φ U.toOpens) := rfl

theorem complexFunctorSite_map {U V : X.AffineZariskiSite} (g : V ⟶ U)
    (h : V.toOpens ≤ U.toOpens) :
    (complexFunctorSite φ).map g.op = deRhamMap (res φ h) := rfl

/-- Restriction of sections as an algebra structure; interface for stating
that sections over a basic open are a localization. -/
@[reducible] def resAlgebra {U V : X.Opens} (h : U ≤ V) : Algebra (Sec φ V) (Sec φ U) :=
  (res φ h).toRingHom.toAlgebra

theorem resAlgebra_algebraMap {U V : X.Opens} (h : U ≤ V) :
    letI := resAlgebra φ h
    algebraMap (Sec φ V) (Sec φ U) = (res φ h).toRingHom := rfl

/-- For an affine open `U` and `f : Γ(X, U)`, the target of the de Rham
presheaf's restriction map towards `D(f)` is a localization of `Sec φ U`
away from `f`, with algebra structure the restriction map itself. This is the
shape a localization theorem for `DR` consumes. -/
theorem isLocalization_away {U : X.Opens} (hU : IsAffineOpen U) (f : Γ(X, U)) :
    @IsLocalization.Away (Sec φ U) _ f (Sec φ (X.basicOpen f)) _
      (resAlgebra φ (X.basicOpen_le f)) :=
  hU.isLocalization_basicOpen f

/-- Site-level form of `isLocalization_away`, for `U` in the small affine
Zariski site. -/
theorem isLocalization_away_site (U : X.AffineZariskiSite) (f : Γ(X, U.toOpens)) :
    @IsLocalization.Away (Sec φ U.toOpens) _ f (Sec φ (X.basicOpen f)) _
      (resAlgebra φ (X.basicOpen_le f)) :=
  U.2.isLocalization_basicOpen f

/-- The ring hom `S →+* Γ(X, ⊤)` induced by a morphism `X ⟶ Spec S`. -/
def structureRingHom {S : CommRingCat.{u}} {X : Scheme.{u}} (f : X ⟶ Spec S) :
    S →+* Γ(X, ⊤) :=
  ((Scheme.ΓSpecIso S).inv ≫ f.appTop).hom

/-- The structure ring hom of a scheme over `Spec ℂ`, with source literally `ℂ`. -/
def cRingHom {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of ℂ)) : ℂ →+* Γ(X, ⊤) :=
  structureRingHom f

/-- The complex-valued de Rham presheaf in degree `p` on the small affine
Zariski site of a scheme over `Spec ℂ`. -/
def presheafSiteC {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of ℂ)) (p : ℕ) :
    (X.AffineZariskiSite)ᵒᵖ ⥤ ModuleCat.{0} ℂ :=
  presheafSite (cRingHom f) p

/-- The complex-valued de Rham complex of presheaves on the small affine
Zariski site of a scheme over `Spec ℂ`. -/
def complexSiteC {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of ℂ)) :
    CochainComplex ((X.AffineZariskiSite)ᵒᵖ ⥤ ModuleCat.{0} ℂ) ℕ :=
  complexSite (cRingHom f)

end DeRhamPresheaf

end HodgePilot
