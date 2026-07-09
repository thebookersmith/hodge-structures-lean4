import HodgePilot.Betti
import HodgePilot.Hyper

/-!
# Pullback functoriality for sheaf cohomology and hypercohomology

For a continuous map `f : X ⟶ Y` of topological spaces, this file constructs
the **pullback maps** on sheaf cohomology and on hypercohomology of complexes
of abelian sheaves — the functoriality layer of the cohomology theories used
throughout this project (Chern-campaign stage CC-S1).

## Main definitions

* `pullbackAb f` — the pullback functor on abelian sheaves along `f`, together
  with its **registered instance pack**: `PreservesFiniteLimits`,
  `PreservesFiniteColimits`, `Additive` (exactness and additivity; these exist
  at this Mathlib pin but are synthesis-opaque, so they are derived here once,
  by the explicit `apply` route, and registered as instances).
* `pullbackConstantSheafIso f` — the identification
  `f⁻¹(constant sheaf) ≅ constant sheaf`, obtained by **uniqueness of left
  adjoints**: both sides are left adjoint to "sections over the top open"
  (no hand-rolled sheafification comparison).
* `pullbackH f F n : H^n(Y, F) →+ H^n(X, f⁻¹F)` — the pullback on Riou's sheaf
  cohomology `Sheaf.H` (Ext from the constant `ℤ`-sheaf), induced by
  `Functor.mapExtAddHom` for the exact functor `pullbackAb f`, with
  `pullbackH_naturality` in the sheaf argument.
* `bettiMap f n : bettiQ Y n →+ bettiQ X n` (and `bettiMapC`) — pullback on
  the sheaf-Betti cohomology of `HodgePilot.Betti`, compatible with the
  `ℚ → ℂ` coefficient change (`toComplexCoeffs_bettiMap`).  This retires the
  functoriality cut of the Betti module: the pullback maps are constructed.
* `schemeBettiMap` / `analyticBettiMap` — instantiations at the Zariski space
  of a morphism of schemes and at the analytic point-space of a morphism of
  affine complex algebras (`CPoints` comap).
* `hyperHPullback F Z K n : ℍ^n(Z, K) →+ ℍ^n(F(Z), F(K))` — the pullback on
  hypercohomology along **any** exact additive functor of abelian categories,
  via `Functor.mapDerivedCategory` and its `Q`-factorization, with naturality
  in the complex (`hyperHPullback_naturality`); instantiated on sheaves on
  spaces as `spaceHyperHPullback`.

## Scope and claim discipline

Everything here is a **constructed map**; no isomorphism between cohomologies
of different spaces is asserted anywhere, and no comparison theorem of any
kind is stated or implied.  The identity/composition laws for these pullback
maps in arbitrary degree (`bettiMap (𝟙 X) = id`, `bettiMap (f ≫ g) =
bettiMap f ∘ bettiMap g`) are **not proven in this file**: at this Mathlib
pin, `Ext.mapExactFunctor` has no recorded compatibility with natural
isomorphisms of functors nor with composition of functors, and those
compatibilities are exactly what the laws require.  The word *Betti* is, as
in `HodgePilot.Betti`, only a gloss for sheaf cohomology of the constant
sheaf; no relation to singular cohomology is asserted.
-/

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

universe u

noncomputable section

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 2000000

namespace HodgePilot.PullbackCohomology

open HodgePilot.Betti

/-! ## 1. The pullback functor on abelian sheaves and its instance pack -/

section InstancePack

variable {X Y : TopCat.{u}} (f : X ⟶ Y)

/-- The pullback functor on abelian sheaves along a continuous map
`f : X ⟶ Y`, as the chosen left adjoint of the pushforward along the
(representably flat, continuous) functor `Opens.map f` of sites. -/
def pullbackAb :
    Sheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{u} ⥤
      Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u} :=
  (Opens.map f).sheafPullback AddCommGrpCat.{u}
    (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)

-- Exactness half 1: finite limits.  The blanket instance exists at the pin
-- but is synthesis-opaque (`inferInstance` dies at whnf); the explicit
-- `apply` route below compiles at ordinary budget and *registers* the
-- instance, so that all downstream synthesis (e.g. `mapExtAddHom`) fires.
attribute [local instance] CategoryTheory.Limits.reflectsLimits_of_reflectsIsomorphisms in
instance instPreservesFiniteLimitsPullbackAb : PreservesFiniteLimits (pullbackAb f) := by
  unfold pullbackAb
  apply Functor.sheafPullbackConstruction.preservesFiniteLimits

/-- The pullback functor is a left adjoint (to the pushforward). -/
instance instIsLeftAdjointPullbackAb : (pullbackAb f).IsLeftAdjoint :=
  ((Opens.map f).sheafAdjunctionContinuous AddCommGrpCat.{u}
    (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)).isLeftAdjoint

/-- Exactness half 2: finite colimits (from being a left adjoint). -/
instance instPreservesFiniteColimitsPullbackAb :
    PreservesFiniteColimits (pullbackAb f) :=
  PreservesColimitsOfSize.preservesFiniteColimits.{0, 0} _

/-- The pushforward functor is additive (it is componentwise composition
with `(Opens.map f).op`). -/
instance instAdditivePushforwardAb :
    ((Opens.map f).sheafPushforwardContinuous AddCommGrpCat.{u}
      (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)).Additive where
  map_add := rfl

/-- The pullback functor is additive, as a left adjoint of an additive
functor. -/
instance instAdditivePullbackAb : (pullbackAb f).Additive :=
  ((Opens.map f).sheafAdjunctionContinuous AddCommGrpCat.{u}
    (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)).left_adjoint_additive

-- Receipt: with the instance pack registered, the `Ext`-pullback of
-- `Functor.mapExtAddHom` fires by ordinary instance synthesis.
example (F G : Sheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{u}) (n : ℕ) :
    Abelian.Ext F G n →+
      Abelian.Ext ((pullbackAb f).obj F) ((pullbackAb f).obj G) n :=
  (pullbackAb f).mapExtAddHom F G n

end InstancePack

/-! ## 2. Pullback of constant sheaves, by uniqueness of left adjoints -/

section ConstantSheaf

variable {X Y : TopCat.{u}} (f : X ⟶ Y)

/-- Evaluating the pushforward of an abelian sheaf at the top open of `Y` is
evaluating the sheaf itself at the top open of `X`: the preimage of `⊤` under
`f` is `⊤`, definitionally. -/
def pushforwardSectionsIso :
    (Opens.map f).sheafPushforwardContinuous AddCommGrpCat.{u}
        (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X) ⋙
      (sheafSections (Opens.grothendieckTopology Y) AddCommGrpCat.{u}).obj
        (op (⊤ : Opens Y)) ≅
    (sheafSections (Opens.grothendieckTopology X) AddCommGrpCat.{u}).obj
      (op (⊤ : Opens X)) :=
  Iso.refl _

/-- The pullback of a constant sheaf is the constant sheaf, **naturally in the
coefficient object**, by uniqueness of left adjoints: `constantSheaf ⋙
pullbackAb f` is left adjoint to `pushforward ⋙ Γ(Y, ⊤)` which *is*
`Γ(X, ⊤)`, and `constantSheaf` is left adjoint to `Γ(X, ⊤)`. -/
def pullbackConstantSheafIso :
    constantSheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{u} ⋙ pullbackAb f ≅
      constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u} :=
  Adjunction.leftAdjointUniq
    (((constantSheafAdj (Opens.grothendieckTopology Y) AddCommGrpCat.{u}
          (opensTopTerminal Y)).comp
        ((Opens.map f).sheafAdjunctionContinuous AddCommGrpCat.{u}
          (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X))).ofNatIsoRight
      (pushforwardSectionsIso f))
    (constantSheafAdj (Opens.grothendieckTopology X) AddCommGrpCat.{u}
      (opensTopTerminal X))

/-- The pullback identification of constant sheaves at a fixed coefficient
object `M`. -/
def pullbackConstIso (M : AddCommGrpCat.{u}) :
    (pullbackAb f).obj
        ((constantSheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{u}).obj M) ≅
      (constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).obj M :=
  (pullbackConstantSheafIso f).app M

/-- Naturality of the constant-sheaf pullback identification in the
coefficient object. -/
lemma pullbackConstIso_naturality {M N : AddCommGrpCat.{u}} (φ : M ⟶ N) :
    (pullbackAb f).map
        ((constantSheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{u}).map φ) ≫
      (pullbackConstIso f N).hom =
    (pullbackConstIso f M).hom ≫
      (constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).map φ :=
  (pullbackConstantSheafIso f).hom.naturality φ

/-- The pullback identification for the constant `ℤ`-sheaf (the coefficient
object of Riou's sheaf cohomology `Sheaf.H`). -/
def pullbackZIso :
    (pullbackAb f).obj (Hyper.zConstSheaf (Opens.grothendieckTopology Y)) ≅
      Hyper.zConstSheaf (Opens.grothendieckTopology X) :=
  pullbackConstIso f (AddCommGrpCat.of (ULift.{u} ℤ))

end ConstantSheaf

/-! ## 3. Pullback on sheaf cohomology `Sheaf.H` -/

section SheafH

variable {X Y : TopCat.{u}} (f : X ⟶ Y)

/-- Pullback on sheaf cohomology along `f : X ⟶ Y`:
`H^n(Y, F) →+ H^n(X, f⁻¹F)`, as the `Ext`-map of the exact functor
`pullbackAb f` precomposed with the constant-sheaf identification. -/
def pullbackH (F : Sheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{u}) (n : ℕ) :
    Sheaf.H F n →+ Sheaf.H ((pullbackAb f).obj F) n :=
  ((Abelian.Ext.mk₀ (pullbackZIso f).inv).precomp ((pullbackAb f).obj F)
      (zero_add n)).comp
    ((pullbackAb f).mapExtAddHom _ F n)

lemma pullbackH_apply (F : Sheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{u})
    (n : ℕ) (x : Sheaf.H F n) :
    pullbackH f F n x =
      (Abelian.Ext.mk₀ (pullbackZIso f).inv).comp
        (x.mapExactFunctor (pullbackAb f)) (zero_add n) :=
  rfl

/-- Naturality of the cohomology pullback in the sheaf argument. -/
lemma pullbackH_naturality {F G : Sheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{u}}
    (φ : F ⟶ G) (n : ℕ) (x : Sheaf.H F n) :
    pullbackH f G n (Sheaf.H.map φ n x) =
      Sheaf.H.map ((pullbackAb f).map φ) n (pullbackH f F n x) := by
  rw [pullbackH_apply, Sheaf.H.map_apply, Sheaf.H.map_apply, pullbackH_apply,
    Abelian.Ext.mapExactFunctor_comp _ _ _ (add_zero n),
    Abelian.Ext.mapExactFunctor_mk₀]
  exact (Abelian.Ext.comp_assoc _ _ _ (zero_add n) (add_zero n) (by omega)).symm

/-- The cohomology pullback commutes with a change of coefficients of constant
sheaves, through the constant-sheaf identification: for `φ : M ⟶ N`, first
changing coefficients and then pulling back agrees with first pulling back and
then changing coefficients. -/
lemma pullbackH_constMap_comm {M N : AddCommGrpCat.{u}} (φ : M ⟶ N) (n : ℕ)
    (x : Sheaf.H
      ((constantSheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{u}).obj M) n) :
    Sheaf.H.map
        ((constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).map φ) n
        (Sheaf.H.map (pullbackConstIso f M).hom n (pullbackH f _ n x)) =
      Sheaf.H.map (pullbackConstIso f N).hom n
        (pullbackH f _ n
          (Sheaf.H.map
            ((constantSheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{u}).map φ)
            n x)) := by
  rw [pullbackH_naturality, ← Sheaf.H.map_comp_apply, ← Sheaf.H.map_comp_apply,
    pullbackConstIso_naturality]

end SheafH

/-! ## 4. Betti functoriality: pullback on constant-sheaf cohomology -/

section Betti

variable {X Y : TopCat.{u}} (f : X ⟶ Y)

/-- The pullback of the constant `ℚ`-sheaf of `HodgePilot.Betti` is the
constant `ℚ`-sheaf. -/
def bettiPullbackIsoQ : (pullbackAb f).obj (bettiSheafQ Y) ≅ bettiSheafQ X :=
  pullbackConstIso f (AddCommGrpCat.of (ULift.{u} ℚ))

/-- The pullback of the constant `ℂ`-sheaf of `HodgePilot.Betti` is the
constant `ℂ`-sheaf. -/
def bettiPullbackIsoC : (pullbackAb f).obj (bettiSheafC Y) ≅ bettiSheafC X :=
  pullbackConstIso f (AddCommGrpCat.of (ULift.{u} ℂ))

/-- Pullback on sheaf-Betti cohomology with rational coefficients:
`H^n(Y, ℚ) →+ H^n(X, ℚ)` for a continuous map `f : X ⟶ Y`.  A constructed
additive map (the identity/composition laws in arbitrary degree are not
proven at this pin; see the module docstring). -/
def bettiMap (n : ℕ) : bettiQ Y n →+ bettiQ X n :=
  (Sheaf.H.map (bettiPullbackIsoQ f).hom n).comp (pullbackH f (bettiSheafQ Y) n)

/-- Pullback on sheaf-Betti cohomology with complex coefficients. -/
def bettiMapC (n : ℕ) : bettiC Y n →+ bettiC X n :=
  (Sheaf.H.map (bettiPullbackIsoC f).hom n).comp (pullbackH f (bettiSheafC Y) n)

@[simp]
lemma bettiMap_zero (n : ℕ) : bettiMap f n 0 = 0 :=
  map_zero _

lemma bettiMap_add (n : ℕ) (x y : bettiQ Y n) :
    bettiMap f n (x + y) = bettiMap f n x + bettiMap f n y :=
  map_add _ _ _

/-- The Betti pullback commutes with the `ℚ → ℂ` coefficient change: the
square `H^n(Y,ℚ) → H^n(Y,ℂ) → H^n(X,ℂ)` = `H^n(Y,ℚ) → H^n(X,ℚ) → H^n(X,ℂ)`
commutes. -/
lemma toComplexCoeffs_bettiMap (n : ℕ) (x : bettiQ Y n) :
    toComplexCoeffs X n (bettiMap f n x) = bettiMapC f n (toComplexCoeffs Y n x) :=
  pullbackH_constMap_comm f coeffHom n x

end Betti

/-! ## 5. Instantiation hooks: schemes and analytic point-spaces -/

section Hooks

/-- Pullback on the sheaf-Betti cohomology of the underlying Zariski spaces of
a morphism of schemes (the topological layer of `π*`; nothing scheme-theoretic
beyond the underlying continuous map is used). -/
noncomputable abbrev schemeBettiMap {S T : AlgebraicGeometry.Scheme.{u}}
    (f : S ⟶ T) (n : ℕ) :=
  bettiMap f.base n

/-- Pullback on the sheaf-Betti cohomology of analytic point-spaces: a
morphism of affine complex algebras `f : A →ₐ[ℂ] B` induces (contravariantly
on points, hence covariantly here) `H^n((Spec A)(ℂ)_an, ℚ) →+
H^n((Spec B)(ℂ)_an, ℚ)` — naturality of the analytic junction of
`HodgePilot.Betti` in the algebra. -/
def analyticBettiMap {A B : Type u} [CommRing A] [Algebra ℂ A]
    [CommRing B] [Algebra ℂ B] (f : A →ₐ[ℂ] B) (n : ℕ) :
    analyticBettiQ A n →+ analyticBettiQ B n :=
  bettiMap (X := anTop B) (Y := anTop A)
    (TopCat.ofHom ⟨HodgePilot.Analytic.comap f, HodgePilot.Analytic.continuous_comap f⟩) n

end Hooks

/-! ## 6. Pullback on hypercohomology along an exact functor -/

section HyperPullback

open HodgePilot.Hyper

universe v₁ v₂ u₁ u₂ w₁ w₂

variable {C : Type u₁} [Category.{v₁} C] [Abelian C]
  {D : Type u₂} [Category.{v₂} D] [Abelian D]
  [HasDerivedCategory.{w₁} C] [HasDerivedCategory.{w₂} D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- Pullback on hypercohomology along an exact additive functor `F` of abelian
categories: `ℍ^n(Z, K) →+ ℍ^n(F(Z), F(K))`, via the induced functor
`F.mapDerivedCategory` of derived categories, its compatibility with the
single-complex functor (on the `Z` side) and its `Q`-factorization (on the
`K` side). -/
def hyperHPullback (Z : C) (K : CochainComplex C ℤ) (n : ℤ) :
    hyperH Z K n →+
      hyperH (F.obj Z) ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) n :=
  (AddMonoidHom.mk'
    (fun w : (DerivedCategory.singleFunctor C 0 ⋙ F.mapDerivedCategory).obj Z ⟶
        (shiftFunctor (DerivedCategory D) n).obj
          (F.mapDerivedCategory.obj (DerivedCategory.Q.obj K)) =>
      (F.mapDerivedCategorySingleFunctor 0).inv.app Z ≫ w ≫
        (shiftFunctor (DerivedCategory D) n).map (F.mapDerivedCategoryFactors.hom.app K))
    (fun w₁ w₂ => by rw [Preadditive.add_comp, Preadditive.comp_add])).comp
  (AddMonoidHom.mk'
    (fun x : hyperH Z K n => ShiftedHom.map x F.mapDerivedCategory)
    (fun x y => ShiftedHom.map_add x y F.mapDerivedCategory))

lemma hyperHPullback_apply (Z : C) (K : CochainComplex C ℤ) (n : ℤ) (x : hyperH Z K n) :
    hyperHPullback F Z K n x =
      (F.mapDerivedCategorySingleFunctor 0).inv.app Z ≫
        ShiftedHom.map x F.mapDerivedCategory ≫
          (shiftFunctor (DerivedCategory D) n).map (F.mapDerivedCategoryFactors.hom.app K) :=
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Auxiliary, honestly-typed form of `hyperHPullback_naturality`: the
equality of the two composites *after* the single-functor comparison morphism,
stated for a raw morphism `y` so that all rewriting happens at the canonical
instances. -/
lemma hyperHPullback_naturality_aux (Z : C) {K L : CochainComplex C ℤ} (φ : K ⟶ L)
    (n : ℤ)
    (y : (DerivedCategory.singleFunctor C 0).obj Z ⟶
        (shiftFunctor (DerivedCategory C) n).obj (DerivedCategory.Q.obj K)) :
    (F.mapDerivedCategory.map
          (y ≫ (shiftFunctor (DerivedCategory C) n).map (DerivedCategory.Q.map φ)) ≫
        (F.mapDerivedCategory.commShiftIso n).hom.app (DerivedCategory.Q.obj L)) ≫
      (shiftFunctor (DerivedCategory D) n).map (F.mapDerivedCategoryFactors.hom.app L) =
    ((F.mapDerivedCategory.map y ≫
          (F.mapDerivedCategory.commShiftIso n).hom.app (DerivedCategory.Q.obj K)) ≫
        (shiftFunctor (DerivedCategory D) n).map (F.mapDerivedCategoryFactors.hom.app K)) ≫
      (shiftFunctor (DerivedCategory D) n).map
        (DerivedCategory.Q.map ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map φ)) := by
  have hτ := (F.mapDerivedCategory.commShiftIso n).hom.naturality (DerivedCategory.Q.map φ)
  dsimp only [Functor.comp_obj, Functor.comp_map] at hτ
  simp only [Functor.map_comp, Category.assoc, reassoc_of% hτ]
  simp only [← Functor.map_comp, F.mapDerivedCategoryFactors_hom_naturality]

/-- Naturality of the hypercohomology pullback in the complex: pulling back
along `F` commutes with `hyperHMap` along a chain map `φ` (e.g. the inclusion
of a brutal truncation, or a resolution quasi-isomorphism). -/
lemma hyperHPullback_naturality (Z : C) {K L : CochainComplex C ℤ} (φ : K ⟶ L)
    (n : ℤ) (x : hyperH Z K n) :
    hyperHPullback F Z L n (hyperHMap Z φ n x) =
      hyperHMap (F.obj Z) ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map φ) n
        (hyperHPullback F Z K n x) :=
  (congrArg (fun q => (F.mapDerivedCategorySingleFunctor 0).inv.app Z ≫ q)
      (hyperHPullback_naturality_aux F Z φ n x)).trans
    (Category.assoc _ _ _).symm

end HyperPullback

/-! ## 7. Instantiation: hypercohomology pullback on sheaves on spaces -/

section SpaceHyper

open HodgePilot.Hyper

variable {X Y : TopCat.{u}} (f : X ⟶ Y)

/-- Pullback on the hypercohomology of a complex of abelian sheaves along a
continuous map `f : X ⟶ Y`, with the constant-`ℤ`-sheaf coefficient object
identified via `pullbackZIso`:
`ℍ^n(Y, K) →+ ℍ^n(X, f⁻¹K)` (termwise pullback of the complex). -/
def spaceHyperHPullback
    (K : CochainComplex (Sheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{u}) ℤ)
    (n : ℤ) :
    spaceHyperH Y (zConstSheaf _) K n →+
      spaceHyperH X (zConstSheaf _)
        (((pullbackAb f).mapHomologicalComplex (ComplexShape.up ℤ)).obj K) n :=
  letI := HasDerivedCategory.standard
    (Sheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{u})
  letI := HasDerivedCategory.standard
    (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})
  (AddMonoidHom.mk'
    (fun w : hyperH ((pullbackAb f).obj (zConstSheaf _))
        (((pullbackAb f).mapHomologicalComplex (ComplexShape.up ℤ)).obj K) n =>
      (DerivedCategory.singleFunctor
          (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) 0).map
          (pullbackZIso f).inv ≫ w)
    (fun w₁ w₂ =>
      show _ ≫ (w₁ + w₂) = (_ ≫ w₁) + (_ ≫ w₂) from
        Preadditive.comp_add _ _ _ _ _ _)).comp
  (hyperHPullback (pullbackAb f) (zConstSheaf _) K n)

end SpaceHyper

end HodgePilot.PullbackCohomology
