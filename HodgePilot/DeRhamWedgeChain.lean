import HodgePilot.DeRhamSheaf
import HodgePilot.DeRhamWedge
import Mathlib.CategoryTheory.Sites.Monoidal
import Mathlib.CategoryTheory.Sites.Abelian
import Mathlib.CategoryTheory.Monoidal.FunctorCategory
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric

/-! # The termwise sheaf-level wedge on the de Rham sheaves of ℤ-modules

For a scheme `X` over `Spec R` (via `φ : R →+* Γ(X, ⊤)`), this file carries
the ring-level graded wedge of `HodgePilot.DeRhamWedge` to the small affine
Zariski site, in three stages:

* **ring level**: naturality of the wedge under the de Rham functoriality
  maps (`DeRham.map_drWedge`) and its ℤ-bilinear repackaging
  (`DeRham.drWedgeZ`);
* **presheaf level** (`ModuleCat ℤ`-valued, universe 0): the degree-`(i,j)`
  wedge as a morphism `presheafZ φ i ⊗ presheafZ φ j ⟶ presheafZ φ (i + j)`
  out of the pointwise presheaf tensor (`wedgePresheafZ`), with the
  ℤ-signed graded Leibniz compatibility with the exterior differential as a
  presheaf-map identity (`wedgePresheafZ_d`);
* **sheaf level**: the degree-`p` de Rham sheaf of ℤ-modules
  (`deRhamSheafZ`, no sheafification — the presheaf is a sheaf), and the
  termwise sheaf-level wedge `wedgeSheafZ φ i j : sheafifiedTensorZ φ i j ⟶
  deRhamSheafZ φ (i + j)` whose source is the **sheafification of the
  pointwise presheaf tensor**, with the same ℤ-signed Leibniz identity at
  the sheaf level (`wedgeSheafZ_d`).

The named in-run probe of this unit (rung A2 of the recon memo) SUCCEEDED at
universe 0: `HasWeakSheafify J (ModuleCat ℤ)`, `(J.W).IsMonoidal`, and Riou's
`Sheaf.monoidalCategory` all synthesize/admit at the affine Zariski site of
`X : Scheme.{0}`; the retype-once receipt is `sheafModuleZMonoidal` below
(`Sheaf.monoidalCategory` is a def, not an instance — CYC-G2).

## The chain-map packaging gap (documented, not constructed)

The complex-level packaging `σ≥1Ω ⊗ σ≥1Ω ⟶ σ≥2Ω` as a single morphism of
`CochainComplex (Sheaf J (ModuleCat ℤ)) ℤ` under the `HomologicalComplex`
monoidal tensor is NOT constructed here.  Two ingredients are missing at
this pin for that packaging at the sheaf level: (i) the localized monoidal
tensor of `Sheaf.monoidalCategory` has no
`(curriedTensor (Sheaf J (ModuleCat ℤ))).Additive` (nor
zero-morphism-preservation) instance, so `HomologicalComplex.HasTensor` for
complexes of sheaves cannot even be stated without first proving additivity
of the localized tensor; (ii) the degreewise coproduct assembly
(`mapBifunctor` over `ComplexShape.up ℤ`) and the factoring of the truncated
tensor through the higher brutal truncation are not built.  Degreewise, the
content is present: the summands of the truncated tensor in bidegree
`(i, j)` with `i, j ≥ 1` land in total degree `i + j ≥ 2`, and `wedgeSheafZ`
with `wedgeSheafZ_d` provides exactly the termwise maps and the
d-compatibility that such a packaging would assemble.

## Claim discipline

Termwise sheaf-level multiplication maps on the de Rham sheaves of
ℤ-modules over the small affine Zariski site, at exactly the constructed
scope: one morphism out of the sheafified pointwise tensor in each bidegree,
with the ℤ-signed graded Leibniz identity.  No chain map of complexes of
sheaves is constructed; no monoidal category structure on sheaves is
consumed by the constructions (the probe receipt `sheafModuleZMonoidal` is
provided but unused); no cup product exists here and none is claimed; NO
(hyper)cohomology product is constructed, claimed, or implied; nothing here
makes the Hodge conjecture statable.

## Credits

The de Rham presheaf/sheaf layer is `HodgePilot.DeRhamPresheaf` /
`HodgePilot.DeRhamSheaf` on Andrew Yang's small affine Zariski site; the
ring-level wedge is `HodgePilot.DeRhamWedge`; sheafification and the
monoidal-site material probed here are by Joël Riou
(`Mathlib/CategoryTheory/Sites/Monoidal.lean`).
-/

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 1000000

noncomputable section

open CategoryTheory AlgebraicGeometry Finsupp Opposite MonoidalCategory

open scoped TensorProduct

namespace HodgePilot

namespace DeRham

universe u v

variable (A : Type u) (B B' : Type v) [CommRing A] [CommRing B] [CommRing B']
  [Algebra A B] [Algebra A B']

/-- Postcomposition distributes over `Fin.append`. -/
private theorem comp_append {α β : Type*} (f : α → β) {p q : ℕ}
    (t : Fin p → α) (t' : Fin q → α) :
    f ∘ Fin.append t t' = Fin.append (f ∘ t) (f ∘ t') := by
  refine funext (Fin.addCases (fun k => ?_) (fun k => ?_))
  · simp only [Function.comp_apply, Fin.append_left]
  · simp only [Function.comp_apply, Fin.append_right]

variable {A B B'}

/-- **Naturality of the graded wedge** under the de Rham functoriality maps:
`map ψ (x ∧ y) = map ψ x ∧ map ψ y`.  Ring level only. -/
theorem map_drWedge (ψ : B →ₐ[A] B') (p q : ℕ) (x : DR A B p) (y : DR A B q) :
    DeRham.map ψ (p + q) (drWedge A B p q x y) =
      drWedge A B' p q (DeRham.map ψ p x) (DeRham.map ψ q y) := by
  obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  induction u using Finsupp.induction_linear with
  | zero =>
      simp only [Submodule.Quotient.mk_zero, map_zero, LinearMap.zero_apply]
  | add f g hf hg =>
      simp only [Submodule.Quotient.mk_add, map_add, LinearMap.add_apply]
      rw [hf, hg]
  | single t s =>
      induction v using Finsupp.induction_linear with
      | zero => simp only [Submodule.Quotient.mk_zero, map_zero]
      | add f g hf hg =>
          simp only [Submodule.Quotient.mk_add, map_add]
          rw [hf, hg]
      | single t' s' =>
          rw [drWedge_gen, map_mk_single, map_mk_single, map_mk_single,
            drWedge_gen, comp_append, map_mul]

variable (A B)

/-- Evaluation of `B`-linear maps at a point, as an additive map (used to
restate bilinearity over ℤ at the correct scalar instance). -/
private def evalAddHom {q n : ℕ} (y : DR A B q) :
    (DR A B q →ₗ[B] DR A B n) →+ DR A B n where
  toFun F := F y
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The graded wedge of `HodgePilot.DeRhamWedge`, repackaged as a
ℤ-bilinear map (the shape consumed by the presheaf tensor over
`ModuleCat ℤ`).  Ring level only. -/
def drWedgeZ (p q : ℕ) : DR A B p →ₗ[ℤ] DR A B q →ₗ[ℤ] DR A B (p + q) :=
  LinearMap.mk₂ ℤ (fun x y => drWedge A B p q x y)
    (fun x x' y => by rw [map_add, LinearMap.add_apply])
    (fun c x y => by
      rw [map_zsmul]
      exact map_zsmul (evalAddHom A B y) c (drWedge A B p q x))
    (fun x y y' => map_add _ _ _)
    (fun c x y => map_zsmul _ _ _)

@[simp] theorem drWedgeZ_apply (p q : ℕ) (x : DR A B p) (y : DR A B q) :
    drWedgeZ A B p q x y = drWedge A B p q x y := rfl

end DeRham

namespace DeRhamWedgeChain

open DeRham DeRhamPresheaf DeRhamSheaf

/-- The forgetful functor from `R`-modules to ℤ-modules, with the canonical
integer scalar action (`AddCommGroup.toIntModule`) on the same carrier. -/
def intModuleFunctor (R : Type) [Ring R] : ModuleCat.{0} R ⥤ ModuleCat.{0} ℤ where
  obj M := ModuleCat.of ℤ M
  map f := ModuleCat.ofHom f.hom.toAddMonoidHom.toIntLinearMap
  map_id _ := ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)
  map_comp _ _ := ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)

variable {R : Type} [CommRing R] {X : Scheme.{0}} (φ : R →+* Γ(X, ⊤))

/-! ## The presheaf level -/

/-- The degree-`p` de Rham presheaf on the small affine Zariski site, as a
presheaf of ℤ-modules (universe 0). -/
def presheafZ (p : ℕ) : (X.AffineZariskiSite)ᵒᵖ ⥤ ModuleCat.{0} ℤ :=
  presheafSite φ p ⋙ intModuleFunctor R

@[simp] theorem presheafZ_obj (p : ℕ) (U : X.AffineZariskiSite) :
    (presheafZ φ p).obj (op U) =
      ModuleCat.of ℤ (DR R (Sec φ U.toOpens) p) := rfl

theorem presheafZ_map (p : ℕ) {U V : X.AffineZariskiSite} (g : V ⟶ U)
    (h : V.toOpens ≤ U.toOpens) :
    (presheafZ φ p).map g.op =
      ModuleCat.ofHom
        (DeRham.map (res φ h) p).toAddMonoidHom.toIntLinearMap := rfl

theorem presheafZ_map_apply (p : ℕ) {U V : (X.AffineZariskiSite)ᵒᵖ}
    (f : U ⟶ V) (x : DR R (Sec φ U.unop.toOpens) p) :
    (presheafZ φ p).map f x =
      DeRham.map
        (res φ ((Scheme.AffineZariskiSite.toOpensFunctor X).map f.unop).le) p
        x := rfl

/-- The exterior differential of the ℤ-module-valued de Rham presheaves. -/
def dPresheafZ (p : ℕ) : presheafZ φ p ⟶ presheafZ φ (p + 1) :=
  Functor.whiskerRight (dSite φ p) (intModuleFunctor R)

theorem dPresheafZ_app_apply (p : ℕ) (U : (X.AffineZariskiSite)ᵒᵖ)
    (x : DR R (Sec φ U.unop.toOpens) p) :
    (dPresheafZ φ p).app U x = DeRham.d R (Sec φ U.unop.toOpens) p x := rfl

/-- Degree transport of the ℤ-module-valued de Rham presheaves along an
equality of degrees (the presheaf-level `drCongr`; no `eqToHom`). -/
def presheafZCongr {m n : ℕ} (h : m = n) : presheafZ φ m ≅ presheafZ φ n :=
  match n, h with
  | _, rfl => Iso.refl _

theorem presheafZCongr_hom_app_apply {m n : ℕ} (h : m = n)
    (U : (X.AffineZariskiSite)ᵒᵖ) (z : DR R (Sec φ U.unop.toOpens) m) :
    (presheafZCongr φ h).hom.app U z = drCongr R (Sec φ U.unop.toOpens) h z := by
  match n, h with
  | _, rfl => rfl

/-- **The presheaf-level wedge**: the degree-`(i,j)` graded wedge as a
morphism out of the pointwise presheaf tensor over `ModuleCat ℤ`.
Presheaf level only; see the module docstring for the claim discipline. -/
def wedgePresheafZ (i j : ℕ) :
    presheafZ φ i ⊗ presheafZ φ j ⟶ presheafZ φ (i + j) where
  app U := ModuleCat.ofHom
    (TensorProduct.lift (drWedgeZ R (Sec φ U.unop.toOpens) i j))
  naturality {U V} f := by
    refine ModuleCat.hom_ext (TensorProduct.ext' fun x y => ?_)
    show TensorProduct.lift (drWedgeZ R (Sec φ V.unop.toOpens) i j)
        ((presheafZ φ i).map f x ⊗ₜ (presheafZ φ j).map f y) =
      (presheafZ φ (i + j)).map f
        (TensorProduct.lift (drWedgeZ R (Sec φ U.unop.toOpens) i j) (x ⊗ₜ y))
    rw [TensorProduct.lift.tmul, TensorProduct.lift.tmul, drWedgeZ_apply,
      drWedgeZ_apply, presheafZ_map_apply, presheafZ_map_apply,
      presheafZ_map_apply]
    exact (map_drWedge _ i j x y).symm

theorem wedgePresheafZ_app_tmul (i j : ℕ) (U : (X.AffineZariskiSite)ᵒᵖ)
    (x : DR R (Sec φ U.unop.toOpens) i) (y : DR R (Sec φ U.unop.toOpens) j) :
    (wedgePresheafZ φ i j).app U (x ⊗ₜ y) =
      drWedge R (Sec φ U.unop.toOpens) i j x y := rfl

/-- **The presheaf-level graded Leibniz identity**: `d ∘ ∧ = (∧ ∘ (d ⊗ 1))`
transported along the degree equality, plus `(-1)^i`-signed `∧ ∘ (1 ⊗ d)`,
as an identity of presheaf morphisms out of the pointwise tensor. -/
theorem wedgePresheafZ_d (i j : ℕ) :
    wedgePresheafZ φ i j ≫ dPresheafZ φ (i + j) =
      (dPresheafZ φ i ⊗ₘ 𝟙 (presheafZ φ j)) ≫ wedgePresheafZ φ (i + 1) j ≫
          (presheafZCongr φ (Nat.add_right_comm i 1 j)).hom +
        ((-1 : ℤ) ^ i) •
          ((𝟙 (presheafZ φ i) ⊗ₘ dPresheafZ φ j) ≫ wedgePresheafZ φ i (j + 1)) := by
  refine NatTrans.ext (funext fun U => ?_)
  rw [NatTrans.app_add, NatTrans.app_zsmul, NatTrans.comp_app, NatTrans.comp_app,
    NatTrans.comp_app, NatTrans.comp_app]
  refine ModuleCat.hom_ext (TensorProduct.ext' fun x y => ?_)
  have happ : ∀ (M N : ModuleCat.{0} ℤ) (c : ℤ) (F : M ⟶ N) (z : M),
      (c • F) z = c • F z := fun M N c F z =>
    map_zsmul
      ({ toFun := fun G => G z, map_zero' := rfl, map_add' := fun _ _ => rfl } :
        (M ⟶ N) →+ N) c F
  show DeRham.d R (Sec φ U.unop.toOpens) (i + j)
      ((wedgePresheafZ φ i j).app U (x ⊗ₜ y)) =
    (presheafZCongr φ (Nat.add_right_comm i 1 j)).hom.app U
        ((wedgePresheafZ φ (i + 1) j).app U
          (((dPresheafZ φ i ⊗ₘ 𝟙 (presheafZ φ j)).app U) (x ⊗ₜ y))) +
      (((-1 : ℤ) ^ i) •
        ((𝟙 (presheafZ φ i) ⊗ₘ dPresheafZ φ j).app U ≫
          (wedgePresheafZ φ i (j + 1)).app U)) (x ⊗ₜ y)
  rw [happ]
  have key := @d_drWedge R (Sec φ U.unop.toOpens) _
    (DeRhamPresheaf.instCommRingSec φ U.unop.toOpens)
    (DeRhamPresheaf.instAlgebraSec φ U.unop.toOpens) i j x y
  rw [← presheafZCongr_hom_app_apply φ (Nat.add_right_comm i 1 j) U] at key
  exact key

/-! ## The sheaf level -/

/-- The sheaf condition for the ℤ-module-valued de Rham presheaf. -/
theorem isSheaf_presheafZ (p : ℕ) :
    Presheaf.IsSheaf (Scheme.AffineZariskiSite.grothendieckTopology X)
      (presheafZ φ p) := by
  rw [Presheaf.isSheaf_iff_isSheaf_forget _ _ (forget (ModuleCat.{0} ℤ)),
    isSheaf_iff_isSheaf_of_type]
  exact DeRhamSheaf.isSheaf_forget φ p

/-- The degree-`p` de Rham sheaf of ℤ-modules on the small affine Zariski
site (no sheafification: the presheaf is a sheaf).  Reducible so that the
underlying presheaf is visible to rewrite motives. -/
@[reducible] def deRhamSheafZ (p : ℕ) :
    Sheaf (Scheme.AffineZariskiSite.grothendieckTopology X) (ModuleCat.{0} ℤ) :=
  ⟨presheafZ φ p, isSheaf_presheafZ φ p⟩

/-- The exterior differential as a morphism of de Rham sheaves of
ℤ-modules. -/
def dSheafZ (p : ℕ) : deRhamSheafZ φ p ⟶ deRhamSheafZ φ (p + 1) :=
  ⟨dPresheafZ φ p⟩

theorem dSheafZ_hom (p : ℕ) : (dSheafZ φ p).hom = dPresheafZ φ p := rfl

/-- Degree transport of the de Rham sheaves of ℤ-modules along an equality
of degrees. -/
def sheafZCongr {m n : ℕ} (h : m = n) : deRhamSheafZ φ m ≅ deRhamSheafZ φ n :=
  match n, h with
  | _, rfl => Iso.refl _

theorem sheafZCongr_hom_hom {m n : ℕ} (h : m = n) :
    (sheafZCongr φ h).hom.hom = (presheafZCongr φ h).hom := by
  match n, h with
  | _, rfl => rfl

/-- The sheafification of the pointwise tensor of two de Rham presheaves of
ℤ-modules: the source object of the termwise sheaf-level wedge.  (The named
probe of this unit showed `HasWeakSheafify` holds here; no monoidal category
structure on sheaves is used.) -/
@[reducible] def sheafifiedTensorZ (i j : ℕ) :
    Sheaf (Scheme.AffineZariskiSite.grothendieckTopology X) (ModuleCat.{0} ℤ) :=
  (presheafToSheaf _ _).obj (presheafZ φ i ⊗ presheafZ φ j)

/-- The counit of the sheafification adjunction, retyped once at the
sheafified underlying presheaf (retype-once device; private). -/
private def counitAt
    (H : Sheaf (Scheme.AffineZariskiSite.grothendieckTopology X)
      (ModuleCat.{0} ℤ)) :
    (presheafToSheaf _ _).obj H.obj ⟶ H :=
  (sheafificationAdjunction _ _).counit.app H

private theorem counitAt_comp
    {H H' : Sheaf (Scheme.AffineZariskiSite.grothendieckTopology X)
      (ModuleCat.{0} ℤ)} (g : H ⟶ H') :
    counitAt H ≫ g = (presheafToSheaf _ _).map g.hom ≫ counitAt H' :=
  ((sheafificationAdjunction _ _).counit.naturality g).symm

/-- **The termwise sheaf-level wedge**: sheafify the presheaf-level wedge
and compose with the counit of the sheafification adjunction (an
isomorphism on the sheaf `deRhamSheafZ φ (i + j)`).  Termwise sheaf-level
multiplication only: no chain map of complexes of sheaves, and NO
(hyper)cohomology product, is constructed, claimed, or implied; nothing
here makes the Hodge conjecture statable. -/
def wedgeSheafZ (i j : ℕ) : sheafifiedTensorZ φ i j ⟶ deRhamSheafZ φ (i + j) :=
  (presheafToSheaf _ _).map (wedgePresheafZ φ i j) ≫ counitAt (deRhamSheafZ φ (i + j))

private theorem wedgeSheafZ_def (i j : ℕ) :
    wedgeSheafZ φ i j =
      (presheafToSheaf _ _).map (wedgePresheafZ φ i j) ≫
        counitAt (deRhamSheafZ φ (i + j)) := rfl

/-- Composition on the sheaf side, rewritten through the counit: a
sheafified presheaf map into a sheaf, followed by a sheaf map, is the
sheafification of the composite with the value of the sheaf map. -/
private theorem map_comp_counit
    {P : (X.AffineZariskiSiteᵒᵖ) ⥤ ModuleCat.{0} ℤ}
    {H H' : Sheaf (Scheme.AffineZariskiSite.grothendieckTopology X)
      (ModuleCat.{0} ℤ)}
    (w : P ⟶ H.obj) (g : H ⟶ H') :
    ((presheafToSheaf _ _).map w ≫ counitAt H) ≫ g =
      (presheafToSheaf _ _).map (w ≫ g.hom) ≫ counitAt H' := by
  rw [Category.assoc, counitAt_comp, ← Category.assoc, ← Functor.map_comp]

/-- **The sheaf-level graded Leibniz identity** for the termwise wedge, the
image of `wedgePresheafZ_d` under sheafification.  Termwise sheaf-level
statement only. -/
theorem wedgeSheafZ_d (i j : ℕ) :
    wedgeSheafZ φ i j ≫ dSheafZ φ (i + j) =
      (presheafToSheaf _ _).map (dPresheafZ φ i ⊗ₘ 𝟙 (presheafZ φ j)) ≫
          wedgeSheafZ φ (i + 1) j ≫
            (sheafZCongr φ (Nat.add_right_comm i 1 j)).hom +
        ((-1 : ℤ) ^ i) •
          ((presheafToSheaf _ _).map (𝟙 (presheafZ φ i) ⊗ₘ dPresheafZ φ j) ≫
            wedgeSheafZ φ i (j + 1)) := by
  rw [wedgeSheafZ_def, wedgeSheafZ_def, wedgeSheafZ_def, map_comp_counit,
    map_comp_counit, dSheafZ_hom, sheafZCongr_hom_hom,
    ← Functor.map_comp_assoc, ← Functor.map_comp_assoc, wedgePresheafZ_d,
    Functor.map_add, Preadditive.add_comp, Functor.map_zsmul,
    Preadditive.zsmul_comp]
  exact rfl

/-! ## Probe receipt: the monoidal structure on sheaves of ℤ-modules

The named in-run probe of rung A2.  `Sheaf.monoidalCategory` is a DEF, not
an instance (its header warns of conflict with cartesian structures), so
per CYC-G2 the structure is retyped ONCE at the named definition below;
nothing in this file consumes it. -/

/-- Riou's monoidal category structure on the sheaves of ℤ-modules over the
small affine Zariski site, at universe 0 (probe receipt; a def, not an
instance, deliberately — do not make this an instance). -/
@[reducible] def sheafModuleZMonoidal (X : Scheme.{0}) :
    MonoidalCategory
      (Sheaf (Scheme.AffineZariskiSite.grothendieckTopology X)
        (ModuleCat.{0} ℤ)) :=
  Sheaf.monoidalCategory _ _

end DeRhamWedgeChain

end HodgePilot
