import HodgePilot.GradedFinTensor

/-! # Rigidity and the monoidal fiber functor for weight families

This file closes the remaining monoidal-side gaps of the design-B category
`HodgeFamily` (`GradedFin.lean` / `GradedFinTensor.lean`): the fiber functor
`HodgeFamily.toModuleCat` is upgraded to a monoidal (indeed braided) functor
with respect to the convolution tensor product, and every object of
`HodgeFamily.{0}` is shown to be dualizable, giving a bundled
`RigidCategory (HodgeFamily.{0})` instance.

Unlike the fixed-weight and total-category fiber functors (whose `ε`/`μ` are
identity isomorphisms), the structure maps here are genuinely non-trivial:

* `ε : ℚ ≅ ⨁ n, (𝟙_ HodgeFamily)_n` inserts the unit generator at weight `0`
  (bijective because all other components of the unit are trivial);
* `μ : (⨁ i, X_i) ⊗ (⨁ j, Y_j) ≅ ⨁ n, ⨁_{a+b=n} X_a ⊗ Y_b` is the
  distributor of the tensor product over the direct sums followed by the
  regrouping of the double ℤ-index into the convolution index.

Main results:

* `HodgeFamily.toModuleCatCoreMonoidal` / `toModuleCatMonoidal` — **the fiber
  functor is monoidal** for the convolution tensor product (bundled
  `Functor.Monoidal` instance, via the oplax constructor
  `Functor.CoreMonoidal.mk'`, whose axioms are stated on the explicit
  directions of our unitors);
* `HodgeFamily.toModuleCatBraided` — **the fiber functor is braided** (hence
  symmetric monoidal, both categories being symmetric);
* `HodgeFamily.dualObj` — the componentwise dual family, with the support
  reflected through `n ↦ -n`;
* `HodgeFamily.evalFam` / `HodgeFamily.coevFam` — evaluation and coevaluation
  as morphisms of weight families, concentrated in weight `0`;
* `HodgeFamily.exactPairing` / `hasRightDual` / `rightRigidCategory` /
  `rigidCategory` — **every object of `HodgeFamily.{0}` is dualizable**, as a
  bundled Mathlib `RigidCategory` instance (left duals from right duals
  through the braiding).
-/

open scoped TensorProduct DirectSum

open CategoryTheory MonoidalCategory Module

noncomputable section

universe u

namespace HodgePilot

/-! ## Extensionality for maps out of a tensor product of direct sums -/

section FiberExt

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
  {A : ι → Type u} {B : κ → Type u}
  [∀ i, AddCommGroup (A i)] [∀ i, Module ℚ (A i)]
  [∀ j, AddCommGroup (B j)] [∀ j, Module ℚ (B j)]

/-- Two linear maps out of a tensor product of direct sums agree as soon as
they agree on elementary tensors of canonical inclusions. -/
theorem fiberTensor_ext {T : Type*} [AddCommGroup T] [Module ℚ T]
    {F G : ((⨁ i, A i) ⊗[ℚ] ⨁ j, B j) →ₗ[ℚ] T}
    (h : ∀ (i : ι) (x : A i) (j : κ) (y : B j),
      F (DirectSum.lof ℚ ι A i x ⊗ₜ[ℚ] DirectSum.lof ℚ κ B j y) =
        G (DirectSum.lof ℚ ι A i x ⊗ₜ[ℚ] DirectSum.lof ℚ κ B j y)) :
    F = G := by
  refine TensorProduct.ext ?_
  refine DirectSum.linearMap_ext ℚ fun i => ?_
  refine LinearMap.ext fun x => ?_
  refine DirectSum.linearMap_ext ℚ fun j => ?_
  refine LinearMap.ext fun y => ?_
  exact h i x j y

end FiberExt

namespace HodgeFamily

/-! ## The tensorator: carrier level

The fiber of a convolution tensor product is the tensor product of the
fibers: distribute the two direct sums out of the tensor product, then
regroup the double ℤ-index `(i, j)` into the convolution index
`(i + j, ⟨(i, j), rfl⟩)`. -/

section FiberMu

variable (X Y : HodgeFamily.{u})

/-- Regroup a double ℤ-indexed direct sum of summandwise tensor products into
the convolution shape: the `(i, j)` summand goes to weight `i + j` at the
splitting `(i, j)`. -/
noncomputable def fiberRegroup :
    (⨁ i : ℤ, ⨁ j : ℤ, (X.component i).carrier ⊗[ℚ] (Y.component j).carrier)
      →ₗ[ℚ] ⨁ n : ℤ, ⨁ p : ConvIndex n, convCarrier X Y n p :=
  DirectSum.toModule ℚ ℤ _ fun i =>
    DirectSum.toModule ℚ ℤ _ fun j =>
      (DirectSum.lof ℚ ℤ (fun n => ⨁ p : ConvIndex n, convCarrier X Y n p)
          (i + j)) ∘ₗ
        (DirectSum.lof ℚ (ConvIndex (i + j)) (convCarrier X Y (i + j))
          ⟨(i, j), rfl⟩)

theorem fiberRegroup_lof (i j : ℤ)
    (v : (X.component i).carrier ⊗[ℚ] (Y.component j).carrier) :
    fiberRegroup X Y
        (DirectSum.lof ℚ ℤ
          (fun i => ⨁ j : ℤ, (X.component i).carrier ⊗[ℚ] (Y.component j).carrier) i
          (DirectSum.lof ℚ ℤ
            (fun j => (X.component i).carrier ⊗[ℚ] (Y.component j).carrier) j v)) =
      DirectSum.lof ℚ ℤ (fun n => ⨁ p : ConvIndex n, convCarrier X Y n p) (i + j)
        (DirectSum.lof ℚ (ConvIndex (i + j)) (convCarrier X Y (i + j))
          ⟨(i, j), rfl⟩ v) := by
  show DirectSum.toModule ℚ ℤ _ _
    (DirectSum.lof ℚ ℤ
      (fun i => ⨁ j : ℤ, (X.component i).carrier ⊗[ℚ] (Y.component j).carrier) i
      (DirectSum.lof ℚ ℤ
        (fun j => (X.component i).carrier ⊗[ℚ] (Y.component j).carrier) j v)) = _
  rw [DirectSum.toModule_lof, DirectSum.toModule_lof]
  rfl

/-- The forward tensorator on carriers: distribute the left direct sum, then
the right one summandwise, then regroup into the convolution index. -/
noncomputable def fiberMuFwd :
    ((⨁ i : ℤ, (X.component i).carrier) ⊗[ℚ] ⨁ j : ℤ, (Y.component j).carrier)
      →ₗ[ℚ] ⨁ n : ℤ, ⨁ p : ConvIndex n, convCarrier X Y n p :=
  (fiberRegroup X Y) ∘ₗ
    (DirectSum.lmap fun i =>
      (TensorProduct.directSumRight ℚ ℚ (X.component i).carrier
        (fun j => (Y.component j).carrier)).toLinearMap) ∘ₗ
    (TensorProduct.directSumLeft ℚ ℚ (fun i => (X.component i).carrier)
      (⨁ j : ℤ, (Y.component j).carrier)).toLinearMap

theorem fiberMuFwd_lof_tmul_lof (i j : ℤ) (x : (X.component i).carrier)
    (y : (Y.component j).carrier) :
    fiberMuFwd X Y
        (DirectSum.lof ℚ ℤ (fun i => (X.component i).carrier) i x ⊗ₜ[ℚ]
          DirectSum.lof ℚ ℤ (fun j => (Y.component j).carrier) j y) =
      DirectSum.lof ℚ ℤ (fun n => ⨁ p : ConvIndex n, convCarrier X Y n p) (i + j)
        (DirectSum.lof ℚ (ConvIndex (i + j)) (convCarrier X Y (i + j))
          ⟨(i, j), rfl⟩ (x ⊗ₜ[ℚ] y)) := by
  show fiberRegroup X Y
      (DirectSum.lmap _
        ((TensorProduct.directSumLeft ℚ ℚ (fun i => (X.component i).carrier)
          (⨁ j : ℤ, (Y.component j).carrier))
          (DirectSum.lof ℚ ℤ (fun i => (X.component i).carrier) i x ⊗ₜ[ℚ]
            DirectSum.lof ℚ ℤ (fun j => (Y.component j).carrier) j y))) = _
  rw [TensorProduct.directSumLeft_tmul_lof, DirectSum.lmap_lof]
  show fiberRegroup X Y
      (DirectSum.lof ℚ ℤ
        (fun i => ⨁ j : ℤ, (X.component i).carrier ⊗[ℚ] (Y.component j).carrier) i
        ((TensorProduct.directSumRight ℚ ℚ (X.component i).carrier
          (fun j => (Y.component j).carrier))
          (x ⊗ₜ[ℚ] DirectSum.lof ℚ ℤ (fun j => (Y.component j).carrier) j y))) = _
  rw [TensorProduct.directSumRight_tmul_lof, fiberRegroup_lof]

/-- The backward tensorator on carriers: send the summand at splitting `p` to
the elementary tensor of the canonical inclusions at `p.1` and `p.2`. -/
noncomputable def fiberMuInv :
    (⨁ n : ℤ, ⨁ p : ConvIndex n, convCarrier X Y n p) →ₗ[ℚ]
      ((⨁ i : ℤ, (X.component i).carrier) ⊗[ℚ] ⨁ j : ℤ, (Y.component j).carrier) :=
  DirectSum.toModule ℚ ℤ _ fun n =>
    DirectSum.toModule ℚ (ConvIndex n) _ fun p =>
      TensorProduct.map
        (DirectSum.lof ℚ ℤ (fun i => (X.component i).carrier) p.val.1)
        (DirectSum.lof ℚ ℤ (fun j => (Y.component j).carrier) p.val.2)

theorem fiberMuInv_lof_lof (n : ℤ) (p : ConvIndex n) (v : convCarrier X Y n p) :
    fiberMuInv X Y
        (DirectSum.lof ℚ ℤ (fun n => ⨁ p : ConvIndex n, convCarrier X Y n p) n
          (DirectSum.lof ℚ (ConvIndex n) (convCarrier X Y n) p v)) =
      TensorProduct.map
        (DirectSum.lof ℚ ℤ (fun i => (X.component i).carrier) p.val.1)
        (DirectSum.lof ℚ ℤ (fun j => (Y.component j).carrier) p.val.2) v := by
  show DirectSum.toModule ℚ ℤ _ _
    (DirectSum.lof ℚ ℤ (fun n => ⨁ p : ConvIndex n, convCarrier X Y n p) n
      (DirectSum.lof ℚ (ConvIndex n) (convCarrier X Y n) p v)) = _
  rw [DirectSum.toModule_lof, DirectSum.toModule_lof]

/-- **The tensorator of the fiber functor**, as a linear equivalence: the
tensor product of the total fibers is the total fiber of the convolution
tensor product. -/
noncomputable def fiberMu :
    ((⨁ i : ℤ, (X.component i).carrier) ⊗[ℚ] ⨁ j : ℤ, (Y.component j).carrier)
      ≃ₗ[ℚ] ⨁ n : ℤ, ⨁ p : ConvIndex n, convCarrier X Y n p :=
  LinearEquiv.ofLinear (fiberMuFwd X Y) (fiberMuInv X Y)
    (by
      refine DirectSum.linearMap_ext ℚ fun n => ?_
      show ((fiberMuFwd X Y) ∘ₗ (fiberMuInv X Y)) ∘ₗ
          (DirectSum.lof ℚ ℤ (fun m => ⨁ p : ConvIndex m, convCarrier X Y m p) n) =
        LinearMap.id ∘ₗ
          (DirectSum.lof ℚ ℤ (fun m => ⨁ p : ConvIndex m, convCarrier X Y m p) n)
      refine tensor_ext (T := ⨁ m : ℤ, ⨁ p : ConvIndex m, convCarrier X Y m p)
        X Y fun p x y => ?_
      show fiberMuFwd X Y (fiberMuInv X Y
        (DirectSum.lof ℚ ℤ (fun n => ⨁ p : ConvIndex n, convCarrier X Y n p) n
          (DirectSum.lof ℚ (ConvIndex n) (convCarrier X Y n) p (x ⊗ₜ[ℚ] y)))) =
        DirectSum.lof ℚ ℤ (fun n => ⨁ p : ConvIndex n, convCarrier X Y n p) n
          (DirectSum.lof ℚ (ConvIndex n) (convCarrier X Y n) p (x ⊗ₜ[ℚ] y))
      rw [fiberMuInv_lof_lof, TensorProduct.map_tmul, fiberMuFwd_lof_tmul_lof]
      refine lof_cast_eq p.property ?_
      exact heq_lof_conv (N := convCarrier X Y) p.property rfl HEq.rfl)
    (by
      refine fiberTensor_ext fun i x j y => ?_
      show fiberMuInv X Y (fiberMuFwd X Y
        (DirectSum.lof ℚ ℤ (fun i => (X.component i).carrier) i x ⊗ₜ[ℚ]
          DirectSum.lof ℚ ℤ (fun j => (Y.component j).carrier) j y)) = _
      rw [fiberMuFwd_lof_tmul_lof, fiberMuInv_lof_lof, TensorProduct.map_tmul]
      rfl)

theorem fiberMu_lof_tmul_lof (i j : ℤ) (x : (X.component i).carrier)
    (y : (Y.component j).carrier) :
    fiberMu X Y
        (DirectSum.lof ℚ ℤ (fun i => (X.component i).carrier) i x ⊗ₜ[ℚ]
          DirectSum.lof ℚ ℤ (fun j => (Y.component j).carrier) j y) =
      DirectSum.lof ℚ ℤ (fun n => ⨁ p : ConvIndex n, convCarrier X Y n p) (i + j)
        (DirectSum.lof ℚ (ConvIndex (i + j)) (convCarrier X Y (i + j))
          ⟨(i, j), rfl⟩ (x ⊗ₜ[ℚ] y)) :=
  fiberMuFwd_lof_tmul_lof X Y i j x y

theorem fiberMu_symm_lof_lof (n : ℤ) (p : ConvIndex n) (v : convCarrier X Y n p) :
    (fiberMu X Y).symm
        (DirectSum.lof ℚ ℤ (fun n => ⨁ p : ConvIndex n, convCarrier X Y n p) n
          (DirectSum.lof ℚ (ConvIndex n) (convCarrier X Y n) p v)) =
      TensorProduct.map
        (DirectSum.lof ℚ ℤ (fun i => (X.component i).carrier) p.val.1)
        (DirectSum.lof ℚ ℤ (fun j => (Y.component j).carrier) p.val.2) v :=
  fiberMuInv_lof_lof X Y n p v

end FiberMu

/-! ## The unit comparison ε -/

section FiberEps

/-- The unit comparison of the fiber functor: insert the unit generator at
weight `0`. -/
noncomputable def fiberEpsLin :
    ℚ →ₗ[ℚ] ⨁ n : ℤ, (unitObj.component n).carrier :=
  (DirectSum.lof ℚ ℤ (fun n => (unitObj.component n).carrier) 0) ∘ₗ
    unitη.toLinearMap

theorem fiberEpsLin_bijective : Function.Bijective fiberEpsLin := by
  have h1 : Function.Bijective
      (DirectSum.lof ℚ ℤ (fun n => (unitObj.component n).carrier) 0) :=
    lof_bijective_of_subsingleton 0 fun m hm => unit_component_subsingleton hm
  show Function.Bijective
    ((DirectSum.lof ℚ ℤ (fun n => (unitObj.component n).carrier) 0) ∘ₗ
      unitη.toLinearMap)
  rw [LinearMap.coe_comp]
  exact h1.comp unitη_bijective

/-- **The unit comparison of the fiber functor**, as a linear equivalence. -/
noncomputable def fiberEps : ℚ ≃ₗ[ℚ] ⨁ n : ℤ, (unitObj.component n).carrier :=
  LinearEquiv.ofBijective fiberEpsLin fiberEpsLin_bijective

theorem fiberEps_apply_one :
    fiberEps 1 =
      DirectSum.lof ℚ ℤ (fun n => (unitObj.component n).carrier) 0 unitGen := rfl

theorem fiberEps_symm_lof_unitGen :
    fiberEps.symm
        (DirectSum.lof ℚ ℤ (fun n => (unitObj.component n).carrier) 0 unitGen) =
      1 := by
  rw [← fiberEps_apply_one, LinearEquiv.symm_apply_apply]

end FiberEps

/-! ## The monoidal structure on the fiber functor -/

section FiberMonoidal

/-- The tensorator as an isomorphism in `ModuleCat ℚ`. -/
noncomputable def fiberMuIso (X Y : HodgeFamily.{0}) :
    toModuleCat.obj X ⊗ toModuleCat.obj Y ≅ toModuleCat.obj (tensorObj X Y) :=
  (fiberMu X Y).toModuleIso

theorem fiberMuIso_hom_apply (X Y : HodgeFamily.{0})
    (v : (⨁ i : ℤ, (X.component i).carrier) ⊗[ℚ] ⨁ j : ℤ, (Y.component j).carrier) :
    (fiberMuIso X Y).hom.hom v = fiberMu X Y v := rfl

theorem fiberMuIso_inv_apply (X Y : HodgeFamily.{0})
    (v : ⨁ n : ℤ, ⨁ p : ConvIndex n, convCarrier X Y n p) :
    (fiberMuIso X Y).inv.hom v = (fiberMu X Y).symm v := rfl

/-- The unit comparison as an isomorphism in `ModuleCat ℚ`. -/
noncomputable def fiberEpsIso :
    𝟙_ (ModuleCat.{0} ℚ) ≅ toModuleCat.obj unitObj :=
  fiberEps.toModuleIso

theorem fiberEpsIso_inv_apply (v : ⨁ n : ℤ, (unitObj.component n).carrier) :
    fiberEpsIso.inv.hom v = fiberEps.symm v := rfl

/-- **The core monoidal structure of the fiber functor** for the convolution
tensor product. Built through the oplax constructor `CoreMonoidal.mk'`, whose
axioms are stated on the inverses of `ε` and `μ` — the directions in which
all our structure morphisms (in particular the unitors of `HodgeFamily`) are
explicit. Every axiom is a direct generator computation. -/
noncomputable def toModuleCatCoreMonoidal :
    (toModuleCat : HodgeFamily.{0} ⥤ ModuleCat.{0} ℚ).CoreMonoidal :=
  Functor.CoreMonoidal.mk' fiberEpsIso fiberMuIso
    (μIso_inv_natural_left := by
      intro X Y f X'
      apply ModuleCat.hom_ext
      rw [ModuleCat.hom_comp, ModuleCat.hom_comp]
      refine DirectSum.linearMap_ext ℚ fun n => ?_
      refine tensor_ext X X' fun p x y => ?_
      show (toModuleCat.map f ▷ toModuleCat.obj X').hom
          ((fiberMuIso X X').inv.hom
            (DirectSum.lof ℚ ℤ
              (fun n => ⨁ p : ConvIndex n, convCarrier X X' n p) n
              (DirectSum.lof ℚ (ConvIndex n) (convCarrier X X' n) p
                (x ⊗ₜ[ℚ] y)))) =
        (fiberMuIso Y X').inv.hom
          ((toModuleCat.map (f ▷ X')).hom
            (DirectSum.lof ℚ ℤ
              (fun n => ⨁ p : ConvIndex n, convCarrier X X' n p) n
              (DirectSum.lof ℚ (ConvIndex n) (convCarrier X X' n) p
                (x ⊗ₜ[ℚ] y))))
      rw [fiberMuIso_inv_apply, fiberMu_symm_lof_lof, TensorProduct.map_tmul]
      show ((toModuleCat.map f).hom
            (DirectSum.lof ℚ ℤ (fun i => (X.component i).carrier) p.val.1 x))
            ⊗ₜ[ℚ] (DirectSum.lof ℚ ℤ (fun j => (X'.component j).carrier) p.val.2 y) =
        (fiberMuIso Y X').inv.hom
          ((DirectSum.lmap fun k => ((tensorHom f (𝟙 X')) k).toLinearMap)
            (DirectSum.lof ℚ ℤ
              (fun n => ⨁ p : ConvIndex n, convCarrier X X' n p) n
              (DirectSum.lof ℚ (ConvIndex n) (convCarrier X X' n) p
                (x ⊗ₜ[ℚ] y))))
      rw [DirectSum.lmap_lof, tensorHom_apply_lof_tmul, fiberMuIso_inv_apply,
        fiberMu_symm_lof_lof, TensorProduct.map_tmul]
      show (DirectSum.lmap fun k => (f k).toLinearMap)
            (DirectSum.lof ℚ ℤ (fun i => (X.component i).carrier) p.val.1 x)
            ⊗ₜ[ℚ] (DirectSum.lof ℚ ℤ (fun j => (X'.component j).carrier) p.val.2 y) = _
      rw [DirectSum.lmap_lof]
      rfl)
    (μIso_inv_natural_right := by
      intro X Y X' f
      apply ModuleCat.hom_ext
      rw [ModuleCat.hom_comp, ModuleCat.hom_comp]
      refine DirectSum.linearMap_ext ℚ fun n => ?_
      show ((toModuleCat.obj X' ◁ toModuleCat.map f).hom ∘ₗ
            (fiberMuIso X' X).inv.hom) ∘ₗ
          (DirectSum.lof ℚ ℤ
            (fun m => ⨁ p : ConvIndex m, convCarrier X' X m p) n) =
        ((fiberMuIso X' Y).inv.hom ∘ₗ (toModuleCat.map (X' ◁ f)).hom) ∘ₗ
          (DirectSum.lof ℚ ℤ
            (fun m => ⨁ p : ConvIndex m, convCarrier X' X m p) n)
      refine tensor_ext (T := (⨁ i : ℤ, (X'.component i).carrier) ⊗[ℚ]
          ⨁ j : ℤ, (Y.component j).carrier) X' X fun p w x => ?_
      show (toModuleCat.obj X' ◁ toModuleCat.map f).hom
          ((fiberMuIso X' X).inv.hom
            (DirectSum.lof ℚ ℤ
              (fun m => ⨁ p : ConvIndex m, convCarrier X' X m p) n
              (DirectSum.lof ℚ (ConvIndex n) (convCarrier X' X n) p
                (w ⊗ₜ[ℚ] x)))) =
        (fiberMuIso X' Y).inv.hom
          ((toModuleCat.map (X' ◁ f)).hom
            (DirectSum.lof ℚ ℤ
              (fun m => ⨁ p : ConvIndex m, convCarrier X' X m p) n
              (DirectSum.lof ℚ (ConvIndex n) (convCarrier X' X n) p
                (w ⊗ₜ[ℚ] x))))
      rw [fiberMuIso_inv_apply, fiberMu_symm_lof_lof, TensorProduct.map_tmul]
      show (DirectSum.lof ℚ ℤ (fun i => (X'.component i).carrier) p.val.1 w)
            ⊗ₜ[ℚ] ((DirectSum.lmap fun k => (f k).toLinearMap)
              (DirectSum.lof ℚ ℤ (fun j => (X.component j).carrier) p.val.2 x)) =
        (fiberMuIso X' Y).inv.hom
          ((DirectSum.lmap fun k => ((tensorHom (𝟙 X') f) k).toLinearMap)
            (DirectSum.lof ℚ ℤ
              (fun m => ⨁ p : ConvIndex m, convCarrier X' X m p) n
              (DirectSum.lof ℚ (ConvIndex n) (convCarrier X' X n) p
                (w ⊗ₜ[ℚ] x))))
      rw [DirectSum.lmap_lof, DirectSum.lmap_lof, tensorHom_apply_lof_tmul,
        fiberMuIso_inv_apply, fiberMu_symm_lof_lof, TensorProduct.map_tmul]
      rfl)
    (oplax_associativity := by
      intro X Y Z
      apply ModuleCat.hom_ext
      rw [ModuleCat.hom_comp, ModuleCat.hom_comp, ModuleCat.hom_comp,
        ModuleCat.hom_comp]
      refine DirectSum.linearMap_ext ℚ fun n => ?_
      refine tensor_left_ext X Y Z fun q r x y z => ?_
      show (α_ (toModuleCat.obj X) (toModuleCat.obj Y) (toModuleCat.obj Z)).hom.hom
          (((fiberMuIso X Y).inv ▷ toModuleCat.obj Z).hom
            ((fiberMuIso (tensorObj X Y) Z).inv.hom
              (DirectSum.lof ℚ ℤ
                (fun n => ⨁ q : ConvIndex n, convCarrier (tensorObj X Y) Z n q) n
                (DirectSum.lof ℚ (ConvIndex n)
                  (convCarrier (tensorObj X Y) Z n) q
                  ((DirectSum.lof ℚ (ConvIndex q.val.1)
                    (convCarrier X Y q.val.1) r (x ⊗ₜ[ℚ] y)) ⊗ₜ[ℚ] z))))) =
        (toModuleCat.obj X ◁ (fiberMuIso Y Z).inv).hom
          ((fiberMuIso X (tensorObj Y Z)).inv.hom
            ((toModuleCat.map (α_ X Y Z).hom).hom
              (DirectSum.lof ℚ ℤ
                (fun n => ⨁ q : ConvIndex n, convCarrier (tensorObj X Y) Z n q) n
                (DirectSum.lof ℚ (ConvIndex n)
                  (convCarrier (tensorObj X Y) Z n) q
                  ((DirectSum.lof ℚ (ConvIndex q.val.1)
                    (convCarrier X Y q.val.1) r (x ⊗ₜ[ℚ] y)) ⊗ₜ[ℚ] z)))))
      rw [fiberMuIso_inv_apply, fiberMu_symm_lof_lof, TensorProduct.map_tmul]
      show (α_ (toModuleCat.obj X) (toModuleCat.obj Y) (toModuleCat.obj Z)).hom.hom
          (((fiberMuIso X Y).inv.hom
            (DirectSum.lof ℚ ℤ
              (fun m => ⨁ p : ConvIndex m, convCarrier X Y m p) q.val.1
              (DirectSum.lof ℚ (ConvIndex q.val.1)
                (convCarrier X Y q.val.1) r (x ⊗ₜ[ℚ] y))))
            ⊗ₜ[ℚ] (DirectSum.lof ℚ ℤ (fun k => (Z.component k).carrier) q.val.2 z)) = _
      rw [fiberMuIso_inv_apply, fiberMu_symm_lof_lof, TensorProduct.map_tmul]
      show (DirectSum.lof ℚ ℤ (fun i => (X.component i).carrier) r.val.1 x)
          ⊗ₜ[ℚ] ((DirectSum.lof ℚ ℤ (fun j => (Y.component j).carrier) r.val.2 y)
            ⊗ₜ[ℚ] (DirectSum.lof ℚ ℤ (fun k => (Z.component k).carrier) q.val.2 z)) =
        (toModuleCat.obj X ◁ (fiberMuIso Y Z).inv).hom
          ((fiberMuIso X (tensorObj Y Z)).inv.hom
            ((DirectSum.lmap fun m => ((associatorHom X Y Z) m).toLinearMap)
              (DirectSum.lof ℚ ℤ
                (fun n => ⨁ q : ConvIndex n, convCarrier (tensorObj X Y) Z n q) n
                (DirectSum.lof ℚ (ConvIndex n)
                  (convCarrier (tensorObj X Y) Z n) q
                  ((DirectSum.lof ℚ (ConvIndex q.val.1)
                    (convCarrier X Y q.val.1) r (x ⊗ₜ[ℚ] y)) ⊗ₜ[ℚ] z)))))
      rw [DirectSum.lmap_lof, associatorHom_apply, fiberMuIso_inv_apply,
        fiberMu_symm_lof_lof, TensorProduct.map_tmul]
      show _ = (DirectSum.lof ℚ ℤ (fun i => (X.component i).carrier) r.val.1 x)
          ⊗ₜ[ℚ] ((fiberMuIso Y Z).inv.hom
            (DirectSum.lof ℚ ℤ
              (fun m => ⨁ t : ConvIndex m, convCarrier Y Z m t)
              (r.val.2 + q.val.2)
              (DirectSum.lof ℚ (ConvIndex (r.val.2 + q.val.2))
                (convCarrier Y Z (r.val.2 + q.val.2))
                (assocIdxSnd q r) (y ⊗ₜ[ℚ] z))))
      rw [fiberMuIso_inv_apply, fiberMu_symm_lof_lof, TensorProduct.map_tmul]
      rfl)
    (oplax_left_unitality := by
      intro X
      apply ModuleCat.hom_ext
      rw [ModuleCat.hom_comp, ModuleCat.hom_comp]
      refine DirectSum.linearMap_ext ℚ fun n => ?_
      refine LinearMap.ext fun x => ?_
      show (λ_ (toModuleCat.obj X)).inv.hom
          (DirectSum.lof ℚ ℤ (fun n => (X.component n).carrier) n x) =
        (fiberEpsIso.inv ▷ toModuleCat.obj X).hom
          ((fiberMuIso unitObj X).inv.hom
            ((toModuleCat.map (λ_ X).inv).hom
              (DirectSum.lof ℚ ℤ (fun n => (X.component n).carrier) n x)))
      show (1 : ℚ) ⊗ₜ[ℚ]
          (DirectSum.lof ℚ ℤ (fun n => (X.component n).carrier) n x) =
        (fiberEpsIso.inv ▷ toModuleCat.obj X).hom
          ((fiberMuIso unitObj X).inv.hom
            ((DirectSum.lmap fun k => ((leftUnitorInv X) k).toLinearMap)
              (DirectSum.lof ℚ ℤ (fun n => (X.component n).carrier) n x)))
      rw [DirectSum.lmap_lof]
      show _ = (fiberEpsIso.inv ▷ toModuleCat.obj X).hom
          ((fiberMuIso unitObj X).inv.hom
            (DirectSum.lof ℚ ℤ
              (fun n => ⨁ p : ConvIndex n, convCarrier unitObj X n p) n
              (DirectSum.lof ℚ (ConvIndex n) (convCarrier unitObj X n)
                (leftUnitIdx n) (unitGen ⊗ₜ[ℚ] x))))
      rw [fiberMuIso_inv_apply, fiberMu_symm_lof_lof, TensorProduct.map_tmul]
      show _ = (fiberEpsIso.inv.hom
          (DirectSum.lof ℚ ℤ (fun m => (unitObj.component m).carrier) 0 unitGen))
          ⊗ₜ[ℚ] (DirectSum.lof ℚ ℤ (fun k => (X.component k).carrier) n x)
      rw [fiberEpsIso_inv_apply, fiberEps_symm_lof_unitGen])
    (oplax_right_unitality := by
      intro X
      apply ModuleCat.hom_ext
      rw [ModuleCat.hom_comp, ModuleCat.hom_comp]
      refine DirectSum.linearMap_ext ℚ fun n => ?_
      refine LinearMap.ext fun x => ?_
      show (ρ_ (toModuleCat.obj X)).inv.hom
          (DirectSum.lof ℚ ℤ (fun n => (X.component n).carrier) n x) =
        (toModuleCat.obj X ◁ fiberEpsIso.inv).hom
          ((fiberMuIso X unitObj).inv.hom
            ((toModuleCat.map (ρ_ X).inv).hom
              (DirectSum.lof ℚ ℤ (fun n => (X.component n).carrier) n x)))
      show (DirectSum.lof ℚ ℤ (fun n => (X.component n).carrier) n x) ⊗ₜ[ℚ]
          (1 : ℚ) =
        (toModuleCat.obj X ◁ fiberEpsIso.inv).hom
          ((fiberMuIso X unitObj).inv.hom
            ((DirectSum.lmap fun k => ((rightUnitorInv X) k).toLinearMap)
              (DirectSum.lof ℚ ℤ (fun n => (X.component n).carrier) n x)))
      rw [DirectSum.lmap_lof]
      show _ = (toModuleCat.obj X ◁ fiberEpsIso.inv).hom
          ((fiberMuIso X unitObj).inv.hom
            (DirectSum.lof ℚ ℤ
              (fun n => ⨁ p : ConvIndex n, convCarrier X unitObj n p) n
              (DirectSum.lof ℚ (ConvIndex n) (convCarrier X unitObj n)
                (rightUnitIdx n) (x ⊗ₜ[ℚ] unitGen))))
      rw [fiberMuIso_inv_apply, fiberMu_symm_lof_lof, TensorProduct.map_tmul]
      show _ = (DirectSum.lof ℚ ℤ (fun k => (X.component k).carrier) n x) ⊗ₜ[ℚ]
          (fiberEpsIso.inv.hom
            (DirectSum.lof ℚ ℤ (fun m => (unitObj.component m).carrier) 0 unitGen))
      rw [fiberEpsIso_inv_apply, fiberEps_symm_lof_unitGen])

/-- **The fiber functor is monoidal** for the convolution tensor product
(bundled Mathlib instance). -/
noncomputable instance toModuleCatMonoidal :
    (toModuleCat : HodgeFamily.{0} ⥤ ModuleCat.{0} ℚ).Monoidal :=
  toModuleCatCoreMonoidal.toMonoidal

/-- **The fiber functor is braided** (hence symmetric monoidal, both
categories being symmetric): the tensorator intertwines the convolution
braiding with the braiding of `ℚ`-vector spaces. -/
noncomputable instance toModuleCatBraided :
    (toModuleCat : HodgeFamily.{0} ⥤ ModuleCat.{0} ℚ).Braided where
  braided X Y := by
    apply ModuleCat.hom_ext
    rw [ModuleCat.hom_comp, ModuleCat.hom_comp]
    refine fiberTensor_ext (A := fun i => (X.component i).carrier)
      (B := fun j => (Y.component j).carrier) fun i x j y => ?_
    show (DirectSum.lmap fun k => ((braidingHom X Y) k).toLinearMap)
        (fiberMu X Y
          (DirectSum.lof ℚ ℤ (fun i => (X.component i).carrier) i x ⊗ₜ[ℚ]
            DirectSum.lof ℚ ℤ (fun j => (Y.component j).carrier) j y)) =
      fiberMu Y X
        (DirectSum.lof ℚ ℤ (fun j => (Y.component j).carrier) j y ⊗ₜ[ℚ]
          DirectSum.lof ℚ ℤ (fun i => (X.component i).carrier) i x)
    rw [fiberMu_lof_tmul_lof, DirectSum.lmap_lof, braidingHom_apply_lof_tmul,
      fiberMu_lof_tmul_lof]
    refine lof_cast_eq (show i + j = j + i by omega) ?_
    exact heq_lof_conv (N := convCarrier Y X) (show i + j = j + i by omega)
      rfl HEq.rfl

end FiberMonoidal

/-! ## The dual family -/

section DualObj

theorem subsingleton_dual_of_subsingleton {V : Type u} [AddCommGroup V]
    [Module ℚ V] (h : Subsingleton V) : Subsingleton (Module.Dual ℚ V) :=
  ⟨fun f g => LinearMap.ext fun v => by
    rw [Subsingleton.elim v (0 : V), map_zero, map_zero]⟩

variable (X : HodgeFamily.{u})

/-- **The dual family**: the weight-`n` component is the fixed-weight dual of
the weight-`(-n)` component, so the support is reflected through `n ↦ -n`.
(Reducible, with a structure literal, so that component carriers unfold at
reducible transparency — the same discipline as `tensorObj`.) -/
@[reducible] noncomputable def dualObj : HodgeFamily.{u} where
  component n :=
    { carrier := Module.Dual ℚ (X.component (-n)).carrier
      str := ((X.component (-n)).str.dual).weightCast (neg_neg n) }
  finite_support := (X.finite_support.preimage
      (Set.injOn_of_injective neg_injective)).subset (by
    intro n hn
    show -n ∈ {m : ℤ | ¬ Subsingleton (X.component m).carrier}
    intro hs
    exact hn (subsingleton_dual_of_subsingleton hs))

/-- Subsingleton-ness of components transports along weight equalities. -/
theorem subsingleton_component_congr {a b : ℤ} (h : a = b)
    (hs : Subsingleton (X.component a).carrier) :
    Subsingleton (X.component b).carrier := by subst h; exact hs

end DualObj

/-! ## Component casts along weight equalities -/

section CompCast

variable (X : HodgeFamily.{u})

/-- Transport an element of a component along an equality of weights. -/
noncomputable def compCast : ∀ {a b : ℤ}, a = b →
    ((X.component a).carrier →ₗ[ℚ] (X.component b).carrier)
  | _, _, rfl => LinearMap.id

theorem compCast_self {a : ℤ} (h : a = a) : compCast X h = LinearMap.id := rfl

theorem heq_compCast {a b : ℤ} (h : a = b) (v : (X.component a).carrier) :
    HEq (compCast X h v) v := by subst h; exact HEq.rfl

end CompCast

/-! ## Evaluation -/

section Eval

variable (X : HodgeFamily.{0})

/-- The scalar pairing of a dual-component element against a component
element: the contraction when the weights cancel, `0` otherwise. -/
noncomputable def evalScalar {a b : ℤ}
    (φ : ((dualObj X).component a).carrier) (ξ : (X.component b).carrier) : ℚ :=
  if h : b = -a then φ (compCast X h ξ) else 0

theorem evalScalar_pos {a b : ℤ} (h : b = -a)
    (φ : ((dualObj X).component a).carrier) (ξ : (X.component b).carrier) :
    evalScalar X φ ξ = φ (compCast X h ξ) := dif_pos h

theorem evalScalar_neg {a b : ℤ} (h : ¬ b = -a)
    (φ : ((dualObj X).component a).carrier) (ξ : (X.component b).carrier) :
    evalScalar X φ ξ = 0 := dif_neg h

/-- One summand of the evaluation at weight `0`: contract after transporting
the second factor along the weight cancellation. -/
noncomputable def evalPairLin (a b : ℤ) (h : b = -a) :
    (((dualObj X).component a).carrier ⊗[ℚ] (X.component b).carrier) →ₗ[ℚ] ℚ :=
  (contractLeft ℚ (X.component (-a)).carrier) ∘ₗ
    (LinearMap.lTensor (Module.Dual ℚ (X.component (-a)).carrier) (compCast X h))

theorem evalPairLin_tmul (a b : ℤ) (h : b = -a)
    (φ : ((dualObj X).component a).carrier) (ξ : (X.component b).carrier) :
    evalPairLin X a b h (φ ⊗ₜ[ℚ] ξ) = φ (compCast X h ξ) := by
  show contractLeft ℚ (X.component (-a)).carrier
    ((LinearMap.lTensor (Module.Dual ℚ (X.component (-a)).carrier) (compCast X h))
      (φ ⊗ₜ[ℚ] ξ)) = _
  rw [LinearMap.lTensor_tmul, contractLeft_apply]

/-- The summand evaluation respects the pieces: after transporting along the
weight cancellation this is exactly the fixed-weight `evalHom`. -/
theorem evalPairLin_maps_pieces (a b : ℤ) (h : b = -a) (pq : ℤ × ℤ) :
    (tensorPiece ((dualObj X).component a).str (X.component b).str pq).map
        ((evalPairLin X a b h).baseChange ℂ) ≤ hodgeUnit.H pq := by
  subst h
  have h1 : evalPairLin X a (-a) rfl =
      contractLeft ℚ (X.component (-a)).carrier := by
    show contractLeft ℚ (X.component (-a)).carrier ∘ₗ
        LinearMap.lTensor (Module.Dual ℚ (X.component (-a)).carrier)
          LinearMap.id =
      contractLeft ℚ (X.component (-a)).carrier
    rw [LinearMap.lTensor_id, LinearMap.comp_id]
  rw [h1]
  exact ((X.component (-a)).str).evalHom.maps_pieces pq

/-- The total evaluation at weight `0`, on carriers. -/
noncomputable def evalLin :
    (⨁ p : ConvIndex 0, convCarrier (dualObj X) X 0 p) →ₗ[ℚ] ℚ :=
  DirectSum.toModule ℚ (ConvIndex 0) ℚ fun p =>
    evalPairLin X p.val.1 p.val.2 (by have h := p.property; omega)

theorem evalLin_lof (p : ConvIndex 0) (h : p.val.2 = -p.val.1)
    (v : convCarrier (dualObj X) X 0 p) :
    evalLin X (DirectSum.lof ℚ (ConvIndex 0) (convCarrier (dualObj X) X 0) p v) =
      evalPairLin X p.val.1 p.val.2 h v := by
  show DirectSum.toModule ℚ (ConvIndex 0) ℚ
    (fun p => evalPairLin X p.val.1 p.val.2 (by have h := p.property; omega))
    (DirectSum.lof ℚ (ConvIndex 0) (convCarrier (dualObj X) X 0) p v) = _
  rw [DirectSum.toModule_lof]

/-- Base change of a `toModule` assembly through the direct-sum base-change
equivalence, on the canonical inclusions. -/
theorem toModule_baseChange_lof {ι : Type*} [DecidableEq ι] {M : ι → Type*}
    [∀ i, AddCommGroup (M i)] [∀ i, Module ℚ (M i)] {T : Type*}
    [AddCommGroup T] [Module ℚ T] (f : ∀ i, M i →ₗ[ℚ] T) (i : ι)
    (u : ℂ ⊗[ℚ] M i) :
    (DirectSum.toModule ℚ ι T f).baseChange ℂ
        ((directSumBaseChange M).symm
          (DirectSum.lof ℂ ι (fun i => ℂ ⊗[ℚ] M i) i u)) =
      (f i).baseChange ℂ u := by
  induction u using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul c m =>
      rw [directSumBaseChange_symm_lof_tmul, LinearMap.baseChange_tmul,
        DirectSum.toModule_lof, LinearMap.baseChange_tmul]
  | add a b ha hb =>
      simp only [map_add]
      rw [ha, hb]

theorem evalLin_maps_pieces (pq : ℤ × ℤ) :
    ((convStrTotal (dualObj X) X 0).H pq).map ((evalLin X).baseChange ℂ) ≤
      hodgeUnit.H pq := by
  rw [convStrTotal_H (dualObj X) X 0 pq, Submodule.map_le_iff_le_comap,
    Submodule.map_le_iff_le_comap, directSumPiece_def]
  refine iSup_le fun p => ?_
  intro v hv
  obtain ⟨u, hu, rfl⟩ := Submodule.mem_map.mp hv
  simp only [Submodule.mem_comap]
  rw [show (directSumBaseChange (convCarrier (dualObj X) X 0)).symm.toLinearMap
        (DirectSum.lof ℂ (ConvIndex 0)
          (fun p => ℂ ⊗[ℚ] convCarrier (dualObj X) X 0 p) p u) =
      (directSumBaseChange (convCarrier (dualObj X) X 0)).symm
        (DirectSum.lof ℂ (ConvIndex 0)
          (fun p => ℂ ⊗[ℚ] convCarrier (dualObj X) X 0 p) p u) from rfl,
    show (evalLin X).baseChange ℂ
        ((directSumBaseChange (convCarrier (dualObj X) X 0)).symm
          (DirectSum.lof ℂ (ConvIndex 0)
            (fun p => ℂ ⊗[ℚ] convCarrier (dualObj X) X 0 p) p u)) =
      (evalPairLin X p.val.1 p.val.2
        (by have h := p.property; omega)).baseChange ℂ u from
      toModule_baseChange_lof _ p u]
  exact evalPairLin_maps_pieces X p.val.1 p.val.2
    (by have h := p.property; omega) pq (Submodule.mem_map_of_mem hu)

/-- The weight-`0` evaluation as a morphism of Hodge structures into the
Tate structure `ℚ(0)`. -/
noncomputable def evalHomAux :
    HodgeHom (convStrTotal (dualObj X) X 0) hodgeUnit where
  toLinearMap := evalLin X
  maps_pieces := evalLin_maps_pieces X

/-- The weight-`n` component of the evaluation morphism, given `n = 0`. -/
noncomputable def evalComp :
    ∀ (n : ℤ), n = 0 →
      ((tensorObj (dualObj X) X).component n ⟶ unitObj.component n)
  | _, rfl =>
    @CategoryStruct.comp (HodgeStructCat.{0} 0) _
      ((tensorObj (dualObj X) X).component 0)
      (HodgeStructCat.of ℚ hodgeUnit)
      (unitObj.component 0)
      (evalHomAux X) unitη

/-- **Evaluation as a morphism of weight families**: the contraction
`X^∨ ⊗ X ⟶ 𝟙`, concentrated in weight `0`. -/
noncomputable def evalFam : tensorObj (dualObj X) X ⟶ unitObj :=
  fun n => if h : n = 0 then evalComp X n h else 0

theorem evalFam_zero : evalFam X 0 = evalComp X 0 rfl := dif_pos rfl

theorem evalFam_of_ne {n : ℤ} (h : n ≠ 0) : evalFam X n = 0 := dif_neg h

/-- The generator of the unit component at an arbitrary weight: the unit
generator at weight `0`, and `0` elsewhere. -/
noncomputable def unitGenCast : ∀ {m : ℤ}, m = 0 → (unitObj.component m).carrier
  | _, rfl => unitGen

noncomputable def unitGenAt (m : ℤ) : (unitObj.component m).carrier :=
  if h : m = 0 then unitGenCast h else 0

theorem unitGenAt_zero : unitGenAt 0 = unitGen := dif_pos rfl

theorem unitGenAt_of_ne {m : ℤ} (h : m ≠ 0) : unitGenAt m = 0 := dif_neg h

theorem heq_unitGenAt {m : ℤ} (h : m = 0) : HEq (unitGenAt m) unitGen := by
  subst h
  exact heq_of_eq unitGenAt_zero

/-- **Generator evaluation of the evaluation morphism**, at every weight:
the value is the scalar pairing times the unit generator. -/
theorem evalFam_apply_lof (m : ℤ) (B : ConvIndex m)
    (φ : ((dualObj X).component B.val.1).carrier)
    (ξ : (X.component B.val.2).carrier) :
    (evalFam X m).toLinearMap
        (DirectSum.lof ℚ (ConvIndex m) (convCarrier (dualObj X) X m) B
          (φ ⊗ₜ[ℚ] ξ)) =
      evalScalar X φ ξ • unitGenAt m := by
  by_cases hm : m = 0
  · subst hm
    rw [evalFam_zero]
    show unitη.toLinearMap
        (evalLin X
          (DirectSum.lof ℚ (ConvIndex 0) (convCarrier (dualObj X) X 0) B
            (φ ⊗ₜ[ℚ] ξ))) =
      evalScalar X φ ξ • unitGenAt 0
    have hB : B.val.2 = -B.val.1 := by have h := B.property; omega
    rw [evalLin_lof X B hB, evalPairLin_tmul X B.val.1 B.val.2 hB φ ξ,
      evalScalar_pos X hB φ ξ, unitGenAt_zero,
      show unitGen = unitη.toLinearMap unitOne from rfl, ← map_smul]
    congr 1
    show φ (compCast X hB ξ) = φ (compCast X hB ξ) • (1 : ℚ)
    rw [smul_eq_mul, mul_one]
  · rw [evalFam_of_ne X hm, unitGenAt_of_ne hm, smul_zero,
      HodgeStructCat.zero_toLinearMap']
    rfl

end Eval

/-! ## Coevaluation -/

section Coeval

variable (X : HodgeFamily.{0})

/-- The coevaluation support: the weights `k` whose dual-side component is
non-trivial. -/
noncomputable def coevSupport : Finset ℤ :=
  X.finite_support.toFinset.image fun m => -m

theorem mem_coevSupport_of_not_subsingleton {k : ℤ}
    (h : ¬ Subsingleton (X.component (-k)).carrier) : k ∈ coevSupport X := by
  rw [coevSupport, Finset.mem_image]
  exact ⟨-k, by rw [Set.Finite.mem_toFinset]; exact h, by omega⟩

theorem subsingleton_of_notMem_coevSupport {k : ℤ}
    (h : k ∉ coevSupport X) : Subsingleton (X.component (-k)).carrier := by
  by_contra hs
  exact h (mem_coevSupport_of_not_subsingleton X hs)

/-- The convolution index of the coevaluation summand at dual-weight `k`. -/
abbrev coevIdx (k : ℤ) : ConvIndex 0 := ⟨(-k, k), neg_add_cancel k⟩

/-- The total coevaluation at weight `0`, on carriers: the sum over the
support of the fixed-weight coevaluation elements, inserted at the
splittings `(-k, k)`. -/
noncomputable def coevLin :
    ℚ →ₗ[ℚ] ⨁ p : ConvIndex 0, convCarrier X (dualObj X) 0 p :=
  ∑ k ∈ coevSupport X,
    (DirectSum.lof ℚ (ConvIndex 0) (convCarrier X (dualObj X) 0) (coevIdx k)) ∘ₗ
      (coevaluation ℚ (X.component (-k)).carrier)

theorem coevLin_apply_one :
    coevLin X 1 =
      ∑ k ∈ coevSupport X,
        DirectSum.lof ℚ (ConvIndex 0) (convCarrier X (dualObj X) 0) (coevIdx k)
          (coevaluation ℚ (X.component (-k)).carrier 1) := by
  rw [coevLin, LinearMap.sum_apply]
  rfl

theorem coevLin_maps_pieces (pq : ℤ × ℤ) :
    (hodgeUnit.H pq).map ((coevLin X).baseChange ℂ) ≤
      (convStrTotal X (dualObj X) 0).H pq := by
  by_cases hpq : pq = ((0 : ℤ), (0 : ℤ))
  · subst hpq
    rw [hodgeUnit_H, if_pos rfl, Submodule.map_top]
    intro w hw
    obtain ⟨u, rfl⟩ := LinearMap.mem_range.mp hw
    have hu : u = (TensorProduct.rid ℚ ℂ) u ⊗ₜ[ℚ] (1 : ℚ) := by
      conv_lhs => rw [← (TensorProduct.rid ℚ ℂ).symm_apply_apply u]
      rw [TensorProduct.rid_symm_apply]
    rw [hu,
      show ((TensorProduct.rid ℚ ℂ) u) ⊗ₜ[ℚ] (1 : ℚ) =
          ((TensorProduct.rid ℚ ℂ) u) • ((1 : ℂ) ⊗ₜ[ℚ] (1 : ℚ)) by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one],
      map_smul]
    refine Submodule.smul_mem _ _ ?_
    rw [LinearMap.baseChange_tmul, coevLin_apply_one, TensorProduct.tmul_sum]
    refine Submodule.sum_mem _ fun k _ => ?_
    rw [← directSumBaseChange_symm_lof_tmul, convStrTotal_H]
    refine Submodule.mem_map.mpr ⟨_, ?_, rfl⟩
    rw [directSumPiece_def]
    refine (le_iSup (fun p => ((convStr X (dualObj X) 0 p).H ((0 : ℤ), (0 : ℤ))).map
        (DirectSum.lof ℂ (ConvIndex 0)
          (fun p => ℂ ⊗[ℚ] convCarrier X (dualObj X) 0 p) p)) (coevIdx k))
      (Submodule.mem_map_of_mem ?_)
    show (1 : ℂ) ⊗ₜ[ℚ] (coevaluation ℚ (X.component (-k)).carrier 1) ∈
      tensorPiece (X.component (-k)).str
        (((X.component (-k)).str.dual).weightCast (neg_neg k)) ((0 : ℤ), (0 : ℤ))
    have h1 : ((1 : ℂ) ⊗ₜ[ℚ] (1 : ℚ)) ∈ hodgeUnit.H ((0 : ℤ), (0 : ℤ)) := by
      rw [hodgeUnit_H, if_pos rfl]
      trivial
    have h2 := ((X.component (-k)).str).coevalHom.maps_pieces ((0 : ℤ), (0 : ℤ))
      (Submodule.mem_map_of_mem h1)
    rw [QHodgeStructure.coevalHom_toLinearMap] at h2
    rw [show (coevaluation ℚ (X.component (-k)).carrier).baseChange ℂ
          ((1 : ℂ) ⊗ₜ[ℚ] (1 : ℚ)) =
        (1 : ℂ) ⊗ₜ[ℚ] (coevaluation ℚ (X.component (-k)).carrier 1) from by
      rw [LinearMap.baseChange_tmul]] at h2
    exact h2
  · rw [hodgeUnit_H, if_neg hpq, Submodule.map_bot]
    exact bot_le

/-- The weight-`0` coevaluation as a morphism of Hodge structures from the
Tate structure `ℚ(0)`. -/
noncomputable def coevHomAux :
    HodgeHom hodgeUnit (convStrTotal X (dualObj X) 0) where
  toLinearMap := coevLin X
  maps_pieces := coevLin_maps_pieces X

/-- The weight-`n` component of the coevaluation morphism, given `n = 0`. -/
noncomputable def coevComp :
    ∀ (n : ℤ), n = 0 →
      (unitObj.component n ⟶ (tensorObj X (dualObj X)).component n)
  | _, rfl =>
    @CategoryStruct.comp (HodgeStructCat.{0} 0) _
      (unitObj.component 0)
      (HodgeStructCat.of ℚ hodgeUnit)
      ((tensorObj X (dualObj X)).component 0)
      (eqToHom (singleObj_component_self (HodgeStructCat.of ℚ hodgeUnit)))
      (coevHomAux X)

/-- **Coevaluation as a morphism of weight families**: `𝟙 ⟶ X ⊗ X^∨`,
concentrated in weight `0`. -/
noncomputable def coevFam : unitObj ⟶ tensorObj X (dualObj X) :=
  fun n => if h : n = 0 then coevComp X n h else 0

theorem coevFam_zero : coevFam X 0 = coevComp X 0 rfl := dif_pos rfl

theorem coevFam_of_ne {n : ℤ} (h : n ≠ 0) : coevFam X n = 0 := dif_neg h

/-- Generator evaluation of the coevaluation morphism at weight `0`. -/
theorem coevFam_apply_unitGen :
    (coevFam X 0).toLinearMap unitGen =
      ∑ k ∈ coevSupport X,
        DirectSum.lof ℚ (ConvIndex 0) (convCarrier X (dualObj X) 0) (coevIdx k)
          (coevaluation ℚ (X.component (-k)).carrier 1) := by
  rw [coevFam_zero]
  show coevLin X
      ((eqToHom (singleObj_component_self
        (HodgeStructCat.of ℚ hodgeUnit))).toLinearMap unitGen) = _
  have h1 : (eqToHom (singleObj_component_self
      (HodgeStructCat.of ℚ hodgeUnit))).toLinearMap unitGen = (1 : ℚ) := by
    have h2 : (eqToHom (singleObj_component_self
          (HodgeStructCat.of ℚ hodgeUnit)).symm ≫
        eqToHom (singleObj_component_self (HodgeStructCat.of ℚ hodgeUnit))) =
        𝟙 (HodgeStructCat.of ℚ hodgeUnit) := by
      rw [eqToHom_trans, eqToHom_refl]
    have h3 := congrArg HodgeHom.toLinearMap h2
    exact LinearMap.congr_fun h3 unitOne
  rw [h1, coevLin_apply_one]

end Coeval

/-! ## Generator helpers for the zigzag identities -/

section ZigHelpers

/-- `HEq` congruence for `⊗ₜ` in both factors, along two ℤ-parametrized
families of carriers. -/
theorem heq_tmul_both {C D : ℤ → Type u}
    [∀ m, AddCommGroup (C m)] [∀ m, Module ℚ (C m)]
    [∀ m, AddCommGroup (D m)] [∀ m, Module ℚ (D m)]
    {a a' b b' : ℤ} (ha : a = a') (hb : b = b')
    {x : C a} {x' : C a'} (hx : HEq x x') {y : D b} {y' : D b'}
    (hy : HEq y y') : HEq (x ⊗ₜ[ℚ] y) (x' ⊗ₜ[ℚ] y') := by
  subst ha
  subst hb
  rw [eq_of_heq hx, eq_of_heq hy]

variable (X : HodgeFamily.{u})

theorem id_component_apply (m : ℤ) (v : (X.component m).carrier) :
    ((𝟙 X : X ⟶ X) m).toLinearMap v = v := rfl

theorem leftUnitorInv_apply' (X : HodgeFamily.{0}) (n : ℤ)
    (v : (X.component n).carrier) :
    ((leftUnitorInv X) n).toLinearMap v =
      DirectSum.lof ℚ (ConvIndex n) (convCarrier unitObj X n) (leftUnitIdx n)
        (unitGen ⊗ₜ[ℚ] v) := rfl

theorem rightUnitorInv_apply' (X : HodgeFamily.{0}) (n : ℤ)
    (v : (X.component n).carrier) :
    ((rightUnitorInv X) n).toLinearMap v =
      DirectSum.lof ℚ (ConvIndex n) (convCarrier X unitObj n) (rightUnitIdx n)
        (v ⊗ₜ[ℚ] unitGen) := rfl

/-- The fixed-weight coevaluation element over the rational basis
(zeta-reduced form of `coevaluation_apply_one`). -/
theorem coevaluation_one_expand (V : Type u) [AddCommGroup V] [Module ℚ V]
    [Module.Finite ℚ V] :
    coevaluation ℚ V 1 = ∑ i : Basis.ofVectorSpaceIndex ℚ V,
      (Basis.ofVectorSpace ℚ V) i ⊗ₜ[ℚ] (Basis.ofVectorSpace ℚ V).coord i := by
  rw [coevaluation_apply_one]

end ZigHelpers

/-! ## The associator inverse on generators -/

section AssociatorInv

variable (X Y Z : HodgeFamily.{u})

theorem associator_inv_apply_lof (n : ℤ) (s : ConvIndex n)
    (t : ConvIndex s.val.2) (x : (X.component s.val.1).carrier)
    (y : (Y.component t.val.1).carrier) (z : (Z.component t.val.2).carrier) :
    ((associator X Y Z).inv n).toLinearMap
        (DirectSum.lof ℚ (ConvIndex n) (convCarrier X (tensorObj Y Z) n) s
          (x ⊗ₜ[ℚ]
            DirectSum.lof ℚ (ConvIndex s.val.2) (convCarrier Y Z s.val.2) t
              (y ⊗ₜ[ℚ] z))) =
      DirectSum.lof ℚ (ConvIndex n) (convCarrier (tensorObj X Y) Z n)
        (assocIdxFstInv s t)
        ((DirectSum.lof ℚ (ConvIndex (assocIdxFstInv s t).val.1)
          (convCarrier X Y (assocIdxFstInv s t).val.1) (assocIdxSndInv s t)
          (x ⊗ₜ[ℚ] y)) ⊗ₜ[ℚ] z) := by
  have hfwd : (associatorHom X Y Z n).toLinearMap
      (DirectSum.lof ℚ (ConvIndex n) (convCarrier (tensorObj X Y) Z n)
        (assocIdxFstInv s t)
        ((DirectSum.lof ℚ (ConvIndex (assocIdxFstInv s t).val.1)
          (convCarrier X Y (assocIdxFstInv s t).val.1) (assocIdxSndInv s t)
          (x ⊗ₜ[ℚ] y)) ⊗ₜ[ℚ] z)) =
      DirectSum.lof ℚ (ConvIndex n) (convCarrier X (tensorObj Y Z) n) s
        (x ⊗ₜ[ℚ]
          DirectSum.lof ℚ (ConvIndex s.val.2) (convCarrier Y Z s.val.2) t
            (y ⊗ₜ[ℚ] z)) := by
    rw [associatorHom_apply]
    refine lof_cast_eq ?_ ?_
    · exact Subtype.ext (Prod.ext rfl t.property)
    refine heq_tmul_right
      (C := fun m => ⨁ t' : ConvIndex m, convCarrier Y Z m t')
      (show t.val.1 + t.val.2 = s.val.2 from t.property) x ?_
    exact heq_lof_conv (N := convCarrier Y Z) t.property rfl HEq.rfl
  have hcomp : ((associator X Y Z).inv n).toLinearMap ∘ₗ
      ((associator X Y Z).hom n).toLinearMap = LinearMap.id :=
    congrArg HodgeHom.toLinearMap (congrFun (associator X Y Z).hom_inv_id n)
  calc ((associator X Y Z).inv n).toLinearMap
        (DirectSum.lof ℚ (ConvIndex n) (convCarrier X (tensorObj Y Z) n) s
          (x ⊗ₜ[ℚ]
            DirectSum.lof ℚ (ConvIndex s.val.2) (convCarrier Y Z s.val.2) t
              (y ⊗ₜ[ℚ] z)))
      = ((associator X Y Z).inv n).toLinearMap
          ((associatorHom X Y Z n).toLinearMap
            (DirectSum.lof ℚ (ConvIndex n) (convCarrier (tensorObj X Y) Z n)
              (assocIdxFstInv s t)
              ((DirectSum.lof ℚ (ConvIndex (assocIdxFstInv s t).val.1)
                (convCarrier X Y (assocIdxFstInv s t).val.1)
                (assocIdxSndInv s t) (x ⊗ₜ[ℚ] y)) ⊗ₜ[ℚ] z))) := by
        rw [hfwd]
    _ = _ := LinearMap.congr_fun hcomp _

end AssociatorInv

/-! ## The zigzag identities -/

section ZigZag

variable (X : HodgeFamily.{0})

set_option maxHeartbeats 1600000 in
/-- The surviving summand of the first zigzag, on an elementary coevaluation
vector. -/
theorem zig1_term (n : ℤ) (x : (X.component n).carrier)
    (b : (X.component (-(-n))).carrier)
    (φ : ((dualObj X).component (-n)).carrier) :
    (tensorHom (𝟙 X) (evalFam X) n).toLinearMap
        ((associatorHom X (dualObj X) X n).toLinearMap
          (DirectSum.lof ℚ (ConvIndex n)
            (convCarrier (tensorObj X (dualObj X)) X n) (leftUnitIdx n)
            ((DirectSum.lof ℚ (ConvIndex 0) (convCarrier X (dualObj X) 0)
              (coevIdx (-n)) (b ⊗ₜ[ℚ] φ)) ⊗ₜ[ℚ] x))) =
      DirectSum.lof ℚ (ConvIndex n) (convCarrier X unitObj n)
        (assocIdxFst (leftUnitIdx n) (coevIdx (-n)))
        ((φ (compCast X (show (n : ℤ) = -(-n) by omega) x) • b) ⊗ₜ[ℚ]
          unitGenAt (-n + n)) := by
  rw [associatorHom_apply, tensorHom_apply_lof_tmul, id_component_apply,
    evalFam_apply_lof, evalScalar_pos X (show (n : ℤ) = -(-n) by omega),
    TensorProduct.tmul_smul, TensorProduct.smul_tmul']

set_option maxHeartbeats 1600000 in
/-- The surviving summand of the second zigzag, on an elementary coevaluation
vector. -/
theorem zig2_term (n : ℤ) (φ : ((dualObj X).component n).carrier)
    (b : (X.component (-n)).carrier) (ψ : ((dualObj X).component n).carrier) :
    (tensorHom (evalFam X) (𝟙 (dualObj X)) n).toLinearMap
        (((associator (dualObj X) X (dualObj X)).inv n).toLinearMap
          (DirectSum.lof ℚ (ConvIndex n)
            (convCarrier (dualObj X) (tensorObj X (dualObj X)) n)
            (rightUnitIdx n)
            (φ ⊗ₜ[ℚ] DirectSum.lof ℚ (ConvIndex 0)
              (convCarrier X (dualObj X) 0) (coevIdx n) (b ⊗ₜ[ℚ] ψ)))) =
      DirectSum.lof ℚ (ConvIndex n) (convCarrier unitObj (dualObj X) n)
        (assocIdxFstInv (rightUnitIdx n) (coevIdx n))
        (unitGenAt (n + -n) ⊗ₜ[ℚ] (φ b • ψ)) := by
  rw [associator_inv_apply_lof, tensorHom_apply_lof_tmul, id_component_apply,
    evalFam_apply_lof, evalScalar_pos X (show (-n : ℤ) = -n from rfl),
    compCast_self, LinearMap.id_apply, TensorProduct.smul_tmul]

set_option maxHeartbeats 1600000 in
/-- **The first zigzag**, in explicit inverse-unitor form:
`λ⁻¹ ≫ (coev ▷ X) ≫ α ≫ (X ◁ ev) = ρ⁻¹`. -/
theorem zig_eval_coeval :
    leftUnitorInv X ≫
        tensorHom (coevFam X) (𝟙 X) ≫
          associatorHom X (dualObj X) X ≫ tensorHom (𝟙 X) (evalFam X) =
      rightUnitorInv X := by
  refine hom_ext fun n => ?_
  refine HodgeStructCat.hom_ext (LinearMap.ext fun x => ?_)
  show (tensorHom (𝟙 X) (evalFam X) n).toLinearMap
      ((associatorHom X (dualObj X) X n).toLinearMap
        ((tensorHom (coevFam X) (𝟙 X) n).toLinearMap
          (((leftUnitorInv X) n).toLinearMap x))) =
    ((rightUnitorInv X) n).toLinearMap x
  rw [leftUnitorInv_apply', rightUnitorInv_apply', tensorHom_apply_lof_tmul,
    id_component_apply, coevFam_apply_unitGen, TensorProduct.sum_tmul]
  simp only [map_sum]
  refine (Finset.sum_eq_single (-n) ?_ ?_).trans ?_
  · intro k _ hkn
    generalize (coevaluation ℚ (X.component (-k)).carrier) 1 = w
    induction w using TensorProduct.induction_on with
    | zero => simp only [map_zero, TensorProduct.zero_tmul]
    | tmul b φ =>
        rw [associatorHom_apply, tensorHom_apply_lof_tmul, id_component_apply,
          evalFam_apply_lof,
          evalScalar_neg X (show ¬ (n : ℤ) = -k by omega),
          zero_smul, TensorProduct.tmul_zero, map_zero]
    | add w1 w2 h1 h2 =>
        simp only [TensorProduct.add_tmul, map_add]
        rw [h1, h2, add_zero]
  · intro hns
    have hsub : Subsingleton (X.component n).carrier :=
      subsingleton_component_congr X (show -(-n) = n by omega)
        (subsingleton_of_notMem_coevSupport X hns)
    rw [show (x : (X.component n).carrier) = 0 from @Subsingleton.elim _ hsub _ _]
    simp only [map_zero, TensorProduct.tmul_zero]
  · rw [coevaluation_one_expand, map_sum, TensorProduct.sum_tmul]
    simp only [map_sum]
    refine (Finset.sum_congr rfl fun i _ =>
      zig1_term X n x ((Basis.ofVectorSpace ℚ (X.component (-(-n))).carrier) i)
        ((Basis.ofVectorSpace ℚ (X.component (-(-n))).carrier).coord i)).trans ?_
    rw [← map_sum, ← TensorProduct.sum_tmul]
    simp only [Basis.coord_apply]
    rw [Basis.sum_repr]
    refine lof_cast_eq ?_ ?_
    · exact Subtype.ext (Prod.ext (show -(-n) = n by omega)
        (show -n + n = 0 by omega))
    · exact heq_tmul_both (C := fun m => (X.component m).carrier)
        (D := fun m => (unitObj.component m).carrier)
        (show -(-n) = n by omega) (show -n + n = 0 by omega)
        (heq_compCast X (show (n : ℤ) = -(-n) by omega) x)
        (heq_unitGenAt (show -n + n = 0 by omega))

set_option maxHeartbeats 1600000 in
/-- **The second zigzag**, in explicit inverse-unitor form:
`ρ⁻¹ ≫ (X^∨ ◁ coev) ≫ α⁻¹ ≫ (ev ▷ X^∨) = λ⁻¹`. -/
theorem zig_coeval_eval :
    rightUnitorInv (dualObj X) ≫
        tensorHom (𝟙 (dualObj X)) (coevFam X) ≫
          (associator (dualObj X) X (dualObj X)).inv ≫
            tensorHom (evalFam X) (𝟙 (dualObj X)) =
      leftUnitorInv (dualObj X) := by
  refine hom_ext fun n => ?_
  refine HodgeStructCat.hom_ext (LinearMap.ext fun φ => ?_)
  show (tensorHom (evalFam X) (𝟙 (dualObj X)) n).toLinearMap
      (((associator (dualObj X) X (dualObj X)).inv n).toLinearMap
        ((tensorHom (𝟙 (dualObj X)) (coevFam X) n).toLinearMap
          (((rightUnitorInv (dualObj X)) n).toLinearMap φ))) =
    ((leftUnitorInv (dualObj X)) n).toLinearMap φ
  rw [rightUnitorInv_apply', leftUnitorInv_apply', tensorHom_apply_lof_tmul,
    id_component_apply, coevFam_apply_unitGen, TensorProduct.tmul_sum]
  simp only [map_sum]
  refine (Finset.sum_eq_single n ?_ ?_).trans ?_
  · intro k _ hkn
    generalize (coevaluation ℚ (X.component (-k)).carrier) 1 = w
    induction w using TensorProduct.induction_on with
    | zero => simp only [map_zero, TensorProduct.tmul_zero]
    | tmul b ψ =>
        rw [associator_inv_apply_lof, tensorHom_apply_lof_tmul,
          id_component_apply, evalFam_apply_lof,
          evalScalar_neg X (show ¬ (-k : ℤ) = -n by omega),
          zero_smul, TensorProduct.zero_tmul, map_zero]
    | add w1 w2 h1 h2 =>
        simp only [TensorProduct.tmul_add, map_add]
        rw [h1, h2, add_zero]
  · intro hns
    haveI hsub : Subsingleton (X.component (-n)).carrier :=
      subsingleton_of_notMem_coevSupport X hns
    rw [show (coevaluation ℚ (X.component (-n)).carrier) 1 = 0 from
      Subsingleton.elim _ _]
    simp only [map_zero, TensorProduct.tmul_zero]
  · rw [coevaluation_one_expand, map_sum, TensorProduct.tmul_sum]
    simp only [map_sum]
    refine (Finset.sum_congr rfl fun i _ =>
      zig2_term X n φ ((Basis.ofVectorSpace ℚ (X.component (-n)).carrier) i)
        ((Basis.ofVectorSpace ℚ (X.component (-n)).carrier).coord i)).trans ?_
    rw [← map_sum, ← TensorProduct.tmul_sum,
      Basis.sum_dual_apply_smul_coord]
    refine lof_cast_eq ?_ ?_
    · exact Subtype.ext (Prod.ext (show n + -n = 0 by omega)
        (rfl : (n : ℤ) = n))
    · exact heq_tmul_both (C := fun m => (unitObj.component m).carrier)
        (D := fun m => ((dualObj X).component m).carrier)
        (show n + -n = 0 by omega) (rfl : (n : ℤ) = n)
        (heq_unitGenAt (show n + -n = 0 by omega)) HEq.rfl

end ZigZag

/-! ## The rigid structure -/

section Rigid

/-- **Every object of `HodgeFamily.{0}` is exactly paired with its dual
family**: evaluation and coevaluation satisfy the two triangle identities. -/
noncomputable instance exactPairing (X : HodgeFamily.{0}) :
    ExactPairing X (dualObj X) where
  coevaluation' := coevFam X
  evaluation' := evalFam X
  coevaluation_evaluation' := by
    rw [← cancel_epi (ρ_ (dualObj X)).inv, Iso.inv_hom_id_assoc]
    exact zig_coeval_eval X
  evaluation_coevaluation' := by
    rw [← cancel_epi (λ_ X).inv, Iso.inv_hom_id_assoc]
    exact zig_eval_coeval X

/-- Every object of `HodgeFamily.{0}` has a right dual. -/
noncomputable instance hasRightDual (X : HodgeFamily.{0}) : HasRightDual X :=
  ⟨dualObj X⟩

/-- **The category of finitely-supported weight families is right rigid.** -/
noncomputable instance rightRigidCategory :
    RightRigidCategory (HodgeFamily.{0}) where

/-- **The category of finitely-supported weight families of pure rational
Hodge structures is rigid**: every object is dualizable, as a bundled
Mathlib instance (left duals from right duals through the braiding). -/
noncomputable instance rigidCategory : RigidCategory (HodgeFamily.{0}) :=
  BraidedCategory.rigidCategoryOfRightRigidCategory

end Rigid

end HodgeFamily

#check @HodgeFamily.dualObj
#check @HodgeFamily.evalFam
#check @HodgeFamily.coevFam
#check @HodgeFamily.exactPairing
#check @HodgeFamily.hasRightDual
#check @HodgeFamily.rightRigidCategory
#check @HodgeFamily.rigidCategory
#check @HodgeFamily.fiberMu
#check @HodgeFamily.fiberEps
#check @HodgeFamily.toModuleCatCoreMonoidal
#check @HodgeFamily.toModuleCatMonoidal
#check @HodgeFamily.toModuleCatBraided

end HodgePilot
