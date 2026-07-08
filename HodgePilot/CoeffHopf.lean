import HodgePilot.CoeffCoalgebra
import Mathlib.RingTheory.Bialgebra.Basic
import Mathlib.Algebra.Category.BialgCat.Basic
import Mathlib.Algebra.Category.CommBialgCat
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.Tactic.FastInstance

/-! # The coefficient bialgebra of the tensor-word diagram

Stage 4 (B4) of the reconstruction campaign (`reconstruction_design_memo.md`
§6; Stage-3 substrate and handoff in `coeffcoalgebra_design_memo.md` §4). The
coefficient coalgebra `mtCoalgebra V` of the tensor-word diagram of a single
weight-0 rational Hodge structure `V` (built in `CoeffCoalgebra.lean` as the
coend `∫^{(a,b)} (F T^{a,b})^∨ ⊗ F T^{a,b}` of matrix coefficients of the
fiber functor) is upgraded to a **commutative bialgebra over `ℚ`**:

* **multiplication** is induced by the tensor product of Hodge structures —
  on `(p, q)`-components it is `dualDistrib` on the functionals and the image
  of the *word-concatenation isomorphism* `wordConcat V p q :
  word V p ⊗ word V q ≅ word V (p + q)` on the vectors, followed by the
  matrix-coefficient map at the concatenated word; the two-coend descent is
  performed by two nested `coend.desc` (curried through the Hom-module),
  substituting for the coend Fubini the pin does not have — all of this is
  built **generically** over a packet of *concatenation data*
  (`CoeffMulData`) on an abstract diagram `F : J ⥤ ModuleCat k`, so that
  every descent computation happens against opaque carriers, and the word
  diagram only ever discharges definitional fiber obligations;
* **unit** is `mtUnit V`, the matrix coefficient of the identity of the empty
  word (Stage-3 hook, with `coeffCounit_mtUnit` already in place);
* all multiplicative laws (associativity, unitality, commutativity) are
  generator computations absorbed by the coend relations: any two parsings of
  a concatenation differ by a morphism *between word objects*, so
  `matrixCoeff_naturality` at that morphism — no symmetric-coherence tactic
  is ever needed;
* the bialgebra compatibilities: `ε` is multiplicative by evaluation of
  `dualDistrib`, and `Δ` is multiplicative through the **basis-transport
  lemma** `comulComponent_apply_basis` (matrix-coefficient duplication is
  basis-independent), applied to the product basis carried through
  `wordConcat`.

Main results: `CommRing (mtCoalgebra V)`, `Algebra ℚ (mtCoalgebra V)`
(sharing the coend module structure on the nose), **`Bialgebra ℚ
(mtCoalgebra V)`**, and the bundled objects `mtBialgObj V : BialgCat ℚ` and
`mtCommBialgObj V : CommBialgCat ℚ`.

The antipode (Hopf structure via duals of Hodge structures) is the declared
next stage and is **not** constructed here; nothing in this file claims a
Hopf algebra, a group scheme, or any reconstruction statement. -/

open CategoryTheory Limits Opposite Module MonoidalCategory

open scoped TensorProduct

universe v

noncomputable section

namespace HodgePilot

/-! ## Dual-distribution helpers

Interaction of `TensorProduct.dualDistrib` with maps, the symmetry, the
associator and the unitors — the linear-algebra identities through which the
functional legs of all multiplication laws factor. -/

section DualDistrib

variable {k : Type*} [CommRing k]
variable {M M' N N' P : Type*}
  [AddCommGroup M] [Module k M] [AddCommGroup M'] [Module k M']
  [AddCommGroup N] [Module k N] [AddCommGroup N'] [Module k N']
  [AddCommGroup P] [Module k P]

/-- Naturality of `dualDistrib`: distributing composed functionals is
distributing and precomposing with the tensor product of the maps. -/
theorem dualDistrib_comp (ψ : Module.Dual k M') (χ : Module.Dual k N')
    (u : M →ₗ[k] M') (w : N →ₗ[k] N') :
    TensorProduct.dualDistrib k M N ((ψ ∘ₗ u) ⊗ₜ[k] (χ ∘ₗ w)) =
      TensorProduct.dualDistrib k M' N' (ψ ⊗ₜ[k] χ) ∘ₗ TensorProduct.map u w := by
  apply TensorProduct.ext'
  intro m n
  simp

/-- `dualDistrib` intertwines the symmetry with the swap of functionals. -/
theorem dualDistrib_comp_comm (f : Module.Dual k M) (g : Module.Dual k N) :
    TensorProduct.dualDistrib k N M (g ⊗ₜ[k] f) ∘ₗ
        (TensorProduct.comm k M N).toLinearMap =
      TensorProduct.dualDistrib k M N (f ⊗ₜ[k] g) := by
  apply TensorProduct.ext'
  intro m n
  simp [mul_comm]

/-- `dualDistrib` intertwines the associator with the reassociation of
functionals. -/
theorem dualDistrib_comp_assoc (f : Module.Dual k M) (g : Module.Dual k N)
    (h : Module.Dual k P) :
    TensorProduct.dualDistrib k M (N ⊗[k] P)
        (f ⊗ₜ[k] TensorProduct.dualDistrib k N P (g ⊗ₜ[k] h)) ∘ₗ
        (TensorProduct.assoc k M N P).toLinearMap =
      TensorProduct.dualDistrib k (M ⊗[k] N) P
        (TensorProduct.dualDistrib k M N (f ⊗ₜ[k] g) ⊗ₜ[k] h) := by
  apply TensorProduct.ext_threefold
  intro m n p
  simp [mul_assoc]

/-- Distributing the left-unitor functional against `g` is `g` through the
left unitors. -/
theorem dualDistrib_lid_left (g : Module.Dual k M) :
    TensorProduct.dualDistrib k (k ⊗[k] k) M
        ((TensorProduct.lid k k).toLinearMap ⊗ₜ[k] g) =
      g ∘ₗ (TensorProduct.lid k M).toLinearMap ∘ₗ
        TensorProduct.map (TensorProduct.lid k k).toLinearMap LinearMap.id := by
  apply TensorProduct.ext_threefold
  intro a b m
  simp [smul_eq_mul, mul_assoc]

/-- Distributing `g` against the left-unitor functional is `g` through the
right unitor. -/
theorem dualDistrib_lid_right (g : Module.Dual k M) :
    TensorProduct.dualDistrib k M (k ⊗[k] k)
        (g ⊗ₜ[k] (TensorProduct.lid k k).toLinearMap) =
      g ∘ₗ (TensorProduct.rid k M).toLinearMap ∘ₗ
        TensorProduct.map LinearMap.id (TensorProduct.lid k k).toLinearMap := by
  apply TensorProduct.ext_threefold'
  intro m a b
  simp [smul_eq_mul, mul_comm, mul_assoc]

/-- The coordinate functionals of a tensor-product basis are the
`dualDistrib`-images of the tensored coordinate functionals. -/
theorem basis_tensorProduct_coord {ι κ : Type*} (b : Basis ι k M)
    (c : Basis κ k N) (i : ι) (j : κ) :
    (b.tensorProduct c).coord (i, j) =
      TensorProduct.dualDistrib k M N (b.coord i ⊗ₜ[k] c.coord j) := by
  apply TensorProduct.ext'
  intro m n
  simp [Basis.coord_apply, smul_eq_mul, mul_comm]

end DualDistrib

/-! ## The underlying linear maps of the weight-0 monoidal data

The monoidal structure maps of `HodgeStructCat 0` are structure literals over
the standard `TensorProduct` equivalences, so their underlying linear maps
are available by `rfl`. -/

section FiberLinear

namespace HodgeStructCat

variable (X : HodgeStructCat.{0} 0) {Y Z : HodgeStructCat.{0} 0}

@[simp] theorem whiskerLeft_toLinearMap (f : Y ⟶ Z) :
    HodgeHom.toLinearMap (X ◁ f) =
      TensorProduct.map LinearMap.id f.toLinearMap := rfl

@[simp] theorem whiskerRight_toLinearMap (f : Y ⟶ Z) :
    HodgeHom.toLinearMap (f ▷ X) =
      TensorProduct.map f.toLinearMap LinearMap.id := rfl

@[simp] theorem associator_hom_toLinearMap (W : HodgeStructCat.{0} 0) :
    (α_ X Y W).hom.toLinearMap =
      (TensorProduct.assoc ℚ X.carrier Y.carrier W.carrier).toLinearMap := rfl

@[simp] theorem associator_inv_toLinearMap (W : HodgeStructCat.{0} 0) :
    (α_ X Y W).inv.toLinearMap =
      (TensorProduct.assoc ℚ X.carrier Y.carrier W.carrier).symm.toLinearMap := rfl

@[simp] theorem leftUnitor_hom_toLinearMap :
    (λ_ X).hom.toLinearMap = (TensorProduct.lid ℚ X.carrier).toLinearMap := rfl

@[simp] theorem rightUnitor_hom_toLinearMap :
    (ρ_ X).hom.toLinearMap = (TensorProduct.rid ℚ X.carrier).toLinearMap := rfl

@[simp] theorem braiding_hom_toLinearMap (Y : HodgeStructCat.{0} 0) :
    (β_ X Y).hom.toLinearMap =
      (TensorProduct.comm ℚ X.carrier Y.carrier).toLinearMap := rfl

variable {X}

/-- The underlying linear maps of the two legs of an isomorphism of Hodge
structures compose to the identity (`hom` then `inv`), composition form. -/
theorem iso_hom_inv_toLinearMap (m : X ≅ Y) :
    m.inv.toLinearMap ∘ₗ m.hom.toLinearMap = LinearMap.id := by
  have h := congrArg HodgeHom.toLinearMap m.hom_inv_id
  rwa [comp_toLinearMap, id_toLinearMap] at h

/-- The underlying linear maps of the two legs of an isomorphism of Hodge
structures compose to the identity (`inv` then `hom`), composition form. -/
theorem iso_inv_hom_toLinearMap (m : X ≅ Y) :
    m.hom.toLinearMap ∘ₗ m.inv.toLinearMap = LinearMap.id := by
  have h := congrArg HodgeHom.toLinearMap m.inv_hom_id
  rwa [comp_toLinearMap, id_toLinearMap] at h

@[simp] theorem iso_inv_hom_apply (m : X ≅ Y) (x : X.carrier) :
    m.inv.toLinearMap (m.hom.toLinearMap x) = x :=
  LinearMap.congr_fun (iso_hom_inv_toLinearMap m) x

@[simp] theorem iso_hom_inv_apply (m : X ≅ Y) (y : Y.carrier) :
    m.hom.toLinearMap (m.inv.toLinearMap y) = y :=
  LinearMap.congr_fun (iso_inv_hom_toLinearMap m) y

/-- The underlying `ℚ`-linear equivalence of an isomorphism of weight-0 Hodge
structures. -/
def isoLinearEquiv (m : X ≅ Y) : X.carrier ≃ₗ[ℚ] Y.carrier :=
  LinearEquiv.ofLinear m.hom.toLinearMap m.inv.toLinearMap
    (iso_inv_hom_toLinearMap m) (iso_hom_inv_toLinearMap m)

@[simp] theorem isoLinearEquiv_apply (m : X ≅ Y) (x : X.carrier) :
    isoLinearEquiv m x = m.hom.toLinearMap x := rfl

@[simp] theorem isoLinearEquiv_symm_apply (m : X ≅ Y) (y : Y.carrier) :
    (isoLinearEquiv m).symm y = m.inv.toLinearMap y := rfl

end HodgeStructCat

end FiberLinear

/-! ## Generic additions to the coefficient coalgebra -/

section GenericCoalgebra

variable {k : Type v} [Field k] {J : Type v} [SmallCategory J]
  (F : J ⥤ ModuleCat.{v} k)

/-- **Curried two-sided extensionality**: two bilinear maps out of the
coefficient coalgebra agree as soon as they agree on all pairs of matrix
coefficients. Curried companion of `CoeffCoalgebra.lhom_ext₂`; the entry
point for the bialgebra compatibility squares. -/
theorem CoeffCoalgebra.lhom_ext₂' {M : Type v} [AddCommGroup M] [Module k M]
    {φ ψ : CoeffCoalgebra F →ₗ[k] CoeffCoalgebra F →ₗ[k] M}
    (h : ∀ (X Y : J) (x : Module.Dual k (F.obj X) ⊗[k] F.obj X)
      (y : Module.Dual k (F.obj Y) ⊗[k] F.obj Y),
      φ (matrixCoeff F X x) (matrixCoeff F Y y) =
        ψ (matrixCoeff F X x) (matrixCoeff F Y y)) :
    φ = ψ := by
  apply CoeffCoalgebra.lhom_ext
  intro X
  refine LinearMap.ext fun x => ?_
  simp only [LinearMap.comp_apply]
  apply CoeffCoalgebra.lhom_ext
  intro Y
  refine LinearMap.ext fun y => ?_
  simpa only [LinearMap.comp_apply] using h X Y x y

variable [∀ X : J, Module.Finite k (F.obj X)]

/-- **Matrix-coefficient duplication is basis-independent**: the
comultiplication legs of the coefficient coalgebra can be computed through
*any* finite basis of `F X`, not only the `Basis.ofVectorSpace` basis fixed
in the construction — the coevaluation element `∑ᵢ bᵢ ⊗ bⁱ` does not depend
on the basis (`sum_basis_tmul_dualMap` at the identity map). -/
theorem comulComponent_apply_basis (X : J) {ι : Type v} [Fintype ι]
    (b : Basis ι k (F.obj X)) (f : Module.Dual k (F.obj X)) (v : F.obj X) :
    comulComponent F X (f ⊗ₜ[k] v) =
      ∑ i, matrixCoeff F X (f ⊗ₜ[k] b i) ⊗ₜ[k]
        matrixCoeff F X (b.coord i ⊗ₜ[k] v) := by
  rw [comulComponent_tmul]
  have key := congrArg
    (TensorProduct.map
      (matrixCoeff F X ∘ₗ
        TensorProduct.mk k (Module.Dual k (F.obj X)) (F.obj X) f)
      (matrixCoeff F X ∘ₗ
        (TensorProduct.mk k (Module.Dual k (F.obj X)) (F.obj X)).flip v))
    (sum_basis_tmul_dualMap b (coeffBasis F X) LinearMap.id)
  simp only [map_sum, TensorProduct.map_tmul, LinearMap.comp_apply,
    TensorProduct.mk_apply, LinearMap.flip_apply, LinearMap.id_apply,
    LinearMap.dualMap_id] at key
  exact key.symm

end GenericCoalgebra

/-! ## Concatenation data and the generic multiplication

The multiplication of the coefficient coalgebra is constructed **generically**
from *concatenation data* on the diagram: a binary operation `mul` on the
index category, concatenation maps `F X ⊗ F Y → F (mul X Y)` with inverses,
and index-level morphisms (`right`, `left`, `assocMor`, `swapMor`,
`lunitMor`, `runitMor`) whose fibers implement the evident maps — the shape
in which a monoidal structure on the diagram reaches the coend. All descent
plumbing and every multiplicative law is proved in this section against an
abstract functor `F`, where the carrier types are opaque; the Hodge word
diagram instantiates the data with `wordConcat` and definitional fiber
computations. -/

section GenericMul

variable {k : Type v} [Field k] {J : Type v} [SmallCategory J]

/-- **Concatenation data** on a diagram `F : J ⥤ ModuleCat k`: a
multiplication on the indices, fiberwise concatenation isomorphisms (given
as mutually inverse linear maps), index morphisms absorbing one-sided maps,
the associativity and symmetry re-parsings, and a one-dimensional unit
object. This is exactly the structure through which a symmetric monoidal
structure on the diagram induces a commutative multiplication on the
coefficient coalgebra. -/
structure CoeffMulData (F : J ⥤ ModuleCat.{v} k) where
  /-- Concatenation of indices. -/
  mul : J → J → J
  /-- Fiberwise concatenation. -/
  concat : ∀ X Y : J, (F.obj X ⊗[k] F.obj Y) →ₗ[k] F.obj (mul X Y)
  /-- Fiberwise splitting (inverse of concatenation). -/
  concatInv : ∀ X Y : J, F.obj (mul X Y) →ₗ[k] (F.obj X ⊗[k] F.obj Y)
  concatInv_concat : ∀ (X Y : J) (x : F.obj X ⊗[k] F.obj Y),
    concatInv X Y (concat X Y x) = x
  concat_concatInv : ∀ (X Y : J) (y : F.obj (mul X Y)),
    concat X Y (concatInv X Y y) = y
  /-- Right whiskering on indices. -/
  right : ∀ (X : J) {Y Y' : J}, (Y ⟶ Y') → (mul X Y ⟶ mul X Y')
  right_concat : ∀ (X : J) {Y Y' : J} (u : Y ⟶ Y') (a : F.obj X)
    (b : F.obj Y), (F.map (right X u)).hom (concat X Y (a ⊗ₜ[k] b)) =
      concat X Y' (a ⊗ₜ[k] (F.map u).hom b)
  /-- Left whiskering on indices. -/
  left : ∀ {X X' : J} (_ : X ⟶ X') (Y : J), mul X Y ⟶ mul X' Y
  left_concat : ∀ {X X' : J} (t : X ⟶ X') (Y : J) (a : F.obj X)
    (b : F.obj Y), (F.map (left t Y)).hom (concat X Y (a ⊗ₜ[k] b)) =
      concat X' Y ((F.map t).hom a ⊗ₜ[k] b)
  /-- Re-association of a double concatenation. -/
  assocMor : ∀ X Y Z : J, mul (mul X Y) Z ⟶ mul X (mul Y Z)
  assoc_concat : ∀ (X Y Z : J) (a : F.obj X) (b : F.obj Y) (c : F.obj Z),
    (F.map (assocMor X Y Z)).hom
        (concat (mul X Y) Z (concat X Y (a ⊗ₜ[k] b) ⊗ₜ[k] c)) =
      concat X (mul Y Z) (a ⊗ₜ[k] concat Y Z (b ⊗ₜ[k] c))
  /-- The symmetry of a concatenation. -/
  swapMor : ∀ X Y : J, mul X Y ⟶ mul Y X
  swap_concat : ∀ (X Y : J) (a : F.obj X) (b : F.obj Y),
    (F.map (swapMor X Y)).hom (concat X Y (a ⊗ₜ[k] b)) =
      concat Y X (b ⊗ₜ[k] a)
  /-- The unit index (the empty word). -/
  one : J
  /-- The unit vector of the one-dimensional unit fiber. -/
  unitVec : F.obj one
  /-- The unit functional of the one-dimensional unit fiber. -/
  unitFunc : Module.Dual k (F.obj one)
  unitFunc_unitVec : unitFunc unitVec = 1
  /-- Left unit absorption on indices. -/
  lunitMor : ∀ Y : J, mul one Y ⟶ Y
  lunit_concat : ∀ (Y : J) (x : F.obj one) (w : F.obj Y),
    (F.map (lunitMor Y)).hom (concat one Y (x ⊗ₜ[k] w)) = unitFunc x • w
  /-- Right unit absorption on indices. -/
  runitMor : ∀ Y : J, mul Y one ⟶ Y
  runit_concat : ∀ (Y : J) (x : F.obj one) (w : F.obj Y),
    (F.map (runitMor Y)).hom (concat Y one (w ⊗ₜ[k] x)) = unitFunc x • w
  /-- The unit fiber is one-dimensional: a `PUnit`-indexed basis whose
  vector is `unitVec` and whose coordinate is `unitFunc`. -/
  unitBasis : Basis PUnit k (F.obj one)
  unitBasis_default : unitBasis default = unitVec
  unitBasis_coord : ∀ x : F.obj one, unitBasis.coord default x = unitFunc x

namespace CoeffMulData

variable {F : J ⥤ ModuleCat.{v} k} (D : CoeffMulData F)

/-- The concatenation as a linear equivalence. -/
def concatEquiv (X Y : J) : (F.obj X ⊗[k] F.obj Y) ≃ₗ[k] F.obj (D.mul X Y) :=
  LinearEquiv.ofLinear (D.concat X Y) (D.concatInv X Y)
    (LinearMap.ext (D.concat_concatInv X Y))
    (LinearMap.ext (D.concatInv_concat X Y))

/-- Two maps out of a concatenated fiber agree as soon as they agree after
concatenation. -/
theorem concat_cancel {X Y : J} {T : Type v} [AddCommGroup T] [Module k T]
    {φ φ' : F.obj (D.mul X Y) →ₗ[k] T}
    (h : φ ∘ₗ D.concat X Y = φ' ∘ₗ D.concat X Y) : φ = φ' := by
  refine LinearMap.ext fun y => ?_
  have hy := LinearMap.congr_fun h (D.concatInv X Y y)
  simpa only [LinearMap.comp_apply, D.concat_concatInv] using hy

/-- Two maps out of `F (mul X Y) ⊗ F Z` agree as soon as they agree after
concatenating the left factor. -/
theorem concat_cancel_left {X Y Z : J} {T : Type v} [AddCommGroup T]
    [Module k T] {φ φ' : (F.obj (D.mul X Y) ⊗[k] F.obj Z) →ₗ[k] T}
    (h : φ ∘ₗ LinearMap.rTensor (F.obj Z) (D.concat X Y) =
      φ' ∘ₗ LinearMap.rTensor (F.obj Z) (D.concat X Y)) : φ = φ' := by
  apply TensorProduct.ext'
  intro s c
  have hs := LinearMap.congr_fun h (D.concatInv X Y s ⊗ₜ[k] c)
  simpa only [LinearMap.comp_apply, LinearMap.rTensor_tmul,
    D.concat_concatInv] using hs

/-- Two maps out of `F X ⊗ F (mul Y Z)` agree as soon as they agree after
concatenating the right factor. -/
theorem concat_cancel_right {X Y Z : J} {T : Type v} [AddCommGroup T]
    [Module k T] {φ φ' : (F.obj X ⊗[k] F.obj (D.mul Y Z)) →ₗ[k] T}
    (h : φ ∘ₗ LinearMap.lTensor (F.obj X) (D.concat Y Z) =
      φ' ∘ₗ LinearMap.lTensor (F.obj X) (D.concat Y Z)) : φ = φ' := by
  apply TensorProduct.ext'
  intro a s
  have hs := LinearMap.congr_fun h (a ⊗ₜ[k] D.concatInv Y Z s)
  simpa only [LinearMap.comp_apply, LinearMap.lTensor_tmul,
    D.concat_concatInv] using hs

/-- The multiplication leg at a pair of indices: distribute the functionals
(`dualDistrib` transported along the splitting), concatenate the vectors,
and take the matrix coefficient at the concatenated index. -/
def mulAux (X Y : J) :
    (Module.Dual k (F.obj X) ⊗[k] F.obj X) ⊗[k]
        (Module.Dual k (F.obj Y) ⊗[k] F.obj Y) →ₗ[k] CoeffCoalgebra F :=
  matrixCoeff F (D.mul X Y) ∘ₗ
    TensorProduct.map
      ((D.concatInv X Y).dualMap ∘ₗ
        TensorProduct.dualDistrib k (F.obj X) (F.obj Y))
      (D.concat X Y) ∘ₗ
    (TensorProduct.tensorTensorTensorComm k
      (Module.Dual k (F.obj X)) (F.obj X)
      (Module.Dual k (F.obj Y)) (F.obj Y)).toLinearMap

@[simp]
theorem mulAux_tmul (X Y : J)
    (f : Module.Dual k (F.obj X)) (v : F.obj X)
    (g : Module.Dual k (F.obj Y)) (w : F.obj Y) :
    D.mulAux X Y ((f ⊗ₜ[k] v) ⊗ₜ[k] (g ⊗ₜ[k] w)) =
      matrixCoeff F (D.mul X Y)
        ((TensorProduct.dualDistrib k (F.obj X) (F.obj Y) (f ⊗ₜ[k] g) ∘ₗ
            D.concatInv X Y) ⊗ₜ[k] D.concat X Y (v ⊗ₜ[k] w)) := by
  simp [mulAux, LinearMap.dualMap_apply']

/-! ### Dinaturality in the right slot -/

theorem right_functional (X : J) {Y Y' : J} (u : Y ⟶ Y')
    (f : Module.Dual k (F.obj X)) (g : Module.Dual k (F.obj Y')) :
    (TensorProduct.dualDistrib k (F.obj X) (F.obj Y') (f ⊗ₜ[k] g) ∘ₗ
        D.concatInv X Y') ∘ₗ (F.map (D.right X u)).hom =
      TensorProduct.dualDistrib k (F.obj X) (F.obj Y)
        (f ⊗ₜ[k] (g ∘ₗ (F.map u).hom)) ∘ₗ D.concatInv X Y := by
  apply D.concat_cancel
  apply TensorProduct.ext'
  intro a b
  simp only [LinearMap.comp_apply, D.right_concat, D.concatInv_concat,
    TensorProduct.dualDistrib_apply]

private theorem mulAux_dinatural_right (X : J) ⦃Y Y' : J⦄ (u : Y ⟶ Y') :
    (TensorProduct.curry (D.mulAux X Y)).flip ∘ₗ
        LinearMap.rTensor (F.obj Y) (F.map u).hom.dualMap =
      (TensorProduct.curry (D.mulAux X Y')).flip ∘ₗ
        LinearMap.lTensor (Module.Dual k (F.obj Y')) (F.map u).hom := by
  apply TensorProduct.ext'
  intro g w
  simp only [LinearMap.comp_apply, LinearMap.rTensor_tmul,
    LinearMap.lTensor_tmul]
  apply TensorProduct.ext'
  intro f v
  simp only [LinearMap.flip_apply, TensorProduct.curry_apply, mulAux_tmul,
    LinearMap.dualMap_apply']
  have hnat := matrixCoeff_naturality F (D.right X u)
    (TensorProduct.dualDistrib k (F.obj X) (F.obj Y') (f ⊗ₜ[k] g) ∘ₗ
      D.concatInv X Y')
    (D.concat X Y (v ⊗ₜ[k] w))
  rw [LinearMap.dualMap_apply', D.right_functional X u f g,
    D.right_concat X u v w] at hnat
  exact hnat

/-- First-descent leg at `(X, Y)`: the multiplication leg curried through
the Hom-module of the fixed `X`-component. -/
private def mulLeg₁ (X Y : J) :
    ((coeffDiagram F).obj (op Y)).obj Y ⟶
      ModuleCat.of k
        ((Module.Dual k (F.obj X) ⊗[k] F.obj X) →ₗ[k] CoeffCoalgebra F) :=
  ModuleCat.ofHom (TensorProduct.curry (D.mulAux X Y)).flip

private theorem mulLeg₁_dinatural (X : J) ⦃Y Y' : J⦄ (u : Y ⟶ Y') :
    ((coeffDiagram F).map u.op).app Y ≫ D.mulLeg₁ X Y =
      ((coeffDiagram F).obj (op Y')).map u ≫ D.mulLeg₁ X Y' := by
  apply ModuleCat.hom_ext
  rw [ModuleCat.hom_comp, ModuleCat.hom_comp]
  exact D.mulAux_dinatural_right X u

/-- First descent: for each index `X`, the multiplication legs at `(X, ·)`
descend along the coend in the right slot, valued in the Hom-module of
linear maps out of the `X`-component. -/
private def descRight (X : J) :
    coeffSpace F ⟶
      ModuleCat.of k
        ((Module.Dual k (F.obj X) ⊗[k] F.obj X) →ₗ[k] CoeffCoalgebra F) :=
  coend.desc (D.mulLeg₁ X) (D.mulLeg₁_dinatural X)

private theorem descRight_matrixCoeff (X Y : J) :
    (D.descRight X).hom ∘ₗ matrixCoeff F Y =
      (TensorProduct.curry (D.mulAux X Y)).flip := by
  have h := congrArg ModuleCat.Hom.hom
    (coend.ι_desc (D.mulLeg₁ X) (D.mulLeg₁_dinatural X) Y)
  rw [ModuleCat.hom_comp] at h
  exact h

/-- The flipped first descent: the multiplication with the left slot still
on generators. -/
private def mulFlip (X : J) :
    Module.Dual k (F.obj X) ⊗[k] F.obj X →ₗ[k]
      (CoeffCoalgebra F →ₗ[k] CoeffCoalgebra F) :=
  (D.descRight X).hom.flip

@[simp]
private theorem mulFlip_matrixCoeff (X Y : J)
    (x : Module.Dual k (F.obj X) ⊗[k] F.obj X)
    (y : Module.Dual k (F.obj Y) ⊗[k] F.obj Y) :
    D.mulFlip X x (matrixCoeff F Y y) = D.mulAux X Y (x ⊗ₜ[k] y) := by
  have h := LinearMap.congr_fun (D.descRight_matrixCoeff X Y) y
  rw [LinearMap.comp_apply] at h
  exact congrArg (fun φ => φ x) h

/-! ### Dinaturality in the left slot -/

theorem left_functional {X X' : J} (t : X ⟶ X') (Y : J)
    (f : Module.Dual k (F.obj X')) (g : Module.Dual k (F.obj Y)) :
    (TensorProduct.dualDistrib k (F.obj X') (F.obj Y) (f ⊗ₜ[k] g) ∘ₗ
        D.concatInv X' Y) ∘ₗ (F.map (D.left t Y)).hom =
      TensorProduct.dualDistrib k (F.obj X) (F.obj Y)
        ((f ∘ₗ (F.map t).hom) ⊗ₜ[k] g) ∘ₗ D.concatInv X Y := by
  apply D.concat_cancel
  apply TensorProduct.ext'
  intro a b
  simp only [LinearMap.comp_apply, D.left_concat, D.concatInv_concat,
    TensorProduct.dualDistrib_apply]

private theorem mulFlip_dinatural ⦃X X' : J⦄ (t : X ⟶ X') :
    D.mulFlip X ∘ₗ
        LinearMap.rTensor (F.obj X) (F.map t).hom.dualMap =
      D.mulFlip X' ∘ₗ
        LinearMap.lTensor (Module.Dual k (F.obj X')) (F.map t).hom := by
  apply TensorProduct.ext'
  intro f v
  simp only [LinearMap.comp_apply, LinearMap.rTensor_tmul,
    LinearMap.lTensor_tmul]
  apply CoeffCoalgebra.lhom_ext
  intro Y
  apply TensorProduct.ext'
  intro g w
  simp only [LinearMap.comp_apply, mulFlip_matrixCoeff, mulAux_tmul,
    LinearMap.dualMap_apply']
  have hnat := matrixCoeff_naturality F (D.left t Y)
    (TensorProduct.dualDistrib k (F.obj X') (F.obj Y) (f ⊗ₜ[k] g) ∘ₗ
      D.concatInv X' Y)
    (D.concat X Y (v ⊗ₜ[k] w))
  rw [LinearMap.dualMap_apply', D.left_functional t Y f g,
    D.left_concat t Y v w] at hnat
  exact hnat

/-- Second-descent leg at `X`. -/
private def mulLeg₂ (X : J) :
    ((coeffDiagram F).obj (op X)).obj X ⟶
      ModuleCat.of k (CoeffCoalgebra F →ₗ[k] CoeffCoalgebra F) :=
  ModuleCat.ofHom (D.mulFlip X)

private theorem mulLeg₂_dinatural ⦃X X' : J⦄ (t : X ⟶ X') :
    ((coeffDiagram F).map t.op).app X ≫ D.mulLeg₂ X =
      ((coeffDiagram F).obj (op X')).map t ≫ D.mulLeg₂ X' := by
  apply ModuleCat.hom_ext
  rw [ModuleCat.hom_comp, ModuleCat.hom_comp]
  exact D.mulFlip_dinatural t

/-- **The multiplication of the coefficient coalgebra** induced by the
concatenation data, as a bilinear map: matrix coefficients multiply by
`dualDistrib` on the functionals and concatenation on the vectors,
descended through both coends. -/
def coeffMul : CoeffCoalgebra F →ₗ[k] CoeffCoalgebra F →ₗ[k] CoeffCoalgebra F :=
  (coend.desc D.mulLeg₂ D.mulLeg₂_dinatural).hom

private theorem coeffMul_comp_matrixCoeff (X : J) :
    D.coeffMul ∘ₗ matrixCoeff F X = D.mulFlip X := by
  have h := congrArg ModuleCat.Hom.hom
    (coend.ι_desc D.mulLeg₂ D.mulLeg₂_dinatural X)
  rw [ModuleCat.hom_comp] at h
  exact h

/-- The multiplication on a pair of matrix coefficients is the
multiplication leg at the pair of indices. -/
@[simp]
theorem coeffMul_matrixCoeff (X Y : J)
    (x : Module.Dual k (F.obj X) ⊗[k] F.obj X)
    (y : Module.Dual k (F.obj Y) ⊗[k] F.obj Y) :
    D.coeffMul (matrixCoeff F X x) (matrixCoeff F Y y) =
      D.mulAux X Y (x ⊗ₜ[k] y) := by
  have h := LinearMap.congr_fun (D.coeffMul_comp_matrixCoeff X) x
  rw [LinearMap.comp_apply] at h
  rw [h, D.mulFlip_matrixCoeff]

/-- **Generator form of the multiplication**: the product of two matrix
coefficients on pure tensors. -/
theorem coeffMul_matrixCoeff_tmul (X Y : J)
    (f : Module.Dual k (F.obj X)) (v : F.obj X)
    (g : Module.Dual k (F.obj Y)) (w : F.obj Y) :
    D.coeffMul (matrixCoeff F X (f ⊗ₜ[k] v)) (matrixCoeff F Y (g ⊗ₜ[k] w)) =
      matrixCoeff F (D.mul X Y)
        ((TensorProduct.dualDistrib k (F.obj X) (F.obj Y) (f ⊗ₜ[k] g) ∘ₗ
            D.concatInv X Y) ⊗ₜ[k] D.concat X Y (v ⊗ₜ[k] w)) := by
  rw [D.coeffMul_matrixCoeff, D.mulAux_tmul]

/-! ### The multiplicative laws

Each law is a generator computation: the two parsings of an iterated
concatenation differ by the image of an index-level morphism (`assocMor`,
`swapMor`, `lunitMor`, `runitMor`), and `matrixCoeff_naturality` at that
morphism — the coend relations absorb everything. -/

theorem assoc_functional (X Y Z : J) (f : Module.Dual k (F.obj X))
    (g : Module.Dual k (F.obj Y)) (h : Module.Dual k (F.obj Z)) :
    (TensorProduct.dualDistrib k (F.obj X) (F.obj (D.mul Y Z))
          (f ⊗ₜ[k] (TensorProduct.dualDistrib k (F.obj Y) (F.obj Z)
            (g ⊗ₜ[k] h) ∘ₗ D.concatInv Y Z)) ∘ₗ
        D.concatInv X (D.mul Y Z)) ∘ₗ (F.map (D.assocMor X Y Z)).hom =
      TensorProduct.dualDistrib k (F.obj (D.mul X Y)) (F.obj Z)
        ((TensorProduct.dualDistrib k (F.obj X) (F.obj Y) (f ⊗ₜ[k] g) ∘ₗ
          D.concatInv X Y) ⊗ₜ[k] h) ∘ₗ D.concatInv (D.mul X Y) Z := by
  apply D.concat_cancel
  apply D.concat_cancel_left
  apply TensorProduct.ext_threefold
  intro a b c
  simp only [LinearMap.comp_apply, LinearMap.rTensor_tmul, D.assoc_concat,
    D.concatInv_concat, TensorProduct.dualDistrib_apply, mul_assoc]

/-- **Associativity of the coefficient multiplication.** -/
theorem coeffMul_assoc (x y z : CoeffCoalgebra F) :
    D.coeffMul (D.coeffMul x y) z = D.coeffMul x (D.coeffMul y z) := by
  suffices h : (D.coeffMul).compr₂ D.coeffMul =
      ((LinearMap.llcomp k (CoeffCoalgebra F) (CoeffCoalgebra F)
        (CoeffCoalgebra F)).comp D.coeffMul).compl₂ D.coeffMul by
    have h3 := LinearMap.congr_fun
      (LinearMap.congr_fun (LinearMap.congr_fun h x) y) z
    simpa only [LinearMap.compr₂_apply, LinearMap.compl₂_apply,
      LinearMap.comp_apply, LinearMap.llcomp_apply] using h3
  apply CoeffCoalgebra.lhom_ext
  intro X
  apply TensorProduct.ext'
  intro f v
  simp only [LinearMap.comp_apply]
  apply CoeffCoalgebra.lhom_ext
  intro Y
  apply TensorProduct.ext'
  intro g w
  simp only [LinearMap.comp_apply]
  apply CoeffCoalgebra.lhom_ext
  intro Z
  apply TensorProduct.ext'
  intro h c
  simp only [LinearMap.comp_apply, LinearMap.compr₂_apply,
    LinearMap.compl₂_apply, LinearMap.llcomp_apply]
  rw [D.coeffMul_matrixCoeff_tmul X Y f v g w,
    D.coeffMul_matrixCoeff_tmul Y Z g w h c,
    D.coeffMul_matrixCoeff_tmul (D.mul X Y) Z _ _ h c,
    D.coeffMul_matrixCoeff_tmul X (D.mul Y Z) f v _ _]
  have hnat := matrixCoeff_naturality F (D.assocMor X Y Z)
    (TensorProduct.dualDistrib k (F.obj X) (F.obj (D.mul Y Z))
        (f ⊗ₜ[k] (TensorProduct.dualDistrib k (F.obj Y) (F.obj Z)
          (g ⊗ₜ[k] h) ∘ₗ D.concatInv Y Z)) ∘ₗ
      D.concatInv X (D.mul Y Z))
    (D.concat (D.mul X Y) Z (D.concat X Y (v ⊗ₜ[k] w) ⊗ₜ[k] c))
  rw [LinearMap.dualMap_apply', D.assoc_functional X Y Z f g h,
    D.assoc_concat X Y Z v w c] at hnat
  exact hnat

theorem swap_functional (X Y : J) (f : Module.Dual k (F.obj X))
    (g : Module.Dual k (F.obj Y)) :
    (TensorProduct.dualDistrib k (F.obj Y) (F.obj X) (g ⊗ₜ[k] f) ∘ₗ
        D.concatInv Y X) ∘ₗ (F.map (D.swapMor X Y)).hom =
      TensorProduct.dualDistrib k (F.obj X) (F.obj Y) (f ⊗ₜ[k] g) ∘ₗ
        D.concatInv X Y := by
  apply D.concat_cancel
  apply TensorProduct.ext'
  intro a b
  simp only [LinearMap.comp_apply, D.swap_concat, D.concatInv_concat,
    TensorProduct.dualDistrib_apply, mul_comm]

/-- **Commutativity of the coefficient multiplication.** -/
theorem coeffMul_comm : D.coeffMul = D.coeffMul.flip := by
  apply CoeffCoalgebra.lhom_ext
  intro X
  apply TensorProduct.ext'
  intro f v
  simp only [LinearMap.comp_apply]
  apply CoeffCoalgebra.lhom_ext
  intro Y
  apply TensorProduct.ext'
  intro g w
  simp only [LinearMap.comp_apply, LinearMap.flip_apply]
  rw [D.coeffMul_matrixCoeff_tmul X Y f v g w,
    D.coeffMul_matrixCoeff_tmul Y X g w f v]
  have hnat := matrixCoeff_naturality F (D.swapMor X Y)
    (TensorProduct.dualDistrib k (F.obj Y) (F.obj X) (g ⊗ₜ[k] f) ∘ₗ
      D.concatInv Y X)
    (D.concat X Y (v ⊗ₜ[k] w))
  rw [LinearMap.dualMap_apply', D.swap_functional X Y f g,
    D.swap_concat X Y v w] at hnat
  exact hnat

/-! ### The unit -/

/-- **The unit of the coefficient multiplication**: the matrix coefficient
of the unit functional against the unit vector at the unit index. -/
def coeffOne : CoeffCoalgebra F :=
  matrixCoeff F D.one (D.unitFunc ⊗ₜ[k] D.unitVec)

theorem lunit_functional (Y : J) (g : Module.Dual k (F.obj Y)) :
    g ∘ₗ (F.map (D.lunitMor Y)).hom =
      TensorProduct.dualDistrib k (F.obj D.one) (F.obj Y)
        (D.unitFunc ⊗ₜ[k] g) ∘ₗ D.concatInv D.one Y := by
  apply D.concat_cancel
  apply TensorProduct.ext'
  intro x w
  simp only [LinearMap.comp_apply, D.lunit_concat, D.concatInv_concat,
    TensorProduct.dualDistrib_apply, map_smul, smul_eq_mul]

/-- **Left unitality.** -/
theorem coeffMul_coeffOne_left : D.coeffMul D.coeffOne = LinearMap.id := by
  apply CoeffCoalgebra.lhom_ext
  intro Y
  apply TensorProduct.ext'
  intro g w
  show D.coeffMul (matrixCoeff F D.one (D.unitFunc ⊗ₜ[k] D.unitVec))
      (matrixCoeff F Y (g ⊗ₜ[k] w)) = matrixCoeff F Y (g ⊗ₜ[k] w)
  rw [D.coeffMul_matrixCoeff_tmul D.one Y D.unitFunc D.unitVec g w]
  have hnat := matrixCoeff_naturality F (D.lunitMor Y) g
    (D.concat D.one Y (D.unitVec ⊗ₜ[k] w))
  rw [LinearMap.dualMap_apply', D.lunit_functional Y g,
    D.lunit_concat Y D.unitVec w, D.unitFunc_unitVec, one_smul] at hnat
  exact hnat

theorem runit_functional (Y : J) (g : Module.Dual k (F.obj Y)) :
    g ∘ₗ (F.map (D.runitMor Y)).hom =
      TensorProduct.dualDistrib k (F.obj Y) (F.obj D.one)
        (g ⊗ₜ[k] D.unitFunc) ∘ₗ D.concatInv Y D.one := by
  apply D.concat_cancel
  apply TensorProduct.ext'
  intro w x
  simp only [LinearMap.comp_apply, D.runit_concat, D.concatInv_concat,
    TensorProduct.dualDistrib_apply, map_smul, smul_eq_mul, mul_comm]

/-- **Right unitality.** -/
theorem coeffMul_coeffOne_right : D.coeffMul.flip D.coeffOne = LinearMap.id := by
  apply CoeffCoalgebra.lhom_ext
  intro Y
  apply TensorProduct.ext'
  intro g w
  show D.coeffMul (matrixCoeff F Y (g ⊗ₜ[k] w))
      (matrixCoeff F D.one (D.unitFunc ⊗ₜ[k] D.unitVec)) =
    matrixCoeff F Y (g ⊗ₜ[k] w)
  rw [D.coeffMul_matrixCoeff_tmul Y D.one g w D.unitFunc D.unitVec]
  have hnat := matrixCoeff_naturality F (D.runitMor Y) g
    (D.concat Y D.one (w ⊗ₜ[k] D.unitVec))
  rw [LinearMap.dualMap_apply', D.runit_functional Y g,
    D.runit_concat Y D.unitVec w, D.unitFunc_unitVec, one_smul] at hnat
  exact hnat

/-! ### The counit is multiplicative -/

/-- The counit is multiplicative, bilinear form: evaluating a product of
matrix coefficients is the product of the evaluations (`dualDistrib`
evaluated through the split concatenation). -/
theorem compr₂_coeffMul_coeffCounit :
    (D.coeffMul).compr₂ (coeffCounit F) =
      LinearMap.smulRight (coeffCounit F) (coeffCounit F) := by
  apply CoeffCoalgebra.lhom_ext
  intro X
  apply TensorProduct.ext'
  intro f v
  simp only [LinearMap.comp_apply]
  apply CoeffCoalgebra.lhom_ext
  intro Y
  apply TensorProduct.ext'
  intro g w
  simp only [LinearMap.comp_apply, LinearMap.compr₂_apply,
    LinearMap.smulRight_apply]
  rw [D.coeffMul_matrixCoeff_tmul X Y f v g w]
  simp only [coeffCounit_matrixCoeff, LinearMap.comp_apply,
    D.concatInv_concat, TensorProduct.dualDistrib_apply,
    LinearMap.smul_apply, smul_eq_mul]

theorem coeffCounit_coeffOne : coeffCounit F D.coeffOne = 1 := by
  show coeffCounit F (matrixCoeff F D.one (D.unitFunc ⊗ₜ[k] D.unitVec)) = 1
  rw [coeffCounit_matrixCoeff, D.unitFunc_unitVec]

/-! ### The comultiplication is multiplicative

Matrix-coefficient duplication is basis-independent
(`comulComponent_apply_basis`), so the comultiplication of a product can be
computed through the product basis transported along the concatenation —
which is exactly the product of the comultiplications. -/

section Comul

variable [∀ X : J, Module.Finite k (F.obj X)]

/-- The comultiplication of the unit is the unit tensored with itself: the
unit fiber is one-dimensional, so the duplication sum has a single term. -/
theorem coeffComul_coeffOne :
    coeffComul F D.coeffOne = D.coeffOne ⊗ₜ[k] D.coeffOne := by
  have h1 : coeffComul F D.coeffOne =
      comulComponent F D.one (D.unitFunc ⊗ₜ[k] D.unitVec) :=
    LinearMap.congr_fun (coeffComul_comp_matrixCoeff F D.one) _
  have hcoord : D.unitBasis.coord default = D.unitFunc :=
    LinearMap.ext D.unitBasis_coord
  rw [h1, comulComponent_apply_basis F D.one D.unitBasis]
  simp only [Finset.univ_unique, Finset.sum_singleton, D.unitBasis_default,
    hcoord]
  rfl

/-- **The comultiplication of a product of matrix coefficients**: computing
the duplication through the concatenation-transported product basis turns
`Δ(x · y)` into the double sum of products of the duplication legs of `x`
and `y`. -/
theorem coeffComul_coeffMul (X Y : J)
    (f : Module.Dual k (F.obj X)) (v : F.obj X)
    (g : Module.Dual k (F.obj Y)) (w : F.obj Y) :
    coeffComul F (D.coeffMul (matrixCoeff F X (f ⊗ₜ[k] v))
        (matrixCoeff F Y (g ⊗ₜ[k] w))) =
      ∑ i, ∑ j,
        D.coeffMul (matrixCoeff F X (f ⊗ₜ[k] coeffBasis F X i))
            (matrixCoeff F Y (g ⊗ₜ[k] coeffBasis F Y j)) ⊗ₜ[k]
          D.coeffMul (matrixCoeff F X ((coeffBasis F X).coord i ⊗ₜ[k] v))
            (matrixCoeff F Y ((coeffBasis F Y).coord j ⊗ₜ[k] w)) := by
  set bC : Basis (Basis.ofVectorSpaceIndex k (F.obj X) ×
      Basis.ofVectorSpaceIndex k (F.obj Y)) k (F.obj (D.mul X Y)) :=
    ((coeffBasis F X).tensorProduct (coeffBasis F Y)).map (D.concatEquiv X Y)
    with hbC
  have hb : ∀ (i : Basis.ofVectorSpaceIndex k (F.obj X))
      (j : Basis.ofVectorSpaceIndex k (F.obj Y)),
      bC (i, j) = D.concat X Y (coeffBasis F X i ⊗ₜ[k] coeffBasis F Y j) := by
    intro i j
    rw [hbC]
    simp [Basis.tensorProduct_apply, concatEquiv]
  have hc : ∀ (i : Basis.ofVectorSpaceIndex k (F.obj X))
      (j : Basis.ofVectorSpaceIndex k (F.obj Y)),
      bC.coord (i, j) =
        TensorProduct.dualDistrib k (F.obj X) (F.obj Y)
          ((coeffBasis F X).coord i ⊗ₜ[k] (coeffBasis F Y).coord j) ∘ₗ
          D.concatInv X Y := by
    intro i j
    refine LinearMap.ext fun s => ?_
    have h2 : bC.coord (i, j) s =
        ((coeffBasis F X).tensorProduct (coeffBasis F Y)).coord (i, j)
          ((D.concatEquiv X Y).symm s) := by
      rw [hbC]
      simp [Basis.coord_apply, Basis.map_repr]
    have h3 := LinearMap.congr_fun
      (basis_tensorProduct_coord (coeffBasis F X) (coeffBasis F Y) i j)
      ((D.concatEquiv X Y).symm s)
    rw [h2, h3]
    rfl
  rw [D.coeffMul_matrixCoeff_tmul X Y f v g w]
  have h1 : coeffComul F (matrixCoeff F (D.mul X Y)
      ((TensorProduct.dualDistrib k (F.obj X) (F.obj Y) (f ⊗ₜ[k] g) ∘ₗ
          D.concatInv X Y) ⊗ₜ[k] D.concat X Y (v ⊗ₜ[k] w))) =
      comulComponent F (D.mul X Y)
        ((TensorProduct.dualDistrib k (F.obj X) (F.obj Y) (f ⊗ₜ[k] g) ∘ₗ
          D.concatInv X Y) ⊗ₜ[k] D.concat X Y (v ⊗ₜ[k] w)) :=
    LinearMap.congr_fun (coeffComul_comp_matrixCoeff F (D.mul X Y)) _
  rw [h1, comulComponent_apply_basis F (D.mul X Y) bC]
  rw [← Finset.univ_product_univ, Finset.sum_product]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  congr 1
  · rw [D.coeffMul_matrixCoeff_tmul X Y f (coeffBasis F X i) g
      (coeffBasis F Y j), hb i j]
  · rw [D.coeffMul_matrixCoeff_tmul X Y ((coeffBasis F X).coord i) v
      ((coeffBasis F Y).coord j) w, hc i j]

end Comul

/-! ### The packaged instances

The ring, algebra and bialgebra structures induced by the concatenation
data, as plain definitions (they depend on the data, so they cannot be
instances at this generality; the Hodge instantiation registers them). -/

/-- The commutative ring structure on the coefficient coalgebra induced by
the concatenation data. The additive structure is *the* coend module
structure, shared on the nose (`fast_instance%` keeps the parent
projections definitionally the registered instances). -/
@[reducible] def commRing : CommRing (CoeffCoalgebra F) := fast_instance%
  { CoeffCoalgebra.instAddCommGroup F with
    mul := fun x y => D.coeffMul x y
    one := D.coeffOne
    left_distrib := fun x y z => map_add (D.coeffMul x) y z
    right_distrib := fun x y z =>
      LinearMap.congr_fun (map_add D.coeffMul x y) z
    zero_mul := fun x => LinearMap.congr_fun (map_zero D.coeffMul) x
    mul_zero := fun x => map_zero (D.coeffMul x)
    mul_assoc := D.coeffMul_assoc
    one_mul := fun x => LinearMap.congr_fun D.coeffMul_coeffOne_left x
    mul_one := fun x => LinearMap.congr_fun D.coeffMul_coeffOne_right x
    mul_comm := fun x y =>
      LinearMap.congr_fun (LinearMap.congr_fun D.coeffMul_comm x) y }

/-- The `k`-algebra structure on the coefficient coalgebra induced by the
concatenation data, sharing the coend module structure on the nose. -/
@[reducible] def algebra : letI := D.commRing; Algebra k (CoeffCoalgebra F) := by
  letI := D.commRing
  exact fast_instance% Algebra.ofModule
    (fun r x y => by
      show D.coeffMul (r • x) y = r • D.coeffMul x y
      rw [map_smul]
      rfl)
    (fun r x y => map_smul (D.coeffMul x) r y)

/-- **The bialgebra structure on the coefficient coalgebra** induced by the
concatenation data: the coalgebra is the coefficient coalgebra's, the
algebra is `D.algebra`, and the compatibility squares are the generator
computations `compr₂_coeffMul_coeffCounit`, `coeffCounit_coeffOne`,
`coeffComul_coeffOne` and `coeffComul_coeffMul`. -/
@[reducible] def bialgebra [∀ X : J, Module.Finite k (F.obj X)] :
    letI := D.commRing; letI := D.algebra
    Bialgebra k (CoeffCoalgebra F) := by
  letI := D.commRing
  letI := D.algebra
  refine
    { toAlgebra := D.algebra
      toCoalgebra := CoeffCoalgebra.instCoalgebra F
      counit_one := ?_
      mul_compr₂_counit := ?_
      comul_one := ?_
      mul_compr₂_comul := ?_ }
  · exact D.coeffCounit_coeffOne
  · have hmul : LinearMap.mul k (CoeffCoalgebra F) = D.coeffMul :=
      LinearMap.ext fun x => LinearMap.ext fun y => rfl
    have hk : (LinearMap.mul k k).compl₁₂ (coeffCounit F) (coeffCounit F) =
        LinearMap.smulRight (coeffCounit F) (coeffCounit F) :=
      LinearMap.ext fun x => LinearMap.ext fun y => rfl
    rw [show (Coalgebra.counit : CoeffCoalgebra F →ₗ[k] k) = coeffCounit F
      from rfl, hmul, hk]
    exact D.compr₂_coeffMul_coeffCounit
  · rw [show (Coalgebra.comul : CoeffCoalgebra F →ₗ[k] _) = coeffComul F
      from rfl, Algebra.TensorProduct.one_def]
    exact D.coeffComul_coeffOne
  · apply CoeffCoalgebra.lhom_ext
    intro X
    apply TensorProduct.ext'
    intro f v
    simp only [LinearMap.comp_apply]
    apply CoeffCoalgebra.lhom_ext
    intro Y
    apply TensorProduct.ext'
    intro g w
    simp only [LinearMap.comp_apply, LinearMap.compr₂_apply,
      LinearMap.compl₁₂_apply, LinearMap.mul_apply',
      CoeffCoalgebra.comul_def]
    rw [show (matrixCoeff F X (f ⊗ₜ[k] v) * matrixCoeff F Y (g ⊗ₜ[k] w) :
        CoeffCoalgebra F) =
      D.coeffMul (matrixCoeff F X (f ⊗ₜ[k] v))
        (matrixCoeff F Y (g ⊗ₜ[k] w)) from rfl]
    rw [D.coeffComul_coeffMul X Y f v g w,
      coeffComul_matrixCoeff F X f v, coeffComul_matrixCoeff F Y g w,
      Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Algebra.TensorProduct.tmul_mul_tmul]
    rfl

end CoeffMulData

end GenericMul

/-! ## Word concatenation

The concatenation isomorphism `word V p ⊗ word V q ≅ word V (p + q)` in
`HodgeStructCat 0`, assembled from associators, one braiding (moving the
functional letters of `p` past the vector letters of `q`) and the
tensor-power addition isomorphisms. It is used **opaquely** throughout the
file: every multiplicative law conjugates a mismatch of parsings into a
genuine `WordCat`-morphism through this isomorphism, and only the
cancellation `hom ≫ inv = 𝟙` is ever needed — the coherence data is never
unfolded. -/

section WordConcat

/-- Componentwise addition on the word indices (the `InducedCategory`
wrapper hides the `ℕ × ℕ` instance from instance search). Concatenation of
words multiplies matrix coefficients over this monoid structure. -/
instance instAddWordCat (V : HodgeStructCat.{0} 0) : Add (WordCat V) :=
  inferInstanceAs (Add (ℕ × ℕ))

/-- Addition of tensor powers: the fixed-association iso
`X^{⊗a} ⊗ X^{⊗c} ≅ X^{⊗(a+c)}`, by right unitor and associators. -/
def tensorPowMul (X : HodgeStructCat.{0} 0) :
    (a c : ℕ) → tensorPow X a ⊗ tensorPow X c ≅ tensorPow X (a + c)
  | a, 0 => ρ_ (tensorPow X a)
  | a, c + 1 =>
      (α_ (tensorPow X a) (tensorPow X c) X).symm ≪≫
        MonoidalCategory.whiskerRightIso (tensorPowMul X a c) X

/-- **Word concatenation**: the isomorphism
`word V p ⊗ word V q ≅ word V (p + q)` of weight-0 Hodge structures — the
single braiding `β_` moves the dual letters of `p` past the vector letters
of `q`, and `tensorPowMul` merges the letter blocks. All multiplicative
structure on the coefficient coalgebra is induced by this map. -/
def wordConcat (V : HodgeStructCat.{0} 0) (p q : ℕ × ℕ) :
    word V p ⊗ word V q ≅ word V (p + q) :=
  α_ (tensorPow V p.1) (tensorPow (HodgeStructCat.dualObj V) p.2) (word V q) ≪≫
    MonoidalCategory.whiskerLeftIso (tensorPow V p.1)
      ((α_ (tensorPow (HodgeStructCat.dualObj V) p.2) (tensorPow V q.1)
          (tensorPow (HodgeStructCat.dualObj V) q.2)).symm ≪≫
        MonoidalCategory.whiskerRightIso
          (β_ (tensorPow (HodgeStructCat.dualObj V) p.2) (tensorPow V q.1))
          (tensorPow (HodgeStructCat.dualObj V) q.2) ≪≫
        α_ (tensorPow V q.1) (tensorPow (HodgeStructCat.dualObj V) p.2)
          (tensorPow (HodgeStructCat.dualObj V) q.2)) ≪≫
    (α_ (tensorPow V p.1) (tensorPow V q.1)
      (tensorPow (HodgeStructCat.dualObj V) p.2 ⊗
        tensorPow (HodgeStructCat.dualObj V) q.2)).symm ≪≫
    MonoidalCategory.whiskerRightIso (tensorPowMul V p.1 q.1)
      (tensorPow (HodgeStructCat.dualObj V) p.2 ⊗
        tensorPow (HodgeStructCat.dualObj V) q.2) ≪≫
    MonoidalCategory.whiskerLeftIso (tensorPow V (p.1 + q.1))
      (tensorPowMul (HodgeStructCat.dualObj V) p.2 q.2)

variable (V : HodgeStructCat.{0} 0)

/-- The underlying linear map of the word-concatenation isomorphism:
`F p ⊗ F q → F (p + q)` on the word fibers. -/
def wordConcatHom (p q : WordCat V) :
    (wordFiber V).obj p ⊗[ℚ] (wordFiber V).obj q →ₗ[ℚ]
      (wordFiber V).obj (p + q) :=
  (wordConcat V p q).hom.toLinearMap

/-- The underlying linear map of the inverse of the word-concatenation
isomorphism: `F (p + q) → F p ⊗ F q` on the word fibers. -/
def wordConcatInv (p q : WordCat V) :
    (wordFiber V).obj (p + q) →ₗ[ℚ]
      (wordFiber V).obj p ⊗[ℚ] (wordFiber V).obj q :=
  (wordConcat V p q).inv.toLinearMap

theorem wordConcatInv_comp_wordConcatHom (p q : WordCat V) :
    wordConcatInv V p q ∘ₗ wordConcatHom V p q = LinearMap.id :=
  HodgeStructCat.iso_hom_inv_toLinearMap (wordConcat V p q)

theorem wordConcatHom_comp_wordConcatInv (p q : WordCat V) :
    wordConcatHom V p q ∘ₗ wordConcatInv V p q = LinearMap.id :=
  HodgeStructCat.iso_inv_hom_toLinearMap (wordConcat V p q)

@[simp] theorem wordConcatInv_wordConcatHom_apply (p q : WordCat V)
    (x : (wordFiber V).obj p ⊗[ℚ] (wordFiber V).obj q) :
    wordConcatInv V p q (wordConcatHom V p q x) = x :=
  HodgeStructCat.iso_inv_hom_apply (wordConcat V p q) x

@[simp] theorem wordConcatHom_wordConcatInv_apply (p q : WordCat V)
    (y : (wordFiber V).obj (p + q)) :
    wordConcatHom V p q (wordConcatInv V p q y) = y :=
  HodgeStructCat.iso_hom_inv_apply (wordConcat V p q) y

/-- **Matrix-coefficient naturality along morphisms of word objects**, in
precomposition form: for a morphism `e` of Hodge structures between two word
objects, the matrix coefficient of `ψ ∘ e` against `ξ` at the source word is
the matrix coefficient of `ψ` against `e ξ` at the target word. This is the
coend relation of `CoeffCoalgebra.lean` restated so that no `Functor.map`
or `dualMap` plumbing appears at use sites; every multiplicative law below
is an application of this lemma at a `wordConcat`-conjugated morphism. -/
theorem matrixCoeff_word_naturality {s t : WordCat V}
    (e : word V s ⟶ word V t)
    (ψ : Module.Dual ℚ ((wordFiber V).obj t)) (ξ : (wordFiber V).obj s) :
    matrixCoeff (wordFiber V) s ((ψ ∘ₗ e.toLinearMap) ⊗ₜ[ℚ] ξ) =
      matrixCoeff (wordFiber V) t (ψ ⊗ₜ[ℚ] e.toLinearMap ξ) :=
  matrixCoeff_naturality (wordFiber V)
    (InducedCategory.homMk (X := s) (Y := t) e) ψ ξ

/-- Two linear maps out of a concatenated word fiber agree as soon as they
agree after the concatenation isomorphism (its inverse splits the
composition). -/
theorem wordConcatHom_cancel {p q : WordCat V} {T : Type}
    [AddCommGroup T] [Module ℚ T]
    {φ φ' : (wordFiber V).obj (p + q) →ₗ[ℚ] T}
    (h : φ ∘ₗ wordConcatHom V p q = φ' ∘ₗ wordConcatHom V p q) : φ = φ' := by
  refine LinearMap.ext fun y => ?_
  have hy := LinearMap.congr_fun h (wordConcatInv V p q y)
  simpa only [LinearMap.comp_apply, wordConcatHom_wordConcatInv_apply] using hy

end WordConcat

/-! ## The concatenation data of the word diagram

The `CoeffMulData` instantiation: indices multiply by componentwise
addition, concatenation is `wordConcat`, and the index-level morphisms are
`InducedCategory.homMk` of the `wordConcat`-conjugated structure morphisms
of `HodgeStructCat 0`. Every fiber obligation is discharged by respelling
the (definitionally transparent) fiber of the conjugate in coend spelling
and cancelling `wordConcatInv ∘ wordConcatHom`. -/

section WordMulData

variable (V : HodgeStructCat.{0} 0)

/-- The unit functional on the empty-word fiber `ℚ ⊗ ℚ`: the left unitor.
(The underlying functional of `mtUnit`.) -/
def wordUnitFunc : Module.Dual ℚ ((wordFiber V).obj ((0, 0) : WordCat V)) :=
  show Module.Dual ℚ (ℚ ⊗[ℚ] ℚ) from (TensorProduct.lid ℚ ℚ).toLinearMap

/-- The unit vector `1 ⊗ 1` of the empty-word fiber. -/
def wordUnitVec : (wordFiber V).obj ((0, 0) : WordCat V) :=
  show ℚ ⊗[ℚ] ℚ from (1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ)

/-- The one-element basis of the empty-word fiber, with vector `1 ⊗ 1` and
coordinate the left unitor. -/
def wordUnitBasis : Basis PUnit ℚ ((wordFiber V).obj ((0, 0) : WordCat V)) :=
  (Basis.singleton PUnit ℚ).map
    (show ℚ ≃ₗ[ℚ] ((wordFiber V).obj ((0, 0) : WordCat V)) from
      (TensorProduct.lid ℚ ℚ).symm)

/-- **The concatenation data of the tensor-word diagram**: word indices add,
fibers concatenate along `wordConcat`, and the one-sided maps, the
associator, the braiding and the unitors of `HodgeStructCat 0` supply the
index-level morphisms. This is the packet from which the generic layer
builds the bialgebra. -/
def wordMulData : CoeffMulData (wordFiber V) where
  mul p q := p + q
  concat := wordConcatHom V
  concatInv := wordConcatInv V
  concatInv_concat := wordConcatInv_wordConcatHom_apply V
  concat_concatInv := wordConcatHom_wordConcatInv_apply V
  right p {q q'} u := InducedCategory.homMk
    ((wordConcat V p q).inv ≫ (word V p ◁ u.hom) ≫ (wordConcat V p q').hom)
  right_concat p {q q'} u a b := by
    show ((wordConcatHom V p q' ∘ₗ
          TensorProduct.map LinearMap.id ((wordFiber V).map u).hom) ∘ₗ
        wordConcatInv V p q) (wordConcatHom V p q (a ⊗ₜ[ℚ] b)) =
      wordConcatHom V p q' (a ⊗ₜ[ℚ] ((wordFiber V).map u).hom b)
    simp only [LinearMap.comp_apply, wordConcatInv_wordConcatHom_apply,
      TensorProduct.map_tmul, LinearMap.id_apply]
  left {p p'} t q := InducedCategory.homMk
    ((wordConcat V p q).inv ≫ (t.hom ▷ word V q) ≫ (wordConcat V p' q).hom)
  left_concat {p p'} t q a b := by
    show ((wordConcatHom V p' q ∘ₗ
          TensorProduct.map ((wordFiber V).map t).hom LinearMap.id) ∘ₗ
        wordConcatInv V p q) (wordConcatHom V p q (a ⊗ₜ[ℚ] b)) =
      wordConcatHom V p' q (((wordFiber V).map t).hom a ⊗ₜ[ℚ] b)
    simp only [LinearMap.comp_apply, wordConcatInv_wordConcatHom_apply,
      TensorProduct.map_tmul, LinearMap.id_apply]
  assocMor p q r := InducedCategory.homMk
    ((wordConcat V (p + q) r).inv ≫
      ((wordConcat V p q).inv ▷ word V r) ≫
      (α_ (word V p) (word V q) (word V r)).hom ≫
      (word V p ◁ (wordConcat V q r).hom) ≫
      (wordConcat V p (q + r)).hom)
  assoc_concat p q r a b c := by
    show ((((wordConcatHom V p (q + r) ∘ₗ
            TensorProduct.map LinearMap.id (wordConcatHom V q r)) ∘ₗ
          (TensorProduct.assoc ℚ ((wordFiber V).obj p) ((wordFiber V).obj q)
            ((wordFiber V).obj r)).toLinearMap) ∘ₗ
        TensorProduct.map (wordConcatInv V p q) LinearMap.id) ∘ₗ
        wordConcatInv V (p + q) r)
        (wordConcatHom V (p + q) r
          (wordConcatHom V p q (a ⊗ₜ[ℚ] b) ⊗ₜ[ℚ] c)) =
      wordConcatHom V p (q + r) (a ⊗ₜ[ℚ] wordConcatHom V q r (b ⊗ₜ[ℚ] c))
    simp only [LinearMap.comp_apply, wordConcatInv_wordConcatHom_apply,
      TensorProduct.map_tmul, LinearMap.id_apply, LinearEquiv.coe_coe,
      TensorProduct.assoc_tmul]
  swapMor p q := InducedCategory.homMk
    ((wordConcat V p q).inv ≫ (β_ (word V p) (word V q)).hom ≫
      (wordConcat V q p).hom)
  swap_concat p q a b := by
    show ((wordConcatHom V q p ∘ₗ
          (TensorProduct.comm ℚ ((wordFiber V).obj p)
            ((wordFiber V).obj q)).toLinearMap) ∘ₗ
        wordConcatInv V p q) (wordConcatHom V p q (a ⊗ₜ[ℚ] b)) =
      wordConcatHom V q p (b ⊗ₜ[ℚ] a)
    simp only [LinearMap.comp_apply, wordConcatInv_wordConcatHom_apply,
      LinearEquiv.coe_coe, TensorProduct.comm_tmul]
  one := ((0, 0) : WordCat V)
  unitVec := wordUnitVec V
  unitFunc := wordUnitFunc V
  unitFunc_unitVec := by
    show (TensorProduct.lid ℚ ℚ).toLinearMap ((1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ)) = 1
    simp
  lunitMor q := InducedCategory.homMk
    ((wordConcat V ((0, 0) : WordCat V) q).inv ≫
      ((λ_ (𝟙_ (HodgeStructCat.{0} 0))).hom ▷ word V q) ≫
      (λ_ (word V q)).hom)
  lunit_concat q x w := by
    show (((TensorProduct.lid ℚ ((wordFiber V).obj q)).toLinearMap ∘ₗ
          TensorProduct.map (wordUnitFunc V) LinearMap.id) ∘ₗ
        wordConcatInv V ((0, 0) : WordCat V) q)
        (wordConcatHom V ((0, 0) : WordCat V) q (x ⊗ₜ[ℚ] w)) =
      wordUnitFunc V x • w
    simp only [LinearMap.comp_apply, wordConcatInv_wordConcatHom_apply,
      TensorProduct.map_tmul, LinearMap.id_apply, LinearEquiv.coe_coe,
      TensorProduct.lid_tmul]
  runitMor q := InducedCategory.homMk
    ((wordConcat V q ((0, 0) : WordCat V)).inv ≫
      (word V q ◁ (λ_ (𝟙_ (HodgeStructCat.{0} 0))).hom) ≫
      (ρ_ (word V q)).hom)
  runit_concat q x w := by
    show (((TensorProduct.rid ℚ ((wordFiber V).obj q)).toLinearMap ∘ₗ
          TensorProduct.map LinearMap.id (wordUnitFunc V)) ∘ₗ
        wordConcatInv V q ((0, 0) : WordCat V))
        (wordConcatHom V q ((0, 0) : WordCat V) (w ⊗ₜ[ℚ] x)) =
      wordUnitFunc V x • w
    simp only [LinearMap.comp_apply, wordConcatInv_wordConcatHom_apply,
      TensorProduct.map_tmul, LinearMap.id_apply, LinearEquiv.coe_coe,
      TensorProduct.rid_tmul]
  unitBasis := wordUnitBasis V
  unitBasis_default := by
    show ((Basis.singleton PUnit ℚ).map
      (show ℚ ≃ₗ[ℚ] ((wordFiber V).obj ((0, 0) : WordCat V)) from
        (TensorProduct.lid ℚ ℚ).symm)) default = wordUnitVec V
    rw [Basis.map_apply, Basis.singleton_apply]
    exact TensorProduct.lid_symm_apply (1 : ℚ)
  unitBasis_coord x :=
    Basis.singleton_repr PUnit ℚ ((TensorProduct.lid ℚ ℚ) x) PUnit.unit

end WordMulData

/-! ## The bialgebra structure on `mtCoalgebra V` -/

section MtBialgebra

variable (V : HodgeStructCat.{0} 0)

/-- **The coefficient coalgebra of the tensor-word diagram is a commutative
ring**, with multiplication induced by word concatenation and unit `mtUnit`.
The additive structure is the coend module structure on the nose. -/
noncomputable instance instCommRingMtCoalgebra : CommRing (mtCoalgebra V) :=
  (wordMulData V).commRing

/-- The `ℚ`-algebra structure on the coefficient coalgebra, sharing the
coend module structure on the nose. -/
noncomputable instance instAlgebraMtCoalgebra : Algebra ℚ (mtCoalgebra V) :=
  (wordMulData V).algebra

/-- **The coefficient coalgebra of the tensor-word diagram of a weight-0
rational Hodge structure is a bialgebra over `ℚ`**: the coalgebra of
`CoeffCoalgebra.lean` and the concatenation algebra are compatible. -/
noncomputable instance instBialgebraMtCoalgebra : Bialgebra ℚ (mtCoalgebra V) :=
  (wordMulData V).bialgebra

/-- The ring multiplication is the descended concatenation multiplication. -/
theorem mtCoalgebra_mul_def (x y : mtCoalgebra V) :
    x * y = (wordMulData V).coeffMul x y := rfl

/-- The ring unit is the Stage-3 hook `mtUnit`. -/
theorem mtCoalgebra_one_def : (1 : mtCoalgebra V) = mtUnit V := rfl

/-- **Generator form of the multiplication**: the product of two matrix
coefficients on pure tensors is the matrix coefficient, at the concatenated
word, of the distributed functionals against the concatenated vectors. -/
theorem matrixCoeff_mul_matrixCoeff (p q : WordCat V)
    (f : Module.Dual ℚ ((wordFiber V).obj p)) (v : (wordFiber V).obj p)
    (g : Module.Dual ℚ ((wordFiber V).obj q)) (w : (wordFiber V).obj q) :
    matrixCoeff (wordFiber V) p (f ⊗ₜ[ℚ] v) *
        matrixCoeff (wordFiber V) q (g ⊗ₜ[ℚ] w) =
      matrixCoeff (wordFiber V) (p + q)
        ((TensorProduct.dualDistrib ℚ ((wordFiber V).obj p)
            ((wordFiber V).obj q) (f ⊗ₜ[ℚ] g) ∘ₗ wordConcatInv V p q) ⊗ₜ[ℚ]
          wordConcatHom V p q (v ⊗ₜ[ℚ] w)) :=
  (wordMulData V).coeffMul_matrixCoeff_tmul p q f v g w

/-- The counit of the coefficient coalgebra is multiplicative (bialgebra
compatibility, in the Stage-3 vocabulary). -/
theorem coeffCounit_mul (x y : mtCoalgebra V) :
    coeffCounit (wordFiber V) (x * y) =
      coeffCounit (wordFiber V) x * coeffCounit (wordFiber V) y :=
  Bialgebra.counit_mul x y

/-- The comultiplication of the coefficient coalgebra is multiplicative
(bialgebra compatibility, in the Stage-3 vocabulary). -/
theorem coeffComul_mul (x y : mtCoalgebra V) :
    coeffComul (wordFiber V) (x * y) =
      coeffComul (wordFiber V) x * coeffComul (wordFiber V) y :=
  Bialgebra.comul_mul x y

/-- The comultiplication of the unit (`Δ(1) = 1 ⊗ 1`, through the
one-dimensional empty-word fiber). -/
theorem coeffComul_mtUnit :
    coeffComul (wordFiber V) (mtUnit V) = mtUnit V ⊗ₜ[ℚ] mtUnit V :=
  (wordMulData V).coeffComul_coeffOne

/-- Compile-time witness: the module structure underlying the algebra is
the coend module structure on the nose (no instance diamond). -/
example : (Algebra.toModule : Module ℚ (mtCoalgebra V)) =
    CoeffCoalgebra.instModule (wordFiber V) := rfl

/-- Compile-time witness: the coalgebra underlying the bialgebra is the
Stage-3 coalgebra on the nose. -/
example : (Bialgebra.toCoalgebra : Coalgebra ℚ (mtCoalgebra V)) =
    CoeffCoalgebra.instCoalgebra (wordFiber V) := rfl

/-- Compile-time witness: the bialgebra instance is found by instance
search. -/
noncomputable example : Bialgebra ℚ (mtCoalgebra V) := inferInstance

/-- The coefficient bialgebra of the tensor words of `V`, as an object of
the bundled category of `ℚ`-bialgebras. -/
noncomputable def mtBialgObj : BialgCat ℚ :=
  BialgCat.of ℚ (mtCoalgebra V)

/-- The coefficient bialgebra of the tensor words of `V`, as an object of
the bundled category of *commutative* `ℚ`-bialgebras. -/
noncomputable def mtCommBialgObj : CommBialgCat ℚ :=
  CommBialgCat.of ℚ (mtCoalgebra V)

end MtBialgebra

end HodgePilot
