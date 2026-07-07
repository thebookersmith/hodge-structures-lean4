import HodgePilot.Coherence
import HodgePilot.Symmetric
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.CategoryTheory.Monoidal.Rigid.Braided

/-! # The total category of pure rational Hodge structures (all weights)

This file implements design (A) of the symmetric-layer memo (§7): the *total*
category `HodgeStruct` whose objects are pure rational Hodge structures of
**any** weight, with the weight stored as a *data field* rather than a type
index. Morphisms are `ℚ`-linear maps whose complexification respects the
`(p,q)`-decompositions — the `maps_pieces` condition of `Morphisms.lean`
verbatim, which is now meaningful between structures of *different* weights.

Main results:

* `HodgeStruct` / `HodgeStruct.Hom` / `HodgeStruct.category` — the bundled
  total category, at every universe;
* `HodgeStruct.eq_zero_of_weight_ne` — **automatic vanishing**: between
  objects of different weights every morphism is zero (each source piece is
  forced into a piece indexed by the wrong weight sum, which is `⊥` by the
  support condition; internality then kills the complexified map, and
  faithful flatness of `ℂ/ℚ` kills the map itself);
* `HodgeStruct.monoidalCategory` — a Mathlib `MonoidalCategory` instance on
  `HodgeStruct.{0}` with **no weight casts anywhere**: the tensor product of
  objects of weights `n` and `m` simply has weight `n + m`, the unit is
  `ℚ(0)` at weight `0`, and the associator and unitors are ordinary
  morphisms because `Hom` no longer demands equal weights. The entire
  `weightCast`/`castWeight` bookkeeping layer of the fixed-weight development
  evaporates;
* `HodgeStruct.braidedCategory` / `HodgeStruct.symmetricCategory` — the
  braided and symmetric structures;
* `HodgeStruct.incl n` — the weight-`n` inclusion functor
  `HodgeStructCat n ⥤ HodgeStruct` (faithful at every weight and universe;
  monoidal and braided at weight `0`, universe `0`);
* `HodgeStruct.toModuleCat` — the fiber functor to `ℚ`-vector spaces
  (faithful at every universe; monoidal and braided at universe `0`, with
  identity `ε`/`μ`, and it commutes with the inclusions on the nose);
* `HodgeStruct.exactPairing` / `hasRightDual` / `rigidCategory` — **every
  object is dualizable**: `⟨-n, V^*, h.dual⟩` is a right dual of
  `⟨n, V, h⟩` via the evaluation/coevaluation of `Rigidity.lean` (now
  cast-free morphisms), the triangle identities being Mathlib's
  `contractLeft_assoc_coevaluation`(`'`); a `RigidCategory` instance follows
  through the braiding (`BraidedCategory.rigidCategoryOfRightRigidCategory`).

**Universe constraint.** The monoidal unit's carrier is `ℚ : Type 0`, so the
monoidal (hence braided, symmetric, rigid) instances live on
`HodgeStruct.{0}`, exactly as for the fixed-weight instance of
`Coherence.lean`. The category itself, the vanishing lemma, both functors
and their faithfulness are universe-polymorphic.

**Not abelian.** `HodgeStruct` has zero morphisms and (weight-wise)
Hom-groups, but a biproduct `X ⊕ Y` of objects of different weights is not
pure of any weight, so the total category is *not* additive and *not*
abelian. The abelian totalization is design (B) — finitely supported weight
families with the convolution tensor — a follow-up module.

**Design notes.**

* All coherence data reuses the fixed-weight development *by proof
  transport*: `weightCast` leaves the piece family `H` untouched, so the
  `maps_pieces` fields of `assocHom`, the unitors, `braidHom`, `evalHom` and
  `coevalHom` of `Monoidal.lean`/`Braiding.lean`/`Rigidity.lean` are
  *definitionally* the stripe conditions needed here — no lemma is re-proved.
* The only genuinely re-proved statement is `tensorPiece_map_le`, the
  weight-free form of `HodgeHom.tensorHom`'s piece condition (the original
  proof never used the weights; it is restated for arbitrary weight pairs).
* When transporting a `maps_pieces` proof, the accompanying `toLinearMap`
  data must be stated as the *existing* morphism's `.toLinearMap` field, not
  re-elaborated afresh: writing `((… ).symm : _ →ₗ[ℚ] _)` anew produces a
  coercion term the unifier cannot cheaply reconcile with the transported
  proof's type (an `isDefEq`/`whnf` heartbeat timeout under
  `Submodule.map`), while the field-projection form aligns syntactically and
  elaborates instantly. Forward maps (plain `.toLinearMap` of equivalences)
  are unaffected.
-/

open scoped TensorProduct

open CategoryTheory MonoidalCategory Module

noncomputable section

universe u

namespace HodgePilot

/-! ## A flatness lemma: `w ↦ 1 ⊗ₜ w` is injective

Used to descend "the complexification of `f` is zero" to `f = 0` in the
automatic-vanishing theorem. -/

/-- The canonical map `w ↦ (1 : ℂ) ⊗ₜ w` into the complexification is
injective: it is the base change of the (injective) algebra map `ℚ → ℂ`
along the flat module `W`, composed with the left unitor. -/
theorem oneTmul_injective (W : Type u) [AddCommGroup W] [Module ℚ W] :
    Function.Injective (fun w : W => (1 : ℂ) ⊗ₜ[ℚ] w) := by
  have halg : Function.Injective (Algebra.linearMap ℚ ℂ) := by
    intro a b hab
    have hcast : ((a : ℚ) : ℂ) = ((b : ℚ) : ℂ) := by
      rw [← eq_ratCast (algebraMap ℚ ℂ) a, ← eq_ratCast (algebraMap ℚ ℂ) b]
      exact hab
    exact_mod_cast hcast
  have h1 : (fun w : W => (1 : ℂ) ⊗ₜ[ℚ] w) =
      ⇑((Algebra.linearMap ℚ ℂ).rTensor W) ∘ ⇑(TensorProduct.lid ℚ W).symm := by
    funext w
    simp only [Function.comp_apply, TensorProduct.lid_symm_apply,
      LinearMap.rTensor_tmul, Algebra.linearMap_apply, map_one]
  rw [h1]
  exact (Module.Flat.rTensor_preserves_injective_linearMap _ halg).comp
    (TensorProduct.lid ℚ W).symm.injective

/-! ## The weight-free tensor piece condition

The `maps_pieces` proof of `HodgeHom.tensorHom` never uses the weights of
the four structures; this is its weight-free restatement, the only piece of
the fixed-weight development that must be re-proved rather than transported.
-/

section TensorPieceMap

variable {n n' m m' : ℤ} {V V' W W' : Type*}
  [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V]
  [AddCommGroup V'] [Module ℚ V'] [Module.Finite ℚ V']
  [AddCommGroup W] [Module ℚ W] [Module.Finite ℚ W]
  [AddCommGroup W'] [Module ℚ W'] [Module.Finite ℚ W']

/-- The tensor product of two linear maps that respect the `(p,q)`-pieces
respects the tensor pieces, summand by summand — for structures of four
possibly different weights. -/
theorem tensorPiece_map_le {h : QHodgeStructure n V} {h' : QHodgeStructure n' V'}
    {k : QHodgeStructure m W} {k' : QHodgeStructure m' W'}
    {φ : V →ₗ[ℚ] V'} {ψ : W →ₗ[ℚ] W'}
    (hφ : ∀ pq : ℤ × ℤ, (h.H pq).map (φ.baseChange ℂ) ≤ h'.H pq)
    (hψ : ∀ pq : ℤ × ℤ, (k.H pq).map (ψ.baseChange ℂ) ≤ k'.H pq)
    (pq : ℤ × ℤ) :
    (tensorPiece h k pq).map ((TensorProduct.map φ ψ).baseChange ℂ) ≤
      tensorPiece h' k' pq := by
  rw [tensorPiece_def h k pq]
  simp_rw [Submodule.map_iSup]
  refine iSup₂_le fun x hx => ?_
  intro w hw
  obtain ⟨t, ht, rfl⟩ := Submodule.mem_map.mp hw
  obtain ⟨s, hs, rfl⟩ := Submodule.mem_map.mp ht
  obtain ⟨u, rfl⟩ := LinearMap.mem_range.mp hs
  clear hw ht hs
  induction u using TensorProduct.induction_on with
  | zero => simp only [map_zero]; exact Submodule.zero_mem _
  | add u₁ u₂ h₁ h₂ => simp only [map_add]; exact Submodule.add_mem _ h₁ h₂
  | tmul a b =>
      simp only [TensorProduct.mapIncl, TensorProduct.map_tmul,
        Submodule.coe_subtype, LinearEquiv.coe_coe]
      rw [baseChange_map_tensorEquiv]
      have hle : (LinearMap.range
            (TensorProduct.mapIncl (h'.H x.1) (k'.H x.2))).map
          (tensorEquiv V' W').toLinearMap ≤ tensorPiece h' k' pq :=
        le_iSup₂ (f := fun (x : (ℤ × ℤ) × (ℤ × ℤ)) (_ : x.1 + x.2 = pq) =>
          (LinearMap.range (TensorProduct.mapIncl (h'.H x.1) (k'.H x.2))).map
            (tensorEquiv V' W').toLinearMap) x hx
      refine hle (Submodule.mem_map_of_mem (LinearMap.mem_range.mpr
        ⟨(⟨_, hφ x.1 (Submodule.mem_map_of_mem a.2)⟩ : h'.H x.1) ⊗ₜ[ℂ]
          (⟨_, hψ x.2 (Submodule.mem_map_of_mem b.2)⟩ : k'.H x.2), rfl⟩))

end TensorPieceMap

/-! ## Objects and morphisms of the total category -/

/-- An object of the total category of pure rational Hodge structures: a
weight `n : ℤ` (a *data field*, not a type index), a finite-dimensional
`ℚ`-vector space, and a pure Hodge structure of that weight on it. -/
structure HodgeStruct where
  /-- The weight. -/
  weight : ℤ
  /-- The underlying `ℚ`-vector space. -/
  carrier : Type u
  [isAddCommGroup : AddCommGroup carrier]
  [isModule : Module ℚ carrier]
  [isFinite : Module.Finite ℚ carrier]
  /-- The pure rational Hodge structure of weight `weight` on the carrier. -/
  str : QHodgeStructure weight carrier

attribute [instance] HodgeStruct.isAddCommGroup HodgeStruct.isModule
  HodgeStruct.isFinite

namespace HodgeStruct

instance : CoeSort (HodgeStruct.{u}) (Type u) :=
  ⟨HodgeStruct.carrier⟩

/-- The object of the total category associated to a pure rational Hodge
structure of weight `n`. -/
def of (n : ℤ) (V : Type u) [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V]
    (hV : QHodgeStructure n V) : HodgeStruct.{u} where
  weight := n
  carrier := V
  str := hV

/-- A morphism of the total category: a `ℚ`-linear map whose complexification
carries each `(p,q)`-piece of the source into the corresponding piece of the
target — the `maps_pieces` condition of `Morphisms.lean` verbatim, now
between structures of possibly different weights. -/
structure Hom (X Y : HodgeStruct.{u}) where
  /-- The underlying `ℚ`-linear map. -/
  toLinearMap : X.carrier →ₗ[ℚ] Y.carrier
  maps_pieces : ∀ pq : ℤ × ℤ,
    (X.str.H pq).map (toLinearMap.baseChange ℂ) ≤ Y.str.H pq

namespace Hom

/-- Morphisms of the total category are determined by their underlying linear
maps (the `maps_pieces` field is a `Prop`). -/
theorem ext' {X Y : HodgeStruct.{u}} {f g : Hom X Y}
    (h : f.toLinearMap = g.toLinearMap) : f = g := by
  cases f; cases g; cases h; rfl

/-- The identity morphism. -/
def id (X : HodgeStruct.{u}) : Hom X X where
  toLinearMap := LinearMap.id
  maps_pieces := fun pq => by
    rw [LinearMap.baseChange_id, Submodule.map_id]

/-- Composition of morphisms of the total category. -/
def comp {X Y Z : HodgeStruct.{u}} (g : Hom Y Z) (f : Hom X Y) : Hom X Z where
  toLinearMap := g.toLinearMap.comp f.toLinearMap
  maps_pieces := fun pq => by
    rw [LinearMap.baseChange_comp, Submodule.map_comp]
    exact le_trans (Submodule.map_mono (f.maps_pieces pq)) (g.maps_pieces pq)

theorem comp_id {X Y : HodgeStruct.{u}} (f : Hom X Y) :
    f.comp (Hom.id X) = f := by
  cases f; rfl

theorem id_comp {X Y : HodgeStruct.{u}} (f : Hom X Y) :
    (Hom.id Y).comp f = f := by
  cases f; rfl

theorem comp_assoc {X Y Z S : HodgeStruct.{u}}
    (h : Hom Z S) (g : Hom Y Z) (f : Hom X Y) :
    (h.comp g).comp f = h.comp (g.comp f) := by
  cases h; cases g; cases f; rfl

end Hom

/-- **The total category of pure rational Hodge structures**, all weights
together, at every universe. -/
instance category : Category (HodgeStruct.{u}) where
  Hom X Y := Hom X Y
  id X := Hom.id X
  comp f g := Hom.comp g f
  id_comp f := Hom.comp_id f
  comp_id f := Hom.id_comp f
  assoc f g h := (Hom.comp_assoc h g f).symm

/-- Two morphisms of the total category are equal when their underlying
linear maps agree. -/
@[ext]
theorem hom_ext {X Y : HodgeStruct.{u}} {f g : X ⟶ Y}
    (h : f.toLinearMap = g.toLinearMap) : f = g :=
  Hom.ext' h

@[simp] theorem id_toLinearMap (X : HodgeStruct.{u}) :
    (𝟙 X : X ⟶ X).toLinearMap = LinearMap.id := rfl

@[simp] theorem comp_toLinearMap {X Y Z : HodgeStruct.{u}}
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).toLinearMap = g.toLinearMap.comp f.toLinearMap := rfl

/-! ## Automatic vanishing across weights -/

/-- The zero morphism, between any two objects of the total category. -/
instance homZero (X Y : HodgeStruct.{u}) : Zero (X ⟶ Y) :=
  ⟨{ toLinearMap := 0
     maps_pieces := fun pq => by
       rw [LinearMap.baseChange_zero, Submodule.map_zero]
       exact bot_le }⟩

@[simp] theorem zero_toLinearMap (X Y : HodgeStruct.{u}) :
    (0 : X ⟶ Y).toLinearMap = 0 := rfl

/-- The underlying linear map of a morphism between objects of *different*
weights is zero: every nonzero source piece sits over the source weight, so
its image piece sits over the wrong weight for the target and is `⊥` by the
support condition; internality of the source decomposition then forces the
complexified map to vanish, and injectivity of `w ↦ 1 ⊗ₜ w` descends this to
the rational map. -/
theorem toLinearMap_eq_zero_of_weight_ne {X Y : HodgeStruct.{u}} (f : X ⟶ Y)
    (hw : X.weight ≠ Y.weight) : f.toLinearMap = 0 := by
  -- Step 1: every piece maps to `⊥`.
  have hbot : ∀ pq : ℤ × ℤ,
      (X.str.H pq).map (f.toLinearMap.baseChange ℂ) ≤ ⊥ := by
    intro pq
    by_cases hp : pq.1 + pq.2 = X.weight
    · have hY : Y.str.H pq = ⊥ := Y.str.supported pq (by rw [hp]; exact hw)
      exact hY ▸ f.maps_pieces pq
    · rw [X.str.supported pq hp, Submodule.map_bot]
  -- Step 2: internality makes the complexified map vanish.
  have hrange : LinearMap.range (f.toLinearMap.baseChange ℂ) = ⊥ := by
    rw [← Submodule.map_top, ← X.str.isInternal.submodule_iSup_eq_top,
      Submodule.map_iSup]
    exact le_bot_iff.mp (iSup_le hbot)
  have hbc : f.toLinearMap.baseChange ℂ = 0 := LinearMap.range_eq_bot.mp hrange
  -- Step 3: descend to the rational map.
  refine LinearMap.ext fun v => ?_
  have h0 : f.toLinearMap.baseChange ℂ ((1 : ℂ) ⊗ₜ[ℚ] v) = 0 := by
    rw [hbc]; rfl
  rw [LinearMap.baseChange_tmul] at h0
  refine oneTmul_injective Y.carrier ?_
  show (1 : ℂ) ⊗ₜ[ℚ] (f.toLinearMap v) = (1 : ℂ) ⊗ₜ[ℚ] (0 : Y.carrier)
  rw [TensorProduct.tmul_zero]
  exact h0

/-- **Automatic vanishing**: between objects of different weights, every
morphism of the total category is zero. -/
theorem eq_zero_of_weight_ne {X Y : HodgeStruct.{u}} (f : X ⟶ Y)
    (hw : X.weight ≠ Y.weight) : f = 0 :=
  hom_ext (toLinearMap_eq_zero_of_weight_ne f hw)

/-! ## The tensor product — with no weight casts

The tensor product of objects of weights `n` and `m` is the object of weight
`n + m` carried by `Tensor.lean`'s construction; because `Hom` no longer
demands equal weights, the associator, unitors and braiding are ordinary
morphisms, and *no `weightCast` appears anywhere*. All stripe conditions are
the `maps_pieces` fields of the fixed-weight development, transported
definitionally (`weightCast` does not touch the piece family `H`). -/

/-- The tensor product of two objects of the total category: weight
`X.weight + Y.weight` on `X.carrier ⊗[ℚ] Y.carrier`. -/
noncomputable def tensorObj (X Y : HodgeStruct.{u}) : HodgeStruct.{u} :=
  of (X.weight + Y.weight) (X.carrier ⊗[ℚ] Y.carrier) (X.str.tensor Y.str)

/-- The tensor product of two morphisms of the total category. -/
noncomputable def Hom.tensor {X₁ Y₁ X₂ Y₂ : HodgeStruct.{u}}
    (f : Hom X₁ Y₁) (g : Hom X₂ Y₂) :
    Hom (X₁.tensorObj X₂) (Y₁.tensorObj Y₂) where
  toLinearMap := TensorProduct.map f.toLinearMap g.toLinearMap
  maps_pieces := tensorPiece_map_le f.maps_pieces g.maps_pieces

@[simp] theorem Hom.tensor_toLinearMap {X₁ Y₁ X₂ Y₂ : HodgeStruct.{u}}
    (f : Hom X₁ Y₁) (g : Hom X₂ Y₂) :
    (f.tensor g).toLinearMap =
      TensorProduct.map f.toLinearMap g.toLinearMap := rfl

/-- The unit object: the Tate structure `ℚ(0)` at weight `0`. Its carrier is
`ℚ : Type 0`, which pins the monoidal instance to universe `0`. -/
noncomputable def unitObj : HodgeStruct.{0} := of 0 ℚ hodgeUnit

/-- The associator of the total category, as a morphism — cast-free: source
weight `(n + m) + p`, target weight `n + (m + p)`, no constraint demanded. -/
noncomputable def assocHom (X Y Z : HodgeStruct.{u}) :
    Hom ((X.tensorObj Y).tensorObj Z) (X.tensorObj (Y.tensorObj Z)) where
  toLinearMap := (TensorProduct.assoc ℚ X.carrier Y.carrier Z.carrier).toLinearMap
  maps_pieces := (X.str.assocHom Y.str Z.str).maps_pieces

/-- The inverse associator of the total category, as a morphism. Both fields
are those of the fixed-weight `assocInv` (stating the coercion afresh
mis-aligns the unifier — see the design notes). -/
noncomputable def assocInv (X Y Z : HodgeStruct.{u}) :
    Hom (X.tensorObj (Y.tensorObj Z)) ((X.tensorObj Y).tensorObj Z) where
  toLinearMap := (X.str.assocInv Y.str Z.str).toLinearMap
  maps_pieces := (X.str.assocInv Y.str Z.str).maps_pieces

/-- The associator isomorphism of the total category. -/
noncomputable def assocIso (X Y Z : HodgeStruct.{u}) :
    (X.tensorObj Y).tensorObj Z ≅ X.tensorObj (Y.tensorObj Z) where
  hom := assocHom X Y Z
  inv := assocInv X Y Z
  hom_inv_id := by
    apply hom_ext
    refine LinearMap.ext fun v => ?_
    show (TensorProduct.assoc ℚ _ _ _).symm ((TensorProduct.assoc ℚ _ _ _) v) = v
    exact (TensorProduct.assoc ℚ _ _ _).symm_apply_apply v
  inv_hom_id := by
    apply hom_ext
    refine LinearMap.ext fun v => ?_
    show (TensorProduct.assoc ℚ _ _ _) ((TensorProduct.assoc ℚ _ _ _).symm v) = v
    exact (TensorProduct.assoc ℚ _ _ _).apply_symm_apply v

/-- The left unitor of the total category, as a morphism `𝟙(0) ⊗ X ⟶ X` —
cast-free: source weight `0 + n`, target weight `n`. -/
noncomputable def leftUnitorHom (X : HodgeStruct.{0}) :
    Hom (unitObj.tensorObj X) X where
  toLinearMap := (TensorProduct.lid ℚ X.carrier).toLinearMap
  maps_pieces := X.str.leftUnitorHom.maps_pieces

/-- The inverse left unitor of the total category, as a morphism. -/
noncomputable def leftUnitorInv (X : HodgeStruct.{0}) :
    Hom X (unitObj.tensorObj X) where
  toLinearMap := X.str.leftUnitorInv.toLinearMap
  maps_pieces := X.str.leftUnitorInv.maps_pieces

/-- The left unitor isomorphism of the total category. -/
noncomputable def leftUnitorIso (X : HodgeStruct.{0}) :
    unitObj.tensorObj X ≅ X where
  hom := leftUnitorHom X
  inv := leftUnitorInv X
  hom_inv_id := by
    apply hom_ext
    refine LinearMap.ext fun v => ?_
    show (TensorProduct.lid ℚ _).symm ((TensorProduct.lid ℚ _) v) = v
    exact (TensorProduct.lid ℚ _).symm_apply_apply v
  inv_hom_id := by
    apply hom_ext
    refine LinearMap.ext fun v => ?_
    show (TensorProduct.lid ℚ _) ((TensorProduct.lid ℚ _).symm v) = v
    exact (TensorProduct.lid ℚ _).apply_symm_apply v

/-- The right unitor of the total category, as a morphism `X ⊗ 𝟙(0) ⟶ X`. -/
noncomputable def rightUnitorHom (X : HodgeStruct.{0}) :
    Hom (X.tensorObj unitObj) X where
  toLinearMap := (TensorProduct.rid ℚ X.carrier).toLinearMap
  maps_pieces := X.str.rightUnitorHom.maps_pieces

/-- The inverse right unitor of the total category, as a morphism. -/
noncomputable def rightUnitorInv (X : HodgeStruct.{0}) :
    Hom X (X.tensorObj unitObj) where
  toLinearMap := X.str.rightUnitorInv.toLinearMap
  maps_pieces := X.str.rightUnitorInv.maps_pieces

/-- The right unitor isomorphism of the total category. -/
noncomputable def rightUnitorIso (X : HodgeStruct.{0}) :
    X.tensorObj unitObj ≅ X where
  hom := rightUnitorHom X
  inv := rightUnitorInv X
  hom_inv_id := by
    apply hom_ext
    refine LinearMap.ext fun v => ?_
    show (TensorProduct.rid ℚ _).symm ((TensorProduct.rid ℚ _) v) = v
    exact (TensorProduct.rid ℚ _).symm_apply_apply v
  inv_hom_id := by
    apply hom_ext
    refine LinearMap.ext fun v => ?_
    show (TensorProduct.rid ℚ _) ((TensorProduct.rid ℚ _).symm v) = v
    exact (TensorProduct.rid ℚ _).apply_symm_apply v

/-- **The monoidal category of pure rational Hodge structures of all
weights** — with no weight or cast constraints on the monoidal structure.
The instance lives at universe `0` because the unit's carrier is
`ℚ : Type 0`. All coherence laws reduce, after `hom_ext`, to the same
linear-level identities on elementary tensors as in `Coherence.lean`. -/
noncomputable instance monoidalCategory : MonoidalCategory (HodgeStruct.{0}) where
  tensorObj X Y := X.tensorObj Y
  whiskerLeft X _ _ f := (Hom.id X).tensor f
  whiskerRight f Y := f.tensor (Hom.id Y)
  tensorHom f g := f.tensor g
  tensorUnit := unitObj
  associator := assocIso
  leftUnitor := leftUnitorIso
  rightUnitor := rightUnitorIso
  tensorHom_def f g := by
    apply hom_ext
    exact TensorProduct.ext' fun _ _ => rfl
  id_tensorHom_id X₁ X₂ := by
    apply hom_ext
    exact TensorProduct.ext' fun _ _ => rfl
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ := by
    apply hom_ext
    exact TensorProduct.ext' fun _ _ => rfl
  whiskerLeft_id X Y := by
    apply hom_ext
    exact TensorProduct.ext' fun _ _ => rfl
  id_whiskerRight X Y := by
    apply hom_ext
    exact TensorProduct.ext' fun _ _ => rfl
  associator_naturality f₁ f₂ f₃ := by
    apply hom_ext
    exact TensorProduct.ext_threefold fun _ _ _ => rfl
  leftUnitor_naturality f := by
    apply hom_ext
    exact TensorProduct.ext' fun c v => (f.toLinearMap.map_smul c v).symm
  rightUnitor_naturality f := by
    apply hom_ext
    exact TensorProduct.ext' fun v c => (f.toLinearMap.map_smul c v).symm
  pentagon W X Y Z := by
    apply hom_ext
    exact TensorProduct.ext_fourfold fun _ _ _ _ => rfl
  triangle X Y := by
    apply hom_ext
    exact unitor_triangle_linear X.str Y.str

/-! ## The braided and symmetric structures -/

/-- The braiding of the total category, as a morphism `X ⊗ Y ⟶ Y ⊗ X` —
cast-free: source weight `n + m`, target weight `m + n`. -/
noncomputable def braidHom (X Y : HodgeStruct.{u}) :
    Hom (X.tensorObj Y) (Y.tensorObj X) where
  toLinearMap := (TensorProduct.comm ℚ X.carrier Y.carrier).toLinearMap
  maps_pieces := (X.str.braidHom Y.str).maps_pieces

/-- The braiding isomorphism of the total category. -/
noncomputable def braidingIso (X Y : HodgeStruct.{0}) : X ⊗ Y ≅ Y ⊗ X where
  hom := braidHom X Y
  inv := braidHom Y X
  hom_inv_id := by
    apply hom_ext
    exact TensorProduct.ext' fun _ _ => rfl
  inv_hom_id := by
    apply hom_ext
    exact TensorProduct.ext' fun _ _ => rfl

/-- **The braided structure on the total category.** Naturality and both
hexagons reduce to `rfl` on elementary tensors. -/
noncomputable instance braidedCategory : BraidedCategory (HodgeStruct.{0}) where
  braiding := braidingIso
  braiding_naturality_right := by
    intro X Y Z f
    apply hom_ext
    exact TensorProduct.ext' fun _ _ => rfl
  braiding_naturality_left := by
    intro X Y f Z
    apply hom_ext
    exact TensorProduct.ext' fun _ _ => rfl
  hexagon_forward := by
    intro X Y Z
    apply hom_ext
    exact TensorProduct.ext_threefold fun _ _ _ => rfl
  hexagon_reverse := by
    intro X Y Z
    apply hom_ext
    exact TensorProduct.ext_threefold' fun _ _ _ => rfl

/-- **The symmetric monoidal category of pure rational Hodge structures of
all weights.** The symmetry axiom is the involutivity of the braiding. -/
noncomputable instance symmetricCategory : SymmetricCategory (HodgeStruct.{0}) where
  symmetry := by
    intro X Y
    apply hom_ext
    exact TensorProduct.ext' fun _ _ => rfl

/-! ## The weight-`n` inclusion functors -/

/-- The morphism of the total category underlying a fixed-weight morphism. -/
def Hom.ofHodgeHom {n : ℤ} {X Y : HodgeStructCat.{u} n} (f : X ⟶ Y) :
    Hom (of n X.carrier X.str) (of n Y.carrier Y.str) where
  toLinearMap := f.toLinearMap
  maps_pieces := f.maps_pieces

/-- **The weight-`n` inclusion functor** from the fixed-weight category into
the total category, at every weight and universe. -/
def incl (n : ℤ) : HodgeStructCat.{u} n ⥤ HodgeStruct.{u} where
  obj X := of n X.carrier X.str
  map f := Hom.ofHodgeHom f
  map_id _ := hom_ext rfl
  map_comp _ _ := hom_ext rfl

/-- The inclusion functors are faithful. -/
instance incl_faithful (n : ℤ) : (incl.{u} n).Faithful where
  map_injective {_ _ _ _} h :=
    HodgeStructCat.hom_ext (congrArg Hom.toLinearMap h)

/-- The weight-`0` inclusion functor is monoidal: `ε` and `μ` are identity
isomorphisms, since the total category's tensor product and unit restrict on
the nose to the weight-`0` ones (the collapsing `weightCast (zero_add 0)` of
the fixed-weight instance is definitionally invisible). -/
noncomputable def inclCoreMonoidal : (incl.{0} 0).CoreMonoidal where
  εIso := Iso.refl _
  μIso X Y := Iso.refl _
  μIso_hom_natural_left := by
    intro X Y f X'
    apply hom_ext
    exact TensorProduct.ext' fun _ _ => rfl
  μIso_hom_natural_right := by
    intro X Y X' f
    apply hom_ext
    exact TensorProduct.ext' fun _ _ => rfl
  associativity := by
    intro X Y Z
    apply hom_ext
    exact TensorProduct.ext_threefold fun _ _ _ => rfl
  left_unitality := by
    intro X
    apply hom_ext
    exact TensorProduct.ext' fun _ _ => rfl
  right_unitality := by
    intro X
    apply hom_ext
    exact TensorProduct.ext' fun _ _ => rfl

/-- **The weight-`0` inclusion functor is monoidal** (bundled instance). -/
noncomputable instance inclMonoidal : (incl.{0} 0).Monoidal :=
  inclCoreMonoidal.toMonoidal

/-- **The weight-`0` inclusion functor is braided** (hence symmetric
monoidal, both categories being symmetric). -/
noncomputable instance inclBraided : (incl.{0} 0).Braided where
  braided := by
    intro X Y
    apply hom_ext
    exact TensorProduct.ext' fun _ _ => rfl

/-! ## The fiber functor -/

/-- **The fiber functor** from the total category to `ℚ`-vector spaces,
forgetting the weight and the Hodge structure. -/
def toModuleCat : HodgeStruct.{u} ⥤ ModuleCat.{u} ℚ where
  obj X := ModuleCat.of ℚ X.carrier
  map f := ModuleCat.ofHom f.toLinearMap
  map_id X := by
    simp only [id_toLinearMap, ModuleCat.ofHom_id]
  map_comp f g := by
    simp only [comp_toLinearMap, ModuleCat.ofHom_comp]

@[simp] theorem toModuleCat_obj (X : HodgeStruct.{u}) :
    toModuleCat.obj X = ModuleCat.of ℚ X.carrier := rfl

@[simp] theorem toModuleCat_map {X Y : HodgeStruct.{u}} (f : X ⟶ Y) :
    toModuleCat.map f = ModuleCat.ofHom f.toLinearMap := rfl

/-- **The fiber functor is faithful**, at every universe. -/
instance toModuleCat_faithful : (toModuleCat.{u}).Faithful where
  map_injective {_ _ _ _} h := hom_ext (congrArg ModuleCat.Hom.hom h)

/-- The fiber functor commutes with the weight-`n` inclusions on the nose. -/
theorem incl_comp_toModuleCat (n : ℤ) :
    incl.{u} n ⋙ toModuleCat.{u} = HodgeStructCat.toModuleCat := rfl

/-- The fiber functor is monoidal: `ε` and `μ` are identity isomorphisms,
because the total category's tensor product is carried by the module tensor
product on the nose (same design alignment as the fixed-weight fiber
functor). -/
noncomputable def toModuleCatCoreMonoidal : (toModuleCat.{0}).CoreMonoidal where
  εIso := Iso.refl _
  μIso X Y := Iso.refl _
  μIso_hom_natural_left := by
    intro X Y f X'
    apply ModuleCat.hom_ext
    exact TensorProduct.ext' fun _ _ => rfl
  μIso_hom_natural_right := by
    intro X Y X' f
    apply ModuleCat.hom_ext
    exact TensorProduct.ext' fun _ _ => rfl
  associativity := by
    intro X Y Z
    apply ModuleCat.hom_ext
    exact TensorProduct.ext_threefold fun _ _ _ => rfl
  left_unitality := by
    intro X
    apply ModuleCat.hom_ext
    exact TensorProduct.ext' fun _ _ => rfl
  right_unitality := by
    intro X
    apply ModuleCat.hom_ext
    exact TensorProduct.ext' fun _ _ => rfl

/-- **The fiber functor is monoidal** (bundled instance, universe `0`). -/
noncomputable instance toModuleCatMonoidal : (toModuleCat.{0}).Monoidal :=
  toModuleCatCoreMonoidal.toMonoidal

/-- **The fiber functor is braided** (hence symmetric monoidal). -/
noncomputable instance toModuleCatBraided : (toModuleCat.{0}).Braided where
  braided := by
    intro X Y
    apply ModuleCat.hom_ext
    exact TensorProduct.ext' fun _ _ => rfl

/-! ## Rigidity: every object is dualizable

The dual of `⟨n, V, h⟩` is `⟨-n, V^*, h.dual⟩`; evaluation and coevaluation
are the cast-free forms of `Rigidity.lean`'s `evalHom`/`coevalHom`, and the
two triangle laws of `ExactPairing` are exactly Mathlib's
`contractLeft_assoc_coevaluation`(`'`) — the same identities restated in
`Monoidal.lean`'s zigzag section. The braiding then upgrades right rigidity
to a full `RigidCategory` instance. -/

/-- The dual object of the total category: weight `-n` on the dual space. -/
noncomputable def dualObj (X : HodgeStruct.{u}) : HodgeStruct.{u} :=
  of (-X.weight) (Module.Dual ℚ X.carrier) X.str.dual

/-- Evaluation `X^* ⊗ X ⟶ 𝟙(0)`, as a cast-free morphism of the total
category (weights `-n + n` and `0` — no constraint demanded). -/
noncomputable def evalHom (X : HodgeStruct.{0}) :
    Hom ((dualObj X).tensorObj X) unitObj where
  toLinearMap := contractLeft ℚ X.carrier
  maps_pieces := X.str.evalHom.maps_pieces

/-- Coevaluation `𝟙(0) ⟶ X ⊗ X^*`, as a cast-free morphism of the total
category. -/
noncomputable def coevalHom (X : HodgeStruct.{0}) :
    Hom unitObj (X.tensorObj (dualObj X)) where
  toLinearMap := coevaluation ℚ X.carrier
  maps_pieces := X.str.coevalHom.maps_pieces

/-- **Every object of the total category is paired exactly with its dual**:
evaluation and coevaluation satisfy the two triangle identities. -/
noncomputable instance exactPairing (X : HodgeStruct.{0}) :
    ExactPairing X (dualObj X) where
  coevaluation' := coevalHom X
  evaluation' := evalHom X
  coevaluation_evaluation' := by
    apply hom_ext
    exact contractLeft_assoc_coevaluation ℚ X.carrier
  evaluation_coevaluation' := by
    apply hom_ext
    exact contractLeft_assoc_coevaluation' ℚ X.carrier

/-- Every object of the total category has a right dual. -/
noncomputable instance hasRightDual (X : HodgeStruct.{0}) : HasRightDual X :=
  ⟨dualObj X⟩

/-- **The total category is right rigid.** -/
noncomputable instance rightRigidCategory :
    RightRigidCategory (HodgeStruct.{0}) where

/-- **The total category of pure rational Hodge structures is rigid**: every
object is dualizable, as a bundled Mathlib instance (left duals from right
duals through the braiding). -/
noncomputable instance rigidCategory : RigidCategory (HodgeStruct.{0}) :=
  BraidedCategory.rigidCategoryOfRightRigidCategory

end HodgeStruct

#check @HodgeStruct.category
#check @HodgeStruct.eq_zero_of_weight_ne
#check @HodgeStruct.monoidalCategory
#check @HodgeStruct.braidedCategory
#check @HodgeStruct.symmetricCategory
#check @HodgeStruct.incl
#check @HodgeStruct.incl_faithful
#check @HodgeStruct.inclMonoidal
#check @HodgeStruct.toModuleCat
#check @HodgeStruct.toModuleCat_faithful
#check @HodgeStruct.toModuleCatMonoidal
#check @HodgeStruct.exactPairing
#check @HodgeStruct.rigidCategory

end HodgePilot
