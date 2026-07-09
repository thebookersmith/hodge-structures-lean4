import HodgePilot.CoeffHopf
import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.RingTheory.HopfAlgebra.Convolution
import Mathlib.Algebra.Category.HopfAlgCat.Basic
import Mathlib.Algebra.Category.CommHopfAlgCat

/-! # The antipode of the coefficient bialgebra

Stage 4, second unit (B4.5) of the reconstruction campaign
(`reconstruction_design_memo.md` §6; bialgebra substrate and gotchas in
`CoeffHopf.lean`). The commutative bialgebra `mtCoalgebra V` of the
tensor-word diagram of a single weight-0 rational Hodge structure `V` is
completed to a **Hopf algebra over `ℚ`**: the antipode is induced by
**duality of Hodge structures**.

* On a matrix coefficient `ι_p(f ⊗ v)` of the word `p = (a, b)` the antipode
  is the matrix coefficient, at the *dual word* `(b, a)`, of the transposed
  data: `S(ι_p(f ⊗ v)) = ι_{(b,a)}(⟨-, v⟩ ⊗ f)`, where the fiber of the dual
  word is identified with the linear dual of the fiber of `p` along the
  isomorphism `wordDual V p : word V (b, a) ≅ (word V p)^∨` assembled from
  the rigid structure of `HodgeStructCat 0` (`Tannakian.lean`) — the dual
  word reverses the letters, and the symmetry absorbs the reversal.
* As in `CoeffHopf.lean`, everything is built **generically**: a packet of
  *duality data* (`CoeffAntipodeData`) on an abstract diagram — a dual index
  `inv`, fiberwise duality isomorphisms, index-level transpose, evaluation
  and coevaluation morphisms with prescribed fibers — descends to the
  antipode through the coend, and both antipode axioms are generator
  computations absorbed by the coend relations: the convolution `S * id`
  contracts through the index-level *evaluation* morphism, and `id * S`
  expands through the index-level *coevaluation* morphism.
* The word diagram discharges the packet with `wordDual` and the pin's
  rigid-category evaluation/coevaluation of `HodgeStructCat 0`
  (`dualEval`/`dualCoeval`, whose fibers are `contractLeft` and
  `coevaluation` on the nose); the index-level transpose is the right
  adjoint mate `fᘁ`, whose fiber is proved to be `LinearMap.dualMap`.

Main results: **`HopfAlgebra ℚ (mtCoalgebra V)`** (sharing the Stage-4
bialgebra on the nose), the generator formula
`antipode_matrixCoeff`, and the bundled objects `mtHopfObj V : HopfAlgCat ℚ`
and `mtCommHopfObj V : CommHopfAlgCat ℚ`.

Nothing here claims a group scheme, Tannaka reconstruction, or any
comparison of categories; those are later stages. -/

open CategoryTheory Limits Opposite Module MonoidalCategory

open scoped TensorProduct

universe v

noncomputable section

namespace HodgePilot

/-! ## More fibers of the weight-0 monoidal data

The inverse unitors and the rigid-structure evaluation/coevaluation of
`HodgeStructCat 0` are structure literals over the standard linear-algebra
maps, so their underlying linear maps are available by `rfl`; the fiber of a
right adjoint mate is the linear-map transpose. -/

section FiberLinearMore

namespace HodgeStructCat

variable (X : HodgeStructCat.{0} 0)

@[simp] theorem leftUnitor_inv_toLinearMap :
    (λ_ X).inv.toLinearMap =
      (TensorProduct.lid ℚ X.carrier).symm.toLinearMap := rfl

@[simp] theorem rightUnitor_inv_toLinearMap :
    (ρ_ X).inv.toLinearMap =
      (TensorProduct.rid ℚ X.carrier).symm.toLinearMap := rfl

@[simp] theorem dualEval_toLinearMap :
    (dualEval X).toLinearMap = contractLeft ℚ X.carrier := rfl

@[simp] theorem dualCoeval_toLinearMap :
    (dualCoeval X).toLinearMap = coevaluation ℚ X.carrier := rfl

/-- The coevaluation element of a finite-dimensional carrier over the
`Basis.ofVectorSpace` basis (zeta-reduced `coevaluation_apply_one`). -/
private theorem coev_one_ofVectorSpace (M : Type) [AddCommGroup M] [Module ℚ M]
    [Module.Finite ℚ M] :
    coevaluation ℚ M 1 = ∑ i : Basis.ofVectorSpaceIndex ℚ M,
      Basis.ofVectorSpace ℚ M i ⊗ₜ[ℚ] (Basis.ofVectorSpace ℚ M).coord i := by
  rw [coevaluation_apply_one]

variable {X} {Y : HodgeStructCat.{0} 0}

/-- **The fiber of the right adjoint mate is the linear transpose**: for a
morphism `f` of weight-0 Hodge structures, the underlying linear map of
`fᘁ : Yᘁ ⟶ Xᘁ` is `LinearMap.dualMap` of the underlying linear map of `f`.
The right-hand sides of the rigid-structure zigzags are computed through the
`Basis.ofVectorSpace` coevaluation element. -/
theorem rightAdjointMate_toLinearMap (f : X ⟶ Y) :
    HodgeHom.toLinearMap (fᘁ) = LinearMap.dualMap f.toLinearMap := by
  refine LinearMap.ext fun g => ?_
  show (TensorProduct.lid ℚ (Module.Dual ℚ X.carrier))
      (LinearMap.rTensor (Module.Dual ℚ X.carrier) (contractLeft ℚ Y.carrier)
        ((TensorProduct.assoc ℚ (Module.Dual ℚ Y.carrier) Y.carrier
            (Module.Dual ℚ X.carrier)).symm
          (LinearMap.lTensor (Module.Dual ℚ Y.carrier)
            (LinearMap.rTensor (Module.Dual ℚ X.carrier) f.toLinearMap)
            (LinearMap.lTensor (Module.Dual ℚ Y.carrier)
              (coevaluation ℚ X.carrier)
              ((TensorProduct.rid ℚ (Module.Dual ℚ Y.carrier)).symm g))))) =
    f.toLinearMap.dualMap g
  rw [TensorProduct.rid_symm_apply, LinearMap.lTensor_tmul,
    coev_one_ofVectorSpace]
  conv_rhs => rw [← (Basis.ofVectorSpace ℚ X.carrier).sum_dual_apply_smul_coord
    (LinearMap.dualMap f.toLinearMap g)]
  simp only [TensorProduct.tmul_sum, map_sum, LinearMap.lTensor_tmul,
    LinearMap.rTensor_tmul, TensorProduct.assoc_symm_tmul,
    contractLeft_apply, TensorProduct.lid_tmul, LinearMap.dualMap_apply]

end HodgeStructCat

end FiberLinearMore

/-! ## Duality data and the generic antipode

The antipode of the coefficient bialgebra is constructed **generically**
from *duality data* on the diagram: a dual index `inv`, fiberwise duality
isomorphisms `F (inv X) ≅ (F X)^∨` (given as mutually inverse linear maps),
an index-level transpose whose fibers are the linear transposes, and
index-level evaluation/coevaluation morphisms whose fibers implement the
contraction and the coevaluation element — the shape in which a rigid
structure on the diagram reaches the coend. The antipode descends along the
coend by dinaturality through the transpose, and each antipode axiom is a
generator computation: the convolution `S * id` contracts through `evalMor`,
and `id * S` expands through `coevalMor`. -/

section GenericAntipode

variable {k : Type v} [Field k] {J : Type v} [SmallCategory J]
  {F : J ⥤ ModuleCat.{v} k}

/-- **Duality data** on a diagram `F : J ⥤ ModuleCat k` carrying
concatenation data `D`: a dual index, fiberwise duality isomorphisms with
the linear dual, an index-level transpose, and index-level evaluation and
coevaluation morphisms with prescribed fibers. This is exactly the structure
through which a rigid symmetric monoidal structure on the diagram induces an
antipode on the coefficient bialgebra. -/
structure CoeffAntipodeData [∀ X : J, Module.Finite k (F.obj X)]
    (D : CoeffMulData F) where
  /-- The dual index (the dual word). -/
  inv : J → J
  /-- The fiberwise identification of the dual-index fiber with the linear
  dual of the fiber. -/
  dualAt : ∀ X : J, F.obj (inv X) →ₗ[k] Module.Dual k (F.obj X)
  /-- The inverse fiberwise identification. -/
  dualInv : ∀ X : J, Module.Dual k (F.obj X) →ₗ[k] F.obj (inv X)
  dualInv_dualAt : ∀ (X : J) (y : F.obj (inv X)), dualInv X (dualAt X y) = y
  dualAt_dualInv : ∀ (X : J) (f : Module.Dual k (F.obj X)),
    dualAt X (dualInv X f) = f
  /-- The index-level transpose of a morphism. -/
  transposeMor : ∀ {X Y : J}, (X ⟶ Y) → (inv Y ⟶ inv X)
  transpose_dual : ∀ {X Y : J} (u : X ⟶ Y) (y : F.obj (inv Y)),
    dualAt X ((F.map (transposeMor u)).hom y) = dualAt Y y ∘ₗ (F.map u).hom
  /-- The index-level evaluation morphism (the contraction of a word against
  its dual word). -/
  evalMor : ∀ X : J, D.mul (inv X) X ⟶ D.one
  eval_concat : ∀ (X : J) (y : F.obj (inv X)) (v : F.obj X),
    (F.map (evalMor X)).hom (D.concat (inv X) X (y ⊗ₜ[k] v)) =
      dualAt X y v • D.unitVec
  /-- The index-level coevaluation morphism (the coevaluation element of a
  word paired with its dual word). -/
  coevalMor : ∀ X : J, D.one ⟶ D.mul X (inv X)
  coeval_unitVec : ∀ X : J,
    (F.map (coevalMor X)).hom D.unitVec =
      D.concat X (inv X) (∑ i, coeffBasis F X i ⊗ₜ[k]
        dualInv X ((coeffBasis F X).coord i))

namespace CoeffAntipodeData

variable [∀ X : J, Module.Finite k (F.obj X)] {D : CoeffMulData F}
  (E : CoeffAntipodeData D)

/-- The antipode leg at an index: swap the functional and the vector, send
the vector to the evaluation functional on the dual-index fiber and the
functional to its dual-index vector, and take the matrix coefficient at the
dual index. -/
def antipodeAux (X : J) :
    Module.Dual k (F.obj X) ⊗[k] F.obj X →ₗ[k] CoeffCoalgebra F :=
  matrixCoeff F (E.inv X) ∘ₗ
    TensorProduct.map (E.dualAt X).flip (E.dualInv X) ∘ₗ
    (TensorProduct.comm k (Module.Dual k (F.obj X)) (F.obj X)).toLinearMap

@[simp]
theorem antipodeAux_tmul (X : J) (f : Module.Dual k (F.obj X)) (v : F.obj X) :
    E.antipodeAux X (f ⊗ₜ[k] v) =
      matrixCoeff F (E.inv X)
        ((E.dualAt X).flip v ⊗ₜ[k] E.dualInv X f) := by
  simp [antipodeAux]

/-- The evaluation functional at a transported vector: transposing under the
duality data turns precomposition with `F u` into postcomposition. -/
theorem flip_dualAt_transpose {X Y : J} (u : X ⟶ Y) (v : F.obj X) :
    (E.dualAt X).flip v ∘ₗ (F.map (E.transposeMor u)).hom =
      (E.dualAt Y).flip ((F.map u).hom v) := by
  refine LinearMap.ext fun y => ?_
  simp only [LinearMap.comp_apply, LinearMap.flip_apply]
  rw [E.transpose_dual u y]
  rfl

/-- The dual-index vector of a precomposed functional is the transpose image
of the dual-index vector. -/
theorem dualInv_comp {X Y : J} (u : X ⟶ Y) (f : Module.Dual k (F.obj Y)) :
    E.dualInv X (f ∘ₗ (F.map u).hom) =
      (F.map (E.transposeMor u)).hom (E.dualInv Y f) := by
  have h := E.transpose_dual u (E.dualInv Y f)
  rw [E.dualAt_dualInv] at h
  rw [← h, E.dualInv_dualAt]

private theorem antipodeAux_dinatural ⦃X Y : J⦄ (u : X ⟶ Y) :
    E.antipodeAux X ∘ₗ
        LinearMap.rTensor (F.obj X) (F.map u).hom.dualMap =
      E.antipodeAux Y ∘ₗ
        LinearMap.lTensor (Module.Dual k (F.obj Y)) (F.map u).hom := by
  apply TensorProduct.ext'
  intro f v
  simp only [LinearMap.comp_apply, LinearMap.rTensor_tmul,
    LinearMap.lTensor_tmul, antipodeAux_tmul]
  have hnat := matrixCoeff_naturality F (E.transposeMor u)
    ((E.dualAt X).flip v) (E.dualInv Y f)
  rw [LinearMap.dualMap_apply', E.flip_dualAt_transpose u v] at hnat
  rw [LinearMap.dualMap_apply', E.dualInv_comp u f]
  exact hnat.symm

/-- The antipode legs, as morphisms out of the coend diagram. -/
private def antipodeLeg (X : J) :
    ((coeffDiagram F).obj (op X)).obj X ⟶ ModuleCat.of k (CoeffCoalgebra F) :=
  ModuleCat.ofHom (E.antipodeAux X)

private theorem antipodeLeg_dinatural ⦃X Y : J⦄ (u : X ⟶ Y) :
    ((coeffDiagram F).map u.op).app X ≫ E.antipodeLeg X =
      ((coeffDiagram F).obj (op Y)).map u ≫ E.antipodeLeg Y := by
  apply ModuleCat.hom_ext
  rw [ModuleCat.hom_comp, ModuleCat.hom_comp]
  exact E.antipodeAux_dinatural u

/-- **The antipode of the coefficient coalgebra** induced by the duality
data: on matrix coefficients, transpose to the dual index; descended along
the coend (the coend relations at the index-level transposes make the legs
dinatural). -/
def coeffAntipode : CoeffCoalgebra F →ₗ[k] CoeffCoalgebra F :=
  (coend.desc E.antipodeLeg E.antipodeLeg_dinatural).hom

private theorem coeffAntipode_comp_matrixCoeff (X : J) :
    E.coeffAntipode ∘ₗ matrixCoeff F X = E.antipodeAux X := by
  have h := congrArg ModuleCat.Hom.hom
    (coend.ι_desc E.antipodeLeg E.antipodeLeg_dinatural X)
  rw [ModuleCat.hom_comp] at h
  exact h

/-- **Generator form of the antipode**: the antipode of a matrix coefficient
on a pure tensor is the matrix coefficient, at the dual index, of the
evaluation functional of the vector against the dual-index image of the
functional. -/
@[simp]
theorem coeffAntipode_matrixCoeff (X : J) (f : Module.Dual k (F.obj X))
    (v : F.obj X) :
    E.coeffAntipode (matrixCoeff F X (f ⊗ₜ[k] v)) =
      matrixCoeff F (E.inv X) ((E.dualAt X).flip v ⊗ₜ[k] E.dualInv X f) := by
  have h := LinearMap.congr_fun (E.coeffAntipode_comp_matrixCoeff X)
    (f ⊗ₜ[k] v)
  rw [LinearMap.comp_apply, E.antipodeAux_tmul] at h
  exact h

/-! ### The antipode axioms

Both convolution identities are generator computations. For `S * id`, the
functional legs of the summed products collect into a single functional that
factors through the index-level evaluation morphism (`sum_eval_functional`),
and the coend relation at `evalMor X` contracts the whole sum to the unit.
For `id * S`, the vector legs collect into the coevaluation element, which
is the fiber of the index-level coevaluation morphism, and the coend
relation at `coevalMor X` evaluates the remaining functional on the
one-dimensional unit fiber (`coeval_functional`). -/

/-- The summed evaluation functionals of the duplication legs factor through
the index-level evaluation morphism. -/
theorem sum_eval_functional (X : J) :
    ∑ i, (TensorProduct.dualDistrib k (F.obj (E.inv X)) (F.obj X)
        ((E.dualAt X).flip (coeffBasis F X i) ⊗ₜ[k] (coeffBasis F X).coord i) ∘ₗ
      D.concatInv (E.inv X) X) =
      D.unitFunc ∘ₗ (F.map (E.evalMor X)).hom := by
  apply D.concat_cancel
  apply TensorProduct.ext'
  intro y w
  simp only [LinearMap.comp_apply, LinearMap.sum_apply, D.concatInv_concat,
    TensorProduct.dualDistrib_apply, LinearMap.flip_apply, E.eval_concat,
    map_smul, smul_eq_mul, D.unitFunc_unitVec, mul_one]
  have h := LinearMap.congr_fun
    ((coeffBasis F X).sum_dual_apply_smul_coord (E.dualAt X y)) w
  simpa only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul] using h

/-- The functional leg of `id * S` evaluated through the index-level
coevaluation morphism is the evaluation of the original coefficient. -/
theorem coeval_functional (X : J) (f : Module.Dual k (F.obj X)) (v : F.obj X) :
    (TensorProduct.dualDistrib k (F.obj X) (F.obj (E.inv X))
        (f ⊗ₜ[k] (E.dualAt X).flip v) ∘ₗ D.concatInv X (E.inv X)) ∘ₗ
      (F.map (E.coevalMor X)).hom = f v • D.unitFunc := by
  refine Basis.ext D.unitBasis fun i => ?_
  have hi : D.unitBasis i = D.unitVec := by
    rw [← D.unitBasis_default]
  rw [hi]
  simp only [LinearMap.comp_apply, E.coeval_unitVec, D.concatInv_concat,
    map_sum, TensorProduct.dualDistrib_apply, LinearMap.flip_apply,
    E.dualAt_dualInv, LinearMap.smul_apply, D.unitFunc_unitVec, smul_eq_mul,
    mul_one]
  have h := LinearMap.congr_fun
    ((coeffBasis F X).sum_dual_apply_smul_coord f) v
  simpa only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    mul_comm] using h

/-- **The left convolution identity on generators**: the sum
`∑ᵢ S(ι(f ⊗ eᵢ)) · ι(eⁱ ⊗ v)` contracts through the index-level evaluation
morphism to `f(v) · 1`. -/
theorem antipode_convolution_left (X : J) (f : Module.Dual k (F.obj X))
    (v : F.obj X) :
    ∑ i, D.coeffMul
        (E.coeffAntipode (matrixCoeff F X (f ⊗ₜ[k] coeffBasis F X i)))
        (matrixCoeff F X ((coeffBasis F X).coord i ⊗ₜ[k] v)) =
      f v • D.coeffOne := by
  simp only [E.coeffAntipode_matrixCoeff, D.coeffMul_matrixCoeff_tmul]
  rw [← map_sum, ← TensorProduct.sum_tmul, E.sum_eval_functional,
    ← LinearMap.dualMap_apply', matrixCoeff_naturality, E.eval_concat,
    E.dualAt_dualInv, TensorProduct.tmul_smul, map_smul]
  rfl

/-- **The right convolution identity on generators**: the sum
`∑ᵢ ι(f ⊗ eᵢ) · S(ι(eⁱ ⊗ v))` expands through the index-level coevaluation
morphism to `f(v) · 1`. -/
theorem antipode_convolution_right (X : J) (f : Module.Dual k (F.obj X))
    (v : F.obj X) :
    ∑ i, D.coeffMul (matrixCoeff F X (f ⊗ₜ[k] coeffBasis F X i))
        (E.coeffAntipode (matrixCoeff F X ((coeffBasis F X).coord i ⊗ₜ[k] v))) =
      f v • D.coeffOne := by
  simp only [E.coeffAntipode_matrixCoeff, D.coeffMul_matrixCoeff_tmul]
  rw [← map_sum, ← TensorProduct.tmul_sum, ← map_sum, ← E.coeval_unitVec,
    ← matrixCoeff_naturality, LinearMap.dualMap_apply', E.coeval_functional,
    ← TensorProduct.smul_tmul', map_smul]
  rfl

/-- **The Hopf-algebra structure on the coefficient bialgebra** induced by
the duality data: the bialgebra is `D.bialgebra`, the antipode is the
descended transpose, and both antipode axioms are the generator convolution
identities. -/
@[reducible] def hopfAlgebra :
    letI := D.commRing; letI := D.algebra
    HopfAlgebra k (CoeffCoalgebra F) := by
  letI := D.commRing
  letI := D.algebra
  refine
    { toBialgebra := D.bialgebra
      antipode := E.coeffAntipode
      mul_antipode_rTensor_comul := ?_
      mul_antipode_lTensor_comul := ?_ }
  · apply CoeffCoalgebra.lhom_ext
    intro X
    apply TensorProduct.ext'
    intro f v
    simp only [LinearMap.comp_apply]
    rw [show (Coalgebra.comul : CoeffCoalgebra F →ₗ[k] _) = coeffComul F
        from rfl,
      show (Coalgebra.counit : CoeffCoalgebra F →ₗ[k] k) = coeffCounit F
        from rfl,
      coeffComul_matrixCoeff, coeffCounit_matrixCoeff, map_sum, map_sum,
      Algebra.linearMap_apply, Algebra.algebraMap_eq_smul_one]
    simp only [LinearMap.rTensor_tmul, LinearMap.mul'_apply]
    exact E.antipode_convolution_left X f v
  · apply CoeffCoalgebra.lhom_ext
    intro X
    apply TensorProduct.ext'
    intro f v
    simp only [LinearMap.comp_apply]
    rw [show (Coalgebra.comul : CoeffCoalgebra F →ₗ[k] _) = coeffComul F
        from rfl,
      show (Coalgebra.counit : CoeffCoalgebra F →ₗ[k] k) = coeffCounit F
        from rfl,
      coeffComul_matrixCoeff, coeffCounit_matrixCoeff, map_sum, map_sum,
      Algebra.linearMap_apply, Algebra.algebraMap_eq_smul_one]
    simp only [LinearMap.lTensor_tmul, LinearMap.mul'_apply]
    exact E.antipode_convolution_right X f v

end CoeffAntipodeData

end GenericAntipode

/-! ## The dual of a word

The isomorphism `word V (b, a) ≅ (word V (a, b))^∨` of weight-0 Hodge
structures: the dual word reverses the letters, and the braiding absorbs the
reversal. Assembled from the unit dual, the tensor-dual comparison
`rightDualTensorIso` of the rigid structure, and the double-dual isomorphism
(the `weightCast` stacks of `Rigidity.lean` collapse definitionally). It is
used **opaquely** throughout: no fiber of `wordDual` is ever computed — the
duality data only ever cancels `hom` against `inv` and transports along the
coend relations. -/

section WordDual

namespace HodgeStructCat

/-- The double-dual isomorphism of the weight-0 category (the
`QHodgeStructure`-level isomorphism of `Rigidity.lean`, whose `weightCast`
stacks collapse definitionally at weight `0`). -/
def doubleDualObjIso (X : HodgeStructCat.{0} 0) : X ≅ dualObj (dualObj X) :=
  X.str.doubleDualIso

/-- The unit is its own dual: comparison of the unit exact pairing with the
rigid-structure pairing. -/
def dualUnitIso : (𝟙_ (HodgeStructCat.{0} 0)) ≅ dualObj (𝟙_ (HodgeStructCat.{0} 0)) :=
  rightDualIso exactPairingUnit (exactPairing (𝟙_ (HodgeStructCat.{0} 0)))

end HodgeStructCat

/-- Congruence of tensor powers along an isomorphism of weight-0 Hodge
structures. -/
def tensorPowIso {X Y : HodgeStructCat.{0} 0} (e : X ≅ Y) :
    (n : ℕ) → tensorPow X n ≅ tensorPow Y n
  | 0 => Iso.refl (𝟙_ (HodgeStructCat.{0} 0))
  | n + 1 => tensorIso (tensorPowIso e n) e

/-- The dual of a tensor power: the fixed-association isomorphism
`(X^∨)^{⊗n} ≅ (X^{⊗n})^∨`, by induction through the braiding and the
tensor-dual comparison of the rigid structure. -/
def powDualIso (X : HodgeStructCat.{0} 0) :
    (n : ℕ) → tensorPow (HodgeStructCat.dualObj X) n ≅
      HodgeStructCat.dualObj (tensorPow X n)
  | 0 => HodgeStructCat.dualUnitIso
  | n + 1 =>
      β_ (tensorPow (HodgeStructCat.dualObj X) n) (HodgeStructCat.dualObj X) ≪≫
        MonoidalCategory.whiskerLeftIso (HodgeStructCat.dualObj X)
          (powDualIso X n) ≪≫
        (rightDualTensorIso (tensorPow X n) X).symm

/-- **The dual word**: the isomorphism `word V (b, a) ≅ (word V (a, b))^∨`
of weight-0 Hodge structures — the dual word reverses the letters, the
braiding absorbs the reversal, and the double dual returns the dual letters
of the dual word to plain letters. The antipode of the coefficient bialgebra
is induced by this map. -/
def wordDual (V : HodgeStructCat.{0} 0) (p : ℕ × ℕ) :
    word V (p.2, p.1) ≅ HodgeStructCat.dualObj (word V p) :=
  tensorIso
      (tensorPowIso (HodgeStructCat.doubleDualObjIso V) p.2 ≪≫
        powDualIso (HodgeStructCat.dualObj V) p.2)
      (powDualIso V p.1) ≪≫
    (rightDualTensorIso (tensorPow V p.1)
      (tensorPow (HodgeStructCat.dualObj V) p.2)).symm

variable (V : HodgeStructCat.{0} 0)

/-- **The dual word**: swap the letter counts. Packaged as a `WordCat`-typed
operation so that goal terms never carry raw `Prod` projections of
`InducedCategory`-typed indices (which poison `simp`/`rw` matching — see the
gotcha ledger). -/
def dualWord (p : WordCat V) : WordCat V :=
  ((p.2, p.1) : ℕ × ℕ)

/-- The underlying linear map of the dual-word isomorphism: the fiber of the
dual word maps to the linear dual of the fiber. -/
def wordDualHom (p : WordCat V) :
    (wordFiber V).obj (dualWord V p) →ₗ[ℚ]
      Module.Dual ℚ ((wordFiber V).obj p) :=
  (wordDual V p).hom.toLinearMap

/-- The underlying linear map of the inverse of the dual-word isomorphism:
the linear dual of the fiber maps to the fiber of the dual word. -/
def wordDualInv (p : WordCat V) :
    Module.Dual ℚ ((wordFiber V).obj p) →ₗ[ℚ]
      (wordFiber V).obj (dualWord V p) :=
  (wordDual V p).inv.toLinearMap

@[simp] theorem wordDualInv_wordDualHom_apply (p : WordCat V)
    (y : (wordFiber V).obj (dualWord V p)) :
    wordDualInv V p (wordDualHom V p y) = y :=
  HodgeStructCat.iso_inv_hom_apply (wordDual V p) y

@[simp] theorem wordDualHom_wordDualInv_apply (p : WordCat V)
    (f : Module.Dual ℚ ((wordFiber V).obj p)) :
    wordDualHom V p (wordDualInv V p f) = f :=
  HodgeStructCat.iso_hom_inv_apply (wordDual V p) f

end WordDual

/-! ## The duality data of the word diagram

The `CoeffAntipodeData` instantiation: dual words swap the letter counts,
the fiberwise duality is `wordDual`, the index-level transpose is the right
adjoint mate conjugated by `wordDual`, and evaluation/coevaluation are the
rigid-structure `dualEval`/`dualCoeval` of `HodgeStructCat 0` conjugated by
`wordDual` and the concatenation isomorphisms. Every fiber obligation is
discharged by respelling the (definitionally transparent) fiber of the
conjugate in coend spelling. -/

section WordAntipodeData

variable (V : HodgeStructCat.{0} 0)

/-- **The duality data of the tensor-word diagram**: dual words swap the
letter counts, fibers dualize along `wordDual`, and the rigid-category
evaluation and coevaluation of `HodgeStructCat 0` supply the index-level
contraction and coevaluation morphisms. This is the packet from which the
generic layer builds the antipode. -/
def wordAntipodeData : CoeffAntipodeData (wordMulData V) where
  inv := dualWord V
  dualAt p := wordDualHom V p
  dualInv p := wordDualInv V p
  dualInv_dualAt p y := wordDualInv_wordDualHom_apply V p y
  dualAt_dualInv p f := wordDualHom_wordDualInv_apply V p f
  transposeMor {p q} u := InducedCategory.homMk
    ((wordDual V q).hom ≫ rightAdjointMate u.hom ≫ (wordDual V p).inv)
  transpose_dual {p q} u y := by
    show (wordDual V p).hom.toLinearMap
        ((wordDual V p).inv.toLinearMap
          (HodgeHom.toLinearMap (rightAdjointMate u.hom)
            ((wordDual V q).hom.toLinearMap y))) =
      (wordDual V q).hom.toLinearMap y ∘ₗ u.hom.toLinearMap
    rw [show (wordDual V p).hom.toLinearMap
        ((wordDual V p).inv.toLinearMap
          (HodgeHom.toLinearMap (rightAdjointMate u.hom)
            ((wordDual V q).hom.toLinearMap y))) =
        HodgeHom.toLinearMap (rightAdjointMate u.hom)
          ((wordDual V q).hom.toLinearMap y) from
      HodgeStructCat.iso_hom_inv_apply (wordDual V p) _,
      HodgeStructCat.rightAdjointMate_toLinearMap]
    exact LinearMap.dualMap_apply' _ _
  evalMor p := InducedCategory.homMk
    ((wordConcat V (dualWord V p) p).inv ≫
      ((wordDual V p).hom ▷ word V p) ≫
      HodgeStructCat.dualEval (word V p) ≫
      (λ_ (𝟙_ (HodgeStructCat.{0} 0))).inv)
  eval_concat p y v := by
    show ((TensorProduct.lid ℚ ℚ).symm.toLinearMap ∘ₗ
          contractLeft ℚ ((wordFiber V).obj p) ∘ₗ
          TensorProduct.map (wordDualHom V p) LinearMap.id ∘ₗ
          wordConcatInv V (dualWord V p) p)
        (wordConcatHom V (dualWord V p) p (y ⊗ₜ[ℚ] v)) =
      wordDualHom V p y v • wordUnitVec V
    simp only [LinearMap.comp_apply, wordConcatInv_wordConcatHom_apply,
      TensorProduct.map_tmul, LinearMap.id_apply, contractLeft_apply]
    show (TensorProduct.lid ℚ ℚ).symm.toLinearMap (wordDualHom V p y v) =
      wordDualHom V p y v • ((1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ))
    simp only [LinearEquiv.coe_coe, TensorProduct.lid_symm_apply]
    rw [← TensorProduct.tmul_smul, smul_eq_mul, mul_one]
  coevalMor p := InducedCategory.homMk
    ((λ_ (𝟙_ (HodgeStructCat.{0} 0))).hom ≫
      HodgeStructCat.dualCoeval (word V p) ≫
      (word V p ◁ (wordDual V p).inv) ≫
      (wordConcat V p (dualWord V p)).hom)
  coeval_unitVec p := by
    show (wordConcatHom V p (dualWord V p) ∘ₗ
          TensorProduct.map LinearMap.id (wordDualInv V p) ∘ₗ
          coevaluation ℚ ((wordFiber V).obj p) ∘ₗ
          (TensorProduct.lid ℚ ℚ).toLinearMap) (wordUnitVec V) =
      wordConcatHom V p (dualWord V p)
        (∑ i, coeffBasis (wordFiber V) p i ⊗ₜ[ℚ]
          wordDualInv V p ((coeffBasis (wordFiber V) p).coord i))
    simp only [LinearMap.comp_apply]
    rw [show (TensorProduct.lid ℚ ℚ).toLinearMap (wordUnitVec V) = 1 by
        show (TensorProduct.lid ℚ ℚ).toLinearMap ((1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ)) = 1
        simp,
      HodgeStructCat.coev_one_ofVectorSpace]
    simp only [map_sum, TensorProduct.map_tmul, LinearMap.id_apply]

end WordAntipodeData

/-! ## The Hopf-algebra structure on `mtCoalgebra V` -/

section MtHopf

variable (V : HodgeStructCat.{0} 0)

/-- **The coefficient bialgebra of the tensor-word diagram of a weight-0
rational Hodge structure is a Hopf algebra over `ℚ`**: the Stage-4 bialgebra
(word-concatenation multiplication, matrix-coefficient comultiplication) is
completed by the antipode induced by duality of Hodge structures. -/
noncomputable instance instHopfAlgebraMtCoalgebra :
    HopfAlgebra ℚ (mtCoalgebra V) :=
  (wordAntipodeData V).hopfAlgebra

/-- The antipode of the coefficient Hopf algebra is the descended dual-word
transpose. -/
theorem mtCoalgebra_antipode_def :
    HopfAlgebra.antipode ℚ (A := mtCoalgebra V) =
      (wordAntipodeData V).coeffAntipode := rfl

/-- **Generator form of the antipode**: the antipode of a matrix coefficient
of the word `p` on a pure tensor is the matrix coefficient of the dual word
`(p.2, p.1)`, pairing the evaluation functional of the vector against the
dual-word image of the functional — the transpose along duality of Hodge
structures. -/
theorem antipode_matrixCoeff (p : WordCat V)
    (f : Module.Dual ℚ ((wordFiber V).obj p)) (v : (wordFiber V).obj p) :
    HopfAlgebra.antipode ℚ (matrixCoeff (wordFiber V) p (f ⊗ₜ[ℚ] v)) =
      matrixCoeff (wordFiber V) (dualWord V p)
        ((wordDualHom V p).flip v ⊗ₜ[ℚ] wordDualInv V p f) :=
  (wordAntipodeData V).coeffAntipode_matrixCoeff p f v

/-- The antipode fixes the unit `mtUnit` (the matrix coefficient of the
identity of the empty word). -/
theorem antipode_mtUnit :
    HopfAlgebra.antipode ℚ (mtUnit V) = mtUnit V := by
  have h := HopfAlgebra.antipode_one (R := ℚ) (A := mtCoalgebra V)
  rwa [mtCoalgebra_one_def] at h

/-- The counit is invariant under the antipode (specialized Hopf-algebra
fact, in the Stage-3 vocabulary). -/
theorem coeffCounit_antipode (x : mtCoalgebra V) :
    coeffCounit (wordFiber V) (HopfAlgebra.antipode ℚ x) =
      coeffCounit (wordFiber V) x :=
  HopfAlgebra.counit_antipode x

/-- **The antipode is an algebra homomorphism** (the coefficient Hopf
algebra is commutative). -/
noncomputable def mtAntipodeAlgHom : mtCoalgebra V →ₐ[ℚ] mtCoalgebra V :=
  HopfAlgebra.antipodeAlgHom ℚ (mtCoalgebra V)

/-- Compile-time witness: the bialgebra underlying the Hopf algebra is the
Stage-4 bialgebra on the nose (no instance diamond). -/
example : (instHopfAlgebraMtCoalgebra V).toBialgebra =
    instBialgebraMtCoalgebra V := rfl

/-- Compile-time witness: the coalgebra underlying the Hopf algebra is the
Stage-3 coalgebra on the nose. -/
example : (Bialgebra.toCoalgebra : Coalgebra ℚ (mtCoalgebra V)) =
    CoeffCoalgebra.instCoalgebra (wordFiber V) := rfl

/-- Compile-time witness: the Hopf-algebra instance is found by instance
search. -/
noncomputable example : HopfAlgebra ℚ (mtCoalgebra V) := inferInstance

/-- The coefficient Hopf algebra of the tensor words of `V`, as an object of
the bundled category of `ℚ`-Hopf algebras. -/
noncomputable def mtHopfObj : HopfAlgCat ℚ :=
  HopfAlgCat.of ℚ (mtCoalgebra V)

/-- The coefficient Hopf algebra of the tensor words of `V`, as an object of
the bundled category of *commutative* `ℚ`-Hopf algebras. -/
noncomputable def mtCommHopfObj : CommHopfAlgCat ℚ :=
  CommHopfAlgCat.of ℚ (mtCoalgebra V)

end MtHopf

end HodgePilot
