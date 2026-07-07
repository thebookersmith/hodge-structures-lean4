import HodgePilot.Rigidity

/-! # The braiding of pure rational Hodge structures

The commutativity isomorphism `V ⊗ W ≅ W ⊗ V` is compatible with the tensor
Hodge structure of `Tensor.lean`:

* `baseChange_comm_tensorEquiv` — the pointwise commutation: the base change of
  `TensorProduct.comm ℚ V W` intertwines the two base-change equivalences
  `tensorEquiv V W` and `tensorEquiv W V` (with the factor swap on the left);
* `map_baseChange_comm_tensorPiece` — the base-changed commutator carries
  `tensorPiece h k pq` *onto* `tensorPiece k h pq`;
* `QHodgeStructure.braidHom` — the braiding as a morphism of Hodge structures
  `(h ⊗ k)(weight m + n) ⟶ k ⊗ h`, bijective (`braidHom_bijective`), an
  isomorphism in `HodgeStructCat` (`braidIso`);
* `HodgeHom.weightCast` and the collapse lemma
  `QHodgeStructure.weightCast_weightCast` — the weight bookkeeping needed to
  compose two braidings;
* `QHodgeStructure.braidHom_braidHom` — involutivity (the symmetry axiom):
  braiding twice is the identity morphism, at the `HodgeHom` level; the linear
  level is `braidHom_comp_braidHom` (Mathlib's `TensorProduct.comm_comp_comm`);
* `braidHom_hexagon` — the hexagon compatibility with the associator, at the
  linear level, for the underlying maps of the braidings.

The proofs follow the established file patterns: the pointwise lemma is a
double `TensorProduct.induction_on` (as `sigmaQR_tensorEquiv`), the per-summand
lemma is a span chase (as `map_sigma_summand`), and the sup reindexing follows
the `hswap`/`le_antisymm` pattern of `Filtration.lean` with the involution
`(ab, cd) ↦ (cd, ab)` on splittings. -/

open scoped TensorProduct

noncomputable section

namespace HodgePilot

/-! ## The pointwise commutation lemma

The base change of `TensorProduct.comm ℚ V W` relates the two base-change
equivalences. Note the scalar swap: `tensorEquiv V W` produces `(d * c) ⊗ₜ _`
while the swapped route produces `(c * d) ⊗ₜ _`, so `mul_comm` is the core of
the `tmul` case. -/

section Pointwise

variable (V W : Type*) [AddCommGroup V] [Module ℚ V]
  [AddCommGroup W] [Module ℚ W]

/-- Pointwise commutation: the base-changed commutator, evaluated through
`tensorEquiv V W`, is `tensorEquiv W V` of the swapped tensor. -/
theorem baseChange_comm_tensorEquiv (x : ℂ ⊗[ℚ] V) (y : ℂ ⊗[ℚ] W) :
    (TensorProduct.comm ℚ V W).toLinearMap.baseChange ℂ
        (tensorEquiv V W (x ⊗ₜ[ℂ] y)) =
      tensorEquiv W V (y ⊗ₜ[ℂ] x) := by
  induction x using TensorProduct.induction_on with
  | zero =>
      simp only [TensorProduct.zero_tmul, TensorProduct.tmul_zero, map_zero]
  | add x₁ x₂ hx₁ hx₂ =>
      rw [TensorProduct.add_tmul, map_add, map_add, TensorProduct.tmul_add,
        map_add, hx₁, hx₂]
  | tmul c v =>
      induction y using TensorProduct.induction_on with
      | zero =>
          simp only [TensorProduct.tmul_zero, TensorProduct.zero_tmul, map_zero]
      | add y₁ y₂ hy₁ hy₂ =>
          rw [TensorProduct.tmul_add, map_add, map_add, TensorProduct.add_tmul,
            map_add, hy₁, hy₂]
      | tmul d w =>
          simp only [tensorEquiv_tmul, LinearMap.baseChange_tmul,
            LinearEquiv.coe_coe, TensorProduct.comm_tmul]
          rw [mul_comm d c]

end Pointwise

/-! ## Weight-cast bookkeeping for morphisms

`weightCast` leaves the data untouched, so casts collapse definitionally and
morphisms transport for free. These are the helpers needed to compose two
braidings (whose weights are `n + m` and `m + n`). -/

section WeightCast

variable {n n' : ℤ} {V W : Type*}
  [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V]
  [AddCommGroup W] [Module ℚ W] [Module.Finite ℚ W]

/-- Two weight casts collapse to one. `rfl`: the data fields agree
syntactically and the `Prop` fields are proof-irrelevant. -/
@[simp] theorem QHodgeStructure.weightCast_weightCast {n'' : ℤ}
    (h : QHodgeStructure n V) (e : n = n') (e' : n' = n'') :
    (h.weightCast e).weightCast e' = h.weightCast (e.trans e') := rfl

/-- The trivial weight cast is the identity. -/
@[simp] theorem QHodgeStructure.weightCast_rfl (h : QHodgeStructure n V) :
    h.weightCast rfl = h := rfl

/-- Transport a morphism of Hodge structures along an equality of weights.
The underlying linear map and the piece condition are unchanged. -/
def HodgeHom.weightCast {hV : QHodgeStructure n V} {hW : QHodgeStructure n W}
    (f : HodgeHom hV hW) (e : n = n') :
    HodgeHom (hV.weightCast e) (hW.weightCast e) where
  toLinearMap := f.toLinearMap
  maps_pieces := f.maps_pieces

@[simp] theorem HodgeHom.weightCast_toLinearMap {hV : QHodgeStructure n V}
    {hW : QHodgeStructure n W} (f : HodgeHom hV hW) (e : n = n') :
    (f.weightCast e).toLinearMap = f.toLinearMap := rfl

end WeightCast

/-! ## The piece-level swap and the braiding morphism -/

section Braiding

variable {n m : ℤ} {V W : Type*}
  [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V]
  [AddCommGroup W] [Module ℚ W] [Module.Finite ℚ W]

/-- Per-summand swap: the base-changed commutator carries the
`((a,b),(c,d))` summand of `tensorPiece h k` to the `((c,d),(a,b))` summand of
`tensorPiece k h`. A span chase reducing to `baseChange_comm_tensorEquiv`,
following the `map_sigma_summand` pattern. -/
theorem map_baseChange_comm_summand (h : QHodgeStructure n V)
    (k : QHodgeStructure m W) (x : (ℤ × ℤ) × (ℤ × ℤ)) :
    ((LinearMap.range (TensorProduct.mapIncl (h.H x.1) (k.H x.2))).map
        (tensorEquiv V W : _ →ₗ[ℂ] _)).map
      ((TensorProduct.comm ℚ V W).toLinearMap.baseChange ℂ) =
      (LinearMap.range (TensorProduct.mapIncl (k.H x.2) (h.H x.1))).map
        (tensorEquiv W V : _ →ₗ[ℂ] _) := by
  -- Expand both ranges as spans of elementary-tensor images.
  rw [TensorProduct.range_mapIncl, TensorProduct.range_mapIncl,
    Submodule.map₂_eq_span_image2, Submodule.map₂_eq_span_image2]
  simp only [Submodule.map_span]
  congr 1
  -- Set-level computation: push both maps through the `image2`, swap the
  -- argument order, and match pointwise.
  simp only [Set.image_image2]
  rw [Set.image2_swap]
  refine Set.image2_congr fun a _ b _ => ?_
  simp only [TensorProduct.mk_apply, LinearEquiv.coe_coe]
  exact baseChange_comm_tensorEquiv V W b a

/-- **Piece-level swap.** The base-changed commutator maps `tensorPiece h k pq`
*onto* `tensorPiece k h pq`: reindex the defining sup along the involution
`(ab, cd) ↦ (cd, ab)` on splittings; the predicate transports by `add_comm`. -/
theorem map_baseChange_comm_tensorPiece (h : QHodgeStructure n V)
    (k : QHodgeStructure m W) (pq : ℤ × ℤ) :
    (tensorPiece h k pq).map
        ((TensorProduct.comm ℚ V W).toLinearMap.baseChange ℂ) =
      tensorPiece k h pq := by
  rw [tensorPiece_def, tensorPiece_def]
  simp_rw [Submodule.map_iSup, map_baseChange_comm_summand]
  refine le_antisymm (iSup₂_le fun x hx => ?_) (iSup₂_le fun x hx => ?_)
  · -- Forward: the summand at `x` is the RHS summand at the swap of `x`.
    refine le_iSup₂
      (f := fun y (_ : y.1 + y.2 = pq) =>
        (LinearMap.range (TensorProduct.mapIncl (k.H y.1) (h.H y.2))).map
          (tensorEquiv W V).toLinearMap)
      (x.2, x.1) ?_
    rw [add_comm]
    exact hx
  · -- Reverse: the RHS summand at `x` is the LHS summand at the swap of `x`.
    refine le_iSup₂
      (f := fun y (_ : y.1 + y.2 = pq) =>
        (LinearMap.range (TensorProduct.mapIncl (k.H y.2) (h.H y.1))).map
          (tensorEquiv W V).toLinearMap)
      (x.2, x.1) ?_
    rw [add_comm]
    exact hx

/-- **The braiding as a morphism of Hodge structures.** The commutativity map
`V ⊗ W → W ⊗ V` is a morphism `(h ⊗ k)(weight m + n) ⟶ k ⊗ h`. The source is
weight-cast because `HodgeHom` requires both objects at the same literal
weight and `k.tensor h` has weight `m + n`. -/
noncomputable def QHodgeStructure.braidHom (h : QHodgeStructure n V)
    (k : QHodgeStructure m W) :
    HodgeHom ((h.tensor k).weightCast (add_comm n m)) (k.tensor h) where
  toLinearMap := (TensorProduct.comm ℚ V W).toLinearMap
  maps_pieces := fun pq => by
    show (tensorPiece h k pq).map
        ((TensorProduct.comm ℚ V W).toLinearMap.baseChange ℂ) ≤
      tensorPiece k h pq
    exact (map_baseChange_comm_tensorPiece h k pq).le

@[simp] theorem QHodgeStructure.braidHom_toLinearMap (h : QHodgeStructure n V)
    (k : QHodgeStructure m W) :
    (h.braidHom k).toLinearMap = (TensorProduct.comm ℚ V W).toLinearMap := rfl

/-- The braiding is bijective. -/
theorem QHodgeStructure.braidHom_bijective (h : QHodgeStructure n V)
    (k : QHodgeStructure m W) :
    Function.Bijective (h.braidHom k).toLinearMap :=
  (TensorProduct.comm ℚ V W).bijective

/-- Involutivity at the linear level: the two braidings compose to the
identity (Mathlib's `TensorProduct.comm_comp_comm`, by defeq of the
underlying maps). -/
theorem QHodgeStructure.braidHom_comp_braidHom (h : QHodgeStructure n V)
    (k : QHodgeStructure m W) :
    (k.braidHom h).toLinearMap ∘ₗ (h.braidHom k).toLinearMap = LinearMap.id :=
  TensorProduct.comm_comp_comm ℚ V W

/-- **Involutivity (the symmetry axiom) at the `HodgeHom` level.** Braiding
`h ⊗ k → k ⊗ h`, then braiding back (weight-cast from `n + m` to `m + n`),
is the identity morphism. The weight casts collapse definitionally, so the
composite typechecks and the proof is the linear-level involutivity. -/
theorem QHodgeStructure.braidHom_braidHom (h : QHodgeStructure n V)
    (k : QHodgeStructure m W) :
    HodgeHom.comp ((k.braidHom h).weightCast (add_comm n m)) (h.braidHom k) =
      HodgeHom.id ((h.tensor k).weightCast (add_comm n m)) := by
  apply HodgeStructCat.hodgeHom_ext
  exact TensorProduct.comm_comp_comm ℚ V W

end Braiding

/-! ## The braiding isomorphism in `HodgeStructCat` -/

section BraidIso

universe u

variable {n m : ℤ} {V W : Type u}
  [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V]
  [AddCommGroup W] [Module ℚ W] [Module.Finite ℚ W]

/-- **The braiding isomorphism** in the category of pure Hodge structures of
weight `m + n`: `(h ⊗ k)(weight m + n) ≅ k ⊗ h`. -/
noncomputable def QHodgeStructure.braidIso (h : QHodgeStructure n V)
    (k : QHodgeStructure m W) :
    HodgeStructCat.of (V ⊗[ℚ] W) ((h.tensor k).weightCast (add_comm n m)) ≅
      HodgeStructCat.of (W ⊗[ℚ] V) (k.tensor h) where
  hom := h.braidHom k
  inv := (h.braidHom k).inverse (TensorProduct.comm ℚ V W) rfl
  hom_inv_id := by
    apply HodgeStructCat.hom_ext
    refine LinearMap.ext fun z => ?_
    show (TensorProduct.comm ℚ V W).symm ((TensorProduct.comm ℚ V W) z) = z
    exact (TensorProduct.comm ℚ V W).symm_apply_apply z
  inv_hom_id := by
    apply HodgeStructCat.hom_ext
    refine LinearMap.ext fun z => ?_
    show (TensorProduct.comm ℚ V W) ((TensorProduct.comm ℚ V W).symm z) = z
    exact (TensorProduct.comm ℚ V W).apply_symm_apply z

/-- The inverse of the braiding isomorphism is the reverse braiding (up to the
collapsing weight cast): `(comm).symm = comm` reversed is `rfl` in Mathlib, so
the underlying maps are definitionally equal. -/
theorem QHodgeStructure.braidIso_inv (h : QHodgeStructure n V)
    (k : QHodgeStructure m W) :
    (h.braidIso k).inv = (k.braidHom h).weightCast (add_comm n m) :=
  HodgeStructCat.hodgeHom_ext rfl

end BraidIso

/-! ## Hexagon compatibility (linear level)

The hexagon axiom relating the braiding to the associator holds for the
underlying linear maps of the braidings. A categorical statement would require
associator `HodgeHom`s (the monoidal layer), which live in a separate module. -/

section Hexagon

variable {l n m : ℤ} {U V W : Type*}
  [AddCommGroup U] [Module ℚ U] [Module.Finite ℚ U]
  [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V]
  [AddCommGroup W] [Module ℚ W] [Module.Finite ℚ W]

/-- The hexagon identity for the underlying maps of the braidings:
braiding `U` past `V ⊗ W` in one step agrees with braiding past `V` and `W`
one at a time, up to associators. -/
theorem braidHom_hexagon (f : QHodgeStructure l U) (h : QHodgeStructure n V)
    (k : QHodgeStructure m W) :
    (TensorProduct.assoc ℚ V W U).toLinearMap ∘ₗ
        (f.braidHom (h.tensor k)).toLinearMap ∘ₗ
          (TensorProduct.assoc ℚ U V W).toLinearMap =
      ((f.braidHom k).toLinearMap.lTensor V) ∘ₗ
        (TensorProduct.assoc ℚ V U W).toLinearMap ∘ₗ
          ((f.braidHom h).toLinearMap.rTensor W) :=
  TensorProduct.ext_threefold fun _ _ _ => rfl

end Hexagon

#check @QHodgeStructure.braidHom
#check @QHodgeStructure.braidHom_bijective
#check @QHodgeStructure.braidIso
#check @QHodgeStructure.braidHom_braidHom
#check @braidHom_hexagon

end HodgePilot
