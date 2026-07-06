import HodgePilot.Dual
import HodgePilot.Tier7
import HodgePilot.CategoryInstance

/-! # Rigidity of the Tannakian structure

The coherence layer on top of the tensor (`Tensor.lean`) and dual (`Dual.lean`)
modules:

* `QHodgeStructure.twist` — the Tate twist `h(m) := h ⊗ ℚ(m)`, of weight
  `n - 2m`;
* `hodgeUnit` — the unit object `ℚ(0)`, re-indexed to the literal weight `0`;
* `QHodgeStructure.evalHom` — the evaluation (contraction)
  `V^* ⊗ V → ℚ(0)` is a morphism of Hodge structures;
* `QHodgeStructure.doubleDualHom` / `doubleDualIso` — the canonical map
  `V → V^{**}` is a (bijective) morphism `h ⟶ h^{**}`, an isomorphism in
  `HodgeStructCat`;
* `QHodgeStructure.coevalHom` — the coevaluation `ℚ(0) → V ⊗ V^*` is a
  morphism of Hodge structures;
* linear-level zigzag identities relating the two (restatements of
  Mathlib's `contractLeft_assoc_coevaluation`).

**Design notes** (recorded for the next session):

* All bidegree-vanishing arguments reduce to the annihilator design of
  `Dual.lean`: a functional in `dualPiece h pq` kills every piece other than
  `H^{-pq}` (`H_le_otherPieces` + `Submodule.mem_dualAnnihilator`), which makes
  the stripe-compatibility of evaluation and of the double-dual map nearly
  definitional.
* The only genuinely new content is the coevaluation: the transported
  coevaluation element must be shown to lie in the `(0,0)`-piece of
  `V ⊗ V^*`. This is done through the injective comparison map
  `endoOfTensor : (ℂ⊗V) ⊗[ℂ] (ℂ⊗V^*) →ₗ End(ℂ⊗V)`: both the coevaluation
  element and the sum of the Hodge projections map to the identity, and each
  Hodge projection factors through the correct summand (its coordinate
  functionals extend by zero on the other pieces via
  `DirectSum.IsInternal.proj`).
* `DirectSum.IsInternal.proj` (projections of an internal direct sum) and
  `iSupIndep.eq_of_le_of_iSup_eq_top` (a modular-lattice sandwich lemma) are
  general-purpose and candidates for upstreaming. -/

open scoped TensorProduct

open Module

noncomputable section

namespace HodgePilot

/-! ## Projections of an internal direct sum

General-purpose: an internal direct sum has a linear projection onto each
component, computed through the inverse of `DirectSum.coeLinearMap`. Upstream
candidates. -/

section InternalProj

variable {R : Type*} [Semiring R] {M : Type*} [AddCommMonoid M] [Module R M]
variable {ι : Type*} [DecidableEq ι] {A : ι → Submodule R M}

/-- The projection of an internal direct sum onto its `i`-th component. -/
noncomputable def _root_.DirectSum.IsInternal.proj (hA : DirectSum.IsInternal A)
    (i : ι) : M →ₗ[R] A i :=
  DirectSum.component R ι (fun j => A j) i ∘ₗ
    (LinearEquiv.ofBijective (DirectSum.coeLinearMap A) hA).symm.toLinearMap

theorem _root_.DirectSum.IsInternal.proj_of_mem (hA : DirectSum.IsInternal A)
    {i : ι} {x : M} (hx : x ∈ A i) : hA.proj i x = ⟨x, hx⟩ :=
  hA.ofBijective_coeLinearMap_of_mem hx

theorem _root_.DirectSum.IsInternal.proj_of_mem_ne (hA : DirectSum.IsInternal A)
    {i j : ι} (hij : j ≠ i) {x : M} (hx : x ∈ A j) : hA.proj i x = 0 :=
  hA.ofBijective_coeLinearMap_of_mem_ne hij hx

/-- Summing the projections over any finite set containing all indices with
nonzero component recovers the identity. -/
theorem _root_.DirectSum.IsInternal.sum_coe_proj (hA : DirectSum.IsInternal A)
    (u : M) {s : Finset ι} (hs : ∀ i, A i ≠ ⊥ → i ∈ s) :
    (∑ i ∈ s, ((hA.proj i u : A i) : M)) = u := by
  classical
  set x := (LinearEquiv.ofBijective (DirectSum.coeLinearMap A) hA).symm u with hxdef
  have hu : DirectSum.coeLinearMap A x = u :=
    (LinearEquiv.ofBijective (DirectSum.coeLinearMap A) hA).apply_symm_apply u
  have hsupp : x.support ⊆ s := by
    intro i hi
    refine hs i fun hbot => ?_
    refine DFinsupp.mem_support_iff.mp hi ?_
    exact Subtype.ext ((Submodule.eq_bot_iff _).mp hbot _ (x i).2)
  have hkey : (∑ i ∈ x.support, ((x i : A i) : M)) = u := by
    have h1 := congrArg (DirectSum.coeLinearMap A) (DirectSum.sum_support_of x)
    rw [map_sum] at h1
    simp only [DirectSum.coeLinearMap_of] at h1
    exact h1.trans hu
  calc (∑ i ∈ s, ((hA.proj i u : A i) : M))
      = ∑ i ∈ s, ((x i : A i) : M) := Finset.sum_congr rfl fun i _ => rfl
    _ = ∑ i ∈ x.support, ((x i : A i) : M) :=
        (Finset.sum_subset hsupp fun i _ hi => by
          rw [DFinsupp.notMem_support_iff.mp hi]; rfl).symm
    _ = u := hkey

end InternalProj

/-! ## A modular-lattice sandwich lemma -/

section ModularTop

/-- If an independent family `B` dominates a family `C` whose sup is
everything, the two families agree. Holds in any complete modular lattice. -/
theorem _root_.iSupIndep.eq_of_le_of_iSup_eq_top {α : Type*} [CompleteLattice α]
    [IsModularLattice α] {ι : Type*} {B C : ι → α} (hB : iSupIndep B)
    (hle : ∀ i, C i ≤ B i) (htop : (⨆ i, C i) = ⊤) (i : ι) : C i = B i := by
  have hsplit : (⨆ j, C j) = C i ⊔ ⨆ (j) (_ : j ≠ i), C j := by
    refine le_antisymm (iSup_le fun j => ?_)
      (sup_le (le_iSup C i) (iSup₂_le fun j _ => le_iSup C j))
    by_cases hj : j = i
    · subst hj; exact le_sup_left
    · exact le_sup_of_le_right (le_iSup₂ (f := fun j (_ : j ≠ i) => C j) j hj)
  have hdisj : (⨆ (j) (_ : j ≠ i), C j) ⊓ B i = ⊥ :=
    le_bot_iff.mp <| calc
      (⨆ (j) (_ : j ≠ i), C j) ⊓ B i
          ≤ (⨆ (j) (_ : j ≠ i), B j) ⊓ B i :=
            inf_le_inf_right _ (iSup₂_le fun j hj =>
              le_trans (hle j) (le_iSup₂ (f := fun j (_ : j ≠ i) => B j) j hj))
      _ = ⊥ := by rw [inf_comm]; exact disjoint_iff.mp (hB i)
  refine Eq.symm ?_
  calc B i = (⨆ j, C j) ⊓ B i := by rw [htop, top_inf_eq]
    _ = (C i ⊔ ⨆ (j) (_ : j ≠ i), C j) ⊓ B i := by rw [hsplit]
    _ = C i ⊔ (⨆ (j) (_ : j ≠ i), C j) ⊓ B i := sup_inf_assoc_of_le _ (hle i)
    _ = C i ⊔ ⊥ := by rw [hdisj]
    _ = C i := sup_bot_eq _

end ModularTop

/-! ## Structure-level `rfl` lemmas, the Tate twist, and the unit object -/

section Twist

variable {n m : ℤ} {V : Type*} [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V]
  {W : Type*} [AddCommGroup W] [Module ℚ W] [Module.Finite ℚ W]

@[simp] theorem QHodgeStructure.weightCast_H {n' : ℤ} (h : QHodgeStructure n V)
    (e : n = n') : (h.weightCast e).H = h.H := rfl

@[simp] theorem QHodgeStructure.tensor_H (h : QHodgeStructure n V)
    (k : QHodgeStructure m W) : (h.tensor k).H = tensorPiece h k := rfl

@[simp] theorem QHodgeStructure.dual_H (h : QHodgeStructure n V) :
    (h.dual).H = dualPiece h := rfl

/-- **The Tate twist.** `h(m) := h ⊗ ℚ(m)` is pure of weight `n - 2m`. -/
noncomputable def QHodgeStructure.twist (h : QHodgeStructure n V) (m : ℤ) :
    QHodgeStructure (n - 2 * m) (V ⊗[ℚ] ℚ) :=
  (h.tensor (tate m)).weightCast (by ring)

@[simp] theorem QHodgeStructure.twist_H (h : QHodgeStructure n V) (m : ℤ) :
    (h.twist m).H = tensorPiece h (tate m) := rfl

/-- The unit object of the Tannakian structure: the Tate structure `ℚ(0)`,
re-indexed to the literal weight `0`. -/
noncomputable def hodgeUnit : QHodgeStructure 0 ℚ :=
  (tate 0).weightCast (by norm_num)

theorem hodgeUnit_H (pq : ℤ × ℤ) :
    hodgeUnit.H pq = if pq = ((0 : ℤ), (0 : ℤ)) then ⊤ else ⊥ := by
  show (if pq = ((-(0 : ℤ)), (-(0 : ℤ))) then (⊤ : Submodule ℂ (ℂ ⊗[ℚ] ℚ)) else ⊥) = _
  simp only [neg_zero]

end Twist

/-! ## Pointwise bridge lemmas

The base-changed contraction against `tensorEquiv`, the base-changed
double-dual map against `dualEquiv`, and the comparison map into
endomorphisms. All are proved by double induction on elementary tensors. -/

section Pointwise

variable (V : Type*) [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V]

/-- The base-changed contraction, evaluated through `tensorEquiv`: it computes
the pairing `dualEquiv y z`, landing in `ℂ ⊗ ℚ` as `_ ⊗ₜ 1`. -/
theorem baseChange_contractLeft_tensorEquiv (y : ℂ ⊗[ℚ] Module.Dual ℚ V)
    (z : ℂ ⊗[ℚ] V) :
    (contractLeft ℚ V).baseChange ℂ (tensorEquiv (Module.Dual ℚ V) V (y ⊗ₜ[ℂ] z)) =
      dualEquiv V y z ⊗ₜ[ℚ] (1 : ℚ) := by
  induction y using TensorProduct.induction_on with
  | zero => simp only [TensorProduct.zero_tmul, map_zero, LinearMap.zero_apply]
  | add y₁ y₂ hy₁ hy₂ =>
      simp only [TensorProduct.add_tmul, map_add, LinearMap.add_apply, hy₁, hy₂]
  | tmul c f =>
      induction z using TensorProduct.induction_on with
      | zero => simp only [TensorProduct.tmul_zero, map_zero,
          TensorProduct.zero_tmul]
      | add z₁ z₂ hz₁ hz₂ =>
          simp only [TensorProduct.tmul_add, map_add, hz₁, hz₂,
            TensorProduct.add_tmul]
      | tmul d v =>
          rw [tensorEquiv_tmul, LinearMap.baseChange_tmul, contractLeft_apply,
            dualEquiv_tmul]
          calc (d * c) ⊗ₜ[ℚ] (f v)
              = (d * c) ⊗ₜ[ℚ] ((f v) • (1 : ℚ)) := by rw [smul_eq_mul, mul_one]
            _ = ((f v) • (d * c)) ⊗ₜ[ℚ] (1 : ℚ) :=
                (TensorProduct.smul_tmul _ _ _).symm
            _ = (d * c * ((f v : ℚ) : ℂ)) ⊗ₜ[ℚ] (1 : ℚ) := by
                rw [Rat.smul_def]
                congr 1
                ring

/-- The base-changed double-dual map, through the bridge: evaluating
`dualEquiv (eval v')` on `y` is the reversed pairing `dualEquiv y v'`. -/
theorem dualEquiv_baseChange_eval (v' : ℂ ⊗[ℚ] V)
    (y : ℂ ⊗[ℚ] Module.Dual ℚ V) :
    dualEquiv (Module.Dual ℚ V) ((Module.Dual.eval ℚ V).baseChange ℂ v') y =
      dualEquiv V y v' := by
  induction v' using TensorProduct.induction_on with
  | zero => simp only [map_zero, LinearMap.zero_apply]
  | add v₁ v₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]
  | tmul d v =>
      induction y using TensorProduct.induction_on with
      | zero => simp only [map_zero, LinearMap.zero_apply]
      | add y₁ y₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]
      | tmul c f =>
          rw [LinearMap.baseChange_tmul, dualEquiv_tmul, dualEquiv_tmul,
            Module.Dual.eval_apply]
          ring

/-- The comparison map `(ℂ⊗V) ⊗[ℂ] (ℂ⊗V^*) →ₗ End(ℂ⊗V)`, sending `w ⊗ y` to
the rank-one endomorphism `u ↦ (dualEquiv y u) • w`. -/
noncomputable def endoOfTensor :
    ((ℂ ⊗[ℚ] V) ⊗[ℂ] (ℂ ⊗[ℚ] Module.Dual ℚ V)) →ₗ[ℂ]
      ((ℂ ⊗[ℚ] V) →ₗ[ℂ] (ℂ ⊗[ℚ] V)) :=
  dualTensorHom ℂ (ℂ ⊗[ℚ] V) (ℂ ⊗[ℚ] V) ∘ₗ
    (TensorProduct.comm ℂ (ℂ ⊗[ℚ] V) (Module.Dual ℂ (ℂ ⊗[ℚ] V))).toLinearMap ∘ₗ
    (TensorProduct.congr (LinearEquiv.refl ℂ (ℂ ⊗[ℚ] V)) (dualEquiv V)).toLinearMap

@[simp] theorem endoOfTensor_tmul (w : ℂ ⊗[ℚ] V)
    (y : ℂ ⊗[ℚ] Module.Dual ℚ V) :
    endoOfTensor V (w ⊗ₜ[ℂ] y) =
      dualTensorHom ℂ (ℂ ⊗[ℚ] V) (ℂ ⊗[ℚ] V) (dualEquiv V y ⊗ₜ[ℂ] w) := by
  simp only [endoOfTensor, LinearMap.comp_apply, LinearEquiv.coe_coe,
    TensorProduct.congr_tmul, LinearEquiv.refl_apply, TensorProduct.comm_tmul]

theorem endoOfTensor_injective : Function.Injective (endoOfTensor V) := by
  classical
  have hd : Function.Injective (dualTensorHom ℂ (ℂ ⊗[ℚ] V) (ℂ ⊗[ℚ] V)) :=
    Function.LeftInverse.injective
      (g := (dualTensorHomEquivOfBasis (Basis.ofVectorSpace ℂ (ℂ ⊗[ℚ] V))).symm)
      (fun x => dualTensorHomEquivOfBasis_symm_cancel_left _ x)
  have hcoe : ⇑(endoOfTensor V) =
      ⇑(dualTensorHom ℂ (ℂ ⊗[ℚ] V) (ℂ ⊗[ℚ] V)) ∘
        ⇑(TensorProduct.comm ℂ (ℂ ⊗[ℚ] V) (Module.Dual ℂ (ℂ ⊗[ℚ] V))) ∘
        ⇑(TensorProduct.congr (LinearEquiv.refl ℂ (ℂ ⊗[ℚ] V)) (dualEquiv V)) := by
    simp only [endoOfTensor, LinearMap.coe_comp, LinearEquiv.coe_coe]
  rw [hcoe]
  exact hd.comp ((TensorProduct.comm ℂ _ _).injective.comp
    (TensorProduct.congr (LinearEquiv.refl ℂ _) (dualEquiv V)).injective)

omit [Module.Finite ℚ V] in
/-- Rational scalars migrate across `1 ⊗ₜ ·` after casting to `ℂ`. -/
theorem ratCast_smul_one_tmul (q : ℚ) (w : V) :
    ((q : ℂ)) • ((1 : ℂ) ⊗ₜ[ℚ] w) = (1 : ℂ) ⊗ₜ[ℚ] (q • w) := by
  rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one,
    show ((q : ℂ)) = q • (1 : ℂ) by rw [Rat.smul_def, mul_one],
    TensorProduct.smul_tmul]

/-- The transported coevaluation element, written over the rational basis. -/
theorem tensorEquiv_symm_one_coev :
    (tensorEquiv V (Module.Dual ℚ V)).symm ((1 : ℂ) ⊗ₜ[ℚ] coevaluation ℚ V 1) =
      ∑ i : Basis.ofVectorSpaceIndex ℚ V,
        ((1 : ℂ) ⊗ₜ[ℚ] Basis.ofVectorSpace ℚ V i) ⊗ₜ[ℂ]
          ((1 : ℂ) ⊗ₜ[ℚ] (Basis.ofVectorSpace ℚ V).coord i) := by
  rw [coevaluation_apply_one]
  dsimp only
  rw [TensorProduct.tmul_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearEquiv.symm_apply_eq, tensorEquiv_tmul, one_mul]

/-- The transported coevaluation element maps to the identity under the
comparison map: the mathematical content is `∑ᵢ eᵢ^*(v) • eᵢ = v`. -/
theorem endoOfTensor_coev_eq_id :
    endoOfTensor V ((tensorEquiv V (Module.Dual ℚ V)).symm
      ((1 : ℂ) ⊗ₜ[ℚ] coevaluation ℚ V 1)) = LinearMap.id := by
  rw [tensorEquiv_symm_one_coev, map_sum]
  refine LinearMap.ext fun u => ?_
  simp only [LinearMap.sum_apply, LinearMap.id_apply, endoOfTensor_tmul,
    dualTensorHom_apply]
  induction u using TensorProduct.induction_on with
  | zero => simp only [map_zero, zero_smul, Finset.sum_const_zero]
  | add u₁ u₂ h₁ h₂ =>
      simp only [map_add, add_smul, Finset.sum_add_distrib, h₁, h₂]
  | tmul d v =>
      simp only [dualEquiv_tmul, mul_one, mul_smul, ratCast_smul_one_tmul,
        Basis.coord_apply]
      rw [← Finset.smul_sum, ← TensorProduct.tmul_sum, Basis.sum_repr,
        TensorProduct.smul_tmul', smul_eq_mul, mul_one]

end Pointwise

/-! ## Evaluation is a morphism of Hodge structures -/

section Eval

variable {n : ℤ} {V : Type*} [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V]

/-- The stripe-vanishing of the contraction: on a summand
`H^{x₁}(V^*) ⊗ H^{x₂}(V)` with `x₂ ≠ -x₁`, the base-changed contraction is
zero, because functionals in `dualPiece h x₁` annihilate every piece other
than `H^{-x₁}`. -/
theorem map_baseChange_contractLeft_summand (h : QHodgeStructure n V)
    {x1 x2 : ℤ × ℤ} (hne : x2 ≠ (-x1.1, -x1.2)) :
    ((LinearMap.range (TensorProduct.mapIncl (dualPiece h x1) (h.H x2))).map
        ((tensorEquiv (Module.Dual ℚ V) V : _ →ₗ[ℂ] _))).map
      ((contractLeft ℚ V).baseChange ℂ) = ⊥ := by
  rw [TensorProduct.range_mapIncl, Submodule.map₂_eq_span_image2,
    Submodule.map_span, Submodule.map_span, Submodule.span_eq_bot]
  intro z hz
  simp only [Set.image_image2, Set.mem_image2] at hz
  obtain ⟨y, hy, v', hv', rfl⟩ := hz
  obtain ⟨ψ, hψ, rfl⟩ := Submodule.mem_map.mp hy
  have hz0 : ψ v' = 0 := by
    rw [dualPieceAux_def, Submodule.mem_dualAnnihilator] at hψ
    exact hψ v' (H_le_otherPieces h hne hv')
  show (contractLeft ℚ V).baseChange ℂ
      (tensorEquiv (Module.Dual ℚ V) V (((dualEquiv V).symm ψ) ⊗ₜ[ℂ] v')) = 0
  rw [baseChange_contractLeft_tensorEquiv, LinearEquiv.apply_symm_apply, hz0,
    TensorProduct.zero_tmul]

/-- **Evaluation as a morphism of Hodge structures.** The contraction
`V^* ⊗ V → ℚ` is a morphism `(h^* ⊗ h)(weight 0) ⟶ ℚ(0)`. -/
noncomputable def QHodgeStructure.evalHom (h : QHodgeStructure n V) :
    HodgeHom ((h.dual.tensor h).weightCast (neg_add_cancel n)) hodgeUnit where
  toLinearMap := contractLeft ℚ V
  maps_pieces := fun pq => by
    by_cases hpq : pq = ((0 : ℤ), (0 : ℤ))
    · rw [hodgeUnit_H, if_pos hpq]
      exact le_top
    · rw [hodgeUnit_H, if_neg hpq]
      show (tensorPiece h.dual h pq).map ((contractLeft ℚ V).baseChange ℂ) ≤ ⊥
      rw [tensorPiece_def]
      simp_rw [Submodule.map_iSup]
      refine iSup₂_le fun x hx => ?_
      refine le_bot_iff.mpr (map_baseChange_contractLeft_summand h ?_)
      intro heq
      apply hpq
      have h1 : x.1.1 + x.2.1 = pq.1 := congrArg Prod.fst hx
      have h2 : x.1.2 + x.2.2 = pq.2 := congrArg Prod.snd hx
      have h3 : x.2.1 = -x.1.1 := congrArg Prod.fst heq
      have h4 : x.2.2 = -x.1.2 := congrArg Prod.snd heq
      exact Prod.ext (show pq.1 = 0 by omega) (show pq.2 = 0 by omega)

@[simp] theorem QHodgeStructure.evalHom_toLinearMap (h : QHodgeStructure n V) :
    h.evalHom.toLinearMap = contractLeft ℚ V := rfl

end Eval

/-! ## The double dual -/

section DoubleDual

variable {n : ℤ} {V W : Type*}
  [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V]
  [AddCommGroup W] [Module ℚ W] [Module.Finite ℚ W]

/-- A morphism of Hodge structures whose base change is surjective maps each
piece *onto* the corresponding piece (strictness), by the modular-lattice
sandwich lemma. -/
theorem HodgeHom.map_H_eq {hV : QHodgeStructure n V} {hW : QHodgeStructure n W}
    (f : HodgeHom hV hW) (hf : Function.Surjective (f.toLinearMap.baseChange ℂ))
    (pq : ℤ × ℤ) :
    (hV.H pq).map (f.toLinearMap.baseChange ℂ) = hW.H pq :=
  iSupIndep.eq_of_le_of_iSup_eq_top hW.isInternal.submodule_iSupIndep
    f.maps_pieces
    (by
      rw [← Submodule.map_iSup, hV.isInternal.submodule_iSup_eq_top,
        Submodule.map_top]
      exact LinearMap.range_eq_top.mpr hf) pq

/-- The inverse of a bijective morphism of Hodge structures is again a
morphism: strictness (`map_H_eq`) transports the pieces back. -/
noncomputable def HodgeHom.inverse {hV : QHodgeStructure n V}
    {hW : QHodgeStructure n W} (f : HodgeHom hV hW) (e : V ≃ₗ[ℚ] W)
    (he : (e : V →ₗ[ℚ] W) = f.toLinearMap) : HodgeHom hW hV where
  toLinearMap := (e.symm : W →ₗ[ℚ] V)
  maps_pieces := fun pq => by
    have hsurj : Function.Surjective (f.toLinearMap.baseChange ℂ) := by
      have h1 : Function.Surjective f.toLinearMap := by
        rw [← he]
        exact e.surjective
      rw [LinearMap.baseChange_eq_ltensor]
      exact LinearMap.lTensor_surjective ℂ h1
    rw [← f.map_H_eq hsurj pq, ← Submodule.map_comp, ← LinearMap.baseChange_comp,
      ← he]
    have hcomp : (e.symm : W →ₗ[ℚ] V).comp (e : V →ₗ[ℚ] W) = LinearMap.id :=
      LinearMap.ext fun v => e.symm_apply_apply v
    rw [hcomp, LinearMap.baseChange_id, Submodule.map_id]

@[simp] theorem HodgeHom.inverse_toLinearMap {hV : QHodgeStructure n V}
    {hW : QHodgeStructure n W} (f : HodgeHom hV hW) (e : V ≃ₗ[ℚ] W)
    (he : (e : V →ₗ[ℚ] W) = f.toLinearMap) :
    (f.inverse e he).toLinearMap = (e.symm : W →ₗ[ℚ] V) := rfl

/-- **The double dual as a morphism of Hodge structures.** The canonical map
`V → V^{**}` carries `H^{p,q}` into `H^{p,q}((V^*)^*)`: a functional in any
piece of `V^*` other than the pairing partner annihilates `H^{p,q}`, by the
annihilator design of the dual. -/
noncomputable def QHodgeStructure.doubleDualHom (h : QHodgeStructure n V) :
    HodgeHom h ((h.dual.dual).weightCast (neg_neg n)) where
  toLinearMap := Module.Dual.eval ℚ V
  maps_pieces := fun pq => by
    intro w hw
    obtain ⟨v', hv', rfl⟩ := Submodule.mem_map.mp hw
    show (Module.Dual.eval ℚ V).baseChange ℂ v' ∈ dualPiece h.dual pq
    rw [dualPiece_def]
    refine Submodule.mem_map.mpr
      ⟨dualEquiv (Module.Dual ℚ V) ((Module.Dual.eval ℚ V).baseChange ℂ v'), ?_,
        LinearEquiv.symm_apply_apply _ _⟩
    rw [dualPieceAux_def, Submodule.mem_dualAnnihilator]
    intro y hy
    have hker : otherPieces h.dual (-pq.1, -pq.2) ≤
        LinearMap.ker (dualEquiv (Module.Dual ℚ V)
          ((Module.Dual.eval ℚ V).baseChange ℂ v')) := by
      rw [otherPieces_def]
      refine iSup₂_le fun ab hab => ?_
      intro y' hy'
      obtain ⟨ψ, hψ, rfl⟩ := Submodule.mem_map.mp hy'
      rw [LinearMap.mem_ker, dualEquiv_baseChange_eval]
      simp only [LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
      rw [dualPieceAux_def, Submodule.mem_dualAnnihilator] at hψ
      refine hψ v' (H_le_otherPieces h ?_ hv')
      intro heq
      apply hab
      have h1 : pq.1 = -ab.1 := congrArg Prod.fst heq
      have h2 : pq.2 = -ab.2 := congrArg Prod.snd heq
      exact Prod.ext (show ab.1 = -pq.1 by omega) (show ab.2 = -pq.2 by omega)
    exact LinearMap.mem_ker.mp (hker hy)

@[simp] theorem QHodgeStructure.doubleDualHom_toLinearMap
    (h : QHodgeStructure n V) :
    h.doubleDualHom.toLinearMap = Module.Dual.eval ℚ V := rfl

/-- The double-dual morphism is bijective (finite-dimensional reflexivity). -/
theorem QHodgeStructure.doubleDualHom_bijective (h : QHodgeStructure n V) :
    Function.Bijective h.doubleDualHom.toLinearMap :=
  Module.bijective_dual_eval ℚ V

end DoubleDual

section DoubleDualIso

universe u

variable {n : ℤ} {V : Type u} [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V]

/-- **The double-dual isomorphism** in the category of pure Hodge structures
of weight `n`: `h ≅ h^{**}`. -/
noncomputable def QHodgeStructure.doubleDualIso (h : QHodgeStructure n V) :
    HodgeStructCat.of V h ≅
      HodgeStructCat.of (Module.Dual ℚ (Module.Dual ℚ V))
        ((h.dual.dual).weightCast (neg_neg n)) where
  hom := h.doubleDualHom
  inv := h.doubleDualHom.inverse (Module.evalEquiv ℚ V)
    (Module.evalEquiv_toLinearMap ℚ V)
  hom_inv_id := by
    apply HodgeStructCat.hom_ext
    refine LinearMap.ext fun v => ?_
    show (Module.evalEquiv ℚ V).symm (Module.Dual.eval ℚ V v) = v
    exact (Module.evalEquiv ℚ V).symm_apply_apply v
  inv_hom_id := by
    apply HodgeStructCat.hom_ext
    refine LinearMap.ext fun φ => ?_
    show Module.Dual.eval ℚ V ((Module.evalEquiv ℚ V).symm φ) = φ
    exact (Module.evalEquiv ℚ V).apply_symm_apply φ

end DoubleDualIso

/-! ## Coevaluation is a morphism of Hodge structures -/

section Coeval

variable {n : ℤ} {V : Type*} [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V]

/-- Each Hodge projection of `ℂ ⊗ V`, viewed as an endomorphism, is the image
under the comparison map of an element of the summand
`H^{pq}(V) ⊗ H^{-pq}(V^*)`: expand the projection over a basis of `H^{pq}`;
the coordinate functionals, precomposed with the projection, annihilate every
other piece and hence lie in `dualPiece h (-pq)`. -/
theorem exists_endoOfTensor_eq_proj (h : QHodgeStructure n V) (pq : ℤ × ℤ) :
    ∃ t ∈ LinearMap.range
        (TensorProduct.mapIncl (h.H pq) (dualPiece h (-pq.1, -pq.2))),
      endoOfTensor V t = (h.H pq).subtype ∘ₗ h.isInternal.proj pq := by
  classical
  set e : Basis _ ℂ (h.H pq) := Basis.ofVectorSpace ℂ (h.H pq) with he
  set φ : _ → Module.Dual ℂ (ℂ ⊗[ℚ] V) :=
    fun i => (e.coord i) ∘ₗ (h.isInternal.proj pq) with hφ
  have hφmem : ∀ i, φ i ∈ dualPieceAux h (-pq.1, -pq.2) := by
    intro i
    have haux : dualPieceAux h (-pq.1, -pq.2) =
        (otherPieces h pq).dualAnnihilator := by
      rw [dualPieceAux_pair, neg_neg, neg_neg]
    rw [haux, Submodule.mem_dualAnnihilator]
    intro w hw
    have hker : otherPieces h pq ≤ LinearMap.ker (φ i) := by
      rw [otherPieces_def]
      refine iSup₂_le fun ab hab => ?_
      intro a ha
      rw [LinearMap.mem_ker, hφ]
      show e.coord i (h.isInternal.proj pq a) = 0
      rw [h.isInternal.proj_of_mem_ne hab ha, map_zero]
    exact LinearMap.mem_ker.mp (hker hw)
  refine ⟨∑ i, ((e i : ℂ ⊗[ℚ] V) ⊗ₜ[ℂ] ((dualEquiv V).symm (φ i))), ?_, ?_⟩
  · refine Submodule.sum_mem _ fun i _ => ?_
    exact LinearMap.mem_range.mpr
      ⟨(e i) ⊗ₜ[ℂ] (⟨(dualEquiv V).symm (φ i),
        Submodule.mem_map.mpr ⟨φ i, hφmem i, rfl⟩⟩ :
          dualPiece h (-pq.1, -pq.2)), rfl⟩
  · rw [map_sum]
    refine LinearMap.ext fun u => ?_
    simp only [LinearMap.sum_apply, endoOfTensor_tmul, dualTensorHom_apply,
      LinearEquiv.apply_symm_apply, hφ, LinearMap.comp_apply,
      Submodule.coe_subtype, Basis.coord_apply]
    have hsub : ((h.H pq).subtype)
        (∑ i, (e.repr (h.isInternal.proj pq u) i) • e i)
        = ∑ i, (e.repr (h.isInternal.proj pq u) i) • ((e i : ℂ ⊗[ℚ] V)) := by
      rw [map_sum]
      simp only [map_smul, Submodule.coe_subtype]
    rw [← hsub, Basis.sum_repr]
    rfl

/-- **The coevaluation element lies in the `(0,0)`-piece.** Both the
transported coevaluation element and the sum of the Hodge projections map to
the identity under the injective comparison map, so they coincide; the
projection sum visibly lies in the ungrouped `(0,0)`-sup. -/
theorem coev_one_mem (h : QHodgeStructure n V) :
    ((1 : ℂ) ⊗ₜ[ℚ] coevaluation ℚ V 1) ∈
      tensorPiece h h.dual ((0 : ℤ), (0 : ℤ)) := by
  classical
  set S : Submodule ℂ ((ℂ ⊗[ℚ] V) ⊗[ℂ] (ℂ ⊗[ℚ] Module.Dual ℚ V)) :=
    ⨆ (x : (ℤ × ℤ) × (ℤ × ℤ)) (_ : x.1 + x.2 = ((0 : ℤ), (0 : ℤ))),
      LinearMap.range (TensorProduct.mapIncl (h.H x.1) (dualPiece h x.2))
    with hSdef
  have hpiece : tensorPiece h h.dual ((0 : ℤ), (0 : ℤ)) =
      S.map ((tensorEquiv V (Module.Dual ℚ V) : _ →ₗ[ℂ] _)) := by
    rw [tensorPiece_def, hSdef]
    simp_rw [Submodule.map_iSup]
    rfl
  choose t ht hteq using fun pq : ℤ × ℤ => exists_endoOfTensor_eq_proj h pq
  have hfin : {ab : ℤ × ℤ | h.H ab ≠ ⊥}.Finite :=
    WellFoundedGT.finite_ne_bot_of_iSupIndep h.isInternal.submodule_iSupIndep
  have hTmem : (∑ pq ∈ hfin.toFinset, t pq) ∈ S := by
    refine Submodule.sum_mem _ fun pq _ => ?_
    have hle : LinearMap.range
        (TensorProduct.mapIncl (h.H pq) (dualPiece h (-pq.1, -pq.2))) ≤ S := by
      rw [hSdef]
      refine le_iSup₂
        (f := fun (x : (ℤ × ℤ) × (ℤ × ℤ)) (_ : x.1 + x.2 = ((0 : ℤ), (0 : ℤ))) =>
          LinearMap.range (TensorProduct.mapIncl (h.H x.1) (dualPiece h x.2)))
        (pq, (-pq.1, -pq.2)) ?_
      exact Prod.ext (add_neg_cancel pq.1) (add_neg_cancel pq.2)
    exact hle (ht pq)
  have hTid : endoOfTensor V (∑ pq ∈ hfin.toFinset, t pq) = LinearMap.id := by
    rw [map_sum]
    refine LinearMap.ext fun u => ?_
    rw [LinearMap.sum_apply]
    have hterm : ∀ pq ∈ hfin.toFinset, (endoOfTensor V (t pq)) u
        = ((h.isInternal.proj pq u : h.H pq) : ℂ ⊗[ℚ] V) := fun pq _ => by
      rw [hteq pq]; rfl
    rw [Finset.sum_congr rfl hterm]
    exact h.isInternal.sum_coe_proj u fun i hi => hfin.mem_toFinset.mpr hi
  have hteqT : (tensorEquiv V (Module.Dual ℚ V)).symm
      ((1 : ℂ) ⊗ₜ[ℚ] coevaluation ℚ V 1) = ∑ pq ∈ hfin.toFinset, t pq :=
    endoOfTensor_injective V (by rw [endoOfTensor_coev_eq_id, hTid])
  rw [hpiece]
  refine Submodule.mem_map.mpr
    ⟨(tensorEquiv V (Module.Dual ℚ V)).symm ((1 : ℂ) ⊗ₜ[ℚ] coevaluation ℚ V 1),
      ?_, (tensorEquiv V (Module.Dual ℚ V)).apply_symm_apply _⟩
  rw [hteqT]
  exact hTmem

/-- **Coevaluation as a morphism of Hodge structures.** The coevaluation
`ℚ → V ⊗ V^*` is a morphism `ℚ(0) ⟶ (h ⊗ h^*)(weight 0)`. -/
noncomputable def QHodgeStructure.coevalHom (h : QHodgeStructure n V) :
    HodgeHom hodgeUnit ((h.tensor h.dual).weightCast (add_neg_cancel n)) where
  toLinearMap := coevaluation ℚ V
  maps_pieces := fun pq => by
    by_cases hpq : pq = ((0 : ℤ), (0 : ℤ))
    · subst hpq
      rw [hodgeUnit_H, if_pos rfl, Submodule.map_top]
      intro w hw
      obtain ⟨u, rfl⟩ := LinearMap.mem_range.mp hw
      show (coevaluation ℚ V).baseChange ℂ u ∈
        tensorPiece h h.dual ((0 : ℤ), (0 : ℤ))
      have hu : u = (TensorProduct.rid ℚ ℂ) u ⊗ₜ[ℚ] (1 : ℚ) := by
        conv_lhs => rw [← (TensorProduct.rid ℚ ℂ).symm_apply_apply u]
        rw [TensorProduct.rid_symm_apply]
      rw [hu, LinearMap.baseChange_tmul,
        show ((TensorProduct.rid ℚ ℂ) u) ⊗ₜ[ℚ] (coevaluation ℚ V 1)
            = ((TensorProduct.rid ℚ ℂ) u) •
              ((1 : ℂ) ⊗ₜ[ℚ] (coevaluation ℚ V 1)) by
          rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]]
      exact Submodule.smul_mem _ _ (coev_one_mem h)
    · rw [hodgeUnit_H, if_neg hpq, Submodule.map_bot]
      exact bot_le

@[simp] theorem QHodgeStructure.coevalHom_toLinearMap (h : QHodgeStructure n V) :
    h.coevalHom.toLinearMap = coevaluation ℚ V := rfl

end Coeval

/-! ## Zigzag identities (linear level)

The triangle identities relating evaluation and coevaluation hold for the
underlying linear maps of `evalHom` and `coevalHom` — they are Mathlib's
`contractLeft_assoc_coevaluation`(`'`). A categorical statement would require
associator/unitor morphisms for the Hodge tensor product, which do not exist
yet (future work). -/

section Zigzag

variable {n : ℤ} {V : Type*} [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V]

theorem evalHom_assoc_coevalHom (h : QHodgeStructure n V) :
    (h.evalHom.toLinearMap).rTensor (Module.Dual ℚ V) ∘ₗ
        (TensorProduct.assoc ℚ (Module.Dual ℚ V) V
          (Module.Dual ℚ V)).symm.toLinearMap ∘ₗ
          (h.coevalHom.toLinearMap).lTensor (Module.Dual ℚ V) =
      (TensorProduct.lid ℚ (Module.Dual ℚ V)).symm.toLinearMap ∘ₗ
        (TensorProduct.rid ℚ (Module.Dual ℚ V)).toLinearMap :=
  contractLeft_assoc_coevaluation ℚ V

theorem evalHom_assoc_coevalHom' (h : QHodgeStructure n V) :
    (h.evalHom.toLinearMap).lTensor V ∘ₗ
        (TensorProduct.assoc ℚ V (Module.Dual ℚ V) V).toLinearMap ∘ₗ
          (h.coevalHom.toLinearMap).rTensor V =
      (TensorProduct.rid ℚ V).symm.toLinearMap ∘ₗ
        (TensorProduct.lid ℚ V).toLinearMap :=
  contractLeft_assoc_coevaluation' ℚ V

end Zigzag

#check @QHodgeStructure.twist
#check @QHodgeStructure.evalHom
#check @QHodgeStructure.doubleDualHom
#check @QHodgeStructure.doubleDualIso
#check @QHodgeStructure.coevalHom

end HodgePilot
