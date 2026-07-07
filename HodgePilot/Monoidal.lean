import HodgePilot.Rigidity

/-! # Monoidal coherence for pure rational Hodge structures

The associators and unitors of the tensor product of ℚ-vector spaces are
morphisms of Hodge structures:

* `HodgeHom.castWeight` / `HodgeHom.tensorHom` — transport of a morphism along
  an equality of weights, and the tensor product of two morphisms;
* `QHodgeStructure.leftUnitorHom` / `rightUnitorHom` — `TensorProduct.lid` and
  `TensorProduct.rid` as (bijective) Hodge morphisms
  `(𝟙 ⊗ h)(weight n) ⟶ h` and `(h ⊗ 𝟙)(weight n) ⟶ h`, with inverses and
  isomorphisms in `HodgeStructCat`;
* `QHodgeStructure.assocHom` — `TensorProduct.assoc` as a (bijective) Hodge
  morphism `((h ⊗ k) ⊗ l)(weight n+(m+p)) ⟶ h ⊗ (k ⊗ l)`, with inverse and
  isomorphism in `HodgeStructCat`;
* `evalHom_assocHom_coevalHom`(`'`) — the zigzag (triangle) identities of
  `Rigidity.lean`, upgraded from equalities of linear maps to equalities of
  Hodge morphisms.

**Design notes.**

* A `HodgeHom` only demands `map (H pq) ≤ H' pq`; strictness (`map_H_eq`)
  upgrades this to an equality automatically for bijective morphisms. This
  removes any need for the piece-level *equality* between the two nested sups
  of the associator: every stripe-compatibility proof here is an elementwise
  chase through one summand at a time.
* Each proof reduces, after destructuring `Submodule.mem_map` and
  `LinearMap.mem_range` and inducting over the `mapIncl` argument, to a
  pointwise identity on elementary tensors relating `tensorEquiv` composites
  through `lid`/`rid`/`assoc`/`map` (section `Pointwise`).
* The associator's source pieces contain a nested sup (`tensorPiece h k`
  inside a `mapIncl`). Membership in a sup cannot be destructured
  elementwise; instead the goal is transposed to a bound
  `tensorPiece h k uv ≤ Submodule.comap F …` for the *linear* map
  `F = assoc ∘ tensorEquiv ∘ (· ⊗ₜ z)`, which `iSup₂_le` then dispatches
  summand by summand.
* Weight bookkeeping: casts appear exactly where `Rigidity.lean` put them
  (`zero_add`, `add_zero`, `add_assoc` on the source of each coherence
  morphism); `HodgeHom.castWeight` re-indexes a morphism along an equality of
  weights with no `Eq.rec` in the data, so all composites in the zigzag
  theorems typecheck by definitional unfolding plus proof irrelevance. -/

open scoped TensorProduct

noncomputable section

namespace HodgePilot

/-! ## Pointwise bridge lemmas

The base-changed unitors, associator and tensor-of-maps, computed through
`tensorEquiv` on elementary tensors. All are proved by (iterated) induction on
elementary tensors. -/

section Pointwise

variable (V W X : Type*) [AddCommGroup V] [Module ℚ V]
  [AddCommGroup W] [Module ℚ W] [AddCommGroup X] [Module ℚ X]

/-- The base-changed left unitor through `tensorEquiv`: it acts by the scalar
`rid u` on the second factor. -/
theorem baseChange_lid_tensorEquiv (u : ℂ ⊗[ℚ] ℚ) (z : ℂ ⊗[ℚ] V) :
    (TensorProduct.lid ℚ V).toLinearMap.baseChange ℂ
        (tensorEquiv ℚ V (u ⊗ₜ[ℂ] z)) =
      TensorProduct.rid ℚ ℂ u • z := by
  induction u using TensorProduct.induction_on with
  | zero => simp only [TensorProduct.zero_tmul, map_zero, zero_smul]
  | add u₁ u₂ h₁ h₂ =>
      simp only [TensorProduct.add_tmul, map_add, h₁, h₂, add_smul]
  | tmul c q =>
      induction z using TensorProduct.induction_on with
      | zero => simp only [TensorProduct.tmul_zero, map_zero, smul_zero]
      | add z₁ z₂ h₁ h₂ =>
          simp only [TensorProduct.tmul_add, map_add, h₁, h₂, smul_add]
      | tmul d v =>
          rw [tensorEquiv_tmul, LinearMap.baseChange_tmul, TensorProduct.rid_tmul,
            show (TensorProduct.lid ℚ V).toLinearMap (q ⊗ₜ[ℚ] v) = q • v from rfl,
            ← TensorProduct.smul_tmul, TensorProduct.smul_tmul', smul_eq_mul]
          simp only [Rat.smul_def]
          congr 1
          ring

/-- The base-changed right unitor through `tensorEquiv`: it acts by the scalar
`rid u` on the first factor. -/
theorem baseChange_rid_tensorEquiv (z : ℂ ⊗[ℚ] V) (u : ℂ ⊗[ℚ] ℚ) :
    (TensorProduct.rid ℚ V).toLinearMap.baseChange ℂ
        (tensorEquiv V ℚ (z ⊗ₜ[ℂ] u)) =
      TensorProduct.rid ℚ ℂ u • z := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [TensorProduct.zero_tmul, map_zero, smul_zero]
  | add z₁ z₂ h₁ h₂ =>
      simp only [TensorProduct.add_tmul, map_add, h₁, h₂, smul_add]
  | tmul c v =>
      induction u using TensorProduct.induction_on with
      | zero => simp only [TensorProduct.tmul_zero, map_zero, zero_smul]
      | add u₁ u₂ h₁ h₂ =>
          simp only [TensorProduct.tmul_add, map_add, h₁, h₂, add_smul]
      | tmul d q =>
          rw [tensorEquiv_tmul, LinearMap.baseChange_tmul, TensorProduct.rid_tmul,
            show (TensorProduct.rid ℚ V).toLinearMap (v ⊗ₜ[ℚ] q) = q • v from rfl,
            ← TensorProduct.smul_tmul, TensorProduct.smul_tmul', smul_eq_mul]
          simp only [Rat.smul_def]
          congr 1
          ring

/-- The base-changed associator relates the two `tensorEquiv` composites: on
elementary tensors both routes produce the same triple tensor, up to
reassociating the scalar product (`mul_assoc`). -/
theorem baseChange_assoc_tensorEquiv (a : ℂ ⊗[ℚ] V) (b : ℂ ⊗[ℚ] W)
    (t : ℂ ⊗[ℚ] X) :
    (TensorProduct.assoc ℚ V W X).toLinearMap.baseChange ℂ
        (tensorEquiv (V ⊗[ℚ] W) X ((tensorEquiv V W (a ⊗ₜ[ℂ] b)) ⊗ₜ[ℂ] t)) =
      tensorEquiv V (W ⊗[ℚ] X) (a ⊗ₜ[ℂ] (tensorEquiv W X (b ⊗ₜ[ℂ] t))) := by
  induction a using TensorProduct.induction_on with
  | zero => simp only [TensorProduct.zero_tmul, map_zero]
  | add a₁ a₂ h₁ h₂ =>
      simp only [TensorProduct.add_tmul, map_add, h₁, h₂]
  | tmul c₁ v =>
      induction b using TensorProduct.induction_on with
      | zero => simp only [TensorProduct.tmul_zero, TensorProduct.zero_tmul, map_zero]
      | add b₁ b₂ h₁ h₂ =>
          simp only [TensorProduct.tmul_add, TensorProduct.add_tmul, map_add, h₁, h₂]
      | tmul c₂ w =>
          induction t using TensorProduct.induction_on with
          | zero => simp only [TensorProduct.tmul_zero, map_zero]
          | add t₁ t₂ h₁ h₂ =>
              simp only [TensorProduct.tmul_add, map_add, h₁, h₂]
          | tmul c₃ y =>
              simp only [tensorEquiv_tmul, LinearMap.baseChange_tmul,
                LinearEquiv.coe_coe, TensorProduct.assoc_tmul]
              congr 1
              ring

/-- The base change of a tensor product of maps, through `tensorEquiv`: it is
the tensor of the two base changes. -/
theorem baseChange_map_tensorEquiv {V' W' : Type*} [AddCommGroup V']
    [Module ℚ V'] [AddCommGroup W'] [Module ℚ W']
    (φ : V →ₗ[ℚ] V') (ψ : W →ₗ[ℚ] W') (a : ℂ ⊗[ℚ] V) (b : ℂ ⊗[ℚ] W) :
    (TensorProduct.map φ ψ).baseChange ℂ (tensorEquiv V W (a ⊗ₜ[ℂ] b)) =
      tensorEquiv V' W' ((φ.baseChange ℂ a) ⊗ₜ[ℂ] (ψ.baseChange ℂ b)) := by
  induction a using TensorProduct.induction_on with
  | zero => simp only [map_zero, TensorProduct.zero_tmul, map_zero]
  | add a₁ a₂ h₁ h₂ =>
      simp only [TensorProduct.add_tmul, map_add, h₁, h₂]
  | tmul c v =>
      induction b using TensorProduct.induction_on with
      | zero => simp only [map_zero, TensorProduct.tmul_zero, map_zero]
      | add b₁ b₂ h₁ h₂ =>
          simp only [TensorProduct.tmul_add, map_add, h₁, h₂]
      | tmul d w =>
          simp only [tensorEquiv_tmul, LinearMap.baseChange_tmul,
            TensorProduct.map_tmul]

end Pointwise

/-! ## Weight cast and tensor product of morphisms -/

section HomOps

variable {n n' m : ℤ} {V V' W W' : Type*}
  [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V]
  [AddCommGroup V'] [Module ℚ V'] [Module.Finite ℚ V']
  [AddCommGroup W] [Module ℚ W] [Module.Finite ℚ W]
  [AddCommGroup W'] [Module ℚ W'] [Module.Finite ℚ W']

/-- Transport a morphism of Hodge structures along an equality of weights. The
data is unchanged (`weightCast` leaves `H` untouched), so no `Eq.rec` appears
in the fields. -/
def HodgeHom.castWeight {hV : QHodgeStructure n V} {hW : QHodgeStructure n W}
    (f : HodgeHom hV hW) (e : n = n') :
    HodgeHom (hV.weightCast e) (hW.weightCast e) where
  toLinearMap := f.toLinearMap
  maps_pieces := f.maps_pieces

@[simp] theorem HodgeHom.castWeight_toLinearMap {hV : QHodgeStructure n V}
    {hW : QHodgeStructure n W} (f : HodgeHom hV hW) (e : n = n') :
    (f.castWeight e).toLinearMap = f.toLinearMap := rfl

/-- **Tensor product of morphisms of Hodge structures.** The tensor product of
the underlying linear maps respects the tensor `(p,q)`-decomposition summand by
summand. -/
noncomputable def HodgeHom.tensorHom {hV : QHodgeStructure n V}
    {hV' : QHodgeStructure n V'} {hW : QHodgeStructure m W}
    {hW' : QHodgeStructure m W'} (f : HodgeHom hV hV') (g : HodgeHom hW hW') :
    HodgeHom (hV.tensor hW) (hV'.tensor hW') where
  toLinearMap := TensorProduct.map f.toLinearMap g.toLinearMap
  maps_pieces := fun pq => by
    show (tensorPiece hV hW pq).map
        ((TensorProduct.map f.toLinearMap g.toLinearMap).baseChange ℂ) ≤
      tensorPiece hV' hW' pq
    rw [tensorPiece_def hV hW pq]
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
              (TensorProduct.mapIncl (hV'.H x.1) (hW'.H x.2))).map
            (tensorEquiv V' W').toLinearMap ≤ tensorPiece hV' hW' pq :=
          le_iSup₂ (f := fun (x : (ℤ × ℤ) × (ℤ × ℤ)) (_ : x.1 + x.2 = pq) =>
            (LinearMap.range (TensorProduct.mapIncl (hV'.H x.1) (hW'.H x.2))).map
              (tensorEquiv V' W').toLinearMap) x hx
        refine hle (Submodule.mem_map_of_mem (LinearMap.mem_range.mpr
          ⟨(⟨_, f.maps_pieces x.1 (Submodule.mem_map_of_mem a.2)⟩ :
              hV'.H x.1) ⊗ₜ[ℂ]
            (⟨_, g.maps_pieces x.2 (Submodule.mem_map_of_mem b.2)⟩ :
              hW'.H x.2), rfl⟩))

@[simp] theorem HodgeHom.tensorHom_toLinearMap {hV : QHodgeStructure n V}
    {hV' : QHodgeStructure n V'} {hW : QHodgeStructure m W}
    {hW' : QHodgeStructure m W'} (f : HodgeHom hV hV') (g : HodgeHom hW hW') :
    (f.tensorHom g).toLinearMap =
      TensorProduct.map f.toLinearMap g.toLinearMap := rfl

end HomOps

/-! ## The unitors -/

section Unitors

variable {n : ℤ} {V : Type*} [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V]

/-- **The left unitor as a morphism of Hodge structures.** `TensorProduct.lid`
carries the pieces of `𝟙(0) ⊗ h` into the pieces of `h`: the unit has a single
nonzero piece at `(0,0)`, so the only surviving summand of `tensorPiece` at
`pq` is `H^{(0,0)}(𝟙) ⊗ H^{pq}(V)`, on which `lid` acts by a scalar. -/
noncomputable def QHodgeStructure.leftUnitorHom (h : QHodgeStructure n V) :
    HodgeHom ((hodgeUnit.tensor h).weightCast (zero_add n)) h where
  toLinearMap := (TensorProduct.lid ℚ V).toLinearMap
  maps_pieces := fun pq => by
    show (tensorPiece hodgeUnit h pq).map
        ((TensorProduct.lid ℚ V).toLinearMap.baseChange ℂ) ≤ h.H pq
    rw [tensorPiece_def hodgeUnit h pq]
    simp_rw [Submodule.map_iSup]
    refine iSup₂_le fun x hx => ?_
    by_cases hx1 : x.1 = ((0 : ℤ), (0 : ℤ))
    · -- The surviving summand: `x.2 = pq`, and `lid` acts by a scalar.
      have hx2 : x.2 = pq := by
        have h1 : x.1.1 + x.2.1 = pq.1 := congrArg Prod.fst hx
        have h2 : x.1.2 + x.2.2 = pq.2 := congrArg Prod.snd hx
        have e1 : x.1.1 = 0 := congrArg Prod.fst hx1
        have e2 : x.1.2 = 0 := congrArg Prod.snd hx1
        exact Prod.ext (by omega) (by omega)
      intro w hw
      obtain ⟨t, ht, rfl⟩ := Submodule.mem_map.mp hw
      obtain ⟨s, hs, rfl⟩ := Submodule.mem_map.mp ht
      obtain ⟨u, rfl⟩ := LinearMap.mem_range.mp hs
      clear hw ht hs
      induction u using TensorProduct.induction_on with
      | zero => simp only [map_zero]; exact Submodule.zero_mem _
      | add u₁ u₂ h₁ h₂ =>
          simp only [map_add]; exact Submodule.add_mem _ h₁ h₂
      | tmul a z =>
          simp only [TensorProduct.mapIncl, TensorProduct.map_tmul,
            Submodule.coe_subtype, LinearEquiv.coe_coe]
          rw [baseChange_lid_tensorEquiv]
          exact Submodule.smul_mem _ _ (hx2 ▸ z.2)
    · -- Off `(0,0)` the unit piece is `⊥`, so the summand dies.
      rw [show hodgeUnit.H x.1 = ⊥ by rw [hodgeUnit_H, if_neg hx1],
        TensorProduct.range_mapIncl, Submodule.map₂_bot_left, Submodule.map_bot,
        Submodule.map_bot]
      exact bot_le

@[simp] theorem QHodgeStructure.leftUnitorHom_toLinearMap
    (h : QHodgeStructure n V) :
    h.leftUnitorHom.toLinearMap = (TensorProduct.lid ℚ V).toLinearMap := rfl

/-- **The right unitor as a morphism of Hodge structures.** -/
noncomputable def QHodgeStructure.rightUnitorHom (h : QHodgeStructure n V) :
    HodgeHom ((h.tensor hodgeUnit).weightCast (add_zero n)) h where
  toLinearMap := (TensorProduct.rid ℚ V).toLinearMap
  maps_pieces := fun pq => by
    show (tensorPiece h hodgeUnit pq).map
        ((TensorProduct.rid ℚ V).toLinearMap.baseChange ℂ) ≤ h.H pq
    rw [tensorPiece_def h hodgeUnit pq]
    simp_rw [Submodule.map_iSup]
    refine iSup₂_le fun x hx => ?_
    by_cases hx2 : x.2 = ((0 : ℤ), (0 : ℤ))
    · have hx1 : x.1 = pq := by
        have h1 : x.1.1 + x.2.1 = pq.1 := congrArg Prod.fst hx
        have h2 : x.1.2 + x.2.2 = pq.2 := congrArg Prod.snd hx
        have e1 : x.2.1 = 0 := congrArg Prod.fst hx2
        have e2 : x.2.2 = 0 := congrArg Prod.snd hx2
        exact Prod.ext (by omega) (by omega)
      intro w hw
      obtain ⟨t, ht, rfl⟩ := Submodule.mem_map.mp hw
      obtain ⟨s, hs, rfl⟩ := Submodule.mem_map.mp ht
      obtain ⟨u, rfl⟩ := LinearMap.mem_range.mp hs
      clear hw ht hs
      induction u using TensorProduct.induction_on with
      | zero => simp only [map_zero]; exact Submodule.zero_mem _
      | add u₁ u₂ h₁ h₂ =>
          simp only [map_add]; exact Submodule.add_mem _ h₁ h₂
      | tmul z a =>
          simp only [TensorProduct.mapIncl, TensorProduct.map_tmul,
            Submodule.coe_subtype, LinearEquiv.coe_coe]
          rw [baseChange_rid_tensorEquiv]
          exact Submodule.smul_mem _ _ (hx1 ▸ z.2)
    · rw [show hodgeUnit.H x.2 = ⊥ by rw [hodgeUnit_H, if_neg hx2],
        TensorProduct.range_mapIncl, Submodule.map₂_bot_right, Submodule.map_bot,
        Submodule.map_bot]
      exact bot_le

@[simp] theorem QHodgeStructure.rightUnitorHom_toLinearMap
    (h : QHodgeStructure n V) :
    h.rightUnitorHom.toLinearMap = (TensorProduct.rid ℚ V).toLinearMap := rfl

theorem QHodgeStructure.leftUnitorHom_bijective (h : QHodgeStructure n V) :
    Function.Bijective h.leftUnitorHom.toLinearMap :=
  (TensorProduct.lid ℚ V).bijective

theorem QHodgeStructure.rightUnitorHom_bijective (h : QHodgeStructure n V) :
    Function.Bijective h.rightUnitorHom.toLinearMap :=
  (TensorProduct.rid ℚ V).bijective

/-- The inverse of the left unitor, as a morphism of Hodge structures
(strictness transports the pieces back). -/
noncomputable def QHodgeStructure.leftUnitorInv (h : QHodgeStructure n V) :
    HodgeHom h ((hodgeUnit.tensor h).weightCast (zero_add n)) :=
  h.leftUnitorHom.inverse (TensorProduct.lid ℚ V) rfl

/-- The inverse of the right unitor, as a morphism of Hodge structures. -/
noncomputable def QHodgeStructure.rightUnitorInv (h : QHodgeStructure n V) :
    HodgeHom h ((h.tensor hodgeUnit).weightCast (add_zero n)) :=
  h.rightUnitorHom.inverse (TensorProduct.rid ℚ V) rfl

@[simp] theorem QHodgeStructure.leftUnitorInv_toLinearMap
    (h : QHodgeStructure n V) :
    h.leftUnitorInv.toLinearMap =
      ((TensorProduct.lid ℚ V).symm : V →ₗ[ℚ] ℚ ⊗[ℚ] V) := rfl

@[simp] theorem QHodgeStructure.rightUnitorInv_toLinearMap
    (h : QHodgeStructure n V) :
    h.rightUnitorInv.toLinearMap =
      ((TensorProduct.rid ℚ V).symm : V →ₗ[ℚ] V ⊗[ℚ] ℚ) := rfl

end Unitors

section UnitorIso

universe u

variable {n : ℤ} {V : Type u} [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V]

/-- **The left unitor isomorphism** in the category of pure Hodge structures of
weight `n`: `𝟙(0) ⊗ h ≅ h`. -/
noncomputable def QHodgeStructure.leftUnitorIso (h : QHodgeStructure n V) :
    HodgeStructCat.of (ℚ ⊗[ℚ] V) ((hodgeUnit.tensor h).weightCast (zero_add n)) ≅
      HodgeStructCat.of V h where
  hom := h.leftUnitorHom
  inv := h.leftUnitorInv
  hom_inv_id := by
    apply HodgeStructCat.hom_ext
    refine LinearMap.ext fun v => ?_
    show (TensorProduct.lid ℚ V).symm ((TensorProduct.lid ℚ V) v) = v
    exact (TensorProduct.lid ℚ V).symm_apply_apply v
  inv_hom_id := by
    apply HodgeStructCat.hom_ext
    refine LinearMap.ext fun v => ?_
    show (TensorProduct.lid ℚ V) ((TensorProduct.lid ℚ V).symm v) = v
    exact (TensorProduct.lid ℚ V).apply_symm_apply v

/-- **The right unitor isomorphism** in the category of pure Hodge structures
of weight `n`: `h ⊗ 𝟙(0) ≅ h`. -/
noncomputable def QHodgeStructure.rightUnitorIso (h : QHodgeStructure n V) :
    HodgeStructCat.of (V ⊗[ℚ] ℚ) ((h.tensor hodgeUnit).weightCast (add_zero n)) ≅
      HodgeStructCat.of V h where
  hom := h.rightUnitorHom
  inv := h.rightUnitorInv
  hom_inv_id := by
    apply HodgeStructCat.hom_ext
    refine LinearMap.ext fun v => ?_
    show (TensorProduct.rid ℚ V).symm ((TensorProduct.rid ℚ V) v) = v
    exact (TensorProduct.rid ℚ V).symm_apply_apply v
  inv_hom_id := by
    apply HodgeStructCat.hom_ext
    refine LinearMap.ext fun v => ?_
    show (TensorProduct.rid ℚ V) ((TensorProduct.rid ℚ V).symm v) = v
    exact (TensorProduct.rid ℚ V).apply_symm_apply v

end UnitorIso

/-! ## The associator -/

section Assoc

variable {n m p : ℤ} {V W X : Type*}
  [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V]
  [AddCommGroup W] [Module ℚ W] [Module.Finite ℚ W]
  [AddCommGroup X] [Module ℚ X] [Module.Finite ℚ X]

/-- Per-summand stripe-compatibility of the associator: the image of the
summand `(H^{uv}(V ⊗ W)) ⊗ H^{ef}(X)` lands in the `(uv + ef)`-piece of
`h ⊗ (k ⊗ l)`. The nested sup inside the first factor is dispatched by
transposing to a `comap` bound and applying `iSup₂_le`. -/
theorem assoc_summand_le (h : QHodgeStructure n V) (k : QHodgeStructure m W)
    (l : QHodgeStructure p X) {uv ef pq : ℤ × ℤ} (hx : uv + ef = pq) :
    ((LinearMap.range (TensorProduct.mapIncl (tensorPiece h k uv) (l.H ef))).map
        (tensorEquiv (V ⊗[ℚ] W) X).toLinearMap).map
      ((TensorProduct.assoc ℚ V W X).toLinearMap.baseChange ℂ) ≤
    tensorPiece h (k.tensor l) pq := by
  intro w hw
  obtain ⟨t, ht, rfl⟩ := Submodule.mem_map.mp hw
  obtain ⟨s, hs, rfl⟩ := Submodule.mem_map.mp ht
  obtain ⟨u, rfl⟩ := LinearMap.mem_range.mp hs
  clear hw ht hs
  induction u using TensorProduct.induction_on with
  | zero => simp only [map_zero]; exact Submodule.zero_mem _
  | add u₁ u₂ h₁ h₂ => simp only [map_add]; exact Submodule.add_mem _ h₁ h₂
  | tmul s z =>
      simp only [TensorProduct.mapIncl, TensorProduct.map_tmul,
        Submodule.coe_subtype, LinearEquiv.coe_coe]
      -- Transpose to a bound on `tensorPiece h k uv` through the linear map
      -- `F = assocBC ∘ tensorEquiv ∘ (· ⊗ₜ z)`.
      have hkey : tensorPiece h k uv ≤ Submodule.comap
          (((TensorProduct.assoc ℚ V W X).toLinearMap.baseChange ℂ) ∘ₗ
            (tensorEquiv (V ⊗[ℚ] W) X).toLinearMap ∘ₗ
            ((TensorProduct.mk ℂ (ℂ ⊗[ℚ] (V ⊗[ℚ] W)) (ℂ ⊗[ℚ] X)).flip
              (z : ℂ ⊗[ℚ] X)))
          (tensorPiece h (k.tensor l) pq) := by
        rw [tensorPiece_def h k uv]
        refine iSup₂_le fun y hy => ?_
        intro s' hs'
        obtain ⟨t', ht', rfl⟩ := Submodule.mem_map.mp hs'
        obtain ⟨u', rfl⟩ := LinearMap.mem_range.mp ht'
        clear hs' ht'
        rw [Submodule.mem_comap]
        induction u' using TensorProduct.induction_on with
        | zero => simp only [map_zero]; exact Submodule.zero_mem _
        | add u₁ u₂ h₁ h₂ =>
            simp only [map_add]; exact Submodule.add_mem _ h₁ h₂
        | tmul a b =>
            simp only [TensorProduct.mapIncl, TensorProduct.map_tmul,
              Submodule.coe_subtype, LinearEquiv.coe_coe, LinearMap.comp_apply,
              LinearMap.flip_apply, TensorProduct.mk_apply]
            rw [baseChange_assoc_tensorEquiv]
            -- The reassociated element sits in the `(y.1, y.2 + ef)` summand.
            have hbz : tensorEquiv W X ((b : ℂ ⊗[ℚ] W) ⊗ₜ[ℂ] (z : ℂ ⊗[ℚ] X)) ∈
                (k.tensor l).H (y.2 + ef) := by
              show _ ∈ tensorPiece k l (y.2 + ef)
              have hle : (LinearMap.range
                    (TensorProduct.mapIncl (k.H y.2) (l.H ef))).map
                  (tensorEquiv W X).toLinearMap ≤ tensorPiece k l (y.2 + ef) :=
                le_iSup₂ (f := fun (x : (ℤ × ℤ) × (ℤ × ℤ))
                    (_ : x.1 + x.2 = y.2 + ef) =>
                  (LinearMap.range
                      (TensorProduct.mapIncl (k.H x.1) (l.H x.2))).map
                    (tensorEquiv W X).toLinearMap) (y.2, ef) rfl
              exact hle (Submodule.mem_map_of_mem
                (LinearMap.mem_range.mpr ⟨b ⊗ₜ[ℂ] z, rfl⟩))
            have hfinal : (LinearMap.range (TensorProduct.mapIncl (h.H y.1)
                  ((k.tensor l).H (y.2 + ef)))).map
                (tensorEquiv V (W ⊗[ℚ] X)).toLinearMap ≤
                tensorPiece h (k.tensor l) pq := by
              rw [tensorPiece_def h (k.tensor l) pq]
              refine le_iSup₂ (f := fun (x : (ℤ × ℤ) × (ℤ × ℤ))
                  (_ : x.1 + x.2 = pq) =>
                (LinearMap.range
                    (TensorProduct.mapIncl (h.H x.1) ((k.tensor l).H x.2))).map
                  (tensorEquiv V (W ⊗[ℚ] X)).toLinearMap) (y.1, y.2 + ef) ?_
              show y.1 + (y.2 + ef) = pq
              rw [← add_assoc, hy]
              exact hx
            exact hfinal (Submodule.mem_map_of_mem (LinearMap.mem_range.mpr
              ⟨a ⊗ₜ[ℂ] (⟨_, hbz⟩ : (k.tensor l).H (y.2 + ef)), rfl⟩))
      have hmem := hkey s.2
      rw [Submodule.mem_comap] at hmem
      simpa only [LinearMap.comp_apply, LinearMap.flip_apply,
        TensorProduct.mk_apply, LinearEquiv.coe_coe] using hmem

/-- **The associator as a morphism of Hodge structures.**
`TensorProduct.assoc` carries the pieces of `(h ⊗ k) ⊗ l` into the pieces of
`h ⊗ (k ⊗ l)`. -/
noncomputable def QHodgeStructure.assocHom (h : QHodgeStructure n V)
    (k : QHodgeStructure m W) (l : QHodgeStructure p X) :
    HodgeHom (((h.tensor k).tensor l).weightCast (add_assoc n m p))
      (h.tensor (k.tensor l)) where
  toLinearMap := (TensorProduct.assoc ℚ V W X).toLinearMap
  maps_pieces := fun pq => by
    show (tensorPiece (h.tensor k) l pq).map
        ((TensorProduct.assoc ℚ V W X).toLinearMap.baseChange ℂ) ≤
      tensorPiece h (k.tensor l) pq
    rw [tensorPiece_def (h.tensor k) l pq]
    simp_rw [Submodule.map_iSup]
    exact iSup₂_le fun x hx => assoc_summand_le h k l hx

@[simp] theorem QHodgeStructure.assocHom_toLinearMap (h : QHodgeStructure n V)
    (k : QHodgeStructure m W) (l : QHodgeStructure p X) :
    (h.assocHom k l).toLinearMap = (TensorProduct.assoc ℚ V W X).toLinearMap :=
  rfl

theorem QHodgeStructure.assocHom_bijective (h : QHodgeStructure n V)
    (k : QHodgeStructure m W) (l : QHodgeStructure p X) :
    Function.Bijective (h.assocHom k l).toLinearMap :=
  (TensorProduct.assoc ℚ V W X).bijective

/-- The inverse of the associator, as a morphism of Hodge structures. -/
noncomputable def QHodgeStructure.assocInv (h : QHodgeStructure n V)
    (k : QHodgeStructure m W) (l : QHodgeStructure p X) :
    HodgeHom (h.tensor (k.tensor l))
      (((h.tensor k).tensor l).weightCast (add_assoc n m p)) :=
  (h.assocHom k l).inverse (TensorProduct.assoc ℚ V W X) rfl

@[simp] theorem QHodgeStructure.assocInv_toLinearMap (h : QHodgeStructure n V)
    (k : QHodgeStructure m W) (l : QHodgeStructure p X) :
    (h.assocInv k l).toLinearMap =
      ((TensorProduct.assoc ℚ V W X).symm :
        V ⊗[ℚ] (W ⊗[ℚ] X) →ₗ[ℚ] (V ⊗[ℚ] W) ⊗[ℚ] X) := rfl

end Assoc

section AssocIso

universe u

variable {n m p : ℤ} {V W X : Type u}
  [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V]
  [AddCommGroup W] [Module ℚ W] [Module.Finite ℚ W]
  [AddCommGroup X] [Module ℚ X] [Module.Finite ℚ X]

/-- **The associator isomorphism** in the category of pure Hodge structures of
weight `n + (m + p)`: `(h ⊗ k) ⊗ l ≅ h ⊗ (k ⊗ l)`. -/
noncomputable def QHodgeStructure.assocIso (h : QHodgeStructure n V)
    (k : QHodgeStructure m W) (l : QHodgeStructure p X) :
    HodgeStructCat.of ((V ⊗[ℚ] W) ⊗[ℚ] X)
        (((h.tensor k).tensor l).weightCast (add_assoc n m p)) ≅
      HodgeStructCat.of (V ⊗[ℚ] (W ⊗[ℚ] X)) (h.tensor (k.tensor l)) where
  hom := h.assocHom k l
  inv := h.assocInv k l
  hom_inv_id := by
    apply HodgeStructCat.hom_ext
    refine LinearMap.ext fun v => ?_
    show (TensorProduct.assoc ℚ V W X).symm ((TensorProduct.assoc ℚ V W X) v) = v
    exact (TensorProduct.assoc ℚ V W X).symm_apply_apply v
  inv_hom_id := by
    apply HodgeStructCat.hom_ext
    refine LinearMap.ext fun v => ?_
    show (TensorProduct.assoc ℚ V W X) ((TensorProduct.assoc ℚ V W X).symm v) = v
    exact (TensorProduct.assoc ℚ V W X).apply_symm_apply v

end AssocIso

/-! ## The zigzag identities as equalities of Hodge morphisms

With unitors, associator, `tensorHom` and `castWeight` available, the
linear-level triangle identities of `Rigidity.lean` upgrade to equalities of
morphisms of Hodge structures. All intermediate objects match by definitional
unfolding (`weightCast` and `tensor` commute definitionally) plus proof
irrelevance. -/

section Zigzag

variable {n : ℤ} {V : Type*} [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V]

/-- **Zigzag (triangle) identity for `V`, as Hodge morphisms:**
`(1_h ⊗ ev) ∘ α ∘ (coev ⊗ 1_h) = ρ⁻¹ ∘ λ` from `𝟙(0) ⊗ h` to `h ⊗ 𝟙(0)`. -/
theorem evalHom_assocHom_coevalHom' (h : QHodgeStructure n V) :
    (((HodgeHom.id h).tensorHom h.evalHom).castWeight (add_zero n)).comp
        (((h.assocHom h.dual h).castWeight
            (show n + (-n + n) = n by omega)).comp
          ((h.coevalHom.tensorHom (HodgeHom.id h)).castWeight (zero_add n))) =
      h.rightUnitorInv.comp h.leftUnitorHom := by
  apply HodgeStructCat.hodgeHom_ext
  exact evalHom_assoc_coevalHom' h

/-- **Zigzag (triangle) identity for `V^*`, as Hodge morphisms:**
`(ev ⊗ 1_{h*}) ∘ α⁻¹ ∘ (1_{h*} ⊗ coev) = λ⁻¹ ∘ ρ` from `h^* ⊗ 𝟙(0)` to
`𝟙(0) ⊗ h^*`. -/
theorem evalHom_assocHom_coevalHom (h : QHodgeStructure n V) :
    ((h.evalHom.tensorHom (HodgeHom.id h.dual)).castWeight (zero_add (-n))).comp
        (((h.dual.assocInv h h.dual).castWeight
            (show -n + (n + -n) = -n by omega)).comp
          (((HodgeHom.id h.dual).tensorHom h.coevalHom).castWeight
            (add_zero (-n)))) =
      (h.dual).leftUnitorInv.comp (h.dual).rightUnitorHom := by
  apply HodgeStructCat.hodgeHom_ext
  exact evalHom_assoc_coevalHom h

end Zigzag

#check @QHodgeStructure.leftUnitorHom
#check @QHodgeStructure.rightUnitorHom
#check @QHodgeStructure.leftUnitorIso
#check @QHodgeStructure.rightUnitorIso
#check @QHodgeStructure.assocHom
#check @QHodgeStructure.assocIso
#check @HodgeHom.tensorHom
#check @evalHom_assocHom_coevalHom'

end HodgePilot
