import HodgePilot.Tier6
import HodgePilot.Internal

/-! # Tensor product of pure rational Hodge structures

The tensor product of a weight-`n` pure Hodge structure on `V` and a weight-`m`
pure Hodge structure on `W` is a weight-`(n + m)` pure Hodge structure on
`V ⊗[ℚ] W`, with
`H^{p,q}(V ⊗ W) = ⨆_{(a,b)+(c,d)=(p,q)} H^{a,b}(V) ⊗ H^{c,d}(W)`.

The construction rests on a base-change equivalence
`(ℂ ⊗ V) ⊗[ℂ] (ℂ ⊗ W) ≃ ℂ ⊗ (V ⊗ W)` and on the fact that the tensor product
distributes over the two internal direct-sum decompositions. Internality of the
`(p,q)`-family is obtained by proving internality of the finer, ungrouped
family indexed by pairs of bidegrees and then regrouping along the addition map
`((a,b),(c,d)) ↦ (a+c, b+d)`; the regrouping lemmas live in the opening
`section Regroup` and are general facts about internal direct sums (upstream
candidates). Conjugation symmetry reduces, via a pointwise identity for `σ`
against the base-change map, to the conjugation symmetry of the two factors. -/

open scoped TensorProduct DirectSum

noncomputable section

namespace HodgePilot

/-! ## Regrouping internal direct sums

General lemmas: an internal direct sum can be regrouped along any map on the
index type, and any linear-equivalence image of an internal direct sum is
internal. These are stated over an arbitrary ring and are candidates for
upstreaming. -/

section Regroup

variable {R : Type*} [Ring R] {M : Type*} [AddCommGroup M] [Module R M]
variable {ι κ : Type*}

/-- **L2** (regrouped independence). If `A` is an independent family, so is the
family of fibrewise sups `i ↦ ⨆_{f k = i} A k`. Uses the repo lemma
`biSup_inf_biSup_le_of_iSupIndep` to intersect the two subfamilies. -/
theorem iSupIndep_biSup_fiber {A : κ → Submodule R M} (hA : iSupIndep A)
    (f : κ → ι) :
    iSupIndep fun i => ⨆ (k) (_ : f k = i), A k := by
  classical
  intro i₀
  rw [disjoint_iff_inf_le]
  -- Bound the sup over `i ≠ i₀` by the sup over `f k ≠ i₀`.
  have hright : (⨆ (i) (_ : i ≠ i₀), ⨆ (k) (_ : f k = i), A k) ≤
      ⨆ (k) (_ : f k ≠ i₀), A k := by
    refine iSup₂_le fun i hi => iSup₂_le fun k hk => ?_
    have hki₀ : f k ≠ i₀ := by rw [hk]; exact hi
    exact le_iSup₂ (f := fun k (_ : f k ≠ i₀) => A k) k hki₀
  calc
    (⨆ (k) (_ : f k = i₀), A k) ⊓
        ⨆ (i) (_ : i ≠ i₀), ⨆ (k) (_ : f k = i), A k
        ≤ (⨆ (k) (_ : f k = i₀), A k) ⊓ ⨆ (k) (_ : f k ≠ i₀), A k :=
          inf_le_inf_left _ hright
    _ ≤ ⨆ (k) (_ : f k = i₀ ∧ f k ≠ i₀), A k :=
          biSup_inf_biSup_le_of_iSupIndep hA (fun k => f k = i₀) (fun k => f k ≠ i₀)
    _ = ⊥ := by
          refine le_bot_iff.mp (iSup₂_le fun k hk => ?_)
          exact absurd hk.1 hk.2

/-- **L3** (regrouped sup). Fibrewise sups reassemble to the total sup. Holds in
any complete lattice. -/
theorem biSup_fiber_eq_iSup (f : κ → ι) (A : κ → Submodule R M) :
    (⨆ i, ⨆ (k) (_ : f k = i), A k) = ⨆ k, A k := by
  rw [iSup_comm]
  refine iSup_congr fun k => ?_
  exact iSup_iSup_eq_right

/-- **L4** (transport along a linear equivalence). The image of an internal
direct sum under a linear equivalence is again internal. -/
theorem _root_.DirectSum.IsInternal.mapEquiv {A : ι → Submodule R M}
    [DecidableEq ι] (hA : DirectSum.IsInternal A) {N : Type*} [AddCommGroup N]
    [Module R N] (e : M ≃ₗ[R] N) :
    DirectSum.IsInternal fun i => (A i).map (e : M →ₗ[R] N) := by
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top] at hA ⊢
  obtain ⟨hindep, hspan⟩ := hA
  refine ⟨?_, ?_⟩
  · -- Independence transports along the order isomorphism `p ↦ p.map e`.
    have hmap := hindep.map_orderIso (Submodule.orderIsoMapComap e)
    have hfun : (Submodule.orderIsoMapComap e) ∘ A =
        fun i => (A i).map (e : M →ₗ[R] N) := by
      funext i
      rw [Function.comp_apply, Submodule.orderIsoMapComap_apply]
    rwa [hfun] at hmap
  · rw [← Submodule.map_iSup, hspan, Submodule.map_top, LinearEquiv.range]

/-- **L5** (regrouped internality). An internal direct sum regrouped along a map
`f` on the index type is internal. -/
theorem _root_.DirectSum.IsInternal.regroup {A : κ → Submodule R M}
    [DecidableEq ι] [DecidableEq κ] (hA : DirectSum.IsInternal A) (f : κ → ι) :
    DirectSum.IsInternal fun i => ⨆ (k) (_ : f k = i), A k :=
  DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (iSupIndep_biSup_fiber hA.submodule_iSupIndep f)
    (by rw [biSup_fiber_eq_iSup]; exact hA.submodule_iSup_eq_top)

end Regroup

/-! ## The base-change equivalence

`(ℂ ⊗[ℚ] V) ⊗[ℂ] (ℂ ⊗[ℚ] W) ≃ₗ[ℂ] ℂ ⊗[ℚ] (V ⊗[ℚ] W)`, together with its
action on elementary tensors. -/

section Ambient

variable (V W : Type*) [AddCommGroup V] [Module ℚ V]
  [AddCommGroup W] [Module ℚ W]

/-- The base-change equivalence
`(ℂ ⊗[ℚ] V) ⊗[ℂ] (ℂ ⊗[ℚ] W) ≃ₗ[ℂ] ℂ ⊗[ℚ] (V ⊗[ℚ] W)`, obtained by cancelling
the base change on the second factor and reassociating. -/
noncomputable def tensorEquiv :
    ((ℂ ⊗[ℚ] V) ⊗[ℂ] (ℂ ⊗[ℚ] W)) ≃ₗ[ℂ] ℂ ⊗[ℚ] (V ⊗[ℚ] W) :=
  (TensorProduct.AlgebraTensorModule.cancelBaseChange ℚ ℂ ℂ (ℂ ⊗[ℚ] V) W) ≪≫ₗ
    (TensorProduct.AlgebraTensorModule.assoc ℚ ℚ ℂ ℂ V W)

@[simp] theorem tensorEquiv_tmul (c d : ℂ) (v : V) (w : W) :
    tensorEquiv V W ((c ⊗ₜ[ℚ] v) ⊗ₜ[ℂ] (d ⊗ₜ[ℚ] w)) =
      (d * c) ⊗ₜ[ℚ] (v ⊗ₜ[ℚ] w) := by
  simp only [tensorEquiv, LinearEquiv.trans_apply,
    TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul]
  rw [TensorProduct.smul_tmul', smul_eq_mul,
    TensorProduct.AlgebraTensorModule.assoc_tmul]

/-- The pointwise identity relating conjugation `σ` to the base-change
equivalence: `σ` commutes with `tensorEquiv` when transported through the two
factors. The design insight is that `σ = conj ⊗ id` is `ℚ`-linear at bottom, so
no semilinear tensor API is required — a bare double induction suffices. -/
theorem sigmaQR_tensorEquiv (x : ℂ ⊗[ℚ] V) (y : ℂ ⊗[ℚ] W) :
    sigmaQR (V ⊗[ℚ] W) (tensorEquiv V W (x ⊗ₜ[ℂ] y)) =
      tensorEquiv V W (sigmaQR V x ⊗ₜ[ℂ] sigmaQR W y) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x₁ x₂ hx₁ hx₂ =>
      rw [TensorProduct.add_tmul, map_add, map_add, map_add,
        TensorProduct.add_tmul, map_add, hx₁, hx₂]
  | tmul c v =>
      induction y using TensorProduct.induction_on with
      | zero => simp
      | add y₁ y₂ hy₁ hy₂ =>
          rw [TensorProduct.tmul_add, map_add, map_add, map_add,
            TensorProduct.tmul_add, map_add, hy₁, hy₂]
      | tmul d w =>
          simp only [tensorEquiv_tmul, sigmaQR_tmul, map_mul]

end Ambient

/-! ## The pieces of the tensor Hodge structure -/

section Pieces

variable {n m : ℤ} {V W : Type*} [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V]
  [AddCommGroup W] [Module ℚ W] [Module.Finite ℚ W]

/-- The `(p,q)`-piece of the tensor product Hodge structure: the sum over all
splittings `(a,b) + (c,d) = (p,q)` of the images `H^{a,b}(V) ⊗ H^{c,d}(W)`
inside `ℂ ⊗[ℚ] (V ⊗[ℚ] W)`. -/
noncomputable def tensorPiece (h : QHodgeStructure n V) (k : QHodgeStructure m W)
    (pq : ℤ × ℤ) : Submodule ℂ (ℂ ⊗[ℚ] (V ⊗[ℚ] W)) :=
  ⨆ (x : (ℤ × ℤ) × (ℤ × ℤ)) (_ : x.1 + x.2 = pq),
    (LinearMap.range (TensorProduct.mapIncl (h.H x.1) (k.H x.2))).map
      (tensorEquiv V W : _ →ₗ[ℂ] _)

theorem tensorPiece_def (h : QHodgeStructure n V) (k : QHodgeStructure m W)
    (pq : ℤ × ℤ) :
    tensorPiece h k pq =
      ⨆ (x : (ℤ × ℤ) × (ℤ × ℤ)) (_ : x.1 + x.2 = pq),
        (LinearMap.range (TensorProduct.mapIncl (h.H x.1) (k.H x.2))).map
          (tensorEquiv V W : _ →ₗ[ℂ] _) :=
  rfl

/-! ### Internality of the ungrouped tensor family

The finer family indexed by pairs of bidegrees is internal. This is the
substance of the whole file: the tensor product of the two internal
decompositions is internal, via the distributivity of `⊗` over `⨁`. -/

/-- Internality of the ungrouped family `x ↦ range (mapIncl (h.H x.1) (k.H x.2))`
inside `(ℂ ⊗ V) ⊗[ℂ] (ℂ ⊗ W)`. -/
theorem isInternal_tensor_family (h : QHodgeStructure n V)
    (k : QHodgeStructure m W) :
    DirectSum.IsInternal fun x : (ℤ × ℤ) × (ℤ × ℤ) =>
      LinearMap.range (TensorProduct.mapIncl (h.H x.1) (k.H x.2)) := by
  classical
  -- The decomposition equivalences of the two factors.
  let εV : (⨁ ab, h.H ab) ≃ₗ[ℂ] ℂ ⊗[ℚ] V :=
    LinearEquiv.ofBijective (DirectSum.coeLinearMap h.H) h.isInternal
  let εW : (⨁ cd, k.H cd) ≃ₗ[ℂ] ℂ ⊗[ℚ] W :=
    LinearEquiv.ofBijective (DirectSum.coeLinearMap k.H) k.isInternal
  -- Distributivity of ⊗ over ⨁, then apply the two factor equivalences.
  let Θ : (⨁ x : (ℤ × ℤ) × (ℤ × ℤ), (h.H x.1) ⊗[ℂ] (k.H x.2)) ≃ₗ[ℂ]
      (ℂ ⊗[ℚ] V) ⊗[ℂ] (ℂ ⊗[ℚ] W) :=
    (TensorProduct.directSum ℂ ℂ (fun ab => h.H ab) (fun cd => k.H cd)).symm ≪≫ₗ
      TensorProduct.congr εV εW
  -- Per-index corestriction: `mapIncl` is injective (flatness over the field ℂ),
  -- so it corestricts to an equivalence onto its range.
  have hinj : ∀ x : (ℤ × ℤ) × (ℤ × ℤ),
      Function.Injective (TensorProduct.mapIncl (h.H x.1) (k.H x.2)) := fun x =>
    TensorProduct.map_injective_of_flat_flat _ _
      (Submodule.injective_subtype _) (Submodule.injective_subtype _)
  let φ : ∀ x : (ℤ × ℤ) × (ℤ × ℤ),
      ((h.H x.1) ⊗[ℂ] (k.H x.2)) ≃ₗ[ℂ]
        LinearMap.range (TensorProduct.mapIncl (h.H x.1) (k.H x.2)) := fun x =>
    LinearEquiv.ofBijective
      (TensorProduct.mapIncl (h.H x.1) (k.H x.2)).rangeRestrict
      ⟨(LinearMap.injective_rangeRestrict_iff _).mpr (hinj x),
        LinearMap.surjective_rangeRestrict _⟩
  -- Assemble the corestrictions into an equivalence of the two direct sums.
  let Dφ : (⨁ x : (ℤ × ℤ) × (ℤ × ℤ), (h.H x.1) ⊗[ℂ] (k.H x.2)) ≃ₗ[ℂ]
      ⨁ x : (ℤ × ℤ) × (ℤ × ℤ),
        LinearMap.range (TensorProduct.mapIncl (h.H x.1) (k.H x.2)) :=
    DFinsupp.mapRange.linearEquiv φ
  -- Key identity: the canonical inclusion of the range family, precomposed with
  -- `Dφ`, is exactly `Θ`.
  have hkey : (DirectSum.coeLinearMap
        fun x : (ℤ × ℤ) × (ℤ × ℤ) =>
          LinearMap.range (TensorProduct.mapIncl (h.H x.1) (k.H x.2)))
        ∘ₗ Dφ.toLinearMap = Θ.toLinearMap := by
    refine DirectSum.linearMap_ext ℂ fun x => ?_
    -- Destructure the index so `directSum_symm_lof_tmul` fires on a literal pair.
    obtain ⟨x1, x2⟩ := x
    refine TensorProduct.ext' fun a b => ?_
    -- Evaluate the left-hand side on `lof (x1, x2) (a ⊗ₜ b)`.
    have hDφ : Dφ (DirectSum.lof ℂ _ _ (x1, x2) (a ⊗ₜ[ℂ] b)) =
        DirectSum.lof ℂ _ _ (x1, x2) (φ (x1, x2) (a ⊗ₜ[ℂ] b)) := by
      show DFinsupp.mapRange.linearEquiv φ (DFinsupp.single (x1, x2) (a ⊗ₜ[ℂ] b)) =
        DFinsupp.single (x1, x2) (φ (x1, x2) (a ⊗ₜ[ℂ] b))
      simp only [DFinsupp.mapRange.linearEquiv_apply, DFinsupp.mapRange_single]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, hDφ]
    -- LHS: coeLinearMap picks out the range element `↑(φ (x1,x2) (a ⊗ b)) = a ⊗ b`.
    rw [DirectSum.coeLinearMap_lof]
    have hφcoe : ((φ (x1, x2) (a ⊗ₜ[ℂ] b) :
        LinearMap.range (TensorProduct.mapIncl (h.H x1) (k.H x2))) :
          (ℂ ⊗[ℚ] V) ⊗[ℂ] (ℂ ⊗[ℚ] W)) =
        TensorProduct.mapIncl (h.H x1) (k.H x2) (a ⊗ₜ[ℂ] b) := rfl
    rw [hφcoe]
    simp only [TensorProduct.mapIncl, TensorProduct.map_tmul, Submodule.coe_subtype]
    -- RHS: `Θ` on `lof (x1,x2) (a ⊗ₜ b)` computes to `↑a ⊗ₜ ↑b`.
    simp only [Θ, LinearEquiv.trans_apply,
      TensorProduct.directSum_symm_lof_tmul, TensorProduct.congr_tmul, εV, εW,
      LinearEquiv.ofBijective_apply, DirectSum.coeLinearMap_lof]
  -- Conclude bijectivity of the canonical inclusion.
  have hcoe : (DirectSum.coeLinearMap
        fun x : (ℤ × ℤ) × (ℤ × ℤ) =>
          LinearMap.range (TensorProduct.mapIncl (h.H x.1) (k.H x.2)))
        = Θ.toLinearMap ∘ₗ Dφ.symm.toLinearMap := by
    rw [← hkey, LinearMap.comp_assoc, Dφ.comp_symm, LinearMap.comp_id]
  show Function.Bijective ⇑(DirectSum.coeLinearMap
    fun x : (ℤ × ℤ) × (ℤ × ℤ) =>
      LinearMap.range (TensorProduct.mapIncl (h.H x.1) (k.H x.2)))
  rw [hcoe]
  exact Θ.bijective.comp Dφ.symm.bijective

/-- Internality of the grouped `(p,q)`-family, obtained by transporting
`isInternal_tensor_family` through the base-change equivalence and regrouping
along the addition map `x ↦ x.1 + x.2`. The result matches `tensorPiece`
definitionally. -/
theorem isInternal_tensorPiece (h : QHodgeStructure n V)
    (k : QHodgeStructure m W) :
    DirectSum.IsInternal (tensorPiece h k) :=
  ((isInternal_tensor_family h k).mapEquiv (tensorEquiv V W)).regroup
    (fun x => x.1 + x.2)

/-! ### Support -/

/-- Off the antidiagonal `p + q = n + m`, the `(p,q)`-piece vanishes: every
splitting forces one of the two factors into an unsupported bidegree. -/
theorem tensorPiece_supported (h : QHodgeStructure n V) (k : QHodgeStructure m W)
    (pq : ℤ × ℤ) (hpq : pq.1 + pq.2 ≠ n + m) : tensorPiece h k pq = ⊥ := by
  rw [tensorPiece_def, eq_bot_iff]
  refine iSup₂_le fun x hx => ?_
  -- From `x.1 + x.2 = pq`, at least one factor bidegree is off its antidiagonal.
  have hxfst : x.1.1 + x.2.1 = pq.1 := by
    have := congrArg Prod.fst hx; simpa [Prod.fst_add] using this
  have hxsnd : x.1.2 + x.2.2 = pq.2 := by
    have := congrArg Prod.snd hx; simpa [Prod.snd_add] using this
  refine le_bot_iff.mpr ?_
  by_cases hV : x.1.1 + x.1.2 = n
  · by_cases hW : x.2.1 + x.2.2 = m
    · exact absurd (by omega : pq.1 + pq.2 = n + m) hpq
    · -- The second factor vanishes.
      rw [show k.H x.2 = ⊥ from k.supported x.2 hW,
        TensorProduct.range_mapIncl, Submodule.map₂_bot_right, Submodule.map_bot]
  · -- The first factor vanishes.
    rw [show h.H x.1 = ⊥ from h.supported x.1 hV,
      TensorProduct.range_mapIncl, Submodule.map₂_bot_left, Submodule.map_bot]

/-! ### Conjugation symmetry -/

/-- Per-summand conjugation symmetry: conjugation carries the `((a,b),(c,d))`
summand to the `((b,a),(d,c))` summand. This is a span chase reducing to the
pointwise identity `sigmaQR_tensorEquiv` and the conjugation symmetry of the two
factors. -/
theorem map_sigma_summand (h : QHodgeStructure n V) (k : QHodgeStructure m W)
    (x : (ℤ × ℤ) × (ℤ × ℤ)) :
    ((LinearMap.range (TensorProduct.mapIncl (h.H x.1) (k.H x.2))).map
        (tensorEquiv V W : _ →ₗ[ℂ] _)).map (sigmaQ (V ⊗[ℚ] W)) =
      (LinearMap.range (TensorProduct.mapIncl
          (h.H (x.1.2, x.1.1)) (k.H (x.2.2, x.2.1)))).map
        (tensorEquiv V W : _ →ₗ[ℂ] _) := by
  -- Expand both ranges as spans of elementary-tensor images.
  rw [TensorProduct.range_mapIncl, TensorProduct.range_mapIncl,
    Submodule.map₂_eq_span_image2, Submodule.map₂_eq_span_image2]
  simp only [Submodule.map_span]
  congr 1
  -- Set-level computation, pushing both maps through the `image2`.
  simp only [Set.image_image2]
  -- Rewrite the two factor supports as images under `sigmaQ`, using each
  -- factor's own conjugation symmetry (with `Prod` eta on the bidegree).
  have hpV' : h.H (x.1.2, x.1.1) = (h.H x.1).map (sigmaQ V) := by
    rw [← show ((x.1.1, x.1.2) : ℤ × ℤ) = x.1 from Prod.mk.eta,
      h.conj_symm x.1.1 x.1.2]
  have hpW' : k.H (x.2.2, x.2.1) = (k.H x.2).map (sigmaQ W) := by
    rw [← show ((x.2.1, x.2.2) : ℤ × ℤ) = x.2 from Prod.mk.eta,
      k.conj_symm x.2.1 x.2.2]
  rw [hpV', hpW', Submodule.map_coe, Submodule.map_coe,
    Set.image2_image_left, Set.image2_image_right]
  -- Match the two `image2`s pointwise via the σ/tensorEquiv commutation.
  refine Set.image2_congr fun p _ q _ => ?_
  simp only [TensorProduct.mk_apply, sigmaQ_apply, LinearEquiv.coe_coe]
  exact sigmaQR_tensorEquiv V W p q

/-- Conjugation symmetry of the tensor product Hodge structure:
`σ(H^{p,q}(V ⊗ W)) = H^{q,p}(V ⊗ W)`. Reindexes the defining sup along the swap
`((a,b),(c,d)) ↦ ((b,a),(d,c))`, following the `hswap` pattern of
`Filtration.lean`. -/
theorem tensorPiece_conj_symm (h : QHodgeStructure n V) (k : QHodgeStructure m W)
    (p q : ℤ) :
    (tensorPiece h k (p, q)).map (sigmaQ (V ⊗[ℚ] W)) = tensorPiece h k (q, p) := by
  rw [tensorPiece_def, tensorPiece_def]
  simp_rw [Submodule.map_iSup, map_sigma_summand]
  refine le_antisymm (iSup₂_le fun x hx => ?_) (iSup₂_le fun x hx => ?_)
  · -- Forward: the swapped witness lands in the `(q,p)` sup.
    refine le_iSup₂
      (f := fun y (_ : y.1 + y.2 = (q, p)) =>
        (LinearMap.range (TensorProduct.mapIncl (h.H y.1) (k.H y.2))).map
          (tensorEquiv V W).toLinearMap)
      ((x.1.2, x.1.1), (x.2.2, x.2.1)) ?_
    -- Predicate transport.
    have h1 : x.1.1 + x.2.1 = p := by
      have := congrArg Prod.fst hx; simpa [Prod.fst_add] using this
    have h2 : x.1.2 + x.2.2 = q := by
      have := congrArg Prod.snd hx; simpa [Prod.snd_add] using this
    exact Prod.ext (by simp only [Prod.fst_add]; omega)
      (by simp only [Prod.snd_add]; omega)
  · -- Reverse: the RHS summand at `x` matches the LHS summand at the swap of `x`.
    refine le_iSup₂
      (f := fun y (_ : y.1 + y.2 = (p, q)) =>
        (LinearMap.range (TensorProduct.mapIncl
            (h.H (y.1.2, y.1.1)) (k.H (y.2.2, y.2.1)))).map
          (tensorEquiv V W).toLinearMap)
      ((x.1.2, x.1.1), (x.2.2, x.2.1)) ?_
    have h1 : x.1.1 + x.2.1 = q := by
      have := congrArg Prod.fst hx; simpa [Prod.fst_add] using this
    have h2 : x.1.2 + x.2.2 = p := by
      have := congrArg Prod.snd hx; simpa [Prod.snd_add] using this
    exact Prod.ext (by simp only [Prod.fst_add]; omega)
      (by simp only [Prod.snd_add]; omega)

/-! ## Assembly -/

/-- **Tensor product of pure rational Hodge structures.** A weight-`n` structure
on `V` and a weight-`m` structure on `W` give a weight-`(n + m)` structure on
`V ⊗[ℚ] W`, with `(p,q)`-piece the span of all `H^{a,b}(V) ⊗ H^{c,d}(W)` over
`(a,b) + (c,d) = (p,q)`. -/
noncomputable def QHodgeStructure.tensor (h : QHodgeStructure n V)
    (k : QHodgeStructure m W) : QHodgeStructure (n + m) (V ⊗[ℚ] W) where
  H := tensorPiece h k
  supported := tensorPiece_supported h k
  isInternal := isInternal_tensorPiece h k
  conj_symm := tensorPiece_conj_symm h k

end Pieces

#check @QHodgeStructure.tensor

end HodgePilot
