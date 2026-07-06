import HodgePilot.Tensor

/-! # The dual of a pure rational Hodge structure, and internal Hom

The dual of a weight-`n` pure Hodge structure on `V` is a weight-`(-n)` pure
Hodge structure on `Module.Dual ℚ V`, with
`H^{p,q}(V^*) ≅ (H^{-p,-q}(V))^*`. Internal Hom follows as a corollary:
`Hom(V, W) = V^* ⊗ W` has weight `m - n`.

**Design choices** (recorded for the next session):

* The base-change bridge `ℂ ⊗[ℚ] V^* ≃ₗ[ℂ] (ℂ ⊗[ℚ] V)^*` is Mathlib's
  `IsBaseChange.toDualBaseChange` applied to `TensorProduct.isBaseChange`,
  available because `V` is finite free over the field `ℚ`. Its evaluation on
  elementary tensors (`dualEquiv_tmul`) is derived from
  `IsBaseChange.toDualBaseChange_tmul`.
* The `(p,q)`-piece of the dual is defined on the `Dual ℂ`-side as the
  **annihilator of the span of all pieces except `H^{-p,-q}`**
  (`dualPieceAux`), then transported through the bridge (`dualPiece`).
* Internality of the annihilator family is proved by the **lattice route**,
  not the collected-basis route: independence is element-free
  (`dualAnnihilator_sup_eq` on `otherPieces h x₀ ⊔ h.H x₀ = ⊤`), and spanning
  reduces, via `Subspace.dualAnnihilator_inf_eq` iterated over the *finite*
  support of the decomposition (`WellFoundedGT.finite_ne_bot_of_iSupIndep`),
  to the vanishing of the finite intersection `⨅ x₀, otherPieces h x₀`, which
  is the repo lemma `biSup_inf_biSup_le_of_iSupIndep` iterated by Finset
  induction. Transport to `ℂ ⊗ V^*` is `DirectSum.IsInternal.mapEquiv`.
* Conjugation on the dual side is `σ^*(φ) = conj ∘ φ ∘ σ` (`sigmaDual`, a
  `starRingEnd ℂ`-semilinear involution); through the bridge it corresponds
  to `σ` on `ℂ ⊗ V^*` (`sigmaQR_dualEquiv`, proved by double induction on
  elementary tensors — no semilinear-transpose API is needed). At the
  submodule level `σ^*` swaps annihilators of conjugate-swapped spans
  (`map_sigmaDual_dualAnnihilator`).
* Internal Hom is the weight-cast of `h.dual.tensor k`; the cast helper
  `QHodgeStructure.weightCast` transports along an equality of weights with
  no `Eq.rec` in the data. -/

open scoped TensorProduct

noncomputable section

namespace HodgePilot

/-! ## Conjugation on the complex dual

For a rational vector space `V`, the conjugation `σ` of `ℂ ⊗[ℚ] V` induces a
conjugation `φ ↦ conj ∘ φ ∘ σ` of `Module.Dual ℂ (ℂ ⊗[ℚ] V)`, semilinear over
`starRingEnd ℂ` and involutive. -/

section SigmaDual

variable (V : Type*) [AddCommGroup V] [Module ℚ V]

/-- The conjugate of a functional: `conj ∘ φ ∘ σ`, as a `ℂ`-linear
functional on `ℂ ⊗[ℚ] V`. -/
def sigmaDualFun (φ : Module.Dual ℂ (ℂ ⊗[ℚ] V)) : Module.Dual ℂ (ℂ ⊗[ℚ] V) where
  toFun x := starRingEnd ℂ (φ (sigmaQR V x))
  map_add' x y := by simp only [map_add]
  map_smul' c x := by
    simp only [sigmaQR_smul, map_smul, smul_eq_mul, map_mul, starRingEnd_self_apply,
      RingHom.id_apply]

@[simp] theorem sigmaDualFun_apply (φ : Module.Dual ℂ (ℂ ⊗[ℚ] V)) (x : ℂ ⊗[ℚ] V) :
    sigmaDualFun V φ x = starRingEnd ℂ (φ (sigmaQR V x)) := rfl

/-- Conjugation `φ ↦ conj ∘ φ ∘ σ` on the dual of the complexification, as a
`starRingEnd ℂ`-semilinear map. -/
def sigmaDual :
    Module.Dual ℂ (ℂ ⊗[ℚ] V) →ₛₗ[starRingEnd ℂ] Module.Dual ℂ (ℂ ⊗[ℚ] V) where
  toFun := sigmaDualFun V
  map_add' φ ψ := LinearMap.ext fun x => by
    simp only [sigmaDualFun_apply, LinearMap.add_apply, map_add]
  map_smul' c φ := LinearMap.ext fun x => by
    simp only [sigmaDualFun_apply, LinearMap.smul_apply, smul_eq_mul, map_mul]

@[simp] theorem sigmaDual_apply (φ : Module.Dual ℂ (ℂ ⊗[ℚ] V)) (x : ℂ ⊗[ℚ] V) :
    sigmaDual V φ x = starRingEnd ℂ (φ (sigmaQR V x)) := rfl

theorem sigmaDual_sigmaDual (φ : Module.Dual ℂ (ℂ ⊗[ℚ] V)) :
    sigmaDual V (sigmaDual V φ) = φ :=
  LinearMap.ext fun x => by
    rw [sigmaDual_apply, sigmaDual_apply, sigmaQR_involutive, starRingEnd_self_apply]

/-- Conjugation on the dual carries the annihilator of `S` to the annihilator
of `σ(S)`. -/
theorem map_sigmaDual_dualAnnihilator (S : Submodule ℂ (ℂ ⊗[ℚ] V)) :
    S.dualAnnihilator.map (sigmaDual V) = (S.map (sigmaQ V)).dualAnnihilator := by
  refine le_antisymm ?_ ?_
  · intro ψ hψ
    obtain ⟨φ, hφ, rfl⟩ := Submodule.mem_map.mp hψ
    rw [Submodule.mem_dualAnnihilator] at hφ ⊢
    intro w hw
    obtain ⟨s, hs, rfl⟩ := Submodule.mem_map.mp hw
    rw [sigmaDual_apply, sigmaQ_apply, sigmaQR_involutive, hφ s hs, map_zero]
  · intro ψ hψ
    rw [Submodule.mem_dualAnnihilator] at hψ
    refine Submodule.mem_map.mpr ⟨sigmaDual V ψ, ?_, sigmaDual_sigmaDual V ψ⟩
    rw [Submodule.mem_dualAnnihilator]
    intro s hs
    rw [sigmaDual_apply, hψ (sigmaQR V s) (Submodule.mem_map.mpr ⟨s, hs, rfl⟩),
      map_zero]

end SigmaDual

/-! ## The base-change bridge for duals

`ℂ ⊗[ℚ] V^* ≃ₗ[ℂ] (ℂ ⊗[ℚ] V)^*` for finite-dimensional `V`, together with its
action on elementary tensors and its compatibility with conjugation. -/

section Bridge

variable (V : Type*) [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V]

/-- The base-change equivalence for duals,
`ℂ ⊗[ℚ] Module.Dual ℚ V ≃ₗ[ℂ] Module.Dual ℂ (ℂ ⊗[ℚ] V)`: Mathlib's
`IsBaseChange.toDualBaseChange` for the canonical base change
`V → ℂ ⊗[ℚ] V` (finite free over the field `ℚ`). -/
noncomputable def dualEquiv :
    (ℂ ⊗[ℚ] Module.Dual ℚ V) ≃ₗ[ℂ] Module.Dual ℂ (ℂ ⊗[ℚ] V) :=
  (TensorProduct.isBaseChange ℚ V ℂ).toDualBaseChange

@[simp] theorem dualEquiv_tmul (c : ℂ) (f : Module.Dual ℚ V) (d : ℂ) (v : V) :
    dualEquiv V (c ⊗ₜ[ℚ] f) (d ⊗ₜ[ℚ] v) = d * c * (f v : ℂ) := by
  have h1 : (d ⊗ₜ[ℚ] v : ℂ ⊗[ℚ] V) = d • ((1 : ℂ) ⊗ₜ[ℚ] v) := by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  have h2 : dualEquiv V (c ⊗ₜ[ℚ] f) ((1 : ℂ) ⊗ₜ[ℚ] v) = c * algebraMap ℚ ℂ (f v) :=
    (TensorProduct.isBaseChange ℚ V ℂ).toDualBaseChange_tmul c f v
  rw [h1, map_smul, h2, smul_eq_mul, eq_ratCast (algebraMap ℚ ℂ) (f v)]
  ring

/-- The pointwise compatibility of conjugation with the bridge: through
`dualEquiv`, the conjugation `σ` of `ℂ ⊗[ℚ] V^*` corresponds to
`φ ↦ conj ∘ φ ∘ σ` on `(ℂ ⊗[ℚ] V)^*`. Since `σ = conj ⊗ id` is `ℚ`-linear at
bottom, a bare double induction on elementary tensors suffices. -/
theorem sigmaQR_dualEquiv (x : ℂ ⊗[ℚ] Module.Dual ℚ V) :
    dualEquiv V (sigmaQR (Module.Dual ℚ V) x) = sigmaDual V (dualEquiv V x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x₁ x₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  | tmul c f =>
      refine LinearMap.ext fun y => ?_
      induction y using TensorProduct.induction_on with
      | zero => simp only [map_zero]
      | add y₁ y₂ hy₁ hy₂ => rw [map_add, map_add, hy₁, hy₂]
      | tmul d v =>
          rw [sigmaQR_tmul, sigmaDual_apply, sigmaQR_tmul, dualEquiv_tmul,
            dualEquiv_tmul, map_mul, map_mul, starRingEnd_self_apply, map_ratCast]

/-- Inverse form of `sigmaQR_dualEquiv`: `dualEquiv⁻¹` intertwines the dual
conjugation with `σ` on `ℂ ⊗[ℚ] V^*`. -/
theorem dualEquiv_symm_sigmaDual (φ : Module.Dual ℂ (ℂ ⊗[ℚ] V)) :
    (dualEquiv V).symm (sigmaDual V φ) =
      sigmaQ (Module.Dual ℚ V) ((dualEquiv V).symm φ) := by
  have h := sigmaQR_dualEquiv V ((dualEquiv V).symm φ)
  rw [LinearEquiv.apply_symm_apply] at h
  rw [← h, LinearEquiv.symm_apply_apply, sigmaQ_apply]

/-- Submodule-level form of the intertwining: mapping through `dualEquiv⁻¹`
then conjugating equals conjugating (on the dual side) then mapping. -/
theorem map_sigmaQ_map_dualEquiv_symm (S : Submodule ℂ (Module.Dual ℂ (ℂ ⊗[ℚ] V))) :
    (S.map ((dualEquiv V).symm : _ →ₗ[ℂ] _)).map (sigmaQ (Module.Dual ℚ V)) =
      (S.map (sigmaDual V)).map ((dualEquiv V).symm : _ →ₗ[ℂ] _) := by
  ext z
  simp only [Submodule.mem_map]
  constructor
  · rintro ⟨y, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨sigmaDual V x, ⟨x, hx, rfl⟩, dualEquiv_symm_sigmaDual V x⟩
  · rintro ⟨y, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨(dualEquiv V).symm x, ⟨x, hx, rfl⟩, (dualEquiv_symm_sigmaDual V x).symm⟩

end Bridge

/-! ## The pieces of the dual Hodge structure -/

section DualPieces

variable {n : ℤ} {V : Type*} [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V]

/-- The span of all Hodge pieces except `H^{x₀}`. Its annihilator is the
`x₀`-component of the dual decomposition. -/
def otherPieces (h : QHodgeStructure n V) (x₀ : ℤ × ℤ) :
    Submodule ℂ (ℂ ⊗[ℚ] V) :=
  ⨆ (ab : ℤ × ℤ) (_ : ab ≠ x₀), h.H ab

theorem otherPieces_def (h : QHodgeStructure n V) (x₀ : ℤ × ℤ) :
    otherPieces h x₀ = ⨆ (ab : ℤ × ℤ) (_ : ab ≠ x₀), h.H ab :=
  rfl

theorem H_le_otherPieces (h : QHodgeStructure n V) {ab x₀ : ℤ × ℤ}
    (hne : ab ≠ x₀) : h.H ab ≤ otherPieces h x₀ :=
  le_iSup₂ (f := fun ab (_ : ab ≠ x₀) => h.H ab) ab hne

/-- Together with the missing piece, `otherPieces` spans. -/
theorem otherPieces_sup_eq_top (h : QHodgeStructure n V) (x₀ : ℤ × ℤ) :
    otherPieces h x₀ ⊔ h.H x₀ = ⊤ := by
  rw [eq_top_iff, ← h.isInternal.submodule_iSup_eq_top]
  refine iSup_le fun ab => ?_
  by_cases hab : ab = x₀
  · subst hab
    exact le_sup_right
  · exact le_sup_of_le_left (H_le_otherPieces h hab)

/-- If the missing piece is zero, `otherPieces` is everything. -/
theorem otherPieces_eq_top (h : QHodgeStructure n V) {x₀ : ℤ × ℤ}
    (hbot : h.H x₀ = ⊥) : otherPieces h x₀ = ⊤ := by
  have hsup := otherPieces_sup_eq_top h x₀
  rwa [hbot, sup_bot_eq] at hsup

/-- `σ` swaps the bidegree of `otherPieces`, by the conjugation symmetry of
the pieces (the `hswap` reindexing pattern of `Filtration.lean`). -/
theorem map_sigmaQ_otherPieces (h : QHodgeStructure n V) (a b : ℤ) :
    (otherPieces h (a, b)).map (sigmaQ V) = otherPieces h (b, a) := by
  have hswap : ∀ pq : ℤ × ℤ, (h.H pq).map (sigmaQ V) = h.H (pq.2, pq.1) := by
    rintro ⟨x, y⟩
    exact h.conj_symm x y
  rw [otherPieces_def, otherPieces_def]
  simp_rw [Submodule.map_iSup, hswap]
  refine le_antisymm (iSup₂_le fun ab hab => ?_) (iSup₂_le fun ab hab => ?_)
  · refine le_iSup₂ (f := fun cd (_ : cd ≠ (b, a)) => h.H cd) (ab.2, ab.1) ?_
    intro heq
    rw [Prod.mk.injEq] at heq
    exact hab (Prod.ext heq.2 heq.1)
  · refine le_iSup₂ (f := fun cd (_ : cd ≠ (a, b)) => h.H (cd.2, cd.1)) (ab.2, ab.1) ?_
    intro heq
    rw [Prod.mk.injEq] at heq
    exact hab (Prod.ext heq.2 heq.1)

/-- Finite intersections of `otherPieces` collapse onto the pieces outside
the given finite set: iterated `biSup_inf_biSup_le_of_iSupIndep`. -/
theorem biInf_otherPieces_le (h : QHodgeStructure n V) (s : Finset (ℤ × ℤ)) :
    (⨅ x₀ ∈ s, otherPieces h x₀) ≤ ⨆ (ab : ℤ × ℤ) (_ : ab ∉ s), h.H ab := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      have htop : (⨆ (ab : ℤ × ℤ) (_ : ab ∉ (∅ : Finset (ℤ × ℤ))), h.H ab) = ⊤ := by
        rw [eq_top_iff, ← h.isInternal.submodule_iSup_eq_top]
        exact iSup_le fun ab =>
          le_iSup₂ (f := fun ab (_ : ab ∉ (∅ : Finset (ℤ × ℤ))) => h.H ab) ab
            (Finset.notMem_empty ab)
      rw [htop]
      exact le_top
  | insert a s ha ih =>
      rw [Finset.iInf_insert, otherPieces_def]
      refine le_trans (inf_le_inf_left _ ih) ?_
      refine le_trans
        (biSup_inf_biSup_le_of_iSupIndep h.isInternal.submodule_iSupIndep _ _) ?_
      refine iSup₂_le fun ab hab => ?_
      refine le_iSup₂ (f := fun ab (_ : ab ∉ insert a s) => h.H ab) ab ?_
      intro hmem
      rcases Finset.mem_insert.mp hmem with h1 | h2
      · exact hab.1 h1
      · exact hab.2 h2

/-- The `(p,q)`-piece of the dual decomposition, on the `Module.Dual ℂ` side:
the annihilator of the span of all pieces except `H^{-p,-q}`. Classically,
this is the summand of `(ℂ ⊗ V)^* = ⊕ (H^{a,b})^*` corresponding to
`(H^{-p,-q})^*`. -/
def dualPieceAux (h : QHodgeStructure n V) (pq : ℤ × ℤ) :
    Submodule ℂ (Module.Dual ℂ (ℂ ⊗[ℚ] V)) :=
  (otherPieces h (-pq.1, -pq.2)).dualAnnihilator

theorem dualPieceAux_def (h : QHodgeStructure n V) (pq : ℤ × ℤ) :
    dualPieceAux h pq = (otherPieces h (-pq.1, -pq.2)).dualAnnihilator :=
  rfl

theorem dualPieceAux_pair (h : QHodgeStructure n V) (p q : ℤ) :
    dualPieceAux h (p, q) = (otherPieces h (-p, -q)).dualAnnihilator :=
  rfl

/-- The `(p,q)`-piece of the dual Hodge structure on `ℂ ⊗[ℚ] V^*`: the
annihilator piece transported through the base-change bridge. -/
def dualPiece (h : QHodgeStructure n V) (pq : ℤ × ℤ) :
    Submodule ℂ (ℂ ⊗[ℚ] Module.Dual ℚ V) :=
  (dualPieceAux h pq).map ((dualEquiv V).symm : _ →ₗ[ℂ] _)

theorem dualPiece_def (h : QHodgeStructure n V) (pq : ℤ × ℤ) :
    dualPiece h pq = (dualPieceAux h pq).map ((dualEquiv V).symm : _ →ₗ[ℂ] _) :=
  rfl

/-! ### Internality -/

/-- Independence of the annihilator family: away from `pq₀` every annihilator
kills `H^{-pq₀}`, and `ann(otherPieces) ⊓ ann(H^{-pq₀}) = ann(⊤) = ⊥`. -/
theorem iSupIndep_dualPieceAux (h : QHodgeStructure n V) :
    iSupIndep (dualPieceAux h) := by
  intro pq₀
  have hrest : (⨆ (pq : ℤ × ℤ) (_ : pq ≠ pq₀), dualPieceAux h pq) ≤
      (h.H (-pq₀.1, -pq₀.2)).dualAnnihilator := by
    refine iSup₂_le fun pq hpq => ?_
    rw [dualPieceAux_def]
    refine Submodule.dualAnnihilator_anti (H_le_otherPieces h ?_)
    intro heq
    rw [Prod.mk.injEq] at heq
    obtain ⟨h1, h2⟩ := heq
    exact hpq (Prod.ext (by omega) (by omega))
  refine Disjoint.mono_right hrest (disjoint_iff.mpr ?_)
  rw [dualPieceAux_def, ← Submodule.dualAnnihilator_sup_eq, otherPieces_sup_eq_top,
    Submodule.dualAnnihilator_top]

/-- Spanning of the annihilator family. Only finitely many pieces are nonzero
(Noetherian + independence); over that finite support the intersection of the
`otherPieces` is `⊥`, and `Subspace.dualAnnihilator_inf_eq` (iterated by
Finset induction) turns its annihilator — the whole space — into the sup of
the annihilators. -/
theorem iSup_dualPieceAux_eq_top (h : QHodgeStructure n V) :
    (⨆ pq : ℤ × ℤ, dualPieceAux h pq) = ⊤ := by
  classical
  have hfin : {ab : ℤ × ℤ | h.H ab ≠ ⊥}.Finite :=
    WellFoundedGT.finite_ne_bot_of_iSupIndep h.isInternal.submodule_iSupIndep
  -- Finite distribution of annihilators over intersections.
  have hdistrib : ∀ s : Finset (ℤ × ℤ),
      (⨅ x₀ ∈ s, otherPieces h x₀).dualAnnihilator =
        ⨆ x₀ ∈ s, (otherPieces h x₀).dualAnnihilator := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
        have hLHS : (⨅ x₀ ∈ (∅ : Finset (ℤ × ℤ)), otherPieces h x₀) = ⊤ :=
          eq_top_iff.mpr (le_iInf fun x₀ => le_iInf fun hx₀ =>
            absurd hx₀ (Finset.notMem_empty x₀))
        have hRHS : (⨆ x₀ ∈ (∅ : Finset (ℤ × ℤ)),
            (otherPieces h x₀).dualAnnihilator) = ⊥ :=
          le_bot_iff.mp (iSup₂_le fun x₀ hx₀ => absurd hx₀ (Finset.notMem_empty x₀))
        rw [hLHS, hRHS, Submodule.dualAnnihilator_top]
    | insert a s ha ih =>
        rw [Finset.iInf_insert, Finset.iSup_insert, Subspace.dualAnnihilator_inf_eq, ih]
  -- The intersection over the support is trivial.
  have hbot : (⨅ x₀ ∈ hfin.toFinset, otherPieces h x₀) = ⊥ := by
    refine le_bot_iff.mp ((biInf_otherPieces_le h hfin.toFinset).trans ?_)
    refine iSup₂_le fun ab hab => ?_
    have hHbot : h.H ab = ⊥ :=
      of_not_not fun hne => hab (hfin.mem_toFinset.mpr hne)
    exact le_of_eq hHbot
  -- Conclude.
  rw [eq_top_iff]
  calc (⊤ : Submodule ℂ (Module.Dual ℂ (ℂ ⊗[ℚ] V)))
      = (⊥ : Submodule ℂ (ℂ ⊗[ℚ] V)).dualAnnihilator :=
        Submodule.dualAnnihilator_bot.symm
    _ = (⨅ x₀ ∈ hfin.toFinset, otherPieces h x₀).dualAnnihilator := by rw [hbot]
    _ = ⨆ x₀ ∈ hfin.toFinset, (otherPieces h x₀).dualAnnihilator := hdistrib _
    _ ≤ ⨆ pq : ℤ × ℤ, dualPieceAux h pq := by
        refine iSup₂_le fun x₀ hx₀ => ?_
        have hx : dualPieceAux h (-x₀.1, -x₀.2) =
            (otherPieces h x₀).dualAnnihilator := by
          rw [dualPieceAux_pair, neg_neg, neg_neg]
        rw [← hx]
        exact le_iSup (fun pq => dualPieceAux h pq) (-x₀.1, -x₀.2)

theorem isInternal_dualPieceAux (h : QHodgeStructure n V) :
    DirectSum.IsInternal (dualPieceAux h) :=
  DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (iSupIndep_dualPieceAux h) (iSup_dualPieceAux_eq_top h)

/-- Internality of the dual pieces, by transport through the bridge. -/
theorem isInternal_dualPiece (h : QHodgeStructure n V) :
    DirectSum.IsInternal (dualPiece h) :=
  (isInternal_dualPieceAux h).mapEquiv (dualEquiv V).symm

/-! ### Support -/

/-- The dual of a weight-`n` structure is supported on `p + q = -n`: off the
antidiagonal, the missing piece `H^{-p,-q}` is zero, so `otherPieces` is
everything and its annihilator vanishes. -/
theorem dualPiece_supported (h : QHodgeStructure n V) (pq : ℤ × ℤ)
    (hpq : pq.1 + pq.2 ≠ -n) : dualPiece h pq = ⊥ := by
  have hbot : h.H (-pq.1, -pq.2) = ⊥ := by
    refine h.supported _ ?_
    show -pq.1 + -pq.2 ≠ n
    omega
  rw [dualPiece_def, dualPieceAux_def, otherPieces_eq_top h hbot,
    Submodule.dualAnnihilator_top, Submodule.map_bot]

/-! ### Conjugation symmetry -/

/-- Conjugation symmetry on the annihilator side: the dual conjugation carries
the `(p,q)`-annihilator to the `(q,p)`-annihilator. -/
theorem map_sigmaDual_dualPieceAux (h : QHodgeStructure n V) (p q : ℤ) :
    (dualPieceAux h (p, q)).map (sigmaDual V) = dualPieceAux h (q, p) := by
  rw [dualPieceAux_pair, dualPieceAux_pair, map_sigmaDual_dualAnnihilator,
    map_sigmaQ_otherPieces]

/-- Conjugation symmetry of the dual pieces:
`σ(H^{p,q}(V^*)) = H^{q,p}(V^*)`. -/
theorem dualPiece_conj_symm (h : QHodgeStructure n V) (p q : ℤ) :
    (dualPiece h (p, q)).map (sigmaQ (Module.Dual ℚ V)) = dualPiece h (q, p) := by
  rw [dualPiece_def, dualPiece_def, map_sigmaQ_map_dualEquiv_symm,
    map_sigmaDual_dualPieceAux]

/-! ### Assembly -/

/-- **The dual Hodge structure.** The dual of a weight-`n` pure rational Hodge
structure on `V` is a weight-`(-n)` pure rational Hodge structure on
`Module.Dual ℚ V`, with `H^{p,q}(V^*) ≅ (H^{-p,-q}(V))^*` (realized as the
annihilator of `⊕_{(a,b) ≠ (-p,-q)} H^{a,b}`, transported through the
base-change bridge `ℂ ⊗ V^* ≃ (ℂ ⊗ V)^*`). -/
noncomputable def QHodgeStructure.dual (h : QHodgeStructure n V) :
    QHodgeStructure (-n) (Module.Dual ℚ V) where
  H := dualPiece h
  supported := dualPiece_supported h
  isInternal := isInternal_dualPiece h
  conj_symm := dualPiece_conj_symm h

end DualPieces

/-! ## Weight cast and internal Hom -/

section Hom

variable {n m : ℤ} {V W : Type*} [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V]
  [AddCommGroup W] [Module ℚ W] [Module.Finite ℚ W]

/-- Transport a pure Hodge structure along an equality of weights. The data is
unchanged; only the `supported` proof is rewritten, so no `Eq.rec` appears in
the fields. -/
def QHodgeStructure.weightCast {n' : ℤ} (h : QHodgeStructure n V) (e : n = n') :
    QHodgeStructure n' V where
  H := h.H
  supported := fun pq hpq => h.supported pq (by rw [e]; exact hpq)
  isInternal := h.isInternal
  conj_symm := h.conj_symm

/-- **Internal Hom of pure Hodge structures.** `Hom(V, W) = V^* ⊗ W` carries a
pure Hodge structure of weight `m - n`, as the weight-cast of
`h.dual.tensor k` (weight `-n + m`). -/
noncomputable def QHodgeStructure.hom (h : QHodgeStructure n V)
    (k : QHodgeStructure m W) :
    QHodgeStructure (m - n) (Module.Dual ℚ V ⊗[ℚ] W) :=
  (h.dual.tensor k).weightCast (by omega)

end Hom

#check @QHodgeStructure.dual
#check @QHodgeStructure.hom

end HodgePilot
