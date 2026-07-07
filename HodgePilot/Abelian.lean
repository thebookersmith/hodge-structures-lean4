import HodgePilot.Rigidity

/-! # The abelian layer: strictness of morphisms

The headline of this file is **strictness**: for a morphism `f` of pure Hodge
structures of weight `n`, the base-changed map `f_ℂ` satisfies

  `f_ℂ(H^{p,q}(V)) = range f_ℂ ⊓ H^{p,q}(W)`.

The route: a morphism of Hodge structures commutes with the `(p,q)`-projections
of the internal decompositions (`HodgeHom.baseChange_proj_comm`, proved from
`maps_pieces` + internality via `DirectSum.IsInternal.sum_coe_proj`); `⊇` then
falls out by projecting a preimage, and `⊆` is the `maps_pieces` hypothesis.

Also here: `σ`-naturality of base-changed ℚ-linear maps
(`sigmaQ_baseChange`), needed by any sub/quotient structure downstream. -/

open scoped TensorProduct

open Module

noncomputable section

namespace HodgePilot

/-! ## σ-naturality of base-changed maps -/

section SigmaNat

variable {V W : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]

/-- Base-changed ℚ-linear maps intertwine the conjugations `σ` (raw
`sigmaQR` form): `σ_W ∘ g_ℂ = g_ℂ ∘ σ_V`. -/
theorem sigmaQR_baseChange (g : V →ₗ[ℚ] W) (x : ℂ ⊗[ℚ] V) :
    sigmaQR W (g.baseChange ℂ x) = g.baseChange ℂ (sigmaQR V x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul c v =>
      rw [LinearMap.baseChange_tmul, sigmaQR_tmul, sigmaQR_tmul,
        LinearMap.baseChange_tmul]

/-- `σ`-naturality in semilinear (`sigmaQ`) form. -/
theorem sigmaQ_baseChange (g : V →ₗ[ℚ] W) (x : ℂ ⊗[ℚ] V) :
    sigmaQ W (g.baseChange ℂ x) = g.baseChange ℂ (sigmaQ V x) :=
  sigmaQR_baseChange g x

end SigmaNat

/-! ## Morphisms commute with the Hodge projections -/

section Strictness

variable {n : ℤ} {V W : Type*}
  [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V]
  [AddCommGroup W] [Module ℚ W] [Module.Finite ℚ W]
  {hV : QHodgeStructure n V} {hW : QHodgeStructure n W}

/-- A morphism of Hodge structures commutes with the `(p,q)`-projections of
the internal decompositions: `π_W^{pq} ∘ f_ℂ = f_ℂ ∘ π_V^{pq}` (stated at the
level of ambient coercions). Decompose `u` by `sum_coe_proj`; `f_ℂ` sends the
`ab`-component into `H^{ab}(W)` by `maps_pieces`, so projecting the image sum
onto `pq` kills every term but the `pq`-th. -/
theorem HodgeHom.baseChange_proj_comm (f : HodgeHom hV hW) (pq : ℤ × ℤ)
    (u : ℂ ⊗[ℚ] V) :
    ((hW.isInternal.proj pq (f.toLinearMap.baseChange ℂ u) : hW.H pq) : ℂ ⊗[ℚ] W)
      = f.toLinearMap.baseChange ℂ
        ((hV.isInternal.proj pq u : hV.H pq) : ℂ ⊗[ℚ] V) := by
  classical
  have hfin : {ab : ℤ × ℤ | hV.H ab ≠ ⊥}.Finite :=
    WellFoundedGT.finite_ne_bot_of_iSupIndep hV.isInternal.submodule_iSupIndep
  have hmem : ∀ ab : ℤ × ℤ,
      f.toLinearMap.baseChange ℂ
        ((hV.isInternal.proj ab u : hV.H ab) : ℂ ⊗[ℚ] V) ∈ hW.H ab :=
    fun ab =>
      f.maps_pieces ab (Submodule.mem_map_of_mem (hV.isInternal.proj ab u).2)
  have hfu : f.toLinearMap.baseChange ℂ u
      = ∑ ab ∈ hfin.toFinset, f.toLinearMap.baseChange ℂ
          ((hV.isInternal.proj ab u : hV.H ab) : ℂ ⊗[ℚ] V) := by
    rw [← map_sum]
    exact congrArg _
      (hV.isInternal.sum_coe_proj u fun ab hab => hfin.mem_toFinset.mpr hab).symm
  by_cases hpq : pq ∈ hfin.toFinset
  · have hproj : hW.isInternal.proj pq (f.toLinearMap.baseChange ℂ u)
        = ⟨f.toLinearMap.baseChange ℂ
            ((hV.isInternal.proj pq u : hV.H pq) : ℂ ⊗[ℚ] V), hmem pq⟩ := by
      rw [hfu, map_sum,
        Finset.sum_eq_single_of_mem pq hpq
          (fun ab _ hne => hW.isInternal.proj_of_mem_ne hne (hmem ab)),
        hW.isInternal.proj_of_mem (hmem pq)]
    rw [hproj]
  · have hbot : hV.H pq = ⊥ := by
      by_contra hne
      exact hpq (hfin.mem_toFinset.mpr hne)
    have hz : ((hV.isInternal.proj pq u : hV.H pq) : ℂ ⊗[ℚ] V) = 0 :=
      (Submodule.eq_bot_iff _).mp hbot _ (hV.isInternal.proj pq u).2
    have hL : hW.isInternal.proj pq (f.toLinearMap.baseChange ℂ u) = 0 := by
      rw [hfu, map_sum]
      exact Finset.sum_eq_zero fun ab hab =>
        hW.isInternal.proj_of_mem_ne (fun h => hpq (by rwa [h] at hab)) (hmem ab)
    rw [hL, hz, map_zero]
    exact ZeroMemClass.coe_zero _

/-- **Strictness of morphisms of Hodge structures.** For a morphism `f` of
pure Hodge structures of weight `n`, the base change `f_ℂ` maps each Hodge
piece onto everything of that bidegree it can reach:
`f_ℂ(H^{p,q}(V)) = range f_ℂ ⊓ H^{p,q}(W)`. In particular a class in the
image that is pure of type `(p,q)` is the image of a pure class. -/
theorem HodgeHom.map_H_eq_range_inf (f : HodgeHom hV hW) (pq : ℤ × ℤ) :
    (hV.H pq).map (f.toLinearMap.baseChange ℂ)
      = LinearMap.range (f.toLinearMap.baseChange ℂ) ⊓ hW.H pq := by
  refine le_antisymm (le_inf LinearMap.map_le_range (f.maps_pieces pq)) ?_
  intro w hw
  obtain ⟨hwr, hwH⟩ := Submodule.mem_inf.mp hw
  obtain ⟨u, rfl⟩ := LinearMap.mem_range.mp hwr
  refine Submodule.mem_map.mpr
    ⟨((hV.isInternal.proj pq u : hV.H pq) : ℂ ⊗[ℚ] V),
      (hV.isInternal.proj pq u).2, ?_⟩
  have h1 := f.baseChange_proj_comm pq u
  rw [hW.isInternal.proj_of_mem hwH] at h1
  exact h1.symm

end Strictness

/-! ## Pulling back an internal decomposition along an injective map

General-purpose (upstream candidate): an internal direct-sum decomposition
pulls back along an injective linear map whose range is invariant under all
the projections. Applied below with `j` the base change of a kernel
inclusion, whose range is `ker f_ℂ`. -/

section ComapInternal

variable {R : Type*} [Ring R] {M M' : Type*}
  [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M']
  {ι : Type*} [DecidableEq ι] {A : ι → Submodule R M}

/-- The pullback of an internal decomposition along an injective map with
projection-invariant range is internal. -/
theorem _root_.DirectSum.IsInternal.comap_of_injective
    (hA : DirectSum.IsInternal A) {j : M' →ₗ[R] M}
    (hj : Function.Injective j) (hfin : {i | A i ≠ ⊥}.Finite)
    (hinv : ∀ (i : ι) (x : M), x ∈ LinearMap.range j →
      ((hA.proj i x : A i) : M) ∈ LinearMap.range j) :
    DirectSum.IsInternal fun i => (A i).comap j := by
  classical
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top ?_ ?_
  · intro i
    rw [Submodule.disjoint_def]
    intro x hxi hxsup
    have hji : j x ∈ A i := Submodule.mem_comap.mp hxi
    have hjsup : j x ∈ ⨆ (k) (_ : k ≠ i), A k := by
      have hle : (⨆ (k) (_ : k ≠ i), (A k).comap j)
          ≤ ((⨆ (k) (_ : k ≠ i), A k)).comap j :=
        iSup₂_le fun k hk =>
          Submodule.comap_mono (le_iSup₂ (f := fun k (_ : k ≠ i) => A k) k hk)
      exact Submodule.mem_comap.mp (hle hxsup)
    have hz : j x = 0 :=
      Submodule.disjoint_def.mp (hA.submodule_iSupIndep i) (j x) hji hjsup
    exact hj (by rw [hz, map_zero])
  · rw [eq_top_iff]
    intro x _
    have hex : ∀ i : ι, ∃ y : M', j y = ((hA.proj i (j x) : A i) : M) := fun i =>
      LinearMap.mem_range.mp (hinv i (j x) (LinearMap.mem_range.mpr ⟨x, rfl⟩))
    choose y hy using hex
    have hsum : j (∑ i ∈ hfin.toFinset, y i) = j x := by
      rw [map_sum]
      calc (∑ i ∈ hfin.toFinset, j (y i))
          = ∑ i ∈ hfin.toFinset, ((hA.proj i (j x) : A i) : M) :=
            Finset.sum_congr rfl fun i _ => hy i
        _ = j x := hA.sum_coe_proj (j x) fun i hi => hfin.mem_toFinset.mpr hi
    have hxeq : x = ∑ i ∈ hfin.toFinset, y i := (hj hsum).symm
    rw [hxeq]
    refine Submodule.sum_mem _ fun i _ => ?_
    refine Submodule.mem_iSup_of_mem i ?_
    rw [Submodule.mem_comap, hy i]
    exact (hA.proj i (j x)).2

end ComapInternal

/-! ## Pushing forward an internal decomposition along a surjective map -/

section MapInternal

variable {R : Type*} [Ring R] {M M'' : Type*}
  [AddCommGroup M] [Module R M] [AddCommGroup M''] [Module R M'']
  {ι : Type*} [DecidableEq ι] {A : ι → Submodule R M}

/-- General-purpose (upstream candidate): the pushforward of an internal
decomposition along a surjective map with projection-invariant kernel is
internal. Applied below with `π` the base change of a cokernel projection,
whose kernel is `range f_ℂ`. -/
theorem _root_.DirectSum.IsInternal.map_of_surjective
    (hA : DirectSum.IsInternal A) {π : M →ₗ[R] M''}
    (hπ : Function.Surjective π)
    (hinv : ∀ (i : ι) (x : M), x ∈ LinearMap.ker π →
      ((hA.proj i x : A i) : M) ∈ LinearMap.ker π) :
    DirectSum.IsInternal fun i => (A i).map π := by
  classical
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top ?_ ?_
  · intro i
    rw [Submodule.disjoint_def]
    intro z hz1 hz2
    obtain ⟨a, ha, rfl⟩ := Submodule.mem_map.mp hz1
    have hz2' : π a ∈ ((⨆ (k) (_ : k ≠ i), A k)).map π := by
      have hle : (⨆ (k) (_ : k ≠ i), (A k).map π)
          ≤ ((⨆ (k) (_ : k ≠ i), A k)).map π :=
        iSup₂_le fun k hk =>
          Submodule.map_mono (le_iSup₂ (f := fun k (_ : k ≠ i) => A k) k hk)
      exact hle hz2
    obtain ⟨b, hb, hba⟩ := Submodule.mem_map.mp hz2'
    have hker : a - b ∈ LinearMap.ker π := by
      rw [LinearMap.mem_ker, map_sub, hba, sub_self]
    have hprojb : hA.proj i b = 0 := by
      have hkerproj : (⨆ (k) (_ : k ≠ i), A k) ≤ LinearMap.ker (hA.proj i) :=
        iSup₂_le fun k hk => fun y hy =>
          LinearMap.mem_ker.mpr (hA.proj_of_mem_ne hk hy)
      exact LinearMap.mem_ker.mp (hkerproj hb)
    have hproja : ((hA.proj i (a - b) : A i) : M) = a := by
      rw [map_sub, hA.proj_of_mem ha, hprojb, sub_zero]
    have hmem : a ∈ LinearMap.ker π := by
      rw [← hproja]
      exact hinv i (a - b) hker
    exact LinearMap.mem_ker.mp hmem
  · calc (⨆ i, (A i).map π)
        = ((⨆ i, A i)).map π := by rw [Submodule.map_iSup]
      _ = (⊤ : Submodule R M).map π := by rw [hA.submodule_iSup_eq_top]
      _ = ⊤ := by
          rw [Submodule.map_top, LinearMap.range_eq_top]
          exact hπ

end MapInternal

/-! ## σ against comap/map of base-changed maps -/

section SigmaMapComap

variable {V' V : Type*} [AddCommGroup V'] [Module ℚ V']
  [AddCommGroup V] [Module ℚ V]

/-- `σ` commutes with pulling back submodules along base-changed ℚ-linear
maps. -/
theorem map_sigmaQ_comap_baseChange (g : V' →ₗ[ℚ] V)
    (A : Submodule ℂ (ℂ ⊗[ℚ] V)) :
    (A.comap (g.baseChange ℂ)).map (sigmaQ V') =
      (A.map (sigmaQ V)).comap (g.baseChange ℂ) := by
  ext x
  constructor
  · intro hx
    obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp hx
    have hyA : g.baseChange ℂ y ∈ A := Submodule.mem_comap.mp hy
    rw [Submodule.mem_comap, ← sigmaQ_baseChange g y]
    exact Submodule.mem_map_of_mem hyA
  · intro hx
    have hgx : g.baseChange ℂ x ∈ A.map (sigmaQ V) := Submodule.mem_comap.mp hx
    obtain ⟨w, hw, hgw⟩ := Submodule.mem_map.mp hgx
    refine Submodule.mem_map.mpr ⟨sigmaQ V' x, ?_, sigmaQ_sigmaQ V' x⟩
    rw [Submodule.mem_comap, ← sigmaQ_baseChange g x, ← hgw, sigmaQ_sigmaQ]
    exact hw

/-- `σ` commutes with pushing forward submodules along base-changed ℚ-linear
maps. -/
theorem map_sigmaQ_map_baseChange (g : V' →ₗ[ℚ] V)
    (A : Submodule ℂ (ℂ ⊗[ℚ] V')) :
    (A.map (g.baseChange ℂ)).map (sigmaQ V) =
      (A.map (sigmaQ V')).map (g.baseChange ℂ) := by
  ext x
  constructor
  · intro hx
    obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp hx
    obtain ⟨a, ha, rfl⟩ := Submodule.mem_map.mp hy
    rw [sigmaQ_baseChange g a]
    exact Submodule.mem_map_of_mem (Submodule.mem_map_of_mem ha)
  · intro hx
    obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp hx
    obtain ⟨a, ha, rfl⟩ := Submodule.mem_map.mp hy
    rw [← sigmaQ_baseChange g a]
    exact Submodule.mem_map_of_mem (Submodule.mem_map_of_mem ha)

end SigmaMapComap

/-! ## Flat base change of kernels, right-exact base change of quotients -/

section Flatness

variable {V W : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]

/-- The base change along `ℂ/ℚ` of a submodule inclusion is injective
(flatness of `ℂ` over `ℚ`). -/
theorem subtype_baseChange_injective (p : Submodule ℚ V) :
    Function.Injective (p.subtype.baseChange ℂ) := by
  rw [LinearMap.baseChange_eq_ltensor]
  exact Module.Flat.lTensor_preserves_injective_linearMap _
    (Submodule.injective_subtype p)

/-- Flat base change of the kernel: `ker (g_ℂ)` is the image of
`ℂ ⊗ ker g` under the base-changed inclusion. -/
theorem ker_baseChange_eq_range (g : V →ₗ[ℚ] W) :
    LinearMap.ker (g.baseChange ℂ)
      = LinearMap.range ((LinearMap.ker g).subtype.baseChange ℂ) := by
  have h : Function.Exact ((LinearMap.ker g).subtype.baseChange ℂ)
      (g.baseChange ℂ) :=
    Module.Flat.lTensor_exact ℂ (LinearMap.exact_subtype_ker_map g)
  exact LinearMap.exact_iff.mp h

/-- Right-exact base change of the quotient: the kernel of the base-changed
projection `W_ℂ → (W ⧸ range g)_ℂ` is `range g_ℂ`. No flatness needed. -/
theorem ker_mkQ_baseChange (g : V →ₗ[ℚ] W) :
    LinearMap.ker ((LinearMap.range g).mkQ.baseChange ℂ)
      = LinearMap.range (g.baseChange ℂ) := by
  have h : Function.Exact (g.baseChange ℂ)
      ((LinearMap.range g).mkQ.baseChange ℂ) :=
    lTensor_exact ℂ (LinearMap.exact_map_mkQ_range g)
      (Submodule.mkQ_surjective _)
  exact LinearMap.exact_iff.mp h

/-- The base change of a quotient projection is surjective. -/
theorem mkQ_baseChange_surjective (p : Submodule ℚ W) :
    Function.Surjective (p.mkQ.baseChange ℂ) := by
  rw [LinearMap.baseChange_eq_ltensor]
  exact LinearMap.lTensor_surjective ℂ (Submodule.mkQ_surjective p)

end Flatness

/-! ## The kernel Hodge structure -/

section Kernel

variable {n : ℤ} {V W : Type*}
  [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V]
  [AddCommGroup W] [Module ℚ W] [Module.Finite ℚ W]
  {hV : QHodgeStructure n V} {hW : QHodgeStructure n W}

/-- `ker f_ℂ` is invariant under the Hodge projections of the source, because
`f` commutes with the projections. -/
theorem HodgeHom.proj_mem_ker_baseChange (f : HodgeHom hV hW) (pq : ℤ × ℤ)
    {x : ℂ ⊗[ℚ] V} (hx : x ∈ LinearMap.ker (f.toLinearMap.baseChange ℂ)) :
    ((hV.isInternal.proj pq x : hV.H pq) : ℂ ⊗[ℚ] V)
      ∈ LinearMap.ker (f.toLinearMap.baseChange ℂ) := by
  rw [LinearMap.mem_ker] at hx ⊢
  rw [← f.baseChange_proj_comm pq x, hx, map_zero]
  exact ZeroMemClass.coe_zero _

/-- **The kernel Hodge structure.** A morphism `f` of weight-`n` Hodge
structures induces a weight-`n` Hodge structure on the ℚ-space `ker f`: the
`(p,q)`-pieces are the pullbacks of `H^{p,q}(V)` along the base change of the
inclusion `ker f ↪ V` (injective with range `ker f_ℂ`, by flatness). -/
noncomputable def HodgeHom.kernel (f : HodgeHom hV hW) :
    QHodgeStructure n ↥(LinearMap.ker f.toLinearMap) where
  H pq := (hV.H pq).comap ((LinearMap.ker f.toLinearMap).subtype.baseChange ℂ)
  supported pq hpq := by
    rw [hV.supported pq hpq, Submodule.comap_bot, LinearMap.ker_eq_bot]
    exact subtype_baseChange_injective _
  isInternal := by
    refine hV.isInternal.comap_of_injective (subtype_baseChange_injective _)
      (WellFoundedGT.finite_ne_bot_of_iSupIndep hV.isInternal.submodule_iSupIndep)
      (fun pq x hx => ?_)
    rw [← ker_baseChange_eq_range f.toLinearMap] at hx ⊢
    exact f.proj_mem_ker_baseChange pq hx
  conj_symm p q := by
    rw [map_sigmaQ_comap_baseChange, hV.conj_symm p q]

@[simp] theorem HodgeHom.kernel_H (f : HodgeHom hV hW) (pq : ℤ × ℤ) :
    f.kernel.H pq
      = (hV.H pq).comap ((LinearMap.ker f.toLinearMap).subtype.baseChange ℂ) :=
  rfl

/-- The inclusion of the kernel is a morphism of Hodge structures. -/
noncomputable def HodgeHom.kernelIncl (f : HodgeHom hV hW) :
    HodgeHom f.kernel hV where
  toLinearMap := (LinearMap.ker f.toLinearMap).subtype
  maps_pieces _ := Submodule.map_comap_le _ _

@[simp] theorem HodgeHom.kernelIncl_toLinearMap (f : HodgeHom hV hW) :
    f.kernelIncl.toLinearMap = (LinearMap.ker f.toLinearMap).subtype := rfl

/-- The composite `ker f ↪ V → W` vanishes. -/
theorem HodgeHom.toLinearMap_comp_kernelIncl (f : HodgeHom hV hW) :
    f.toLinearMap.comp f.kernelIncl.toLinearMap = 0 :=
  LinearMap.ext fun x => LinearMap.mem_ker.mp x.2

end Kernel

/-! ## The cokernel Hodge structure -/

section Cokernel

variable {n : ℤ} {V W : Type*}
  [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V]
  [AddCommGroup W] [Module ℚ W] [Module.Finite ℚ W]
  {hV : QHodgeStructure n V} {hW : QHodgeStructure n W}

/-- `range f_ℂ` is invariant under the Hodge projections of the target,
because `f` commutes with the projections. -/
theorem HodgeHom.proj_mem_range_baseChange (f : HodgeHom hV hW) (pq : ℤ × ℤ)
    {x : ℂ ⊗[ℚ] W} (hx : x ∈ LinearMap.range (f.toLinearMap.baseChange ℂ)) :
    ((hW.isInternal.proj pq x : hW.H pq) : ℂ ⊗[ℚ] W)
      ∈ LinearMap.range (f.toLinearMap.baseChange ℂ) := by
  obtain ⟨u, rfl⟩ := LinearMap.mem_range.mp hx
  rw [f.baseChange_proj_comm pq u]
  exact LinearMap.mem_range.mpr ⟨_, rfl⟩

/-- **The cokernel Hodge structure.** A morphism `f` of weight-`n` Hodge
structures induces a weight-`n` Hodge structure on the ℚ-space
`W ⧸ range f`: the `(p,q)`-pieces are the images of `H^{p,q}(W)` under the
base change of the quotient projection (surjective with kernel `range f_ℂ`,
by right exactness). -/
noncomputable def HodgeHom.cokernel (f : HodgeHom hV hW) :
    QHodgeStructure n (W ⧸ LinearMap.range f.toLinearMap) where
  H pq := (hW.H pq).map ((LinearMap.range f.toLinearMap).mkQ.baseChange ℂ)
  supported pq hpq := by
    rw [hW.supported pq hpq, Submodule.map_bot]
  isInternal := by
    refine hW.isInternal.map_of_surjective (mkQ_baseChange_surjective _)
      (fun pq x hx => ?_)
    rw [ker_mkQ_baseChange f.toLinearMap] at hx ⊢
    exact f.proj_mem_range_baseChange pq hx
  conj_symm p q := by
    rw [map_sigmaQ_map_baseChange, hW.conj_symm p q]

@[simp] theorem HodgeHom.cokernel_H (f : HodgeHom hV hW) (pq : ℤ × ℤ) :
    f.cokernel.H pq
      = (hW.H pq).map ((LinearMap.range f.toLinearMap).mkQ.baseChange ℂ) :=
  rfl

/-- The quotient projection is a morphism of Hodge structures. -/
noncomputable def HodgeHom.cokernelProj (f : HodgeHom hV hW) :
    HodgeHom hW f.cokernel where
  toLinearMap := (LinearMap.range f.toLinearMap).mkQ
  maps_pieces _ := le_rfl

@[simp] theorem HodgeHom.cokernelProj_toLinearMap (f : HodgeHom hV hW) :
    f.cokernelProj.toLinearMap = (LinearMap.range f.toLinearMap).mkQ := rfl

/-- The composite `V → W → W ⧸ range f` vanishes. -/
theorem HodgeHom.cokernelProj_comp_toLinearMap (f : HodgeHom hV hW) :
    f.cokernelProj.toLinearMap.comp f.toLinearMap = 0 :=
  LinearMap.ext fun v => by
    show (LinearMap.range f.toLinearMap).mkQ (f.toLinearMap v) = 0
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact LinearMap.mem_range.mpr ⟨v, rfl⟩

end Cokernel

/-! ## The image and coimage Hodge structures, and their comparison -/

section RangeBaseChange

variable {V W : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]

/-- The range of the base-changed inclusion `range g ↪ W` is `range g_ℂ`. -/
theorem range_subtype_baseChange (g : V →ₗ[ℚ] W) :
    LinearMap.range ((LinearMap.range g).subtype.baseChange ℂ)
      = LinearMap.range (g.baseChange ℂ) := by
  have hsurj : Function.Surjective (g.rangeRestrict.baseChange ℂ) := by
    rw [LinearMap.baseChange_eq_ltensor]
    exact LinearMap.lTensor_surjective ℂ (LinearMap.surjective_rangeRestrict g)
  have hcomp : (LinearMap.range g).subtype.comp g.rangeRestrict = g :=
    LinearMap.ext fun _ => rfl
  calc LinearMap.range ((LinearMap.range g).subtype.baseChange ℂ)
      = LinearMap.range (((LinearMap.range g).subtype.baseChange ℂ).comp
          (g.rangeRestrict.baseChange ℂ)) :=
        (LinearMap.range_comp_of_range_eq_top _
          (LinearMap.range_eq_top.mpr hsurj)).symm
    _ = LinearMap.range (g.baseChange ℂ) := by
        rw [← LinearMap.baseChange_comp, hcomp]

/-- Right-exact base change of an arbitrary quotient: the kernel of the
base-changed projection `W_ℂ → (W ⧸ p)_ℂ` is the base change of `p` (as the
range of the base-changed inclusion). -/
theorem ker_mkQ_baseChange_subtype (p : Submodule ℚ W) :
    LinearMap.ker (p.mkQ.baseChange ℂ)
      = LinearMap.range (p.subtype.baseChange ℂ) := by
  have h : Function.Exact (p.subtype.baseChange ℂ) (p.mkQ.baseChange ℂ) :=
    lTensor_exact ℂ (LinearMap.exact_subtype_mkQ p) (Submodule.mkQ_surjective _)
  exact LinearMap.exact_iff.mp h

end RangeBaseChange

section Image

variable {n : ℤ} {V W : Type*}
  [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V]
  [AddCommGroup W] [Module ℚ W] [Module.Finite ℚ W]
  {hV : QHodgeStructure n V} {hW : QHodgeStructure n W}

/-- **The image Hodge structure**, on the ℚ-space `range f`: pieces are the
pullbacks of `H^{p,q}(W)` along the base change of `range f ↪ W`, whose range
is `range f_ℂ` — projection-invariant by strictness. -/
noncomputable def HodgeHom.image (f : HodgeHom hV hW) :
    QHodgeStructure n ↥(LinearMap.range f.toLinearMap) where
  H pq := (hW.H pq).comap ((LinearMap.range f.toLinearMap).subtype.baseChange ℂ)
  supported pq hpq := by
    rw [hW.supported pq hpq, Submodule.comap_bot, LinearMap.ker_eq_bot]
    exact subtype_baseChange_injective _
  isInternal := by
    refine hW.isInternal.comap_of_injective (subtype_baseChange_injective _)
      (WellFoundedGT.finite_ne_bot_of_iSupIndep hW.isInternal.submodule_iSupIndep)
      (fun pq x hx => ?_)
    rw [range_subtype_baseChange f.toLinearMap] at hx ⊢
    exact f.proj_mem_range_baseChange pq hx
  conj_symm p q := by
    rw [map_sigmaQ_comap_baseChange, hW.conj_symm p q]

@[simp] theorem HodgeHom.image_H (f : HodgeHom hV hW) (pq : ℤ × ℤ) :
    f.image.H pq
      = (hW.H pq).comap ((LinearMap.range f.toLinearMap).subtype.baseChange ℂ) :=
  rfl

/-- The inclusion of the image is a morphism of Hodge structures. -/
noncomputable def HodgeHom.imageIncl (f : HodgeHom hV hW) :
    HodgeHom f.image hW where
  toLinearMap := (LinearMap.range f.toLinearMap).subtype
  maps_pieces _ := Submodule.map_comap_le _ _

@[simp] theorem HodgeHom.imageIncl_toLinearMap (f : HodgeHom hV hW) :
    f.imageIncl.toLinearMap = (LinearMap.range f.toLinearMap).subtype := rfl

/-- **The coimage Hodge structure**, on the ℚ-space `V ⧸ ker f`: pieces are
the images of `H^{p,q}(V)` under the base change of the quotient projection,
whose kernel is `ker f_ℂ` — projection-invariant since `f` commutes with the
projections. -/
noncomputable def HodgeHom.coimage (f : HodgeHom hV hW) :
    QHodgeStructure n (V ⧸ LinearMap.ker f.toLinearMap) where
  H pq := (hV.H pq).map ((LinearMap.ker f.toLinearMap).mkQ.baseChange ℂ)
  supported pq hpq := by
    rw [hV.supported pq hpq, Submodule.map_bot]
  isInternal := by
    refine hV.isInternal.map_of_surjective (mkQ_baseChange_surjective _)
      (fun pq x hx => ?_)
    rw [ker_mkQ_baseChange_subtype, ← ker_baseChange_eq_range f.toLinearMap]
      at hx ⊢
    exact f.proj_mem_ker_baseChange pq hx
  conj_symm p q := by
    rw [map_sigmaQ_map_baseChange, hV.conj_symm p q]

@[simp] theorem HodgeHom.coimage_H (f : HodgeHom hV hW) (pq : ℤ × ℤ) :
    f.coimage.H pq
      = (hV.H pq).map ((LinearMap.ker f.toLinearMap).mkQ.baseChange ℂ) :=
  rfl

/-- The underlying linear map of the coimage–image comparison: descend
`f.rangeRestrict` along the quotient by `ker f`. -/
noncomputable def HodgeHom.coimageToImageLinear (f : HodgeHom hV hW) :
    (V ⧸ LinearMap.ker f.toLinearMap) →ₗ[ℚ] ↥(LinearMap.range f.toLinearMap) :=
  (LinearMap.ker f.toLinearMap).liftQ f.toLinearMap.rangeRestrict
    (le_of_eq (LinearMap.ker_rangeRestrict f.toLinearMap).symm)

theorem HodgeHom.coimageToImageLinear_comp_mkQ (f : HodgeHom hV hW) :
    f.coimageToImageLinear.comp (LinearMap.ker f.toLinearMap).mkQ
      = f.toLinearMap.rangeRestrict :=
  Submodule.liftQ_mkQ _ f.toLinearMap.rangeRestrict
    (le_of_eq (LinearMap.ker_rangeRestrict f.toLinearMap).symm)

theorem HodgeHom.subtype_comp_coimageToImage_comp_mkQ (f : HodgeHom hV hW) :
    (LinearMap.range f.toLinearMap).subtype.comp
        (f.coimageToImageLinear.comp (LinearMap.ker f.toLinearMap).mkQ)
      = f.toLinearMap := by
  rw [f.coimageToImageLinear_comp_mkQ]
  exact LinearMap.ext fun _ => rfl

/-- Pointwise, after base change: including the comparison of a quotient
class computes `f_ℂ`. -/
theorem HodgeHom.subtype_coimageToImage_apply (f : HodgeHom hV hW)
    (u : ℂ ⊗[ℚ] V) :
    ((LinearMap.range f.toLinearMap).subtype.baseChange ℂ)
        ((f.coimageToImageLinear.baseChange ℂ)
          (((LinearMap.ker f.toLinearMap).mkQ.baseChange ℂ) u))
      = f.toLinearMap.baseChange ℂ u := by
  have h : (((LinearMap.range f.toLinearMap).subtype.comp
      (f.coimageToImageLinear.comp
        (LinearMap.ker f.toLinearMap).mkQ)).baseChange ℂ) u
      = f.toLinearMap.baseChange ℂ u := by
    rw [f.subtype_comp_coimageToImage_comp_mkQ]
  rw [LinearMap.baseChange_comp, LinearMap.baseChange_comp] at h
  exact h

/-- **The coimage–image comparison as a morphism of Hodge structures.** -/
noncomputable def HodgeHom.coimageToImage (f : HodgeHom hV hW) :
    HodgeHom f.coimage f.image where
  toLinearMap := f.coimageToImageLinear
  maps_pieces pq := by
    rw [HodgeHom.coimage_H, HodgeHom.image_H]
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hy
    obtain ⟨u, hu, rfl⟩ := Submodule.mem_map.mp hx
    rw [Submodule.mem_comap, f.subtype_coimageToImage_apply u]
    exact f.maps_pieces pq (Submodule.mem_map_of_mem hu)

@[simp] theorem HodgeHom.coimageToImage_toLinearMap (f : HodgeHom hV hW) :
    f.coimageToImage.toLinearMap = f.coimageToImageLinear := rfl

/-- The coimage–image comparison is bijective: the abelian-category axiom
for pure Hodge structures, at the linear level. -/
theorem HodgeHom.coimageToImage_bijective (f : HodgeHom hV hW) :
    Function.Bijective f.coimageToImageLinear := by
  constructor
  · rw [← LinearMap.ker_eq_bot]
    exact Submodule.ker_liftQ_eq_bot _ _ _
      (le_of_eq (LinearMap.ker_rangeRestrict f.toLinearMap))
  · rw [← LinearMap.range_eq_top]
    have h1 : LinearMap.range f.coimageToImageLinear
        = LinearMap.range f.toLinearMap.rangeRestrict :=
      Submodule.range_liftQ _ _ _
    rw [h1, LinearMap.range_rangeRestrict]

end Image

#check @HodgePilot.sigmaQ_baseChange
#check @HodgePilot.HodgeHom.baseChange_proj_comm
#check @HodgePilot.HodgeHom.map_H_eq_range_inf
#check @HodgePilot.HodgeHom.kernel
#check @HodgePilot.HodgeHom.cokernel

end HodgePilot
