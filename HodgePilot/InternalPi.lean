import HodgePilot.Tensor

/-! # Internal direct sums of finitely-supported families

Infrastructure for the graded total category of Hodge structures ("design B":
objects are finitely-supported weight-indexed families, the tensor product is
a convolution). Carrier decision (see `internalpi_design_memo.md`): the total
of a family `N : ι → Type*` is the direct sum `⨁ i, N i` over the FULL index
type, never a `Finset`-indexed product.

Contents, in three layers plus support helpers:

* **Modular-lattice layer**: two-level independence — an independent family
  `C`, refined below each `C i` by an independent family `A i`, yields an
  independent family over the sigma/product index (`iSupIndep_sigma_of_le`,
  `iSupIndep_prod_of_le`). Pure modular-lattice facts; upstream candidates.
* **Fiber-sup reindexing** (complete lattices): `biSup_fiber_snd`,
  `biSup_fiber_fst`, `biSup_fiber_comp` (fibrewise sups compose along
  composed maps) and `biSup_fiber_add` (the fiber of the addition map
  `(i,j) ↦ i+j` over `n`, reparametrized as `⨆ i, B (i, n-i)`) — the
  convolution-tensor companions to `Tensor.lean`'s `biSup_fiber_eq_iSup`.
* **DirectSum carrier layer**: the canonical decomposition of `⨁ i, N i` by
  the ranges of `DirectSum.lof` (`isInternal_range_lof`); transport of
  independence along injective maps (`iSupIndep_map_of_injective`); and the
  main construction `directSumPiece A k = ⨆ i, (A i k).map (lof i)` with
  `mem_directSumPiece_iff`, `isInternal_directSumPiece` (componentwise
  internal decompositions assemble to an internal decomposition of the
  total — the finite-family generalization of `Additive.lean`'s
  `isInternal_prod`, valid for arbitrary index types), and the semilinear
  transport lemma `directSumPiece_map_of_comm` (for conjugation symmetry).
* **Support helpers**: `moduleFinite_directSum` (a direct sum that is
  componentwise finite and subsingleton off a `Finset` is a finite module)
  and `finite_conv_support` (finite supports convolve to finite supports).
-/

open scoped TensorProduct DirectSum

noncomputable section

namespace HodgePilot

/-! ## Two-level independence in modular lattices

If `C` is an independent family in a complete modular lattice and each `C i`
carries an independent family `A i` of elements below `C i`, then the doubly
indexed family `A` is independent. Mathlib has no such composition lemma;
upstream candidates. -/

section ModularSigma

variable {α : Type*} [CompleteLattice α] [IsModularLattice α]

/-- **Two-level independence, sigma form.** An independent family `C`, refined
below each `C i` by an independent family `A i`, gives an independent family
over the sigma type. The proof is pure modular-lattice algebra: the part of
the complement living under `C i₀` is isolated by the modular law. -/
theorem iSupIndep_sigma_of_le {ι : Type*} {κ : ι → Type*} {C : ι → α}
    {A : ∀ i, κ i → α} (hC : iSupIndep C) (hA : ∀ i, iSupIndep (A i))
    (hle : ∀ i k, A i k ≤ C i) :
    iSupIndep fun p : Σ i, κ i => A p.1 p.2 := by
  rintro ⟨i₀, k₀⟩
  rw [disjoint_iff_inf_le]
  have hbound : (⨆ (p : Σ i, κ i) (_ : p ≠ ⟨i₀, k₀⟩), A p.1 p.2) ≤
      (⨆ (k) (_ : k ≠ k₀), A i₀ k) ⊔ ⨆ (i) (_ : i ≠ i₀), C i := by
    refine iSup₂_le ?_
    rintro ⟨i, k⟩ hp
    by_cases hi : i = i₀
    · subst hi
      have hk : k ≠ k₀ := fun h => hp (by rw [h])
      exact le_sup_of_le_left (le_iSup₂ (f := fun k (_ : k ≠ k₀) => A i k) k hk)
    · exact le_sup_of_le_right
        (le_trans (hle i k) (le_iSup₂ (f := fun i (_ : i ≠ i₀) => C i) i hi))
  refine le_trans (inf_le_inf_left _ hbound) ?_
  have hXC : (⨆ (k) (_ : k ≠ k₀), A i₀ k) ≤ C i₀ := iSup₂_le fun k _ => hle i₀ k
  have hYC : (⨆ (i) (_ : i ≠ i₀), C i) ⊓ C i₀ = ⊥ := by
    rw [inf_comm]
    exact disjoint_iff.mp (hC i₀)
  have hkey : ((⨆ (k) (_ : k ≠ k₀), A i₀ k) ⊔ ⨆ (i) (_ : i ≠ i₀), C i) ⊓ C i₀ =
      ⨆ (k) (_ : k ≠ k₀), A i₀ k := by
    rw [sup_inf_assoc_of_le _ hXC, hYC, sup_bot_eq]
  calc A i₀ k₀ ⊓ ((⨆ (k) (_ : k ≠ k₀), A i₀ k) ⊔ ⨆ (i) (_ : i ≠ i₀), C i)
      = A i₀ k₀ ⊓ (((⨆ (k) (_ : k ≠ k₀), A i₀ k) ⊔ ⨆ (i) (_ : i ≠ i₀), C i) ⊓ C i₀) := by
        rw [inf_comm _ (C i₀), ← inf_assoc, inf_of_le_left (hle i₀ k₀)]
    _ = A i₀ k₀ ⊓ ⨆ (k) (_ : k ≠ k₀), A i₀ k := by rw [hkey]
    _ ≤ ⊥ := disjoint_iff_inf_le.mp (hA i₀ k₀)

/-- **Two-level independence, product form.** Same statement as
`iSupIndep_sigma_of_le` with a constant fiber, for a product index — the form
the doubly indexed direct-sum decompositions below consume. -/
theorem iSupIndep_prod_of_le {ι κ : Type*} {C : ι → α} {A : ι → κ → α}
    (hC : iSupIndep C) (hA : ∀ i, iSupIndep (A i)) (hle : ∀ i k, A i k ≤ C i) :
    iSupIndep fun p : ι × κ => A p.1 p.2 := by
  rintro ⟨i₀, k₀⟩
  rw [disjoint_iff_inf_le]
  have hbound : (⨆ (p : ι × κ) (_ : p ≠ (i₀, k₀)), A p.1 p.2) ≤
      (⨆ (k) (_ : k ≠ k₀), A i₀ k) ⊔ ⨆ (i) (_ : i ≠ i₀), C i := by
    refine iSup₂_le ?_
    rintro ⟨i, k⟩ hp
    by_cases hi : i = i₀
    · subst hi
      have hk : k ≠ k₀ := fun h => hp (by rw [h])
      exact le_sup_of_le_left (le_iSup₂ (f := fun k (_ : k ≠ k₀) => A i k) k hk)
    · exact le_sup_of_le_right
        (le_trans (hle i k) (le_iSup₂ (f := fun i (_ : i ≠ i₀) => C i) i hi))
  refine le_trans (inf_le_inf_left _ hbound) ?_
  have hXC : (⨆ (k) (_ : k ≠ k₀), A i₀ k) ≤ C i₀ := iSup₂_le fun k _ => hle i₀ k
  have hYC : (⨆ (i) (_ : i ≠ i₀), C i) ⊓ C i₀ = ⊥ := by
    rw [inf_comm]
    exact disjoint_iff.mp (hC i₀)
  have hkey : ((⨆ (k) (_ : k ≠ k₀), A i₀ k) ⊔ ⨆ (i) (_ : i ≠ i₀), C i) ⊓ C i₀ =
      ⨆ (k) (_ : k ≠ k₀), A i₀ k := by
    rw [sup_inf_assoc_of_le _ hXC, hYC, sup_bot_eq]
  calc A i₀ k₀ ⊓ ((⨆ (k) (_ : k ≠ k₀), A i₀ k) ⊔ ⨆ (i) (_ : i ≠ i₀), C i)
      = A i₀ k₀ ⊓ (((⨆ (k) (_ : k ≠ k₀), A i₀ k) ⊔ ⨆ (i) (_ : i ≠ i₀), C i) ⊓ C i₀) := by
        rw [inf_comm _ (C i₀), ← inf_assoc, inf_of_le_left (hle i₀ k₀)]
    _ = A i₀ k₀ ⊓ ⨆ (k) (_ : k ≠ k₀), A i₀ k := by rw [hkey]
    _ ≤ ⊥ := disjoint_iff_inf_le.mp (hA i₀ k₀)

end ModularSigma

/-! ## Fiber-sup reindexing

Complete-lattice companions to `Tensor.lean`'s `biSup_fiber_eq_iSup`:
evaluating a fibrewise sup over a product index along a projection, composing
two regroupings, and — the convolution-tensor workhorse — parametrizing the
fiber of the addition map `(i, j) ↦ i + j` over `n` by `i ↦ (i, n - i)`. -/

section FiberSups

variable {α : Type*} [CompleteLattice α]

/-- The fiber of `Prod.snd` over `k`, as a sup: `⨆_{p.2 = k} f p = ⨆ i, f (i, k)`. -/
theorem biSup_fiber_snd {ι κ : Type*} (f : ι × κ → α) (k : κ) :
    (⨆ (p : ι × κ) (_ : p.2 = k), f p) = ⨆ i, f (i, k) := by
  refine le_antisymm (iSup₂_le fun p hp => ?_) (iSup_le fun i => ?_)
  · have hB : f p = f (p.1, k) := by rw [← hp]
    rw [hB]
    exact le_iSup (fun i => f (i, k)) p.1
  · exact le_iSup₂ (f := fun p (_ : p.2 = k) => f p) (i, k) rfl

/-- The fiber of `Prod.fst` over `i`, as a sup: `⨆_{p.1 = i} f p = ⨆ k, f (i, k)`. -/
theorem biSup_fiber_fst {ι κ : Type*} (f : ι × κ → α) (i : ι) :
    (⨆ (p : ι × κ) (_ : p.1 = i), f p) = ⨆ k, f (i, k) := by
  refine le_antisymm (iSup₂_le fun p hp => ?_) (iSup_le fun k => ?_)
  · have hB : f p = f (i, p.2) := by rw [← hp]
    rw [hB]
    exact le_iSup (fun k => f (i, k)) p.2
  · exact le_iSup₂ (f := fun p (_ : p.1 = i) => f p) (i, k) rfl

/-- Fibrewise sups compose: regrouping along `g` and then along `h` is
regrouping along `h ∘ g`. This is the piece-level identity behind iterating
`DirectSum.IsInternal.regroup`, needed when reassociating convolution
tensors. -/
theorem biSup_fiber_comp {ι κ μ : Type*} (g : κ → ι) (h : ι → μ) (A : κ → α)
    (m : μ) :
    (⨆ (i) (_ : h i = m), ⨆ (k) (_ : g k = i), A k) =
      ⨆ (k) (_ : h (g k) = m), A k := by
  refine le_antisymm (iSup₂_le fun i hi => iSup₂_le fun k hk => ?_)
    (iSup₂_le fun k hk => ?_)
  · exact le_iSup₂ (f := fun k (_ : h (g k) = m) => A k) k (by rw [hk, hi])
  · refine le_trans ?_
      (le_iSup₂ (f := fun i (_ : h i = m) => ⨆ (k) (_ : g k = i), A k) (g k) hk)
    exact le_iSup₂ (f := fun k' (_ : g k' = g k) => A k') k rfl

/-- **The convolution fiber.** Over an additive group of indices, the fiber of
the addition map `(i, j) ↦ i + j` over `n` is parametrized by the first
coordinate: `⨆_{p.1 + p.2 = n} B p = ⨆ i, B (i, n - i)`. -/
theorem biSup_fiber_add {γ : Type*} [AddCommGroup γ] (B : γ × γ → α) (n : γ) :
    (⨆ (p : γ × γ) (_ : p.1 + p.2 = n), B p) = ⨆ i, B (i, n - i) := by
  refine le_antisymm (iSup₂_le fun p hp => ?_) (iSup_le fun i => ?_)
  · have hj : p.2 = n - p.1 := by rw [← hp]; abel
    have hB : B p = B (p.1, n - p.1) := by rw [← hj]
    rw [hB]
    exact le_iSup (fun i => B (i, n - i)) p.1
  · exact le_iSup₂ (f := fun p (_ : p.1 + p.2 = n) => B p) (i, n - i)
      (by show i + (n - i) = n; abel)

end FiberSups

/-! ## The canonical decomposition of a direct sum

The ranges of the canonical inclusions `DirectSum.lof R ι N i` form an
internal direct-sum decomposition of `⨁ i, N i`. Mathlib lacks this statement
(it has only the subtype-valued tautology); upstream candidates. -/

section RangeLof

variable {R : Type*} [Ring R] {ι : Type*} [DecidableEq ι] {N : ι → Type*}
  [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)]

theorem lof_injective (i : ι) :
    Function.Injective ⇑(DirectSum.lof R ι N i) := fun a b h => by
  simpa only [DirectSum.lof_apply] using congrArg (fun y : ⨁ i, N i => y i) h

theorem iSupIndep_range_lof :
    iSupIndep fun i => LinearMap.range (DirectSum.lof R ι N i) := by
  intro i₀
  have hle : (⨆ (j) (_ : j ≠ i₀), LinearMap.range (DirectSum.lof R ι N j)) ≤
      LinearMap.ker (DirectSum.component R ι N i₀) := by
    refine iSup₂_le fun j hj => ?_
    rintro - ⟨v, rfl⟩
    rw [LinearMap.mem_ker, DirectSum.component.of, dif_neg hj]
  refine Disjoint.mono_right hle ?_
  rw [disjoint_iff, eq_bot_iff]
  intro x hx
  obtain ⟨⟨v, rfl⟩, hker⟩ := Submodule.mem_inf.mp hx
  rw [LinearMap.mem_ker, DirectSum.component.lof_self] at hker
  rw [Submodule.mem_bot, hker, map_zero]

theorem iSup_range_lof_eq_top :
    (⨆ i, LinearMap.range (DirectSum.lof R ι N i)) = ⊤ := by
  classical
  rw [eq_top_iff]
  intro x _
  rw [← DirectSum.sum_support_of x]
  exact Submodule.sum_mem _ fun i _ =>
    (le_iSup (fun i => LinearMap.range (DirectSum.lof R ι N i)) i) ⟨x i, rfl⟩

/-- The ranges of the canonical inclusions form an internal direct-sum
decomposition of `⨁ i, N i`. -/
theorem isInternal_range_lof :
    DirectSum.IsInternal fun i => LinearMap.range (DirectSum.lof R ι N i) :=
  DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    iSupIndep_range_lof iSup_range_lof_eq_top

end RangeLof

/-! ## Independence transports along injective maps -/

section MapInjective

variable {R : Type*} [Ring R] {M M' : Type*} [AddCommGroup M] [Module R M]
  [AddCommGroup M'] [Module R M'] {κ : Type*}

/-- The image of an independent family of submodules under an injective linear
map is independent. (Mathlib has the order-isomorphism version for
equivalences only; upstream candidate.) -/
theorem iSupIndep_map_of_injective {A : κ → Submodule R M} (hA : iSupIndep A)
    {f : M →ₗ[R] M'} (hf : Function.Injective f) :
    iSupIndep fun k => (A k).map f := by
  intro k
  have hle : (⨆ (j) (_ : j ≠ k), (A j).map f) ≤ (⨆ (j) (_ : j ≠ k), A j).map f :=
    iSup₂_le fun j hj =>
      Submodule.map_mono (le_iSup₂ (f := fun j (_ : j ≠ k) => A j) j hj)
  refine Disjoint.mono_right hle ?_
  rw [disjoint_iff, ← Submodule.map_inf f hf, disjoint_iff.mp (hA k),
    Submodule.map_bot]

end MapInjective

/-! ## Internal decompositions of a direct sum, componentwise

The main construction: a `κ`-indexed family of internal decompositions, one on
each component `N i`, assembles to an internal decomposition of `⨁ i, N i`
with pieces `directSumPiece A k = ⨆ i, (A i k).map (lof i)`. No finiteness or
support hypothesis is needed anywhere in this section — the index type `ι` is
arbitrary. This is the finite-family generalization of `Additive.lean`'s
`iSupIndep_prod`/`iSup_prod_eq_top`/`isInternal_prod` in the carrier form the
graded design B uses. -/

section DirectSumPiece

variable {R : Type*} [Ring R] {ι : Type*} [DecidableEq ι] {N : ι → Type*}
  [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)] {κ : Type*}

/-- The `k`-th piece of the componentwise decomposition of `⨁ i, N i`: the
span of the images of the `k`-th pieces of all components. -/
def directSumPiece (A : ∀ i, κ → Submodule R (N i)) (k : κ) :
    Submodule R (⨁ i, N i) :=
  ⨆ i, (A i k).map (DirectSum.lof R ι N i)

theorem directSumPiece_def (A : ∀ i, κ → Submodule R (N i)) (k : κ) :
    directSumPiece A k = ⨆ i, (A i k).map (DirectSum.lof R ι N i) :=
  rfl

/-- Membership in `directSumPiece` is componentwise: `x` lies in the `k`-th
total piece iff every component `x i` lies in the `k`-th piece of `N i`. -/
theorem mem_directSumPiece_iff {A : ∀ i, κ → Submodule R (N i)} {k : κ}
    {x : ⨁ i, N i} :
    x ∈ directSumPiece A k ↔ ∀ i, x i ∈ A i k := by
  constructor
  · intro hx
    have hle : directSumPiece A k ≤
        ⨅ i, (A i k).comap (DirectSum.component R ι N i) := by
      refine iSup_le fun i => ?_
      rintro - ⟨v, hv, rfl⟩
      rw [Submodule.mem_iInf _]
      intro j
      rw [Submodule.mem_comap, DirectSum.component.of]
      by_cases hij : i = j
      · subst hij
        rw [dif_pos rfl]
        exact hv
      · rw [dif_neg hij]
        exact (A j k).zero_mem
    intro i
    exact (Submodule.mem_iInf _).mp (hle hx) i
  · intro hx
    classical
    rw [← DirectSum.sum_support_of x]
    exact Submodule.sum_mem _ fun i _ =>
      (le_iSup (fun i => (A i k).map (DirectSum.lof R ι N i)) i)
        (Submodule.mem_map_of_mem (hx i))

/-- On a direct sum, the sup of images equals the inf of preimages: a
`DFinsupp` speciality (finite support turns the pointwise condition into a
finite sum of generators). Upstream candidate. -/
theorem directSumPiece_eq_iInf_comap (A : ∀ i, κ → Submodule R (N i)) (k : κ) :
    directSumPiece A k = ⨅ i, (A i k).comap (DirectSum.component R ι N i) := by
  ext x
  rw [mem_directSumPiece_iff, Submodule.mem_iInf _]
  exact Iff.rfl

/-- Congruence in the piece family: componentwise equal families (at the given
index) give equal total pieces. Rewrites the output of
`map_sigma_directSumPiece` along the componentwise `conj_symm`s. -/
theorem directSumPiece_congr {A B : ∀ i, κ → Submodule R (N i)} {k k' : κ}
    (h : ∀ i, A i k = B i k') : directSumPiece A k = directSumPiece B k' :=
  iSup_congr fun i => by rw [h i]

/-- A total piece with all components trivial is trivial (the support lemma
for graded constructions built on `directSumPiece`). -/
theorem directSumPiece_eq_bot {A : ∀ i, κ → Submodule R (N i)} {k : κ}
    (h : ∀ i, A i k = ⊥) : directSumPiece A k = ⊥ := by
  rw [directSumPiece_def]
  refine iSup_eq_bot.mpr fun i => ?_
  rw [h i, Submodule.map_bot]

/-- The doubly indexed family of images `(i, k) ↦ (A i k).map (lof i)` is
independent — the two-level independence lemma applied with the ranges of the
canonical inclusions as the coarse family. -/
theorem iSupIndep_map_lof_prod (A : ∀ i, κ → Submodule R (N i))
    (hA : ∀ i, iSupIndep (A i)) :
    iSupIndep fun p : ι × κ => (A p.1 p.2).map (DirectSum.lof R ι N p.1) :=
  iSupIndep_prod_of_le iSupIndep_range_lof
    (fun i => iSupIndep_map_of_injective (hA i) (lof_injective i))
    (fun _ _ => LinearMap.map_le_range)

/-- Componentwise independent families assemble to an independent family of
total pieces. -/
theorem iSupIndep_directSumPiece {A : ∀ i, κ → Submodule R (N i)}
    (hA : ∀ i, iSupIndep (A i)) :
    iSupIndep (directSumPiece A) := by
  have hfib := iSupIndep_biSup_fiber (iSupIndep_map_lof_prod A hA) Prod.snd
  have hfun : (fun k : κ => ⨆ (p : ι × κ) (_ : p.2 = k),
      (A p.1 p.2).map (DirectSum.lof R ι N p.1)) = directSumPiece A := by
    funext k
    rw [directSumPiece_def]
    exact biSup_fiber_snd
      (fun p : ι × κ => (A p.1 p.2).map (DirectSum.lof R ι N p.1)) k
  rwa [hfun] at hfib

/-- Componentwise spanning families assemble to a spanning family of total
pieces. -/
theorem iSup_directSumPiece_eq_top {A : ∀ i, κ → Submodule R (N i)}
    (hA : ∀ i, (⨆ k, A i k) = ⊤) :
    (⨆ k, directSumPiece A k) = ⊤ := by
  calc (⨆ k, directSumPiece A k)
      = ⨆ i, ⨆ k, (A i k).map (DirectSum.lof R ι N i) := by
        simp_rw [directSumPiece_def]
        exact iSup_comm
    _ = ⨆ i, LinearMap.range (DirectSum.lof R ι N i) :=
        iSup_congr fun i => by
          rw [← Submodule.map_iSup, hA i, Submodule.map_top]
    _ = ⊤ := iSup_range_lof_eq_top

/-- **Internality of componentwise decompositions.** Internal direct-sum
decompositions of each `N i`, indexed by a common type `κ`, assemble to an
internal decomposition of `⨁ i, N i` whose pieces are the
`directSumPiece`s. The index type `ι` is arbitrary — this is the
finite-family/finitely-supported generalization of `isInternal_prod`. -/
theorem isInternal_directSumPiece [DecidableEq κ]
    {A : ∀ i, κ → Submodule R (N i)} (hA : ∀ i, DirectSum.IsInternal (A i)) :
    DirectSum.IsInternal (directSumPiece A) :=
  DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (iSupIndep_directSumPiece fun i => (hA i).submodule_iSupIndep)
    (iSup_directSumPiece_eq_top fun i => (hA i).submodule_iSup_eq_top)

/-- Transport of `directSumPiece` along a diagonal (semilinear) map: if `g` on
the direct sums restricts to `gi` on each component (through the canonical
inclusions), then `g` carries the total piece of `A` to the total piece of the
componentwise images. Semilinear so that it applies to conjugation `σ`. -/
theorem directSumPiece_map_of_comm {R' : Type*} [Ring R'] {N' : ι → Type*}
    [∀ i, AddCommGroup (N' i)] [∀ i, Module R' (N' i)]
    {τ : R →+* R'} [RingHomSurjective τ]
    (g : (⨁ i, N i) →ₛₗ[τ] ⨁ i, N' i) (gi : ∀ i, N i →ₛₗ[τ] N' i)
    (hcomm : ∀ i x, g (DirectSum.lof R ι N i x) = DirectSum.lof R' ι N' i (gi i x))
    (A : ∀ i, κ → Submodule R (N i)) (k : κ) :
    (directSumPiece A k).map g =
      directSumPiece (fun i k => (A i k).map (gi i)) k := by
  rw [directSumPiece_def, directSumPiece_def, Submodule.map_iSup]
  refine iSup_congr fun i => ?_
  ext y
  constructor
  · rintro ⟨-, ⟨v, hv, rfl⟩, rfl⟩
    exact ⟨gi i v, Submodule.mem_map_of_mem hv, (hcomm i v).symm⟩
  · rintro ⟨-, ⟨v, hv, rfl⟩, rfl⟩
    exact ⟨DirectSum.lof R ι N i v, Submodule.mem_map_of_mem hv, hcomm i v⟩

end DirectSumPiece

/-! ## The convolution regroup

A doubly indexed internal decomposition regrouped along the addition map, with
the fiber over `n` parametrized as `i ↦ (i, n - i)` — the exact shape of the
weight decomposition of a convolution tensor product. -/

section Convolution

variable {R : Type*} [Ring R] {M : Type*} [AddCommGroup M] [Module R M]

/-- **Convolution regroup.** An internal decomposition indexed by pairs
`(i, j)` of an additive group regroups along `i + j = n` to an internal
decomposition indexed by `n`, with pieces `⨆ i, B (i, n - i)`. This is
`DirectSum.IsInternal.regroup` along `(i, j) ↦ i + j` composed with the fiber
parametrization `biSup_fiber_add`. -/
theorem isInternal_biSup_fiber_add {γ : Type*} [AddCommGroup γ] [DecidableEq γ]
    {B : γ × γ → Submodule R M} (hB : DirectSum.IsInternal B) :
    DirectSum.IsInternal fun n : γ => ⨆ i, B (i, n - i) := by
  have h := hB.regroup fun p : γ × γ => p.1 + p.2
  have hfun : (fun n : γ => ⨆ (p : γ × γ) (_ : p.1 + p.2 = n), B p) =
      fun n : γ => ⨆ i, B (i, n - i) := funext fun n => biSup_fiber_add B n
  rwa [hfun] at h

end Convolution

/-! ## Finiteness and support helpers

The finiteness side of the carrier decision: internality never needed the
support to be finite, but `Module.Finite` (required by `QHodgeStructure`)
does. -/

section FiniteSupport

variable {R : Type*} [Ring R] {ι : Type*} [DecidableEq ι] {N : ι → Type*}
  [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)]

/-- A direct sum of finite modules that are subsingleton off a `Finset` is a
finite module. (Mathlib has `Module.Finite` for `Π` over a `Finite` index
only; upstream candidate.) -/
theorem moduleFinite_directSum (S : Finset ι)
    (hS : ∀ i, i ∉ S → Subsingleton (N i)) [∀ i, Module.Finite R (N i)] :
    Module.Finite R (⨁ i, N i) := by
  classical
  haveI : Module.Finite R (∀ i : S, N i.val) := inferInstance
  haveI : Module.Finite R (⨁ i : S, N i.val) :=
    Module.Finite.equiv
      (DirectSum.linearEquivFunOnFintype R S (fun i : S => N i.val)).symm
  refine Module.Finite.of_surjective
    (DirectSum.toModule R S (⨁ i, N i) fun i => DirectSum.lof R ι N i.val) ?_
  rw [← LinearMap.range_eq_top, eq_top_iff]
  intro x _
  rw [← DirectSum.sum_support_of x]
  refine Submodule.sum_mem _ fun i hi => ?_
  have hiS : i ∈ S := by
    by_contra hiS
    haveI := hS i hiS
    exact (DFinsupp.mem_support_iff.mp hi) (Subsingleton.elim _ _)
  exact ⟨DirectSum.lof R S (fun j : S => N j.val) ⟨i, hiS⟩ (x i),
    DirectSum.toModule_lof R _ _⟩

/-- `Set.Finite` form of `moduleFinite_directSum`, matching the design-B
`finite_support` field (a `Set.Finite` of non-subsingleton indices). -/
theorem moduleFinite_directSum_of_finite
    (hS : {i | ¬ Subsingleton (N i)}.Finite) [∀ i, Module.Finite R (N i)] :
    Module.Finite R (⨁ i, N i) := by
  classical
  refine moduleFinite_directSum hS.toFinset fun i hi => ?_
  by_contra h
  exact hi (hS.mem_toFinset.mpr h)

end FiniteSupport

section ConvSupport

/-- **Support of a convolution.** If two subsets of an additive group are
finite, so is the set of `n` admitting a splitting `n = i + (n - i)` with
`i` in the first and `n - i` in the second — the support estimate for the
convolution tensor product (the set is contained in the Minkowski sum). -/
theorem finite_conv_support {γ : Type*} [AddCommGroup γ] {SV SW : Set γ}
    (hV : SV.Finite) (hW : SW.Finite) :
    {n : γ | ∃ i, i ∈ SV ∧ n - i ∈ SW}.Finite := by
  refine (hV.add hW).subset ?_
  rintro n ⟨i, hi, hni⟩
  exact Set.mem_add.mpr ⟨i, hi, n - i, hni, by abel⟩

/-- Componentwise-subsingleton bookkeeping for direct sums: nothing to prove,
Mathlib's `DirectSum.unique` instance already gives
`Subsingleton (⨁ i, N i)` from `∀ i, Subsingleton (N i)`; this restates it in
the form design B consumes. -/
theorem subsingleton_directSum {ι : Type*} (N : ι → Type*)
    [∀ i, AddCommMonoid (N i)] [∀ i, Subsingleton (N i)] :
    Subsingleton (⨁ i, N i) :=
  inferInstance

/-- Componentwise-subsingleton bookkeeping for the convolution carrier: if the
two families `P`, `Q` are subsingleton off finite sets, then off a finite set
of `n` the whole convolution carrier `⨁ i, P i ⊗ Q (n - i)` is subsingleton.
This is the `Set.Finite` input that `moduleFinite_directSum` and the design-B
support field consume. -/
theorem finite_not_subsingleton_conv {γ : Type*} [AddCommGroup γ]
    {S : Type*} [CommRing S] (P Q : γ → Type*)
    [∀ i, AddCommGroup (P i)] [∀ i, Module S (P i)]
    [∀ j, AddCommGroup (Q j)] [∀ j, Module S (Q j)]
    (hP : {i | ¬ Subsingleton (P i)}.Finite)
    (hQ : {j | ¬ Subsingleton (Q j)}.Finite) :
    {n : γ | ¬ Subsingleton (⨁ i, (P i ⊗[S] Q (n - i)))}.Finite := by
  refine (finite_conv_support hP hQ).subset ?_
  intro n hn
  by_contra hcon
  refine hn ?_
  have hall : ∀ i, Subsingleton (P i ⊗[S] Q (n - i)) := by
    intro i
    rcases not_and_or.mp fun h : (¬ Subsingleton (P i)) ∧ ¬ Subsingleton (Q (n - i)) =>
        hcon ⟨i, h.1, h.2⟩ with h | h
    · haveI : Subsingleton (P i) := not_not.mp h
      infer_instance
    · haveI : Subsingleton (Q (n - i)) := not_not.mp h
      infer_instance
  exact inferInstance

end ConvSupport

/-! ## Base change of a direct sum, and conjugation

The finite-family analogues of `Additive.lean`'s `prodBaseChange` section:
the ℂ-linear base-change distributor (Mathlib's `TensorProduct.directSumRight`
at the algebra instance — no hand-rolled equivalence needed), its action on
generators, its compatibility with conjugation `σ`, and the resulting
transport of `directSumPiece`s under `σ` — the `conj_symm` engine for the
design-B convolution tensor. -/

section DirectSumBaseChange

variable {ι : Type*} [DecidableEq ι] (M : ι → Type*)
  [∀ i, AddCommGroup (M i)] [∀ i, Module ℚ (M i)]

/-- The base-change equivalence for a direct sum:
`ℂ ⊗[ℚ] (⨁ i, M i) ≃ₗ[ℂ] ⨁ i, ℂ ⊗[ℚ] M i` — Mathlib's
`TensorProduct.directSumRight` already carries the `ℂ`-linear (algebra)
structure. -/
def directSumBaseChange : (ℂ ⊗[ℚ] ⨁ i, M i) ≃ₗ[ℂ] ⨁ i, ℂ ⊗[ℚ] M i :=
  TensorProduct.directSumRight ℚ ℂ ℂ M

@[simp] theorem directSumBaseChange_tmul_lof (c : ℂ) (i : ι) (m : M i) :
    directSumBaseChange M (c ⊗ₜ[ℚ] DirectSum.lof ℚ ι M i m) =
      DirectSum.lof ℂ ι (fun i => ℂ ⊗[ℚ] M i) i (c ⊗ₜ[ℚ] m) :=
  TensorProduct.directSumRight_tmul_lof ℚ ℂ c i m

@[simp] theorem directSumBaseChange_symm_lof_tmul (c : ℂ) (i : ι) (m : M i) :
    (directSumBaseChange M).symm
        (DirectSum.lof ℂ ι (fun i => ℂ ⊗[ℚ] M i) i (c ⊗ₜ[ℚ] m)) =
      c ⊗ₜ[ℚ] DirectSum.lof ℚ ι M i m :=
  TensorProduct.directSumRight_symm_lof_tmul ℚ ℂ c i m

/-- Componentwise evaluation of the base-change equivalence on an elementary
tensor. -/
theorem directSumBaseChange_tmul_apply (c : ℂ) (v : ⨁ i, M i) (i : ι) :
    directSumBaseChange M (c ⊗ₜ[ℚ] v) i = c ⊗ₜ[ℚ] v i :=
  TensorProduct.directSumRight_tmul ℚ ℂ c v i

/-- The componentwise conjugation on `⨁ i, ℂ ⊗[ℚ] M i`, as a `ℚ`-linear map
(each `sigmaQR (M i)` is `ℚ`-linear at bottom — the same design insight as in
`Tensor.lean`, so no semilinear `DFinsupp` API is needed). -/
def sigmaDiag : (⨁ i, ℂ ⊗[ℚ] M i) →ₗ[ℚ] ⨁ i, ℂ ⊗[ℚ] M i :=
  DFinsupp.mapRange.linearMap fun i => sigmaQR (M i)

theorem sigmaDiag_lof (i : ι) (z : ℂ ⊗[ℚ] M i) :
    sigmaDiag M (DirectSum.lof ℂ ι (fun i => ℂ ⊗[ℚ] M i) i z) =
      DirectSum.lof ℂ ι (fun i => ℂ ⊗[ℚ] M i) i (sigmaQR (M i) z) := by
  show DFinsupp.mapRange.linearMap (fun i => sigmaQR (M i)) (DFinsupp.single i z) =
    DFinsupp.single i (sigmaQR (M i) z)
  simp only [DFinsupp.mapRange.linearMap_apply, DFinsupp.mapRange_single]

omit [DecidableEq ι] in
theorem sigmaDiag_apply (y : ⨁ i, ℂ ⊗[ℚ] M i) (i : ι) :
    sigmaDiag M y i = sigmaQR (M i) (y i) := by
  show DFinsupp.mapRange.linearMap (fun i => sigmaQR (M i)) y i = sigmaQR (M i) (y i)
  rw [DFinsupp.mapRange.linearMap_apply, DFinsupp.mapRange_apply]

omit [DecidableEq ι] in
theorem sigmaDiag_sigmaDiag (y : ⨁ i, ℂ ⊗[ℚ] M i) :
    sigmaDiag M (sigmaDiag M y) = y := by
  refine DirectSum.ext_component ℚ fun i => ?_
  show sigmaDiag M (sigmaDiag M y) i = y i
  rw [sigmaDiag_apply, sigmaDiag_apply, sigmaQR_involutive]

/-- Naturality of conjugation with respect to the direct-sum base-change
equivalence: `σ` on `ℂ ⊗[ℚ] (⨁ i, M i)` corresponds to the componentwise `σ`
on `⨁ i, ℂ ⊗[ℚ] M i`. Same double-induction pattern as
`sigmaQR_tensorEquiv` and `prodBaseChange_sigmaQR`. -/
theorem directSumBaseChange_sigmaQR (x : ℂ ⊗[ℚ] ⨁ i, M i) :
    directSumBaseChange M (sigmaQR (⨁ i, M i) x) =
      sigmaDiag M (directSumBaseChange M x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul c v =>
      induction v using DirectSum.induction_on with
      | zero => rw [TensorProduct.tmul_zero, map_zero, map_zero, map_zero]
      | of j m =>
          rw [sigmaQR_tmul, ← DirectSum.lof_eq_of ℚ, directSumBaseChange_tmul_lof,
            directSumBaseChange_tmul_lof, sigmaDiag_lof, sigmaQR_tmul]
      | add v w hv hw =>
          rw [TensorProduct.tmul_add, map_add, map_add, map_add, map_add, hv, hw]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]

/-- The `symm` form of `directSumBaseChange_sigmaQR`. -/
theorem sigmaQR_directSumBaseChange_symm (y : ⨁ i, ℂ ⊗[ℚ] M i) :
    sigmaQR (⨁ i, M i) ((directSumBaseChange M).symm y) =
      (directSumBaseChange M).symm (sigmaDiag M y) := by
  apply (directSumBaseChange M).injective
  rw [directSumBaseChange_sigmaQR, LinearEquiv.apply_symm_apply,
    LinearEquiv.apply_symm_apply]

/-- The componentwise conjugation maps a total piece into the total piece of
the componentwise conjugates. -/
theorem sigmaDiag_mem_directSumPiece {κ : Type*}
    {A : ∀ i, κ → Submodule ℂ (ℂ ⊗[ℚ] M i)} {k : κ} {y : ⨁ i, ℂ ⊗[ℚ] M i}
    (hy : y ∈ directSumPiece A k) :
    sigmaDiag M y ∈ directSumPiece (fun i k => (A i k).map (sigmaQ (M i))) k := by
  rw [mem_directSumPiece_iff] at hy ⊢
  intro i
  rw [sigmaDiag_apply]
  exact ⟨y i, hy i, rfl⟩

/-- Conjugation carries the pullback of a `directSumPiece` along the
base-change equivalence to the pullback of the componentwise conjugates: the
`conj_symm` engine for direct-sum carriers, the finite-family analogue of
`Additive.lean`'s `map_sigma_prodPiece`. -/
theorem map_sigma_directSumPiece {κ : Type*}
    (A : ∀ i, κ → Submodule ℂ (ℂ ⊗[ℚ] M i)) (k : κ) :
    ((directSumPiece A k).map (directSumBaseChange M).symm.toLinearMap).map
        (sigmaQ (⨁ i, M i)) =
      (directSumPiece (fun i k => (A i k).map (sigmaQ (M i))) k).map
        (directSumBaseChange M).symm.toLinearMap := by
  ext x
  constructor
  · rintro ⟨-, ⟨s, hs, rfl⟩, rfl⟩
    exact ⟨sigmaDiag M s, sigmaDiag_mem_directSumPiece M hs,
      (sigmaQR_directSumBaseChange_symm M s).symm⟩
  · rintro ⟨t, ht, rfl⟩
    refine ⟨(directSumBaseChange M).symm (sigmaDiag M t),
      ⟨sigmaDiag M t, ?_, rfl⟩, ?_⟩
    · have ht' : t ∈ directSumPiece (fun i k => (A i k).map (sigmaQ (M i))) k := ht
      rw [mem_directSumPiece_iff] at ht'
      show sigmaDiag M t ∈ directSumPiece A k
      rw [mem_directSumPiece_iff]
      intro i
      rw [sigmaDiag_apply]
      obtain ⟨w, hw, hww⟩ := ht' i
      rw [← hww, sigmaQ_apply, sigmaQR_involutive]
      exact hw
    · rw [sigmaQ_apply, sigmaQR_directSumBaseChange_symm, sigmaDiag_sigmaDiag]
      rfl

end DirectSumBaseChange

end HodgePilot
