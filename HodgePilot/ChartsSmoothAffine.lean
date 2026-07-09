import HodgePilot.ChartsStandardSmooth
import HodgePilot.AnalyticGlue
import Mathlib.RingTheory.RingHom.StandardSmooth
import Mathlib.RingTheory.RingHom.Locally
import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-!
# The manifold flag for smooth affine ℂ-schemes

`HodgePilot.ChartsStandardSmooth` puts a ℂ-analytic (`ω`) manifold structure on
the ℂ-points of a ℂ-algebra with one *global* submersive (standard smooth)
presentation.  This file extends the flag to the smooth affine case in general:
the coordinate ring `S` is only required to admit a family of elements
generating the unit ideal whose localizations are standard smooth of relative
dimension `d` over ℂ — which, by Mathlib's characterization of smoothness
(`AlgebraicGeometry.SmoothOfRelativeDimension` has the ring-hom property
`RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension d)`), covers
every smooth affine ℂ-scheme of pure relative dimension `d`.

The charts are transported from the localizations: for a patch `r : S` with a
submersive presentation of `Localization.Away r` and a ℂ-point `φ₀` with
`φ₀ r ≠ 0`, the ℂ-points of the localization sit inside `CPoints S` as the open
subspace `{ψ | ψ r ≠ 0}` (`HodgePilot.AnalyticGlue.awayHomeomorph`, localization
compatibility), and the slice chart of the presentation through the lifted point
becomes a chart of `CPoints S` at `φ₀`.

* `Patch`, `patchChart` — a standard-smooth localization patch of relative
  dimension `d`, and the associated chart `OpenPartialHomeomorph
  (CPoints S) (Fin d → ℂ)` through a ℂ-point not vanishing at the patch element.
* `analyticAt_finChart_symm_apply`, `analyticAt_patchChart_symm_apply` — the
  transition engine: evaluation of the inverse chart at any element of the
  coordinate ring is ℂ-analytic on the chart target.
* `analyticAt_patchChart_trans` — **cross-patch transition analyticity**: the
  composite of any patch chart with the inverse of any other is ℂ-analytic on
  its domain.  The two patches may come from different localizations and
  different presentations; the transition is, coordinatewise, an evaluation of
  the first chart's inverse divided by a power of the second patch element
  (which does not vanish on the overlap), so analyticity follows from the
  engine and `AnalyticAt.inv`.
* `chartedSpaceSmoothAffine : ChartedSpace (Fin d → ℂ) (CPoints S)` — the atlas
  of all patch charts, with preferred charts selected by a `PatchAssignment`.
* `isManifold_smoothAffine` — **the manifold flag, smooth affine case**: with
  respect to this atlas, `IsManifold 𝓘(ℂ, Fin d → ℂ) ω (CPoints S)`.
* `exists_mem_ne_zero`, `exists_cover_of_locally`, `patchAssignmentOfLocally` —
  cover extraction: a family generating the unit ideal cannot vanish
  simultaneously at a ℂ-point, so `RingHom.Locally
  (RingHom.IsStandardSmoothOfRelativeDimension d) (algebraMap ℂ S)` yields a
  patch through every ℂ-point.
* `locally_of_smoothOfRelativeDimension`, `chartedSpaceSmoothAffineScheme`,
  `isManifold_smoothAffineScheme`,
  `exists_chartedSpace_isManifold_of_smoothOfRelativeDimension` — the scheme
  headline: **for a smooth affine ℂ-scheme of pure relative dimension `d`
  (`AlgebraicGeometry.SmoothOfRelativeDimension d` for the structure morphism
  `Spec S ⟶ Spec ℂ`), the analytic space of its ℂ-points is a `d`-dimensional
  ℂ-analytic manifold**, with charts produced by the inverse-function-theorem
  mechanism from the algebraic Jacobian criterion.

Scope discipline.  Throughout, `d` is the *relative dimension* of the smooth
structure (the common `Algebra.Presentation.dimension` of the patch
presentations, which for a submersive presentation is the rank of the Kähler
module Ω¹); no Krull-dimension statement is made or claimed anywhere in this
file.  The charted-space structures and `IsManifold` theorems are the only
structures constructed: no analytic-space or structure-sheaf refinement, no
statement about non-affine schemes, no smooth-locus statement for non-smooth
schemes, and no relation of these manifolds to any cohomological structure is
made or claimed.  The ring-level and scheme-level entry points are stated for
coordinate rings in `Type 0` (the universe of `RingHom.Locally` at base ℂ and
of `HodgePilot.Analytic.structMor`); the patch/atlas machinery itself is
universe-polymorphic.
-/

open MvPolynomial Topology Algebra HodgePilot.Analytic HodgePilot.JacobianBridge
  HodgePilot.SliceChart HodgePilot.ChartsStandardSmooth AlgebraicGeometry
open scoped Manifold ContDiff

noncomputable section

universe u v t

namespace HodgePilot.ChartsSmoothAffine

/-! ## Localization lemmas -/

section Away

variable {S : Type u} [CommRing S] [Algebra ℂ S]

omit [Algebra ℂ S] in
/-- Every element of `Localization.Away r` clears a power of `r` into the image
of `S`. -/
lemma exists_mul_pow_eq (r : S) (x : Localization.Away r) :
    ∃ (a : S) (n : ℕ),
      x * algebraMap S (Localization.Away r) (r ^ n)
        = algebraMap S (Localization.Away r) a := by
  obtain ⟨⟨a, w⟩, hw⟩ := IsLocalization.surj (M := Submonoid.powers r) x
  dsimp only at hw
  obtain ⟨n, hn⟩ := w.2
  refine ⟨a, n, ?_⟩
  rw [show r ^ n = ↑w from hn]
  exact hw

/-- Evaluation of a lifted ℂ-point on an element of the localization is the
evaluation of a numerator divided by the power of `r` it clears. -/
lemma awayLift_apply_eq_mul_inv (r : S) {x : Localization.Away r} {a : S} {n : ℕ}
    (hx : x * algebraMap S (Localization.Away r) (r ^ n)
      = algebraMap S (Localization.Away r) a)
    (ψ : CPoints S) (hψ : ψ r ≠ 0) :
    awayLift r (Localization.Away r) ψ hψ x = ψ a * (ψ r ^ n)⁻¹ := by
  rw [eq_mul_inv_iff_mul_eq₀ (pow_ne_zero n hψ), ← map_pow]
  have h1 := congrArg (awayLift r (Localization.Away r) ψ hψ) hx
  rw [map_mul, awayLift_algebraMap, awayLift_algebraMap] at h1
  exact h1

/-- **Covering of the ℂ-points**: a family generating the unit ideal cannot
vanish simultaneously at a ℂ-point. -/
theorem exists_mem_ne_zero {s : Set S} (hs : Ideal.span s = ⊤) (φ : CPoints S) :
    ∃ t ∈ s, φ t ≠ 0 := by
  by_contra hcon
  have hsub : s ⊆ ↑(RingHom.ker φ.toRingHom) := fun t ht => by
    by_cases h0 : φ t = 0
    · simpa [RingHom.mem_ker] using h0
    · exact absurd ⟨t, ht, h0⟩ hcon
  have hle := Ideal.span_le.mpr hsub
  rw [hs] at hle
  have h1 : φ 1 = 0 := hle Submodule.mem_top
  rw [map_one] at h1
  exact one_ne_zero h1

end Away

/-! ## Reindexing and the transition engine on `finChart` -/

section Reindex

variable {A : Type u} [CommRing A] [Algebra ℂ A] {ι : Type v} {σ : Type t}
variable [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]
variable (Q : SubmersivePresentation ℂ A ι σ) {d : ℕ}
variable (e : Kappa Q.toPreSubmersivePresentation ≃ Fin d)

omit [Fintype ι] [DecidableEq ι] [DecidableEq σ] in
lemma reindexHomeomorph_symm_apply (y : Fin d → ℂ)
    (k : Kappa Q.toPreSubmersivePresentation) :
    (reindexHomeomorph Q e).symm y k = y (e k) := by
  simp only [reindexHomeomorph, Homeomorph.piCongrLeft_symm_apply]

omit [Fintype ι] [DecidableEq ι] [DecidableEq σ] in
lemma reindexHomeomorph_apply_symm_index
    (x : Kappa Q.toPreSubmersivePresentation → ℂ) (i : Fin d) :
    reindexHomeomorph Q e x i = x (e.symm i) := by
  have h1 := Homeomorph.piCongrLeft_apply_apply (Y := fun _ => ℂ) e x (e.symm i)
  rw [Equiv.apply_symm_apply] at h1
  exact h1

omit [DecidableEq σ] in
/-- The reindexing of the complementary coordinates is analytic (it is a
permutation of coordinate projections). -/
lemma analyticAt_reindexHomeomorph_symm (y₀ : Fin d → ℂ) :
    AnalyticAt ℂ (fun y : Fin d → ℂ => (reindexHomeomorph Q e).symm y) y₀ := by
  have h1 : ⇑(reindexHomeomorph Q e).symm
      = fun (y : Fin d → ℂ) (k : Kappa Q.toPreSubmersivePresentation) => y (e k) := by
    funext y k
    exact reindexHomeomorph_symm_apply Q e y k
  rw [h1]
  exact AnalyticAt.pi fun k =>
    (ContinuousLinearMap.proj (e k) : (Fin d → ℂ) →L[ℂ] ℂ).analyticAt y₀

/-- **The transition engine on the reindexed charts**: evaluation of the
inverse of a `finChart` at any element of the coordinate ring is ℂ-analytic at
every point of the chart target.  (Reindexed form of
`HodgePilot.SliceChart.analyticAt_sliceChartOfSubmersive_symm_apply`.) -/
theorem analyticAt_finChart_symm_apply (φ₀ : CPoints A) (x : A) {y₀ : Fin d → ℂ}
    (hy₀ : y₀ ∈ (finChart Q e φ₀).target) :
    AnalyticAt ℂ (fun y => (finChart Q e φ₀).symm y x) y₀ := by
  have hmem := mem_finChart_target Q e φ₀ hy₀
  have houter : AnalyticAt ℂ
      (fun y' => (sliceChartOfSubmersive Q φ₀).symm y' x)
      ((reindexHomeomorph Q e).symm y₀) := by
    refine analyticAt_sliceChartOfSubmersive_symm_apply Q φ₀ x ?_
    rw [sliceChartOfSubmersive_def, sliceChart_target]
    exact hmem
  have hcomp := houter.comp (analyticAt_reindexHomeomorph_symm Q e y₀)
  refine hcomp.congr (Filter.Eventually.of_forall fun y => ?_)
  show (sliceChartOfSubmersive Q φ₀).symm ((reindexHomeomorph Q e).symm y) x
      = (finChart Q e φ₀).symm y x
  rw [finChart_symm_apply, sliceChartOfSubmersive_def, sliceChart_symm_apply]

end Reindex

/-! ## Standard-smooth localization patches -/

section Patch

/-- A standard-smooth localization patch of `S` of relative dimension `d`: an
element `r : S` together with a submersive presentation of the localization of
`S` away from `r`, of relative dimension `d`.  On the ℂ-points not vanishing at
`r` this produces charts (`patchChart`). -/
structure Patch (S : Type u) [CommRing S] [Algebra ℂ S] (d : ℕ) :
    Type (max u 1) where
  /-- The patch element; the patch covers the ℂ-points not vanishing at it. -/
  r : S
  /-- The variables of the patch presentation. -/
  Vars : Type
  /-- The relations of the patch presentation. -/
  Rels : Type
  /-- The variables are finitely many. -/
  fintypeVars : Fintype Vars
  /-- Decidable equality of the variables. -/
  decEqVars : DecidableEq Vars
  /-- The relations are finitely many. -/
  fintypeRels : Fintype Rels
  /-- Decidable equality of the relations. -/
  decEqRels : DecidableEq Rels
  /-- The submersive presentation of the localization away from `r`. -/
  pres : SubmersivePresentation ℂ (Localization.Away r) Vars Rels
  /-- The presentation has relative dimension `d`. -/
  dimension_eq : pres.dimension = d

attribute [instance] Patch.fintypeVars Patch.decEqVars Patch.fintypeRels Patch.decEqRels

variable {S : Type u} [CommRing S] [Algebra ℂ S] {d : ℕ}

/-- The localization of `S` away from the patch element. -/
abbrev Patch.Loc (p : Patch S d) : Type u := Localization.Away p.r

/-- The complementary variables of the patch presentation, reindexed to
`Fin d` by the relative dimension. -/
def Patch.kappaEquiv (p : Patch S d) :
    Kappa p.pres.toPreSubmersivePresentation ≃ Fin d :=
  (kappaEquivFin p.pres).trans (finCongr p.dimension_eq)

/-- A patch extracted, by choice, from Mathlib's `standard smooth of relative
dimension d` class for the localization. -/
def Patch.ofIsStandardSmooth (r : S)
    (h : Algebra.IsStandardSmoothOfRelativeDimension d ℂ (Localization.Away r)) :
    Patch S d where
  r := r
  Vars := h.out.choose
  Rels := h.out.choose_spec.choose
  fintypeVars := @Fintype.ofFinite _ h.out.choose_spec.choose_spec.choose_spec.choose
  decEqVars := Classical.decEq _
  fintypeRels := @Fintype.ofFinite _ h.out.choose_spec.choose_spec.choose
  decEqRels := Classical.decEq _
  pres := h.out.choose_spec.choose_spec.choose_spec.choose_spec.choose
  dimension_eq := h.out.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec

@[simp]
lemma Patch.ofIsStandardSmooth_r (r : S)
    (h : Algebra.IsStandardSmoothOfRelativeDimension d ℂ (Localization.Away r)) :
    (Patch.ofIsStandardSmooth r h).r = r := rfl

end Patch

/-! ## The patch charts -/

section PatchChart

variable {S : Type u} [CommRing S] [Algebra ℂ S] {d : ℕ}
variable (p : Patch S d) (φ₀ : CPoints S) (h₀ : φ₀ p.r ≠ 0)

/-- The open embedding of the ℂ-points of the patch localization into the
ℂ-points of `S` (localization compatibility,
`HodgePilot.AnalyticGlue.isOpenEmbedding_awayRes`), as an open partial
homeomorphism; nonemptiness is witnessed by the lifted center. -/
def patchEmb : OpenPartialHomeomorph (CPoints p.Loc) (CPoints S) :=
  haveI : Nonempty (CPoints p.Loc) := ⟨awayLift p.r p.Loc φ₀ h₀⟩
  Topology.IsOpenEmbedding.toOpenPartialHomeomorph (awayRes S p.Loc)
    (isOpenEmbedding_awayRes p.r p.Loc)

lemma patchEmb_apply : ⇑(patchEmb p φ₀ h₀) = awayRes S p.Loc := by
  haveI : Nonempty (CPoints p.Loc) := ⟨awayLift p.r p.Loc φ₀ h₀⟩
  exact Topology.IsOpenEmbedding.toOpenPartialHomeomorph_apply _ _

lemma patchEmb_source : (patchEmb p φ₀ h₀).source = Set.univ := by
  haveI : Nonempty (CPoints p.Loc) := ⟨awayLift p.r p.Loc φ₀ h₀⟩
  exact Topology.IsOpenEmbedding.toOpenPartialHomeomorph_source _ _

lemma patchEmb_target :
    (patchEmb p φ₀ h₀).target = {ψ : CPoints S | ψ p.r ≠ 0} := by
  haveI : Nonempty (CPoints p.Loc) := ⟨awayLift p.r p.Loc φ₀ h₀⟩
  have h1 : (patchEmb p φ₀ h₀).target = Set.range (awayRes S p.Loc) :=
    Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target _ _
  rw [h1, range_awayRes p.r p.Loc]

lemma patchEmb_symm_apply (ψ : CPoints S) (hψ : ψ p.r ≠ 0) :
    (patchEmb p φ₀ h₀).symm ψ = awayLift p.r p.Loc ψ hψ := by
  haveI : Nonempty (CPoints p.Loc) := ⟨awayLift p.r p.Loc φ₀ h₀⟩
  conv_lhs => rw [← awayRes_awayLift p.r p.Loc ψ hψ]
  exact Topology.IsOpenEmbedding.toOpenPartialHomeomorph_left_inv _ _

/-- **The patch chart** through a ℂ-point `φ₀` not vanishing at the patch
element: the reindexed slice chart of the patch presentation through the lifted
point, transported along the open embedding of the localization's ℂ-points. -/
def patchChart : OpenPartialHomeomorph (CPoints S) (Fin d → ℂ) :=
  (patchEmb p φ₀ h₀).symm.trans
    (finChart p.pres p.kappaEquiv (awayLift p.r p.Loc φ₀ h₀))

lemma patchChart_eq_trans :
    patchChart p φ₀ h₀
      = (patchEmb p φ₀ h₀).symm.trans
          (finChart p.pres p.kappaEquiv (awayLift p.r p.Loc φ₀ h₀)) := rfl

lemma patchChart_source_subset :
    (patchChart p φ₀ h₀).source ⊆ {ψ : CPoints S | ψ p.r ≠ 0} := by
  rw [patchChart_eq_trans, OpenPartialHomeomorph.trans_source,
    OpenPartialHomeomorph.symm_source, patchEmb_target]
  exact Set.inter_subset_left

/-- The chart is a chart *at* its center. -/
lemma mem_patchChart_source : φ₀ ∈ (patchChart p φ₀ h₀).source := by
  rw [patchChart_eq_trans, OpenPartialHomeomorph.trans_source]
  refine ⟨?_, ?_⟩
  · rw [OpenPartialHomeomorph.symm_source, patchEmb_target]
    exact h₀
  · rw [Set.mem_preimage, patchEmb_symm_apply p φ₀ h₀ φ₀ h₀]
    exact mem_finChart_source p.pres p.kappaEquiv _

lemma patchChart_apply (ψ : CPoints S) (hψ : ψ p.r ≠ 0) :
    patchChart p φ₀ h₀ ψ
      = finChart p.pres p.kappaEquiv (awayLift p.r p.Loc φ₀ h₀)
          (awayLift p.r p.Loc ψ hψ) := by
  rw [patchChart_eq_trans, OpenPartialHomeomorph.trans_apply,
    patchEmb_symm_apply p φ₀ h₀ ψ hψ]

lemma patchChart_symm_apply (y : Fin d → ℂ) :
    (patchChart p φ₀ h₀).symm y
      = awayRes S p.Loc
          ((finChart p.pres p.kappaEquiv (awayLift p.r p.Loc φ₀ h₀)).symm y) := by
  rw [patchChart_eq_trans, OpenPartialHomeomorph.coe_trans_symm,
    Function.comp_apply, OpenPartialHomeomorph.symm_symm, patchEmb_apply]

lemma patchChart_target :
    (patchChart p φ₀ h₀).target
      = (finChart p.pres p.kappaEquiv (awayLift p.r p.Loc φ₀ h₀)).target := by
  rw [patchChart_eq_trans, OpenPartialHomeomorph.trans_target,
    OpenPartialHomeomorph.symm_target, patchEmb_source, Set.preimage_univ,
    Set.inter_univ]

/-- **The transition engine**: evaluation of the inverse patch chart at any
element of the coordinate ring is ℂ-analytic at every point of the chart
target. -/
theorem analyticAt_patchChart_symm_apply (x : S) {y₀ : Fin d → ℂ}
    (hy₀ : y₀ ∈ (patchChart p φ₀ h₀).target) :
    AnalyticAt ℂ (fun y => (patchChart p φ₀ h₀).symm y x) y₀ := by
  rw [patchChart_target] at hy₀
  have h1 := analyticAt_finChart_symm_apply p.pres p.kappaEquiv
    (awayLift p.r p.Loc φ₀ h₀) (algebraMap S p.Loc x) hy₀
  refine h1.congr (Filter.Eventually.of_forall fun y => ?_)
  show (finChart p.pres p.kappaEquiv (awayLift p.r p.Loc φ₀ h₀)).symm y
        (algebraMap S p.Loc x)
      = (patchChart p φ₀ h₀).symm y x
  rw [patchChart_symm_apply]
  exact (awayRes_apply p.Loc _ x).symm

end PatchChart

/-! ## Cross-patch transition analyticity -/

section Transition

variable {S : Type u} [CommRing S] [Algebra ℂ S] {d : ℕ}

/-- **Cross-patch transition analyticity**: the composite of any patch chart
with the inverse of any other patch chart is ℂ-analytic at every point of the
transition source.  The two patches may come from different localizations and
different presentations: coordinatewise, the transition evaluates the first
chart's inverse at a numerator and divides by a power of the second patch
element, which does not vanish on the overlap. -/
theorem analyticAt_patchChart_trans (p q : Patch S d) (φ₁ φ₂ : CPoints S)
    (h₁ : φ₁ p.r ≠ 0) (h₂ : φ₂ q.r ≠ 0) {y₀ : Fin d → ℂ}
    (hy₀ : y₀ ∈ ((patchChart p φ₁ h₁).symm.trans (patchChart q φ₂ h₂)).source) :
    AnalyticAt ℂ (⇑(patchChart q φ₂ h₂) ∘ ⇑(patchChart p φ₁ h₁).symm) y₀ := by
  have hy₀' := hy₀
  rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source]
    at hy₀'
  obtain ⟨hy₁, hy₂⟩ := hy₀'
  rw [Set.mem_preimage] at hy₂
  -- numerators and denominator exponents for the coordinates of the q-chart
  choose a n ha using fun i : Fin d =>
    exists_mul_pow_eq q.r (q.pres.val ((q.kappaEquiv.symm i).val))
  -- analyticity of evaluation through the inverse of the p-chart
  have hbase : ∀ x : S,
      AnalyticAt ℂ (fun y => (patchChart p φ₁ h₁).symm y x) y₀ := fun x =>
    analyticAt_patchChart_symm_apply p φ₁ h₁ x hy₁
  have hr0 : (patchChart p φ₁ h₁).symm y₀ q.r ≠ 0 :=
    patchChart_source_subset q φ₂ h₂ hy₂
  -- the analytic model of the transition
  have hg : AnalyticAt ℂ
      (fun y (i : Fin d) => (patchChart p φ₁ h₁).symm y (a i)
        * ((patchChart p φ₁ h₁).symm y q.r ^ n i)⁻¹) y₀ :=
    AnalyticAt.pi fun i => (hbase (a i)).mul
      (((hbase q.r).pow (n i)).inv (pow_ne_zero _ hr0))
  refine hg.congr ?_
  have hopen := ((patchChart p φ₁ h₁).symm.trans (patchChart q φ₂ h₂)).open_source
  filter_upwards [hopen.mem_nhds hy₀] with y hy
  rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source]
    at hy
  obtain ⟨-, hz₂⟩ := hy
  rw [Set.mem_preimage] at hz₂
  have hzr : (patchChart p φ₁ h₁).symm y q.r ≠ 0 :=
    patchChart_source_subset q φ₂ h₂ hz₂
  -- compute the transition coordinatewise
  rw [Function.comp_apply,
    patchChart_apply q φ₂ h₂ ((patchChart p φ₁ h₁).symm y) hzr]
  funext i
  rw [finChart_apply, reindexHomeomorph_apply_symm_index, chartFun_apply,
    awayLift_apply_eq_mul_inv q.r (ha i) ((patchChart p φ₁ h₁).symm y) hzr]

end Transition

/-! ## The atlas and the manifold flag -/

section Atlas

variable {S : Type u} [CommRing S] [Algebra ℂ S] {d : ℕ}

/-- A patch assignment: for every ℂ-point, a standard-smooth localization patch
of relative dimension `d` whose element does not vanish at the point.  This is
the (choice-extracted) data of a standard-smooth localization cover of `S`; see
`patchAssignmentOfLocally`. -/
structure PatchAssignment (S : Type u) [CommRing S] [Algebra ℂ S] (d : ℕ) where
  /-- The patch through a given ℂ-point. -/
  patch : CPoints S → Patch S d
  /-- The patch element does not vanish at the point. -/
  ne_zero : ∀ φ : CPoints S, φ (patch φ).r ≠ 0

variable (D : PatchAssignment S d)

/-- The ℂ-points of a ℂ-algebra with a standard-smooth localization cover of
relative dimension `d` form a charted space modeled on `ℂᵈ`: the atlas consists
of all patch charts (over all patches and all centers); the preferred chart at
a point is the one selected by the patch assignment.  Not registered as an
instance: the cover is data. -/
@[reducible]
def chartedSpaceSmoothAffine : ChartedSpace (Fin d → ℂ) (CPoints S) where
  atlas := {c | ∃ (p : Patch S d) (φ₀ : CPoints S) (h₀ : φ₀ p.r ≠ 0),
    c = patchChart p φ₀ h₀}
  chartAt φ := patchChart (D.patch φ) φ (D.ne_zero φ)
  mem_chart_source φ := mem_patchChart_source (D.patch φ) φ (D.ne_zero φ)
  chart_mem_atlas φ := ⟨D.patch φ, φ, D.ne_zero φ, rfl⟩

/-- **The manifold flag, smooth affine case**: the analytic space of ℂ-points
of a ℂ-algebra with a standard-smooth localization cover of relative dimension
`d`, charted by the patch charts, is a ℂ-analytic (`ω`) manifold modeled on
`ℂᵈ`.  The transitions are ℂ-analytic by `analyticAt_patchChart_trans`. -/
theorem isManifold_smoothAffine :
    @IsManifold ℂ _ (Fin d → ℂ) _ _ (Fin d → ℂ) _ 𝓘(ℂ, Fin d → ℂ) ω (CPoints S) _
      (chartedSpaceSmoothAffine D) := by
  letI := chartedSpaceSmoothAffine D
  refine isManifold_of_contDiffOn 𝓘(ℂ, Fin d → ℂ) ω (CPoints S) ?_
  rintro c₁ c₂ ⟨p, φ₁, h₁, rfl⟩ ⟨q, φ₂, h₂, rfl⟩
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
    Function.comp_id, Function.id_comp, Set.preimage_id, Set.range_id,
    Set.inter_univ]
  rw [contDiffOn_omega_iff_analyticOn
      ((patchChart p φ₁ h₁).symm.trans (patchChart q φ₂ h₂)).open_source.uniqueDiffOn,
    OpenPartialHomeomorph.coe_trans]
  intro y hy
  exact (analyticAt_patchChart_trans p q φ₁ φ₂ h₁ h₂ hy).analyticWithinAt

end Atlas

/-! ## Cover extraction: from `RingHom.Locally` to a patch assignment -/

section CoverExtraction

variable {S : Type u} [CommRing S] [Algebra ℂ S] {d : ℕ}

/-- A patch assignment from a standard-smooth localization cover: elements
generating the unit ideal whose localizations are standard smooth of relative
dimension `d`. -/
def patchAssignmentOfCover {s : Set S} (hs : Ideal.span s = ⊤)
    (H : ∀ t ∈ s,
      Algebra.IsStandardSmoothOfRelativeDimension d ℂ (Localization.Away t)) :
    PatchAssignment S d where
  patch φ := Patch.ofIsStandardSmooth (exists_mem_ne_zero hs φ).choose
    (H _ (exists_mem_ne_zero hs φ).choose_spec.1)
  ne_zero φ :=
    show φ (exists_mem_ne_zero hs φ).choose ≠ 0 from
      (exists_mem_ne_zero hs φ).choose_spec.2

end CoverExtraction

section Locally

variable {S : Type} [CommRing S] [Algebra ℂ S] {d : ℕ}

/-- Unpacking `RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension d)`
for the structure map of a ℂ-algebra: a family generating the unit ideal whose
localizations are standard smooth of relative dimension `d` over ℂ. -/
theorem exists_cover_of_locally
    (h : RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension d)
      (algebraMap ℂ S)) :
    ∃ (s : Set S) (_ : Ideal.span s = ⊤), ∀ t ∈ s,
      Algebra.IsStandardSmoothOfRelativeDimension d ℂ (Localization.Away t) := by
  obtain ⟨s, hs, H⟩ := h
  refine ⟨s, hs, fun t ht => ?_⟩
  have h1 := H t ht
  rw [← IsScalarTower.algebraMap_eq ℂ S (Localization.Away t)] at h1
  exact (RingHom.isStandardSmoothOfRelativeDimension_algebraMap d).mp h1

/-- A patch assignment extracted from
`RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension d)` for the
structure map — the Lean form of "smooth of pure relative dimension `d`" for
the affine scheme `Spec S` over ℂ. -/
def patchAssignmentOfLocally
    (h : RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension d)
      (algebraMap ℂ S)) :
    PatchAssignment S d :=
  patchAssignmentOfCover (exists_cover_of_locally h).choose_spec.choose
    (exists_cover_of_locally h).choose_spec.choose_spec

/-- A ℂ-algebra that is standard smooth of relative dimension `d` over ℂ — the
global hypothesis of `HodgePilot.ChartsStandardSmooth` — satisfies the
localization-cover hypothesis of this file (with a single trivial patch), so
the two constructions apply to a common class of coordinate rings. -/
theorem locally_of_isStandardSmoothOfRelativeDimension
    [h : Algebra.IsStandardSmoothOfRelativeDimension d ℂ S] :
    RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension d)
      (algebraMap ℂ S) :=
  RingHom.locally_of
    (RingHom.isStandardSmoothOfRelativeDimension_respectsIso (n := d)) _
    ((RingHom.isStandardSmoothOfRelativeDimension_algebraMap d).mpr h)

/-- The manifold flag from the ring-hom-level smoothness datum: existence
form. -/
theorem exists_chartedSpace_isManifold_of_locally
    (h : RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension d)
      (algebraMap ℂ S)) :
    ∃ cs : ChartedSpace (Fin d → ℂ) (CPoints S),
      @IsManifold ℂ _ (Fin d → ℂ) _ _ (Fin d → ℂ) _ 𝓘(ℂ, Fin d → ℂ) ω
        (CPoints S) _ cs :=
  ⟨chartedSpaceSmoothAffine (patchAssignmentOfLocally h),
    isManifold_smoothAffine (patchAssignmentOfLocally h)⟩

end Locally

/-! ## The scheme headline -/

section Scheme

variable (S : Type) [CommRing S] [Algebra ℂ S] (d : ℕ)

/-- Smoothness of relative dimension `d` of the structure morphism
`Spec S ⟶ Spec ℂ` is, at the ring level, exactly
`RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension d)` for the
structure map (Mathlib's `HasRingHomProperty` for
`AlgebraicGeometry.SmoothOfRelativeDimension`). -/
theorem locally_of_smoothOfRelativeDimension
    [SmoothOfRelativeDimension d (structMor S)] :
    RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension d)
      (algebraMap ℂ S) := by
  have h : SmoothOfRelativeDimension d
      (Spec.map (CommRingCat.ofHom (algebraMap ℂ S))) := ‹_›
  have h2 := (HasRingHomProperty.Spec_iff
    (P := @SmoothOfRelativeDimension d)
    (φ := CommRingCat.ofHom (algebraMap ℂ S))).mp h
  simpa using h2

/-- The charted-space structure on the ℂ-points of a smooth affine ℂ-scheme of
pure relative dimension `d`. -/
@[reducible]
def chartedSpaceSmoothAffineScheme [SmoothOfRelativeDimension d (structMor S)] :
    ChartedSpace (Fin d → ℂ) (CPoints S) :=
  chartedSpaceSmoothAffine
    (patchAssignmentOfLocally (locally_of_smoothOfRelativeDimension S d))

/-- **The manifold flag for smooth affine ℂ-schemes**: if the structure
morphism `Spec S ⟶ Spec ℂ` is smooth of relative dimension `d`
(`AlgebraicGeometry.SmoothOfRelativeDimension`), the analytic space of ℂ-points
of `Spec S` is a ℂ-analytic (`ω`) manifold modeled on `ℂᵈ`, with charts
produced by the inverse-function-theorem mechanism from the algebraic Jacobian
criterion.  Here `d` is the relative dimension of the smooth structure (the
rank of the Kähler module Ω¹ on each patch); no Krull-dimension statement is
made. -/
theorem isManifold_smoothAffineScheme
    [SmoothOfRelativeDimension d (structMor S)] :
    @IsManifold ℂ _ (Fin d → ℂ) _ _ (Fin d → ℂ) _ 𝓘(ℂ, Fin d → ℂ) ω (CPoints S) _
      (chartedSpaceSmoothAffineScheme S d) :=
  isManifold_smoothAffine
    (patchAssignmentOfLocally (locally_of_smoothOfRelativeDimension S d))

/-- The manifold flag for smooth affine ℂ-schemes, existence form. -/
theorem exists_chartedSpace_isManifold_of_smoothOfRelativeDimension
    [SmoothOfRelativeDimension d (structMor S)] :
    ∃ cs : ChartedSpace (Fin d → ℂ) (CPoints S),
      @IsManifold ℂ _ (Fin d → ℂ) _ _ (Fin d → ℂ) _ 𝓘(ℂ, Fin d → ℂ) ω
        (CPoints S) _ cs :=
  ⟨chartedSpaceSmoothAffineScheme S d, isManifold_smoothAffineScheme S d⟩

end Scheme

end HodgePilot.ChartsSmoothAffine
