import HodgePilot.ChartsSmoothAffine
import Mathlib.AlgebraicGeometry.OpenImmersion
import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-!
# The manifold flag for smooth ℂ-schemes: gluing charts over affine opens

`HodgePilot.ChartsSmoothAffine` puts a ℂ-analytic (`ω`) manifold structure on
the ℂ-points of a smooth *affine* ℂ-scheme of pure relative dimension `d`.
This file extends the flag beyond the affine case: for an arbitrary scheme `X`
with structure morphism `sX : X ⟶ Spec ℂ` — in particular for any smooth
quasi-projective variety over ℂ — the analytic point-space `SPoints sX` of
`HodgePilot.AnalyticGlue` (the scheme-theoretic ℂ-points with the final
topology from all affine charts) is a ℂ-analytic manifold modeled on `ℂᵈ`,
provided `sX` is smooth of relative dimension `d`
(`AlgebraicGeometry.SmoothOfRelativeDimension d sX`).

The charts are transported from the affine stage: an affine chart
`c : Spec c.A ⟶ X` probes its ℂ-points into `SPoints sX` as an *open
embedding* (`HodgePilot.Analytic.isOpenEmbedding_probeChart`), and the patch
charts of `HodgePilot.ChartsSmoothAffine` on `CPoints c.A` become charts of
`SPoints sX` by composition with the inverse of the probe.

* `exists_probe_eq` — every scheme-theoretic ℂ-point of `X` is the probe of a
  ℂ-point of some affine chart (factor the section through a chart containing
  the image of the unique point of `Spec ℂ`).
* `exists_probe_factor` — near a ℂ-point, one chart's probe factors through
  any other chart whose image contains the underlying scheme point, after
  inverting one element (pointwise form of
  `HodgePilot.Analytic.exists_away_factor`).
* `SPatch`, `probeOPH`, `glueChart` — a *glued patch* is an affine chart of
  `X` together with a standard-smooth localization patch of its coordinate
  ring and a center; its glued chart is the patch chart of the affine stage
  transported along the probe, an
  `OpenPartialHomeomorph (SPoints sX) (Fin d → ℂ)`.
* `analyticAt_transition_eval` — **the cross-chart evaluation engine**:
  reading a point through the inverse of one glued chart and evaluating it in
  the coordinate ring of another chart is ℂ-analytic on the transition
  source.  The two charts may sit over different affine opens of `X`; on the
  overlap the point transports along a localization map, so each evaluation
  is an evaluation in the first chart's ring divided by a power of a
  non-vanishing element.
* `analyticAt_glueChart_trans` — **cross-chart transition analyticity**: the
  composite of any glued chart with the inverse of any other is ℂ-analytic on
  its domain.
* `SPatchAssignment`, `chartedSpaceSPoints`, `isManifold_sPoints` — the atlas
  of all glued charts, with preferred charts selected by an assignment of a
  glued patch centered at every point, and the manifold theorem
  `IsManifold 𝓘(ℂ, Fin d → ℂ) ω (SPoints sX)` for it.
* `smoothOfRelativeDimension_chartRing`, `exists_sPatch_probe_eq`,
  `sPatchAssignmentOfSmooth`, `chartedSpaceSPointsSmooth`,
  `isManifold_sPointsSmooth` — the scheme headline: **if the structure
  morphism `sX : X ⟶ Spec ℂ` is smooth of relative dimension `d`, the
  analytic space of ℂ-points of `X` is a `d`-dimensional ℂ-analytic (`ω`)
  manifold**.  Charts of `X` compose with `sX` to smooth affine ℂ-schemes
  (open immersions are smooth of relative dimension `0`), so the affine stage
  applies to every chart ring.
* `isManifold_sPoints_affine` — sanity anchor: for `X = Spec S` the headline
  specializes to the scheme-level point-space of a smooth affine ℂ-scheme
  (the same space that `HodgePilot.AnalyticGlue.affineSPointsHomeomorph`
  identifies with `CPoints S`).

Scope discipline.  Throughout, `d` is the *relative dimension* of the smooth
structure morphism (on each affine patch the
`Algebra.Presentation.dimension` of a submersive presentation, which is the
rank of the Kähler module Ω¹); no Krull-dimension statement is made or
claimed anywhere in this file.  The charted-space structures and `IsManifold`
theorems are the only structures constructed: no analytic-space or
structure-sheaf refinement is put on `SPoints sX`, no smooth-locus statement
is made for non-smooth `X`, no relation of these manifolds to any
cohomological structure is claimed, and no comparison theorem of any kind is
stated, implied, or approached.  This is the chart-theoretic continuation of
the topological layer of Serre, *Géométrie algébrique et géométrie
analytique*, Ann. Inst. Fourier 6 (1956), §§1–2, at the level of manifold
structure only.
-/

open MvPolynomial Topology Algebra HodgePilot.Analytic HodgePilot.JacobianBridge
  HodgePilot.SliceChart HodgePilot.ChartsStandardSmooth HodgePilot.ChartsSmoothAffine
  AlgebraicGeometry CategoryTheory
open scoped Manifold ContDiff

noncomputable section

universe u v

namespace HodgePilot.ChartsGlue

/-! ## Factoring ℂ-points and probes through charts -/

section ProbeFactor

variable {X : Scheme} (sX : X ⟶ Spec (CommRingCat.of ℂ))

/-- Evaluation through `HodgePilot.Analytic.comap` is evaluation at the image. -/
lemma comap_apply {A : Type u} [CommRing A] [Algebra ℂ A] {B : Type v} [CommRing B]
    [Algebra ℂ B] (f : A →ₐ[ℂ] B) (ψ : CPoints B) (a : A) :
    comap f ψ a = ψ (f a) := rfl

/-- **Every ℂ-point of `X` factors through an affine chart**: a scheme-theoretic
ℂ-point is the probe of a ℂ-point of the coordinate ring of any chart whose
image contains its underlying scheme point; such a chart exists
(`HodgePilot.Analytic.exists_chart_mem`). -/
theorem exists_probe_eq (pt : SPoints sX) :
    ∃ (c : Chart sX) (φ : CPoints c.A), probe sX c.hom c.over φ = pt := by
  obtain ⟨c, hc⟩ := exists_chart_mem sX (toSpace sX pt)
  have hrange : Set.range ⇑pt.1 ⊆ Set.range ⇑c.hom := by
    rintro _ ⟨z, rfl⟩
    have hz : pt.1 z = pt.1 (IsLocalRing.closedPoint ℂ) :=
      congrArg _ (Subsingleton.elim z _)
    rw [hz]
    exact hc
  obtain ⟨l, hl⟩ : ∃ l, l ≫ c.hom = pt.1 :=
    ⟨IsOpenImmersion.lift c.hom pt.1 hrange, IsOpenImmersion.lift_fac c.hom pt.1 hrange⟩
  have hover : l ≫ structMor c.A = 𝟙 _ := by
    rw [← c.over, ← Category.assoc, hl]
    exact pt.2
  refine ⟨c, (bridge c.A).symm ⟨l, hover⟩, ?_⟩
  refine Subtype.ext ?_
  show (bridge c.A ((bridge c.A).symm ⟨l, hover⟩)).1 ≫ c.hom = pt.1
  rw [Equiv.apply_symm_apply]
  exact hl

/-- **Local factorization of one probe through another chart** (pointwise form
of `HodgePilot.Analytic.exists_away_factor`): if the probe of `φ₀` through the
chart `c₁` lands in the range of the probe of `c₂`, there is one element `g`
of `c₁.A` not vanishing at `φ₀` and a ℂ-algebra map from `c₂.A` to the
localization away from `g` through which the probe of every ℂ-point of the
`g`-locus factors. -/
theorem exists_probe_factor (c₁ c₂ : Chart sX) (φ₀ : CPoints c₁.A)
    (h : probe sX c₁.hom c₁.over φ₀ ∈ Set.range (probe sX c₂.hom c₂.over)) :
    ∃ (g : c₁.A) (ρ : c₂.A →ₐ[ℂ] Localization.Away g), φ₀ g ≠ 0 ∧
      ∀ (φ : CPoints c₁.A) (hφ : φ g ≠ 0),
        probe sX c₁.hom c₁.over φ
          = probe sX c₂.hom c₂.over (comap ρ (awayLift g (Localization.Away g) φ hφ)) := by
  have hc : c₁.hom (toZariski φ₀) ∈ Set.range ⇑c₂.hom := by
    obtain ⟨ξ, hξ⟩ := h
    have h1 := congrArg (toSpace sX) hξ
    rw [toSpace_probe sX c₂.hom c₂.over ξ, toSpace_probe sX c₁.hom c₁.over φ₀] at h1
    exact ⟨toZariski ξ, h1⟩
  obtain ⟨g, ρ, hg0, hfact⟩ := exists_away_factor sX c₁.hom c₁.over c₂ hc
  exact ⟨g, ρ, hg0, fun φ hφ => hfact ⟨φ, hφ⟩⟩

end ProbeFactor

/-! ## Glued patches and their charts -/

section SPatchDef

variable {X : Scheme}

/-- A *glued patch* of a scheme `X` over ℂ, of relative dimension `d`: an
affine chart of `X`, a standard-smooth localization patch of its coordinate
ring of relative dimension `d` (`HodgePilot.ChartsSmoothAffine.Patch`), and a
center — a ℂ-point of the chart ring at which the patch element does not
vanish.  Each glued patch produces a chart of the analytic point-space of `X`
(`glueChart`). -/
structure SPatch (sX : X ⟶ Spec (CommRingCat.of ℂ)) (d : ℕ) : Type 1 where
  /-- The affine chart of `X` carrying the patch. -/
  chart : Chart sX
  /-- The standard-smooth localization patch of the chart's coordinate ring. -/
  patch : Patch chart.A d
  /-- The center of the glued chart. -/
  center : CPoints chart.A
  /-- The patch element does not vanish at the center. -/
  ne_zero : center patch.r ≠ 0

end SPatchDef

section SPatch

variable {X : Scheme} {sX : X ⟶ Spec (CommRingCat.of ℂ)} {d : ℕ}

/-- The probe of a glued patch's chart, as an open partial homeomorphism from
the ℂ-points of the chart ring into the analytic point-space of `X` (charts
are open embeddings on ℂ-points,
`HodgePilot.Analytic.isOpenEmbedding_probeChart`); nonemptiness of the source
is witnessed by the center. -/
def probeOPH (P : SPatch sX d) : OpenPartialHomeomorph (CPoints P.chart.A) (SPoints sX) :=
  haveI : Nonempty (CPoints P.chart.A) := ⟨P.center⟩
  Topology.IsOpenEmbedding.toOpenPartialHomeomorph (probe sX P.chart.hom P.chart.over)
    (isOpenEmbedding_probeChart sX P.chart)

lemma probeOPH_apply (P : SPatch sX d) :
    ⇑(probeOPH P) = probe sX P.chart.hom P.chart.over := by
  haveI : Nonempty (CPoints P.chart.A) := ⟨P.center⟩
  exact Topology.IsOpenEmbedding.toOpenPartialHomeomorph_apply _ _

lemma probeOPH_source (P : SPatch sX d) : (probeOPH P).source = Set.univ := by
  haveI : Nonempty (CPoints P.chart.A) := ⟨P.center⟩
  exact Topology.IsOpenEmbedding.toOpenPartialHomeomorph_source _ _

lemma probeOPH_target (P : SPatch sX d) :
    (probeOPH P).target = Set.range (probe sX P.chart.hom P.chart.over) := by
  haveI : Nonempty (CPoints P.chart.A) := ⟨P.center⟩
  exact Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target _ _

lemma probeOPH_symm_probe (P : SPatch sX d) (φ : CPoints P.chart.A) :
    (probeOPH P).symm (probe sX P.chart.hom P.chart.over φ) = φ := by
  haveI : Nonempty (CPoints P.chart.A) := ⟨P.center⟩
  exact Topology.IsOpenEmbedding.toOpenPartialHomeomorph_left_inv _ _

/-- **The glued chart** of a glued patch: the patch chart of the affine stage
(`HodgePilot.ChartsSmoothAffine.patchChart`) through the center, transported
along the probe of the chart into the analytic point-space of `X`. -/
def glueChart (P : SPatch sX d) : OpenPartialHomeomorph (SPoints sX) (Fin d → ℂ) :=
  (probeOPH P).symm.trans (patchChart P.patch P.center P.ne_zero)

lemma glueChart_def (P : SPatch sX d) :
    glueChart P = (probeOPH P).symm.trans (patchChart P.patch P.center P.ne_zero) := rfl

lemma glueChart_apply (P : SPatch sX d) (w : SPoints sX) :
    glueChart P w = patchChart P.patch P.center P.ne_zero ((probeOPH P).symm w) := by
  rw [glueChart_def, OpenPartialHomeomorph.trans_apply]

lemma glueChart_symm_apply (P : SPatch sX d) (y : Fin d → ℂ) :
    (glueChart P).symm y
      = probe sX P.chart.hom P.chart.over
          ((patchChart P.patch P.center P.ne_zero).symm y) := by
  rw [glueChart_def, OpenPartialHomeomorph.coe_trans_symm, Function.comp_apply,
    OpenPartialHomeomorph.symm_symm, probeOPH_apply]

lemma glueChart_source (P : SPatch sX d) :
    (glueChart P).source
      = Set.range (probe sX P.chart.hom P.chart.over)
        ∩ ⇑(probeOPH P).symm ⁻¹' (patchChart P.patch P.center P.ne_zero).source := by
  rw [glueChart_def, OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
    probeOPH_target]

lemma glueChart_target (P : SPatch sX d) :
    (glueChart P).target = (patchChart P.patch P.center P.ne_zero).target := by
  rw [glueChart_def, OpenPartialHomeomorph.trans_target, OpenPartialHomeomorph.symm_target,
    probeOPH_source, Set.preimage_univ, Set.inter_univ]

/-- Probes of ℂ-points in the affine patch chart's source lie in the glued
chart's source. -/
lemma probe_mem_glueChart_source (P : SPatch sX d) {φ : CPoints P.chart.A}
    (hφ : φ ∈ (patchChart P.patch P.center P.ne_zero).source) :
    probe sX P.chart.hom P.chart.over φ ∈ (glueChart P).source := by
  rw [glueChart_source]
  refine ⟨⟨φ, rfl⟩, ?_⟩
  rw [Set.mem_preimage, probeOPH_symm_probe]
  exact hφ

/-- The glued chart is a chart *at* the probe of its center. -/
lemma mem_glueChart_source_center (P : SPatch sX d) :
    probe sX P.chart.hom P.chart.over P.center ∈ (glueChart P).source :=
  probe_mem_glueChart_source P (mem_patchChart_source P.patch P.center P.ne_zero)

end SPatch

/-! ## Transition analyticity -/

section Transition

variable {X : Scheme} {sX : X ⟶ Spec (CommRingCat.of ℂ)} {d : ℕ}

/-- Unpacking membership in the source of a transition between two glued
charts: the point lies in the first patch chart's target, its transport lands
in the range of the second probe, and its read-back through the second probe
lies in the second patch chart's source. -/
lemma mem_glueChart_trans_source {P Q : SPatch sX d} {y₀ : Fin d → ℂ}
    (hy₀ : y₀ ∈ ((glueChart P).symm.trans (glueChart Q)).source) :
    y₀ ∈ (patchChart P.patch P.center P.ne_zero).target
    ∧ probe sX P.chart.hom P.chart.over ((patchChart P.patch P.center P.ne_zero).symm y₀)
        ∈ Set.range (probe sX Q.chart.hom Q.chart.over)
    ∧ (probeOPH Q).symm ((glueChart P).symm y₀)
        ∈ (patchChart Q.patch Q.center Q.ne_zero).source := by
  rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source] at hy₀
  obtain ⟨hy₁, hy₂⟩ := hy₀
  rw [glueChart_target] at hy₁
  rw [Set.mem_preimage, glueChart_source] at hy₂
  obtain ⟨hm, hs⟩ := hy₂
  rw [Set.mem_preimage] at hs
  rw [glueChart_symm_apply] at hm
  exact ⟨hy₁, hm, hs⟩

/-- **The cross-chart evaluation engine**: reading a point through the inverse
of one glued chart, transporting it into the coordinate ring of another glued
patch's chart, and evaluating at any element of that ring is ℂ-analytic at
every point of the transition source.  On the overlap the transport factors
through a localization of the first chart's ring
(`exists_probe_factor`), so the evaluation is an evaluation in the first
chart's ring divided by a power of an element not vanishing there. -/
theorem analyticAt_transition_eval (P Q : SPatch sX d) (x : Q.chart.A) {y₀ : Fin d → ℂ}
    (hy₀ : y₀ ∈ ((glueChart P).symm.trans (glueChart Q)).source) :
    AnalyticAt ℂ (fun y => (probeOPH Q).symm ((glueChart P).symm y) x) y₀ := by
  obtain ⟨hy₁, hmem, -⟩ := mem_glueChart_trans_source hy₀
  obtain ⟨g, ρ, hg0, hfact⟩ :=
    exists_probe_factor sX P.chart Q.chart
      ((patchChart P.patch P.center P.ne_zero).symm y₀) hmem
  obtain ⟨a, n, ha⟩ := exists_mul_pow_eq g (ρ x)
  have hbase : ∀ t : P.chart.A,
      AnalyticAt ℂ (fun y => (patchChart P.patch P.center P.ne_zero).symm y t) y₀ :=
    fun t => analyticAt_patchChart_symm_apply P.patch P.center P.ne_zero t hy₁
  have hmodel : AnalyticAt ℂ
      (fun y => (patchChart P.patch P.center P.ne_zero).symm y a
        * ((patchChart P.patch P.center P.ne_zero).symm y g ^ n)⁻¹) y₀ :=
    (hbase a).mul (((hbase g).pow n).inv (pow_ne_zero n hg0))
  refine hmodel.congr ?_
  have hev : ∀ᶠ y in 𝓝 y₀, (patchChart P.patch P.center P.ne_zero).symm y g ≠ 0 :=
    (hbase g).continuousAt.eventually_ne hg0
  filter_upwards [hev] with y hyg
  rw [glueChart_symm_apply,
    hfact ((patchChart P.patch P.center P.ne_zero).symm y) hyg, probeOPH_symm_probe,
    comap_apply, awayLift_apply_eq_mul_inv g ha _ hyg]

/-- **Cross-chart transition analyticity**: the composite of any glued chart
with the inverse of any other glued chart is ℂ-analytic at every point of the
transition source.  The two glued patches may sit over different affine opens
of `X` and carry different presentations: coordinatewise, the transition
evaluates the transported point at a numerator and divides by a power of the
second patch element, which does not vanish on the overlap. -/
theorem analyticAt_glueChart_trans (P Q : SPatch sX d) {y₀ : Fin d → ℂ}
    (hy₀ : y₀ ∈ ((glueChart P).symm.trans (glueChart Q)).source) :
    AnalyticAt ℂ (⇑(glueChart Q) ∘ ⇑(glueChart P).symm) y₀ := by
  obtain ⟨-, -, hs⟩ := mem_glueChart_trans_source hy₀
  have hbase : ∀ x : Q.chart.A,
      AnalyticAt ℂ (fun y => (probeOPH Q).symm ((glueChart P).symm y) x) y₀ :=
    fun x => analyticAt_transition_eval P Q x hy₀
  have hr0 : (probeOPH Q).symm ((glueChart P).symm y₀) Q.patch.r ≠ 0 :=
    patchChart_source_subset Q.patch Q.center Q.ne_zero hs
  choose a n ha using fun i : Fin d =>
    exists_mul_pow_eq Q.patch.r (Q.patch.pres.val ((Q.patch.kappaEquiv.symm i).val))
  have hmodel : AnalyticAt ℂ (fun y (i : Fin d) =>
      (probeOPH Q).symm ((glueChart P).symm y) (a i)
        * ((probeOPH Q).symm ((glueChart P).symm y) Q.patch.r ^ n i)⁻¹) y₀ :=
    AnalyticAt.pi fun i =>
      (hbase (a i)).mul (((hbase Q.patch.r).pow (n i)).inv (pow_ne_zero _ hr0))
  refine hmodel.congr ?_
  have hev : ∀ᶠ y in 𝓝 y₀, (probeOPH Q).symm ((glueChart P).symm y) Q.patch.r ≠ 0 :=
    (hbase Q.patch.r).continuousAt.eventually_ne hr0
  filter_upwards [hev] with y hyr
  rw [Function.comp_apply, glueChart_apply,
    patchChart_apply Q.patch Q.center Q.ne_zero _ hyr]
  funext i
  rw [finChart_apply, reindexHomeomorph_apply_symm_index, chartFun_apply,
    awayLift_apply_eq_mul_inv Q.patch.r (ha i) _ hyr]

end Transition

/-! ## The atlas and the manifold theorem -/

section AtlasDef

variable {X : Scheme}

/-- A glued patch assignment: for every point of the analytic point-space of
`X`, a glued patch centered exactly at that point (the probe of the center is
the point).  This is the (choice-extracted) data of an affine cover of `X` by
charts with standard-smooth localization covers; see
`sPatchAssignmentOfSmooth`. -/
structure SPatchAssignment (sX : X ⟶ Spec (CommRingCat.of ℂ)) (d : ℕ) : Type 1 where
  /-- The glued patch through a given point. -/
  toPatch : SPoints sX → SPatch sX d
  /-- The patch is centered at the point. -/
  probe_center : ∀ pt : SPoints sX,
    probe sX (toPatch pt).chart.hom (toPatch pt).chart.over (toPatch pt).center = pt

end AtlasDef

section Atlas

variable {X : Scheme} {sX : X ⟶ Spec (CommRingCat.of ℂ)} {d : ℕ}

/-- The analytic point-space of a scheme over ℂ with a glued patch assignment
of relative dimension `d` is a charted space modeled on `ℂᵈ`: the atlas
consists of all glued charts (over all glued patches); the preferred chart at
a point is the one selected by the assignment.  Not registered as an
instance: the cover is data. -/
@[reducible]
def chartedSpaceSPoints (D : SPatchAssignment sX d) :
    ChartedSpace (Fin d → ℂ) (SPoints sX) where
  atlas := {c | ∃ P : SPatch sX d, c = glueChart P}
  chartAt pt := glueChart (D.toPatch pt)
  mem_chart_source pt := by
    have h := mem_glueChart_source_center (D.toPatch pt)
    rwa [D.probe_center pt] at h
  chart_mem_atlas pt := ⟨D.toPatch pt, rfl⟩

/-- **The manifold theorem for glued charts**: the analytic point-space of a
scheme over ℂ with a glued patch assignment of relative dimension `d`,
charted by the glued charts, is a ℂ-analytic (`ω`) manifold modeled on `ℂᵈ`.
The transitions are ℂ-analytic by `analyticAt_glueChart_trans`. -/
theorem isManifold_sPoints (D : SPatchAssignment sX d) :
    @IsManifold ℂ _ (Fin d → ℂ) _ _ (Fin d → ℂ) _ 𝓘(ℂ, Fin d → ℂ) ω (SPoints sX) _
      (chartedSpaceSPoints D) := by
  letI := chartedSpaceSPoints D
  refine isManifold_of_contDiffOn 𝓘(ℂ, Fin d → ℂ) ω (SPoints sX) ?_
  rintro c₁ c₂ ⟨P, rfl⟩ ⟨Q, rfl⟩
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
    Function.comp_id, Function.id_comp, Set.preimage_id, Set.range_id, Set.inter_univ]
  rw [contDiffOn_omega_iff_analyticOn
      ((glueChart P).symm.trans (glueChart Q)).open_source.uniqueDiffOn,
    OpenPartialHomeomorph.coe_trans]
  intro y hy
  exact (analyticAt_glueChart_trans P Q hy).analyticWithinAt

end Atlas

/-! ## Extraction: from scheme smoothness to a glued patch assignment -/

section Scheme

variable {X : Scheme} (sX : X ⟶ Spec (CommRingCat.of ℂ)) (d : ℕ)

/-- The coordinate ring of any affine chart of a ℂ-scheme whose structure
morphism is smooth of relative dimension `d` is itself smooth of relative
dimension `d` over ℂ: open immersions are smooth of relative dimension `0`,
and relative dimensions add under composition. -/
theorem smoothOfRelativeDimension_chartRing [SmoothOfRelativeDimension d sX]
    (c : Chart sX) : SmoothOfRelativeDimension d (structMor c.A) := by
  have h : SmoothOfRelativeDimension (0 + d) (c.hom ≫ sX) := inferInstance
  rw [c.over, zero_add] at h
  exact h

/-- For a ℂ-scheme whose structure morphism is smooth of relative dimension
`d`, every point of the analytic point-space is the probe of the center of
some glued patch of relative dimension `d`. -/
theorem exists_sPatch_probe_eq [SmoothOfRelativeDimension d sX] (pt : SPoints sX) :
    ∃ P : SPatch sX d, probe sX P.chart.hom P.chart.over P.center = pt := by
  obtain ⟨c, φ, hφ⟩ := exists_probe_eq sX pt
  haveI := smoothOfRelativeDimension_chartRing sX d c
  exact ⟨⟨c, (patchAssignmentOfLocally (locally_of_smoothOfRelativeDimension c.A d)).patch φ,
    φ, (patchAssignmentOfLocally (locally_of_smoothOfRelativeDimension c.A d)).ne_zero φ⟩, hφ⟩

/-- A glued patch assignment extracted, by choice, from smoothness of relative
dimension `d` of the structure morphism. -/
def sPatchAssignmentOfSmooth [SmoothOfRelativeDimension d sX] : SPatchAssignment sX d where
  toPatch pt := (exists_sPatch_probe_eq sX d pt).choose
  probe_center pt := (exists_sPatch_probe_eq sX d pt).choose_spec

/-- The charted-space structure on the analytic point-space of a ℂ-scheme
whose structure morphism is smooth of relative dimension `d`. -/
@[reducible]
def chartedSpaceSPointsSmooth [SmoothOfRelativeDimension d sX] :
    ChartedSpace (Fin d → ℂ) (SPoints sX) :=
  chartedSpaceSPoints (sPatchAssignmentOfSmooth sX d)

/-- **The manifold flag for smooth ℂ-schemes**: if the structure morphism
`sX : X ⟶ Spec ℂ` of a scheme `X` is smooth of relative dimension `d`
(`AlgebraicGeometry.SmoothOfRelativeDimension`) — in particular if `X` is a
smooth quasi-projective variety over ℂ of pure relative dimension `d` — the
analytic space of ℂ-points of `X` is a ℂ-analytic (`ω`) manifold modeled on
`ℂᵈ`, with charts produced over affine opens by the
inverse-function-theorem mechanism from the algebraic Jacobian criterion.
Here `d` is the relative dimension of the smooth structure (on each affine
patch the rank of the Kähler module Ω¹); no Krull-dimension statement is
made. -/
theorem isManifold_sPointsSmooth [SmoothOfRelativeDimension d sX] :
    @IsManifold ℂ _ (Fin d → ℂ) _ _ (Fin d → ℂ) _ 𝓘(ℂ, Fin d → ℂ) ω (SPoints sX) _
      (chartedSpaceSPointsSmooth sX d) :=
  isManifold_sPoints (sPatchAssignmentOfSmooth sX d)

/-- The manifold flag for smooth ℂ-schemes, existence form. -/
theorem exists_chartedSpace_isManifold_sPoints [SmoothOfRelativeDimension d sX] :
    ∃ cs : ChartedSpace (Fin d → ℂ) (SPoints sX),
      @IsManifold ℂ _ (Fin d → ℂ) _ _ (Fin d → ℂ) _ 𝓘(ℂ, Fin d → ℂ) ω
        (SPoints sX) _ cs :=
  ⟨chartedSpaceSPointsSmooth sX d, isManifold_sPointsSmooth sX d⟩

end Scheme

/-! ## Affine sanity anchor -/

section Affine

/-- Sanity anchor: for an affine ℂ-scheme `Spec S` smooth of relative
dimension `d`, the scheme-level analytic point-space (the same space that
`HodgePilot.AnalyticGlue.affineSPointsHomeomorph` identifies with
`CPoints S`) is a ℂ-analytic manifold modeled on `ℂᵈ` — the glued
construction specializes to the affine case. -/
theorem isManifold_sPoints_affine (S : Type) [CommRing S] [Algebra ℂ S] (d : ℕ)
    [SmoothOfRelativeDimension d (structMor S)] :
    @IsManifold ℂ _ (Fin d → ℂ) _ _ (Fin d → ℂ) _ 𝓘(ℂ, Fin d → ℂ) ω
      (SPoints (structMor S)) _ (chartedSpaceSPointsSmooth (structMor S) d) :=
  isManifold_sPointsSmooth (structMor S) d

end Affine

end HodgePilot.ChartsGlue
