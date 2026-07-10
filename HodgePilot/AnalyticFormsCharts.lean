import HodgePilot.DiscResolution
import HodgePilot.ChartsGlue
import HodgePilot.PolydiscPoincare

/-! # The chartwise analytic de Rham complex on the analytic point-space of a
# ℂ-scheme

Statement-assembly stage SA.S3 (gaga stage GG.S2, general case): the analytic
de Rham complex as a complex of abelian sheaves on the analytic point-space
`SPoints sX` of a scheme over ℂ carrying glued charts
(`HodgePilot.ChartsGlue`), together with its augmentation from the constant
sheaf `ℂ`, and the chart-restriction comparison with the model-space complex
of `HodgePilot.StalkDetect`.

**The carrier (phase-0 probe record).**  A section of `Ω^p_an` over an open
`U ⊆ SPoints sX` is an *atlas-compatible family*: one model-space section of
`HodgePilot.StalkDetect.formSheafAb d p` over the chart image
`imageOpen c U = c '' (c.source ∩ U)` for **every** glued chart `c`
(`GluedChart sX d`, the *small* subtype of `OpenPartialHomeomorph`s arising
from glued patches — the atlas of `ChartsGlue.chartedSpaceSPoints`,
independent of any patch assignment), compatible across charts by pullback of
alternating forms along the transition maps (`compContinuousLinearMap` at the
`fderiv` of the transition).  This is "Design A" of the SA.S3 brief; the
probe compiled the presheaf squares, the d-gate (`extDeriv_pullback`
transports the compatibility), and the pullback analyticity
(`DifferentiableAt.continuousAlternatingMapCompContinuousLinearMap` +
`HodgePilot.PolydiscPoincare.analyticOnNhd_of_differentiableOn`), so the
fallback "Design B" (pointwise values in a preferred chart) was not needed.
Values stay in the pin's differential-forms layer verbatim — no bespoke
carrier anywhere, exactly as `wall1_poincare_design_memo.md` §4.2 demands, so
`extDeriv_pullback` and the whole model-space calculus of
`HodgePilot.StalkDetect` apply componentwise.

**What is constructed.**

* `GluedChart`, `imageOpen`, `analyticAt_transFun`,
  `exists_gluedChart_mem_source` — the small chart index, chart images of
  opens, the cross-chart transition analyticity re-exported from
  `HodgePilot.ChartsGlue.analyticAt_glueChart_trans`, and the covering
  statement: for a structure morphism smooth of relative dimension `d`,
  every point of `SPoints sX` lies in the source of some glued chart;
* `IsCompat`, `compatSubgroup`, `formPresheafChartsAb`, `formSheafChartsAb` —
  the compatible families, their abelian groups, the presheaf of abelian
  groups, and **the sheaf `Ω^p_an(X_an)`** (sheaf condition proved
  componentwise from the model sheaf via unique gluing);
* `dPresheafChartsAb`, `dSheafFormsCharts` — the exterior derivative,
  componentwise `StalkDetect.dSection` (the local-extension idiom), a
  morphism of sheaves with `d ≫ d = 0`; the compatibility of the family of
  derivatives is `isCompat_dSection`, i.e. `extDeriv_pullback`;
* `analyticDeRhamComplexChartsN` / `analyticDeRhamComplexChartsZ` — **the
  chartwise analytic de Rham complex** (ℕ-indexed, and ℤ-reindexed for the
  hypercohomology machinery of `HodgePilot.Hyper`);
* `augmentCharts` / `augmentCharts_comp_d` / `augmentSingleCharts` — the
  augmentation from the constant sheaf `ℂ`
  (`HodgePilot.Betti.bettiSheafC`), killed by `d`, and its packaging as a
  chain map `ℂ_const[0] ⟶ Ω^•_an` by the degree-0 single-complex device of
  `HodgePilot.DiscResolution` (the same packaging as
  `HodgePilot.HodgePredicateAn.augmentSingle` on the model space);
* `chartSectionEquiv` (with `pullbackFamily`, `chartSectionEquiv_map`,
  `chartSectionEquiv_dSection`, `chartSectionEquiv_augment`) — **the
  chart-restriction comparison**: over any open `U` contained in the source
  of a glued chart `c`, sections of the chartwise sheaf are additively
  equivalent to sections of the model sheaf
  `StalkDetect.formSheafAb d p` over `imageOpen c U`, naturally in `U`,
  compatibly with `d` and with the augmentations (the latter three squares
  are definitional: the equivalence is the `c`-component projection).  The
  inverse direction realizes a model section as the family of its pullbacks
  along all transitions; its analyticity is the several-variables
  differentiable-implies-analytic theorem of stage SCV-3.

## Claim discipline

This file constructs **a complex and an augmentation and a chart-restriction
comparison of sections, nothing more**.  No exactness, no resolution
statement, no Poincaré lemma, and no quasi-isomorphism is stated, proved,
claimed, or implied at `SPoints`-scope — in particular `augmentSingleCharts`
is a *constructed chain map* and nothing here asserts it is a
quasi-isomorphism.  The resolution proven in this development lives on the
model space `ℂⁿ` and nowhere broader (`HodgePilot.PolydiscResolution`,
cited only at that scope).  No comparison of any kind with any algebraic or
singular theory is stated or implied: both sides of `chartSectionEquiv` are
analytic-side sheaf-theoretic objects, related by restriction along a chart
of the same space.  "Analytic point-space" means exactly
`HodgePilot.Analytic.SPoints` with its final topology, as calibrated in
`HodgePilot.AnalyticGlue` — no analytification functor and no analytic-space
structure is claimed; manifold language enters only through the shipped
charted-space flags of `HodgePilot.ChartsGlue`.  "Betti" names the constant
abelian sheaf of `HodgePilot.Betti` and nothing else — no singular
cohomology appears.  Nothing here makes the Hodge conjecture statable.

## Credits

The differential-forms layer (`extDeriv`, `extDeriv_pullback`,
`compContinuousLinearMap` and its calculus) is Mathlib's 2025 normed-space
forms layer (Kudryashov–Lindauer–Wieser); the charts and their transition
analyticity are `HodgePilot.ChartsGlue` on `HodgePilot.AnalyticGlue`; the
model-space sheaf layer mirrored componentwise is `HodgePilot.StalkDetect`;
the several-variables differentiable-implies-analytic input is
`HodgePilot.PolydiscPoincare` (stage SCV-3) on the stage-2 polydisc Cauchy
theory; the sheaf-condition transport is Mathlib's unique-gluing API.
-/

open CategoryTheory Category Limits Opposite TopologicalSpace HomologicalComplex
open HodgePilot.Analytic HodgePilot.ChartsGlue HodgePilot.StalkDetect
open AlgebraicGeometry

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 1000000

noncomputable section

namespace HodgePilot.AnalyticFormsCharts

variable {X : Scheme} {sX : X ⟶ Spec (CommRingCat.of ℂ)} {d : ℕ}

/-! ## Glued charts as a small index, and chart images of opens -/

/-- The glued charts of the analytic point-space, as a *small* type: the
subtype of `OpenPartialHomeomorph (SPoints sX) (Fin d → ℂ)` cut out by "is
the glued chart of some glued patch".  (`ChartsGlue.SPatch sX d` itself lives
in `Type 1`; the chart, an `OpenPartialHomeomorph` between `Type 0` spaces,
does not — and the atlas of `ChartsGlue.chartedSpaceSPoints` is exactly the
image of `glueChart`, independent of the patch assignment.)  Sections of the
chartwise sheaves below quantify over **all** glued charts, never a preferred
one. -/
def GluedChart (sX : X ⟶ Spec (CommRingCat.of ℂ)) (d : ℕ) : Type :=
  {c : OpenPartialHomeomorph (SPoints sX) (Fin d → ℂ) // ∃ P : SPatch sX d, c = glueChart P}

/-- The model image of an open set through a glued chart: the open subset
`c '' (c.source ∩ U)` of `ℂᵈ`. -/
def imageOpen (c : GluedChart sX d) (U : Opens (TopCat.of (SPoints sX))) :
    Opens (TopCat.of (Fin d → ℂ)) :=
  ⟨c.1 '' (c.1.source ∩ (U : Set (SPoints sX))),
    c.1.isOpen_image_source_inter U.isOpen⟩

lemma imageOpen_coe (c : GluedChart sX d) (U : Opens (TopCat.of (SPoints sX))) :
    (imageOpen c U : Set (Fin d → ℂ)) =
      c.1.target ∩ ⇑c.1.symm ⁻¹' (U : Set (SPoints sX)) :=
  c.1.image_source_inter_eq' (U : Set (SPoints sX))

lemma mem_imageOpen_iff (c : GluedChart sX d) {U : Opens (TopCat.of (SPoints sX))}
    {y : Fin d → ℂ} :
    y ∈ imageOpen c U ↔ y ∈ c.1.target ∧ c.1.symm y ∈ U := by
  have h : y ∈ imageOpen c U ↔ y ∈ (imageOpen c U : Set (Fin d → ℂ)) := Iff.rfl
  rw [h, imageOpen_coe]
  exact Set.mem_inter_iff _ _ _

lemma mem_target_of_mem_imageOpen {c : GluedChart sX d}
    {U : Opens (TopCat.of (SPoints sX))} {y : Fin d → ℂ} (hy : y ∈ imageOpen c U) :
    y ∈ c.1.target :=
  ((mem_imageOpen_iff c).mp hy).1

lemma symm_mem_of_mem_imageOpen {c : GluedChart sX d}
    {U : Opens (TopCat.of (SPoints sX))} {y : Fin d → ℂ} (hy : y ∈ imageOpen c U) :
    c.1.symm y ∈ U :=
  ((mem_imageOpen_iff c).mp hy).2

lemma mem_imageOpen_of_source (c : GluedChart sX d) {U : Opens (TopCat.of (SPoints sX))}
    {x : SPoints sX} (hx : x ∈ c.1.source) (hxU : x ∈ U) :
    c.1 x ∈ imageOpen c U :=
  ⟨x, ⟨hx, hxU⟩, rfl⟩

/-- The transition point of a point of `imageOpen c₂ U` lies in
`imageOpen c₁ U` when the read-back lies in the source of `c₁` (stated at the
composite-applied spelling used throughout the compatibility calculus). -/
lemma transition_mem_imageOpen {c₁ c₂ : GluedChart sX d}
    {U : Opens (TopCat.of (SPoints sX))} {y : Fin d → ℂ} (hy : y ∈ imageOpen c₂ U)
    (hsrc : c₂.1.symm y ∈ c₁.1.source) :
    (⇑c₁.1 ∘ ⇑c₂.1.symm) y ∈ imageOpen c₁ U :=
  mem_imageOpen_of_source c₁ hsrc (symm_mem_of_mem_imageOpen hy)

lemma imageOpen_mono (c : GluedChart sX d) {U V : Opens (TopCat.of (SPoints sX))}
    (hUV : U ≤ V) : imageOpen c U ≤ imageOpen c V := by
  intro y hy
  rw [mem_imageOpen_iff] at hy ⊢
  exact ⟨hy.1, hUV hy.2⟩

lemma imageOpen_iSup_le {ι : Type} (c : GluedChart sX d)
    (U : ι → Opens (TopCat.of (SPoints sX))) :
    imageOpen c (iSup U) ≤ ⨆ i, imageOpen c (U i) := by
  intro y hy
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (symm_mem_of_mem_imageOpen hy)
  exact Opens.mem_iSup.mpr
    ⟨i, (mem_imageOpen_iff c).mpr ⟨mem_target_of_mem_imageOpen hy, hi⟩⟩

/-- **Glued charts cover the analytic point-space of a smooth ℂ-scheme**: if
the structure morphism is smooth of relative dimension `d`, every point lies
in the source of some glued chart (`ChartsGlue.exists_sPatch_probe_eq`).
This is the nonvacuity statement for the chartwise sheaves below: under
smoothness, every point of `SPoints sX` is seen by the compatible families. -/
theorem exists_gluedChart_mem_source (sX : X ⟶ Spec (CommRingCat.of ℂ)) (d : ℕ)
    [SmoothOfRelativeDimension d sX] (x : SPoints sX) :
    ∃ c : GluedChart sX d, x ∈ c.1.source := by
  obtain ⟨P, hP⟩ := exists_sPatch_probe_eq sX d x
  exact ⟨⟨glueChart P, ⟨P, rfl⟩⟩, hP ▸ mem_glueChart_source_center P⟩

/-- **Cross-chart transition analyticity at the glued-chart subtype**: the
transition `⇑c₁ ∘ ⇑c₂.symm` between any two glued charts is ℂ-analytic at
every point of the target of `c₂` whose read-back lies in the source of `c₁`
(re-export of `HodgePilot.ChartsGlue.analyticAt_glueChart_trans`). -/
theorem analyticAt_transFun (c₁ c₂ : GluedChart sX d) {y : Fin d → ℂ}
    (hyt : y ∈ c₂.1.target) (hys : c₂.1.symm y ∈ c₁.1.source) :
    AnalyticAt ℂ (⇑c₁.1 ∘ ⇑c₂.1.symm) y := by
  obtain ⟨P₂, hP₂⟩ := c₂.2
  obtain ⟨P₁, hP₁⟩ := c₁.2
  rw [hP₂] at hyt hys
  rw [hP₁] at hys
  rw [hP₁, hP₂]
  refine analyticAt_glueChart_trans P₂ P₁ ?_
  rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source]
  exact ⟨hyt, hys⟩

/-! ## Compatible families: the sections of `Ω^p_an(X_an)`

A family assigns to every glued chart a model-space `p`-form section over the
chart image; compatibility is pullback along transitions.  Value lemmas for
the extension-by-junk of sums, zero, negation, and the
`compContinuousLinearMap` algebra feed the subgroup structure. -/

/-- **Design-A compatibility**: a family of model `p`-form sections (one over
each glued chart's image of `U`) is compatible if, whenever a point of the
`c₂`-image reads back into the source of `c₁`, the `c₂`-component is the
pullback of the `c₁`-component along the transition map `⇑c₁ ∘ ⇑c₂.symm` —
the transformation law of differential forms, at the pin's
`compContinuousLinearMap`/`fderiv` spelling. -/
def IsCompat (p : ℕ) (U : Opens (TopCat.of (SPoints sX)))
    (s : ∀ c : GluedChart sX d,
      (omegaSheaf d (FormSpace d p)).presheaf.obj (op (imageOpen c U))) : Prop :=
  ∀ (c₁ c₂ : GluedChart sX d) (y : Fin d → ℂ), y ∈ imageOpen c₂ U →
    c₂.1.symm y ∈ c₁.1.source →
    sectionExtendV (s c₂) y =
      (sectionExtendV (s c₁) ((⇑c₁.1 ∘ ⇑c₂.1.symm) y)).compContinuousLinearMap
        (fderiv ℂ (⇑c₁.1 ∘ ⇑c₂.1.symm) y)

section ValueLemmas

variable {n : ℕ} {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W]

lemma sectionExtendV_add {U : Opens (TopCat.of (Fin n → ℂ))}
    (f g : (omegaSheaf n W).presheaf.obj (op U)) (y : Fin n → ℂ) :
    sectionExtendV (f + g) y = sectionExtendV f y + sectionExtendV g y := by
  by_cases hy : y ∈ U
  · rw [sectionExtendV_apply_of_mem _ hy, sectionExtendV_apply_of_mem f hy,
      sectionExtendV_apply_of_mem g hy]
    rfl
  · simp only [sectionExtendV, dif_neg hy, add_zero]

lemma sectionExtendV_zero {U : Opens (TopCat.of (Fin n → ℂ))} (y : Fin n → ℂ) :
    sectionExtendV (0 : (omegaSheaf n W).presheaf.obj (op U)) y = 0 := by
  by_cases hy : y ∈ U
  · rw [sectionExtendV_apply_of_mem _ hy]; rfl
  · exact dif_neg hy

lemma sectionExtendV_neg {U : Opens (TopCat.of (Fin n → ℂ))}
    (f : (omegaSheaf n W).presheaf.obj (op U)) (y : Fin n → ℂ) :
    sectionExtendV (-f) y = -sectionExtendV f y := by
  by_cases hy : y ∈ U
  · rw [sectionExtendV_apply_of_mem _ hy, sectionExtendV_apply_of_mem f hy]; rfl
  · simp only [sectionExtendV, dif_neg hy, neg_zero]

end ValueLemmas

section CompCLMAlgebra

variable {E E' F G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup E'] [NormedSpace ℂ E']
  [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G]

lemma add_compContinuousLinearMap {q : ℕ} (φ ψ : F [⋀^Fin q]→L[ℂ] G) (L : E →L[ℂ] F) :
    (φ + ψ).compContinuousLinearMap L =
      φ.compContinuousLinearMap L + ψ.compContinuousLinearMap L := by
  ext m
  simp [ContinuousAlternatingMap.compContinuousLinearMap_apply]

lemma zero_compContinuousLinearMap {q : ℕ} (L : E →L[ℂ] F) :
    (0 : F [⋀^Fin q]→L[ℂ] G).compContinuousLinearMap L = 0 := by
  ext m
  simp [ContinuousAlternatingMap.compContinuousLinearMap_apply]

lemma neg_compContinuousLinearMap {q : ℕ} (φ : F [⋀^Fin q]→L[ℂ] G) (L : E →L[ℂ] F) :
    (-φ).compContinuousLinearMap L = -(φ.compContinuousLinearMap L) := by
  ext m
  simp [ContinuousAlternatingMap.compContinuousLinearMap_apply]

/-- Pullback along a composite is the composite of pullbacks. -/
lemma compContinuousLinearMap_comp {q : ℕ} (φ : F [⋀^Fin q]→L[ℂ] G)
    (A : E' →L[ℂ] F) (B : E →L[ℂ] E') :
    (φ.compContinuousLinearMap A).compContinuousLinearMap B =
      φ.compContinuousLinearMap (A.comp B) := by
  ext m
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply,
    ContinuousLinearMap.coe_comp, Function.comp_assoc]

/-- Pullback along the identity is the identity. -/
lemma compContinuousLinearMap_id {q : ℕ} (φ : F [⋀^Fin q]→L[ℂ] G) :
    φ.compContinuousLinearMap (ContinuousLinearMap.id ℂ F) = φ := by
  ext m
  simp [ContinuousAlternatingMap.compContinuousLinearMap_apply]

/-- `0`-forms pull back identically (there are no arguments to precompose). -/
lemma constOfIsEmpty_compContinuousLinearMap (z : G) (L : E →L[ℂ] F) :
    (ContinuousAlternatingMap.constOfIsEmpty ℂ F (Fin 0) z).compContinuousLinearMap L =
      ContinuousAlternatingMap.constOfIsEmpty ℂ E (Fin 0) z := by
  ext m
  simp [ContinuousAlternatingMap.compContinuousLinearMap_apply]

end CompCLMAlgebra

/-- The compatible families, as a subgroup of the product of the model
section groups over all glued charts. -/
def compatSubgroup (sX : X ⟶ Spec (CommRingCat.of ℂ)) (d p : ℕ)
    (U : Opens (TopCat.of (SPoints sX))) :
    AddSubgroup (∀ c : GluedChart sX d,
      (omegaSheaf d (FormSpace d p)).presheaf.obj (op (imageOpen c U))) where
  carrier := {s | IsCompat p U s}
  add_mem' := by
    intro s t hs ht c₁ c₂ y hy hsrc
    simp only [Pi.add_apply]
    rw [sectionExtendV_add, sectionExtendV_add, hs c₁ c₂ y hy hsrc,
      ht c₁ c₂ y hy hsrc, add_compContinuousLinearMap]
  zero_mem' := by
    intro c₁ c₂ y hy hsrc
    simp only [Pi.zero_apply]
    rw [sectionExtendV_zero, sectionExtendV_zero, zero_compContinuousLinearMap]
  neg_mem' := by
    intro s hs c₁ c₂ y hy hsrc
    simp only [Pi.neg_apply]
    rw [sectionExtendV_neg, sectionExtendV_neg, hs c₁ c₂ y hy hsrc,
      neg_compContinuousLinearMap]

/-- Componentwise restriction preserves compatibility (the model restriction
does not change values on the smaller open, and the transition point of a
point of the smaller image lies in the smaller image). -/
lemma isCompat_map {p : ℕ} {U V : Opens (TopCat.of (SPoints sX))} (hVU : V ≤ U)
    {s : ∀ c : GluedChart sX d,
      (omegaSheaf d (FormSpace d p)).presheaf.obj (op (imageOpen c U))}
    (hs : IsCompat p U s) :
    IsCompat p V (fun c => (omegaSheaf d (FormSpace d p)).presheaf.map
      (homOfLE (imageOpen_mono c hVU)).op (s c)) := by
  intro c₁ c₂ y hy hsrc
  calc sectionExtendV ((omegaSheaf d (FormSpace d p)).presheaf.map
        (homOfLE (imageOpen_mono c₂ hVU)).op (s c₂)) y
      = sectionExtendV (s c₂) y :=
        sectionExtendV_map_eq (imageOpen_mono c₂ hVU) (s c₂) hy
    _ = (sectionExtendV (s c₁) ((⇑c₁.1 ∘ ⇑c₂.1.symm) y)).compContinuousLinearMap
          (fderiv ℂ (⇑c₁.1 ∘ ⇑c₂.1.symm) y) :=
        hs c₁ c₂ y (imageOpen_mono c₂ hVU hy) hsrc
    _ = (sectionExtendV ((omegaSheaf d (FormSpace d p)).presheaf.map
            (homOfLE (imageOpen_mono c₁ hVU)).op (s c₁))
              ((⇑c₁.1 ∘ ⇑c₂.1.symm) y)).compContinuousLinearMap
          (fderiv ℂ (⇑c₁.1 ∘ ⇑c₂.1.symm) y) :=
        congrArg (fun φ => φ.compContinuousLinearMap (fderiv ℂ (⇑c₁.1 ∘ ⇑c₂.1.symm) y))
          (sectionExtendV_map_eq (imageOpen_mono c₁ hVU) (s c₁)
            (transition_mem_imageOpen hy hsrc)).symm

/-- Componentwise restriction as an additive hom of compatible-family
groups. -/
def restrictCompatHom (sX : X ⟶ Spec (CommRingCat.of ℂ)) (d p : ℕ)
    {U V : Opens (TopCat.of (SPoints sX))} (hVU : V ≤ U) :
    ↥(compatSubgroup sX d p U) →+ ↥(compatSubgroup sX d p V) :=
  AddMonoidHom.mk'
    (fun s => ⟨fun c => (omegaSheaf d (FormSpace d p)).presheaf.map
      (homOfLE (imageOpen_mono c hVU)).op (s.1 c), isCompat_map hVU s.2⟩)
    (fun _ _ => rfl)

/-! ## The presheaf and the sheaf `Ω^p_an(X_an)` -/

/-- **The presheaf of chartwise holomorphic `p`-forms** on the analytic
point-space: over `U`, the compatible families of model `p`-form sections
over the chart images of `U`; restriction is componentwise model
restriction. -/
def formPresheafChartsAb (sX : X ⟶ Spec (CommRingCat.of ℂ)) (d p : ℕ) :
    TopCat.Presheaf AddCommGrpCat (TopCat.of (SPoints sX)) where
  obj U := AddCommGrpCat.of ↥(compatSubgroup sX d p (unop U))
  map h := AddCommGrpCat.ofHom (restrictCompatHom sX d p (leOfHom h.unop))
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Components of the restriction, definitionally. -/
lemma formPresheafChartsAb_map_apply (sX : X ⟶ Spec (CommRingCat.of ℂ)) (d p : ℕ)
    {U V : (Opens (TopCat.of (SPoints sX)))ᵒᵖ} (h : U ⟶ V)
    (s : ToType ((formPresheafChartsAb sX d p).obj U)) (c : GluedChart sX d) :
    ((formPresheafChartsAb sX d p).map h s).1 c =
      (omegaSheaf d (FormSpace d p)).presheaf.map
        (homOfLE (imageOpen_mono c (leOfHom h.unop))).op (s.1 c) :=
  rfl

/-- **The sheaf condition, by componentwise unique gluing in the model
sheaf**: a compatible (in the covering sense) family of chartwise sections
glues uniquely — at every fixed glued chart the components glue uniquely in
the model sheaf `omegaSheaf`, and the glued family inherits the cross-chart
compatibility because compatibility is a pointwise condition and every point
of a chart image of `⨆ i, U i` is a point of a chart image of some `U i`. -/
theorem isSheafUniqueGluing_formPresheafChartsAb (sX : X ⟶ Spec (CommRingCat.of ℂ))
    (d p : ℕ) : (formPresheafChartsAb sX d p).IsSheafUniqueGluing := by
  intro ι U sf hsf
  -- componentwise compatibility in the model sheaf
  have hcomp : ∀ c : GluedChart sX d,
      TopCat.Presheaf.IsCompatible (omegaSheaf d (FormSpace d p)).presheaf
        (fun i => imageOpen c (U i)) (fun i => (sf i).1 c) := by
    intro c i j
    refine Subtype.ext (funext fun y => ?_)
    have hyi : y.1 ∈ imageOpen c (U i) :=
      (inf_le_left : imageOpen c (U i) ⊓ imageOpen c (U j) ≤ _) y.2
    have hyj : y.1 ∈ imageOpen c (U j) :=
      (inf_le_right : imageOpen c (U i) ⊓ imageOpen c (U j) ≤ _) y.2
    have hyij : y.1 ∈ imageOpen c (U i ⊓ U j) :=
      (mem_imageOpen_iff c).mpr ⟨mem_target_of_mem_imageOpen hyi,
        symm_mem_of_mem_imageOpen hyi, symm_mem_of_mem_imageOpen hyj⟩
    exact congrArg (fun t => (t.1 c).1
      (⟨y.1, hyij⟩ : ↥(imageOpen c (U i ⊓ U j)))) (hsf i j)
  -- the componentwise unique gluings
  have hglue : ∀ c : GluedChart sX d,
      ∃! g : (omegaSheaf d (FormSpace d p)).presheaf.obj (op (imageOpen c (iSup U))),
        ∀ i : ι, (omegaSheaf d (FormSpace d p)).presheaf.map
          (homOfLE (imageOpen_mono c (le_iSup U i))).op g = (sf i).1 c :=
    fun c => (omegaSheaf d (FormSpace d p)).existsUnique_gluing'
      (fun i => imageOpen c (U i)) (imageOpen c (iSup U))
      (fun i => homOfLE (imageOpen_mono c (le_iSup U i)))
      (imageOpen_iSup_le c U) (fun i => (sf i).1 c) (hcomp c)
  -- the glued family and its compatibility
  have hspec : ∀ (c : GluedChart sX d) (i : ι),
      (omegaSheaf d (FormSpace d p)).presheaf.map
        (homOfLE (imageOpen_mono c (le_iSup U i))).op (hglue c).exists.choose =
      (sf i).1 c :=
    fun c => (hglue c).exists.choose_spec
  have hcompat : IsCompat p (iSup U) (fun c => (hglue c).exists.choose) := by
    intro c₁ c₂ y hy hsrc
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (symm_mem_of_mem_imageOpen hy)
    have hy_i : y ∈ imageOpen c₂ (U i) :=
      (mem_imageOpen_iff c₂).mpr ⟨mem_target_of_mem_imageOpen hy, hi⟩
    have ht_i : (⇑c₁.1 ∘ ⇑c₂.1.symm) y ∈ imageOpen c₁ (U i) :=
      transition_mem_imageOpen hy_i hsrc
    have e₂ : sectionExtendV ((sf i).1 c₂) y =
        sectionExtendV (hglue c₂).exists.choose y := by
      have h := sectionExtendV_map_eq (imageOpen_mono c₂ (le_iSup U i))
        (hglue c₂).exists.choose hy_i
      rw [hspec c₂ i] at h
      exact h
    have e₁ : sectionExtendV ((sf i).1 c₁) ((⇑c₁.1 ∘ ⇑c₂.1.symm) y) =
        sectionExtendV (hglue c₁).exists.choose ((⇑c₁.1 ∘ ⇑c₂.1.symm) y) := by
      have h := sectionExtendV_map_eq (imageOpen_mono c₁ (le_iSup U i))
        (hglue c₁).exists.choose ht_i
      rw [hspec c₁ i] at h
      exact h
    calc sectionExtendV (hglue c₂).exists.choose y
        = sectionExtendV ((sf i).1 c₂) y := e₂.symm
      _ = (sectionExtendV ((sf i).1 c₁) ((⇑c₁.1 ∘ ⇑c₂.1.symm) y)).compContinuousLinearMap
            (fderiv ℂ (⇑c₁.1 ∘ ⇑c₂.1.symm) y) := (sf i).2 c₁ c₂ y hy_i hsrc
      _ = (sectionExtendV (hglue c₁).exists.choose
            ((⇑c₁.1 ∘ ⇑c₂.1.symm) y)).compContinuousLinearMap
            (fderiv ℂ (⇑c₁.1 ∘ ⇑c₂.1.symm) y) :=
          congrArg (fun φ => φ.compContinuousLinearMap
            (fderiv ℂ (⇑c₁.1 ∘ ⇑c₂.1.symm) y)) e₁
  refine ⟨⟨fun c => (hglue c).exists.choose, hcompat⟩, fun i => ?_, fun t ht => ?_⟩
  · -- gluing property
    exact Subtype.ext (funext fun c => hspec c i)
  · -- uniqueness
    refine Subtype.ext (funext fun c => ?_)
    refine (hglue c).unique (fun i => ?_) (fun i => hspec c i)
    exact congrArg (fun z => z.1 c) (ht i)

/-- **`Ω^p_an(X_an)`: the sheaf of chartwise holomorphic `p`-forms** on the
analytic point-space of a ℂ-scheme, as a sheaf of abelian groups on the site
of opens. -/
def formSheafChartsAb (sX : X ⟶ Spec (CommRingCat.of ℂ)) (d p : ℕ) :
    Sheaf (Opens.grothendieckTopology (TopCat.of (SPoints sX))) AddCommGrpCat :=
  ⟨formPresheafChartsAb sX d p,
    (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing _).mpr
      (isSheafUniqueGluing_formPresheafChartsAb sX d p)⟩

lemma formSheafChartsAb_obj (sX : X ⟶ Spec (CommRingCat.of ℂ)) (d p : ℕ)
    (U : (Opens (TopCat.of (SPoints sX)))ᵒᵖ) :
    (formSheafChartsAb sX d p).obj.obj U =
      AddCommGrpCat.of ↥(compatSubgroup sX d p (unop U)) := rfl

/-! ## The exterior derivative and the chartwise complex -/

/-- **The d-gate**: componentwise `dSection` preserves cross-chart
compatibility — the exterior derivative commutes with pullback
(`extDeriv_pullback`), so the family of chartwise exterior derivatives obeys
the same transformation law. -/
theorem isCompat_dSection {p : ℕ} {U : Opens (TopCat.of (SPoints sX))}
    {s : ∀ c : GluedChart sX d,
      (omegaSheaf d (FormSpace d p)).presheaf.obj (op (imageOpen c U))}
    (hs : IsCompat p U s) :
    IsCompat (p + 1) U (fun c => dSection (s c)) := by
  intro c₁ c₂ y₀ hy₀ hsrc
  -- the open neighbourhood of `y₀` where the compatibility hypothesis applies
  have hNopen : IsOpen ((imageOpen c₂ U : Set (Fin d → ℂ)) ∩
      (c₂.1.target ∩ ⇑c₂.1.symm ⁻¹' c₁.1.source)) :=
    (imageOpen c₂ U).isOpen.inter (c₂.1.isOpen_inter_preimage_symm c₁.1.open_source)
  have hy₀N : y₀ ∈ (imageOpen c₂ U : Set (Fin d → ℂ)) ∩
      (c₂.1.target ∩ ⇑c₂.1.symm ⁻¹' c₁.1.source) :=
    ⟨hy₀, mem_target_of_mem_imageOpen hy₀, hsrc⟩
  -- on that neighbourhood, the `c₂`-section is the pullback of the `c₁`-section
  have hfeq : sectionExtendV (s c₂) =ᶠ[nhds y₀]
      fun y => (sectionExtendV (s c₁) ((⇑c₁.1 ∘ ⇑c₂.1.symm) y)).compContinuousLinearMap
        (fderiv ℂ (⇑c₁.1 ∘ ⇑c₂.1.symm) y) :=
    Filter.eventuallyEq_of_mem (hNopen.mem_nhds hy₀N)
      (fun y hy => hs c₁ c₂ y hy.1 hy.2.2)
  have hmem₁ : (⇑c₁.1 ∘ ⇑c₂.1.symm) y₀ ∈ imageOpen c₁ U :=
    transition_mem_imageOpen hy₀ hsrc
  have hτan : AnalyticAt ℂ (⇑c₁.1 ∘ ⇑c₂.1.symm) y₀ :=
    analyticAt_transFun c₁ c₂ (mem_target_of_mem_imageOpen hy₀) hsrc
  have hω : DifferentiableAt ℂ (sectionExtendV (s c₁)) ((⇑c₁.1 ∘ ⇑c₂.1.symm) y₀) :=
    (analyticOnNhd_sectionExtendV (s c₁) _ hmem₁).differentiableAt
  have h₂ : sectionExtendV (dSection (s c₂)) y₀ = extDeriv (sectionExtendV (s c₂)) y₀ :=
    sectionExtendV_apply_of_mem (dSection (s c₂)) hy₀
  have h₁ : sectionExtendV (dSection (s c₁)) ((⇑c₁.1 ∘ ⇑c₂.1.symm) y₀) =
      extDeriv (sectionExtendV (s c₁)) ((⇑c₁.1 ∘ ⇑c₂.1.symm) y₀) :=
    sectionExtendV_apply_of_mem (dSection (s c₁)) hmem₁
  have hmain : extDeriv (sectionExtendV (s c₂)) y₀ =
      (extDeriv (sectionExtendV (s c₁)) ((⇑c₁.1 ∘ ⇑c₂.1.symm) y₀)).compContinuousLinearMap
        (fderiv ℂ (⇑c₁.1 ∘ ⇑c₂.1.symm) y₀) :=
    hfeq.extDeriv_eq.trans (extDeriv_pullback (r := 2) hω (hτan.contDiffAt)
      (minSmoothness_of_isRCLikeNormedField (𝕜 := ℂ)).le)
  exact (h₂.trans hmain).trans
    (congrArg (fun φ => φ.compContinuousLinearMap (fderiv ℂ (⇑c₁.1 ∘ ⇑c₂.1.symm) y₀))
      h₁.symm)

/-- The exterior derivative as a morphism of chartwise-forms presheaves
(componentwise `StalkDetect.dSection`). -/
def dPresheafChartsAb (sX : X ⟶ Spec (CommRingCat.of ℂ)) (d p : ℕ) :
    formPresheafChartsAb sX d p ⟶ formPresheafChartsAb sX d (p + 1) where
  app U := AddCommGrpCat.ofHom
    (AddMonoidHom.mk' (fun s => ⟨fun c => dSection (s.1 c), isCompat_dSection s.2⟩)
      (fun s t => Subtype.ext (funext fun c => dSection_add (s.1 c) (t.1 c))))
  naturality U V i := by
    ext s
    refine Subtype.ext (funext fun c => ?_)
    exact dSection_map (imageOpen_mono c (leOfHom i.unop)) (s.1 c)

/-- **The exterior derivative as a morphism of sheaves**
`Ω^p_an(X_an) ⟶ Ω^{p+1}_an(X_an)`. -/
def dSheafFormsCharts (sX : X ⟶ Spec (CommRingCat.of ℂ)) (d p : ℕ) :
    formSheafChartsAb sX d p ⟶ formSheafChartsAb sX d (p + 1) :=
  ⟨dPresheafChartsAb sX d p⟩

theorem dSheafFormsCharts_comp_dSheafFormsCharts (sX : X ⟶ Spec (CommRingCat.of ℂ))
    (d p : ℕ) :
    dSheafFormsCharts sX d p ≫ dSheafFormsCharts sX d (p + 1) = 0 := by
  apply Sheaf.hom_ext
  show dPresheafChartsAb sX d p ≫ dPresheafChartsAb sX d (p + 1) = 0
  ext U s
  exact Subtype.ext (funext fun c => dSection_dSection (s.1 c))

/-- **The chartwise analytic de Rham complex** of abelian sheaves on the
analytic point-space (ℕ-indexed). -/
def analyticDeRhamComplexChartsN (sX : X ⟶ Spec (CommRingCat.of ℂ)) (d : ℕ) :
    CochainComplex (Sheaf (Opens.grothendieckTopology (TopCat.of (SPoints sX)))
      AddCommGrpCat) ℕ :=
  CochainComplex.of (fun p => formSheafChartsAb sX d p)
    (fun p => dSheafFormsCharts sX d p)
    (fun p => dSheafFormsCharts_comp_dSheafFormsCharts sX d p)

@[simp] theorem analyticDeRhamComplexChartsN_X (sX : X ⟶ Spec (CommRingCat.of ℂ))
    (d p : ℕ) :
    (analyticDeRhamComplexChartsN sX d).X p = formSheafChartsAb sX d p := rfl

theorem analyticDeRhamComplexChartsN_d (sX : X ⟶ Spec (CommRingCat.of ℂ)) (d p : ℕ) :
    (analyticDeRhamComplexChartsN sX d).d p (p + 1) = dSheafFormsCharts sX d p :=
  CochainComplex.of_d (fun q => formSheafChartsAb sX d q)
    (fun q => dSheafFormsCharts sX d q) p

theorem analyticDeRhamComplexChartsN_d_zero_one (sX : X ⟶ Spec (CommRingCat.of ℂ))
    (d : ℕ) :
    (analyticDeRhamComplexChartsN sX d).d 0 1 = dSheafFormsCharts sX d 0 :=
  CochainComplex.of_d (fun q => formSheafChartsAb sX d q)
    (fun q => dSheafFormsCharts sX d q) 0

/-- The chartwise analytic de Rham complex, reindexed over `ℤ` (zero in
negative degrees), ready for the hypercohomology machinery of
`HodgePilot.Hyper`. -/
def analyticDeRhamComplexChartsZ (sX : X ⟶ Spec (CommRingCat.of ℂ)) (d : ℕ) :
    CochainComplex (Sheaf (Opens.grothendieckTopology (TopCat.of (SPoints sX)))
      AddCommGrpCat) ℤ :=
  Hyper.reindexZ (analyticDeRhamComplexChartsN sX d)

/-! ## The augmentation from the constant sheaf `ℂ` -/

/-- The constant `0`-form family with value `z`: over every chart image, the
constant model `0`-form section.  It is compatible: `0`-forms pull back
identically. -/
def constFamily (sX : X ⟶ Spec (CommRingCat.of ℂ)) (d : ℕ)
    (U : Opens (TopCat.of (SPoints sX))) (z : ℂ) :
    ↥(compatSubgroup sX d 0 U) :=
  ⟨fun c => constFormSection d (op (imageOpen c U)) z, by
    intro c₁ c₂ y hy hsrc
    rw [sectionExtendV_apply_of_mem _ hy,
      sectionExtendV_apply_of_mem _ (transition_mem_imageOpen hy hsrc)]
    exact (constOfIsEmpty_compContinuousLinearMap z
      (fderiv ℂ (⇑c₁.1 ∘ ⇑c₂.1.symm) y)).symm⟩

theorem constFamily_add (sX : X ⟶ Spec (CommRingCat.of ℂ)) (d : ℕ)
    (U : Opens (TopCat.of (SPoints sX))) (z z' : ℂ) :
    constFamily sX d U (z + z') = constFamily sX d U z + constFamily sX d U z' :=
  rfl

/-- The augmentation at presheaf level: `ℂ`-constants (coefficients as in
`HodgePilot.Betti.bettiSheafC`, i.e. `ULift ℂ`) to constant `0`-form
families. -/
def augmentPresheafCharts (sX : X ⟶ Spec (CommRingCat.of ℂ)) (d : ℕ) :
    (Functor.const (Opens (TopCat.of (SPoints sX)))ᵒᵖ).obj
        (AddCommGrpCat.of (ULift.{0} ℂ)) ⟶ formPresheafChartsAb sX d 0 where
  app U := AddCommGrpCat.ofHom
    (AddMonoidHom.mk' (fun z => constFamily sX d (unop U) z.down)
      (fun z z' => constFamily_add sX d (unop U) z.down z'.down))
  naturality _ _ _ := rfl

/-- **The augmentation of the chartwise analytic de Rham complex**: from the
constant sheaf `ℂ` (`HodgePilot.Betti.bettiSheafC`, so that downstream
junctions are definitional) to the degree-0 chartwise forms sheaf. -/
def augmentCharts (sX : X ⟶ Spec (CommRingCat.of ℂ)) (d : ℕ) :
    Betti.bettiSheafC (TopCat.of (SPoints sX)) ⟶ formSheafChartsAb sX d 0 :=
  ((sheafificationAdjunction (Opens.grothendieckTopology (TopCat.of (SPoints sX)))
    AddCommGrpCat).homEquiv _ _).symm (augmentPresheafCharts sX d)

theorem augmentCharts_homEquiv (sX : X ⟶ Spec (CommRingCat.of ℂ)) (d : ℕ) :
    ((sheafificationAdjunction (Opens.grothendieckTopology (TopCat.of (SPoints sX)))
      AddCommGrpCat).homEquiv _ _) (augmentCharts sX d) = augmentPresheafCharts sX d :=
  Equiv.apply_symm_apply _ _

/-- The factorization of the augmentation through `toSheafify`, at presheaf
level: over each open, the augmentation of a constant is the constant
`0`-form family (the interface for stalkwise computations, mirroring
`StalkDetect.toSheafify_comp_augment`). -/
theorem toSheafify_comp_augmentCharts (sX : X ⟶ Spec (CommRingCat.of ℂ)) (d : ℕ) :
    toSheafify (Opens.grothendieckTopology (TopCat.of (SPoints sX)))
        ((Functor.const (Opens (TopCat.of (SPoints sX)))ᵒᵖ).obj
          (AddCommGrpCat.of (ULift.{0} ℂ))) ≫
      (sheafToPresheaf (Opens.grothendieckTopology (TopCat.of (SPoints sX)))
        AddCommGrpCat).map (augmentCharts sX d) = augmentPresheafCharts sX d := by
  have h := augmentCharts_homEquiv sX d
  rwa [Adjunction.homEquiv_unit, sheafificationAdjunction_unit_app] at h

theorem augmentPresheafCharts_comp_d (sX : X ⟶ Spec (CommRingCat.of ℂ)) (d : ℕ) :
    augmentPresheafCharts sX d ≫ dPresheafChartsAb sX d 0 = 0 := by
  ext U z
  refine Subtype.ext (funext fun c => ?_)
  show dSection (constFormSection d (op (imageOpen c (unop U))) z.down) = 0
  refine Subtype.ext (funext fun y => ?_)
  show extDeriv (sectionExtendV
    (constFormSection d (op (imageOpen c (unop U))) z.down)) ↑y = 0
  have heq : sectionExtendV (constFormSection d (op (imageOpen c (unop U))) z.down)
      =ᶠ[nhds (↑y : Fin d → ℂ)]
      (fun _ => ContinuousAlternatingMap.constOfIsEmpty ℂ (Fin d → ℂ) (Fin 0) z.down) :=
    Filter.eventuallyEq_of_mem ((imageOpen c (unop U)).isOpen.mem_nhds y.2)
      (fun w hw => sectionExtendV_apply_of_mem _ hw)
  rw [heq.extDeriv_eq]
  exact extDeriv_const_eq_zero _ _

theorem augmentCharts_comp_dSheafFormsCharts (sX : X ⟶ Spec (CommRingCat.of ℂ))
    (d : ℕ) : augmentCharts sX d ≫ dSheafFormsCharts sX d 0 = 0 := by
  have key : ∀ (γ : (presheafToSheaf
        (Opens.grothendieckTopology (TopCat.of (SPoints sX))) AddCommGrpCat).obj
          ((Functor.const (Opens (TopCat.of (SPoints sX)))ᵒᵖ).obj
            (AddCommGrpCat.of (ULift.{0} ℂ))) ⟶ formSheafChartsAb sX d 0),
      ((sheafificationAdjunction _ _).homEquiv _ _) γ = augmentPresheafCharts sX d →
        γ ≫ dSheafFormsCharts sX d 0 = 0 := by
    intro γ hγ
    refine ((sheafificationAdjunction _ _).homEquiv _ _).injective ?_
    calc ((sheafificationAdjunction _ _).homEquiv _ _) (γ ≫ dSheafFormsCharts sX d 0)
        = ((sheafificationAdjunction _ _).homEquiv _ _) γ ≫
            (sheafToPresheaf (Opens.grothendieckTopology (TopCat.of (SPoints sX)))
              AddCommGrpCat).map (dSheafFormsCharts sX d 0) :=
          (sheafificationAdjunction _ _).homEquiv_naturality_right γ
            (dSheafFormsCharts sX d 0)
      _ = augmentPresheafCharts sX d ≫
            (sheafToPresheaf (Opens.grothendieckTopology (TopCat.of (SPoints sX)))
              AddCommGrpCat).map (dSheafFormsCharts sX d 0) :=
          congrArg (· ≫ _) hγ
      _ = 0 := augmentPresheafCharts_comp_d sX d
      _ = ((sheafificationAdjunction _ _).homEquiv _ _) 0 := by
          rw [Adjunction.homEquiv_unit, Functor.map_zero]
          exact comp_zero.symm
  exact key (augmentCharts sX d) (augmentCharts_homEquiv sX d)

/-- **The augmentation is killed by the differential**: `augment ≫ d = 0`. -/
theorem augmentCharts_comp_d (sX : X ⟶ Spec (CommRingCat.of ℂ)) (d : ℕ) :
    augmentCharts sX d ≫ (analyticDeRhamComplexChartsN sX d).d 0 1 = 0 := by
  rw [analyticDeRhamComplexChartsN_d_zero_one]
  exact augmentCharts_comp_dSheafFormsCharts sX d

/-- **The augmentation as a chain map** `ℂ_const[0] ⟶ Ω^•_an(X_an)` over `ℤ`
(the degree-0 single-complex device of `HodgePilot.DiscResolution`, as in
`HodgePilot.HodgePredicateAn.augmentSingle` on the model space).  A
*constructed chain map*: no quasi-isomorphism is stated, claimed, or
implied. -/
def augmentSingleCharts (sX : X ⟶ Spec (CommRingCat.of ℂ)) (d : ℕ) :
    (single (Sheaf (Opens.grothendieckTopology (TopCat.of (SPoints sX)))
        AddCommGrpCat) (ComplexShape.up ℤ) 0).obj
      (Betti.bettiSheafC (TopCat.of (SPoints sX))) ⟶
      analyticDeRhamComplexChartsZ sX d :=
  DiscResolution.singleZeroToReindexZ (augmentCharts sX d) (augmentCharts_comp_d sX d)

theorem augmentSingleCharts_f_zero (sX : X ⟶ Spec (CommRingCat.of ℂ)) (d : ℕ) :
    (augmentSingleCharts sX d).f 0 =
      (singleObjXSelf (ComplexShape.up ℤ) 0
          (Betti.bettiSheafC (TopCat.of (SPoints sX)))).hom ≫
        augmentCharts sX d ≫
          (Hyper.reindexZXIso (analyticDeRhamComplexChartsN sX d) 0).inv :=
  DiscResolution.singleZeroToReindexZ_f_zero _ _

/-! ## The chart-restriction comparison

Over any open `U` contained in the source of a glued chart `c`, the
compatibility condition says exactly that a family is determined by its
`c`-component (every other component is the pullback of the `c`-component
along the transition), and every model section arises: its pullbacks along
all transitions form a compatible family, analytic by the several-variables
differentiable-implies-analytic theorem.  The comparison with the model-space
complex of `HodgePilot.StalkDetect` is therefore a componentwise projection —
so its compatibility with restriction, `d`, and the augmentations is
definitional. -/

section ChartComparison

/-- Pullback analyticity: realizing a model section along all transitions of
a chart containing `U` produces analytic components (differentiability from
the pin's `compContinuousLinearMap` calculus, analyticity by
`HodgePilot.PolydiscPoincare.analyticOnNhd_of_differentiableOn`). -/
theorem analyticOnNhd_pullback {p : ℕ} (c c' : GluedChart sX d)
    {U : Opens (TopCat.of (SPoints sX))} (hU : ∀ x, x ∈ U → x ∈ c.1.source)
    (g : (omegaSheaf d (FormSpace d p)).presheaf.obj (op (imageOpen c U))) :
    AnalyticOnNhd ℂ
      (fun y => (sectionExtendV g ((⇑c.1 ∘ ⇑c'.1.symm) y)).compContinuousLinearMap
        (fderiv ℂ (⇑c.1 ∘ ⇑c'.1.symm) y))
      (imageOpen c' U : Set (Fin d → ℂ)) := by
  have hτ : AnalyticOnNhd ℂ (⇑c.1 ∘ ⇑c'.1.symm) (imageOpen c' U : Set (Fin d → ℂ)) :=
    fun y hy => analyticAt_transFun c c' (mem_target_of_mem_imageOpen hy)
      (hU _ (symm_mem_of_mem_imageOpen hy))
  have hτd : AnalyticOnNhd ℂ (fderiv ℂ (⇑c.1 ∘ ⇑c'.1.symm))
      (imageOpen c' U : Set (Fin d → ℂ)) :=
    hτ.fderiv_of_isOpen (imageOpen c' U).isOpen
  refine PolydiscPoincare.analyticOnNhd_of_differentiableOn (imageOpen c' U).isOpen ?_
  intro y hy
  have hmem : (⇑c.1 ∘ ⇑c'.1.symm) y ∈ imageOpen c U :=
    transition_mem_imageOpen hy (hU _ (symm_mem_of_mem_imageOpen hy))
  have h1 : DifferentiableAt ℂ (fun z => sectionExtendV g ((⇑c.1 ∘ ⇑c'.1.symm) z)) y :=
    ((analyticOnNhd_sectionExtendV g _ hmem).comp (hτ y hy)).differentiableAt
  exact (h1.continuousAlternatingMapCompContinuousLinearMap
    ((hτd y hy).differentiableAt)).differentiableWithinAt

/-- The family of pullbacks of a model section along all transitions of a
chart whose source contains `U`. -/
def pullbackFamily {p : ℕ} (c : GluedChart sX d) {U : Opens (TopCat.of (SPoints sX))}
    (hU : ∀ x, x ∈ U → x ∈ c.1.source)
    (g : (omegaSheaf d (FormSpace d p)).presheaf.obj (op (imageOpen c U)))
    (c' : GluedChart sX d) :
    (omegaSheaf d (FormSpace d p)).presheaf.obj (op (imageOpen c' U)) :=
  sectionOfAnalyticOnNhdV (analyticOnNhd_pullback c c' hU g)

lemma pullbackFamily_apply {p : ℕ} (c : GluedChart sX d)
    {U : Opens (TopCat.of (SPoints sX))} (hU : ∀ x, x ∈ U → x ∈ c.1.source)
    (g : (omegaSheaf d (FormSpace d p)).presheaf.obj (op (imageOpen c U)))
    (c' : GluedChart sX d) (y : ↥(imageOpen c' U)) :
    (pullbackFamily c hU g c').1 y =
      (sectionExtendV g ((⇑c.1 ∘ ⇑c'.1.symm) ↑y)).compContinuousLinearMap
        (fderiv ℂ (⇑c.1 ∘ ⇑c'.1.symm) ↑y) :=
  rfl

/-- **Cocycle**: the pullback family is compatible — pullbacks along the two
legs of a transition triangle agree, by the chain rule and
`compContinuousLinearMap_comp`. -/
theorem isCompat_pullbackFamily {p : ℕ} (c : GluedChart sX d)
    {U : Opens (TopCat.of (SPoints sX))} (hU : ∀ x, x ∈ U → x ∈ c.1.source)
    (g : (omegaSheaf d (FormSpace d p)).presheaf.obj (op (imageOpen c U))) :
    IsCompat p U (pullbackFamily c hU g) := by
  intro c₁ c₂ y₀ hy₀ hsrc
  have hy₀t : y₀ ∈ c₂.1.target := mem_target_of_mem_imageOpen hy₀
  have hsymmU : c₂.1.symm y₀ ∈ U := symm_mem_of_mem_imageOpen hy₀
  have hmem₁ : (⇑c₁.1 ∘ ⇑c₂.1.symm) y₀ ∈ imageOpen c₁ U :=
    transition_mem_imageOpen hy₀ hsrc
  -- the transition point read back through `c₁`
  have hread : c₁.1.symm ((⇑c₁.1 ∘ ⇑c₂.1.symm) y₀) = c₂.1.symm y₀ :=
    c₁.1.left_inv hsrc
  -- differentiability of the two transitions
  have hτ' : AnalyticAt ℂ (⇑c₁.1 ∘ ⇑c₂.1.symm) y₀ :=
    analyticAt_transFun c₁ c₂ hy₀t hsrc
  have hτout : AnalyticAt ℂ (⇑c.1 ∘ ⇑c₁.1.symm) ((⇑c₁.1 ∘ ⇑c₂.1.symm) y₀) := by
    refine analyticAt_transFun c c₁ ?_ ?_
    · exact c₁.1.map_source hsrc
    · rw [hread]
      exact hU _ hsymmU
  -- the two composite transitions agree near `y₀`
  have hNopen : IsOpen (c₂.1.target ∩ ⇑c₂.1.symm ⁻¹' c₁.1.source) :=
    c₂.1.isOpen_inter_preimage_symm c₁.1.open_source
  have hev : (⇑c.1 ∘ ⇑c₁.1.symm) ∘ (⇑c₁.1 ∘ ⇑c₂.1.symm) =ᶠ[nhds y₀]
      ⇑c.1 ∘ ⇑c₂.1.symm := by
    refine Filter.eventuallyEq_of_mem (hNopen.mem_nhds ⟨hy₀t, hsrc⟩) (fun z hz => ?_)
    show c.1 (c₁.1.symm (c₁.1 (c₂.1.symm z))) = c.1 (c₂.1.symm z)
    rw [c₁.1.left_inv hz.2]
  -- the chain rule at `y₀`
  have hchain : fderiv ℂ (⇑c.1 ∘ ⇑c₂.1.symm) y₀ =
      (fderiv ℂ (⇑c.1 ∘ ⇑c₁.1.symm) ((⇑c₁.1 ∘ ⇑c₂.1.symm) y₀)).comp
        (fderiv ℂ (⇑c₁.1 ∘ ⇑c₂.1.symm) y₀) := by
    rw [← hev.fderiv_eq]
    exact fderiv_comp y₀ hτout.differentiableAt hτ'.differentiableAt
  -- the point identity
  have hpt : (⇑c.1 ∘ ⇑c₁.1.symm) ((⇑c₁.1 ∘ ⇑c₂.1.symm) y₀) =
      (⇑c.1 ∘ ⇑c₂.1.symm) y₀ := by
    show c.1 (c₁.1.symm (c₁.1 (c₂.1.symm y₀))) = c.1 (c₂.1.symm y₀)
    rw [c₁.1.left_inv hsrc]
  -- assemble
  calc sectionExtendV (pullbackFamily c hU g c₂) y₀
      = (sectionExtendV g ((⇑c.1 ∘ ⇑c₂.1.symm) y₀)).compContinuousLinearMap
          (fderiv ℂ (⇑c.1 ∘ ⇑c₂.1.symm) y₀) :=
        sectionExtendV_apply_of_mem (pullbackFamily c hU g c₂) hy₀
    _ = ((sectionExtendV g ((⇑c.1 ∘ ⇑c₁.1.symm) ((⇑c₁.1 ∘ ⇑c₂.1.symm)
            y₀))).compContinuousLinearMap
          (fderiv ℂ (⇑c.1 ∘ ⇑c₁.1.symm)
            ((⇑c₁.1 ∘ ⇑c₂.1.symm) y₀))).compContinuousLinearMap
          (fderiv ℂ (⇑c₁.1 ∘ ⇑c₂.1.symm) y₀) := by
        rw [hpt, hchain, compContinuousLinearMap_comp]
    _ = (sectionExtendV (pullbackFamily c hU g c₁)
          ((⇑c₁.1 ∘ ⇑c₂.1.symm) y₀)).compContinuousLinearMap
          (fderiv ℂ (⇑c₁.1 ∘ ⇑c₂.1.symm) y₀) :=
        congrArg (fun φ => φ.compContinuousLinearMap
            (fderiv ℂ (⇑c₁.1 ∘ ⇑c₂.1.symm) y₀))
          (sectionExtendV_apply_of_mem (pullbackFamily c hU g c₁) hmem₁).symm

/-- The pullback family recovers the section at the chart itself: the
self-transition is the identity near the chart image. -/
theorem pullbackFamily_self {p : ℕ} (c : GluedChart sX d)
    {U : Opens (TopCat.of (SPoints sX))} (hU : ∀ x, x ∈ U → x ∈ c.1.source)
    (g : (omegaSheaf d (FormSpace d p)).presheaf.obj (op (imageOpen c U))) :
    pullbackFamily c hU g c = g := by
  refine Subtype.ext (funext fun y => ?_)
  have hyt : (y : Fin d → ℂ) ∈ c.1.target := mem_target_of_mem_imageOpen y.2
  have hev : ⇑c.1 ∘ ⇑c.1.symm =ᶠ[nhds (y : Fin d → ℂ)] id :=
    Filter.eventuallyEq_of_mem (c.1.open_target.mem_nhds hyt)
      (fun z hz => c.1.right_inv hz)
  have hfd : fderiv ℂ (⇑c.1 ∘ ⇑c.1.symm) (y : Fin d → ℂ) =
      ContinuousLinearMap.id ℂ (Fin d → ℂ) := by
    rw [hev.fderiv_eq, fderiv_id]
  have hpt : (⇑c.1 ∘ ⇑c.1.symm) (y : Fin d → ℂ) = (y : Fin d → ℂ) :=
    c.1.right_inv hyt
  show (sectionExtendV g ((⇑c.1 ∘ ⇑c.1.symm) ↑y)).compContinuousLinearMap
      (fderiv ℂ (⇑c.1 ∘ ⇑c.1.symm) ↑y) = g.1 y
  rw [hpt, hfd, compContinuousLinearMap_id, sectionExtendV_apply_of_mem g y.2]

/-- Compatibility determines a family from its component at a chart
containing `U`: every component is the pullback of the `c`-component. -/
theorem pullbackFamily_component {p : ℕ} (c : GluedChart sX d)
    {U : Opens (TopCat.of (SPoints sX))} (hU : ∀ x, x ∈ U → x ∈ c.1.source)
    {s : ∀ c' : GluedChart sX d,
      (omegaSheaf d (FormSpace d p)).presheaf.obj (op (imageOpen c' U))}
    (hs : IsCompat p U s) :
    pullbackFamily c hU (s c) = s := by
  funext c'
  refine Subtype.ext (funext fun y => ?_)
  have h := hs c c' (y : Fin d → ℂ) y.2 (hU _ (symm_mem_of_mem_imageOpen y.2))
  show (sectionExtendV (s c) ((⇑c.1 ∘ ⇑c'.1.symm) ↑y)).compContinuousLinearMap
      (fderiv ℂ (⇑c.1 ∘ ⇑c'.1.symm) ↑y) = (s c').1 y
  rw [← h, sectionExtendV_apply_of_mem (s c') y.2]

/-- **The chart-restriction comparison**: over an open `U` contained in the
source of the glued chart `c`, sections of the chartwise `p`-forms sheaf are
additively equivalent to sections of the model sheaf
`HodgePilot.StalkDetect.formSheafAb d p` over the chart image — forward map
the `c`-component projection, inverse the pullback family. -/
def chartSectionEquiv (c : GluedChart sX d) (U : Opens (TopCat.of (SPoints sX)))
    (hU : ∀ x, x ∈ U → x ∈ c.1.source) (p : ℕ) :
    ToType ((formSheafChartsAb sX d p).obj.obj (op U)) ≃+
      ToType ((formSheafAb d p).obj.obj (op (imageOpen c U))) where
  toFun s := s.1 c
  invFun g := ⟨pullbackFamily c hU g, isCompat_pullbackFamily c hU g⟩
  left_inv s := Subtype.ext (pullbackFamily_component c hU s.2)
  right_inv g := pullbackFamily_self c hU g
  map_add' _ _ := rfl

@[simp] lemma chartSectionEquiv_apply (c : GluedChart sX d)
    (U : Opens (TopCat.of (SPoints sX))) (hU : ∀ x, x ∈ U → x ∈ c.1.source) (p : ℕ)
    (s : ToType ((formSheafChartsAb sX d p).obj.obj (op U))) :
    chartSectionEquiv c U hU p s = s.1 c :=
  rfl

/-- **Naturality of the comparison in the open**: the equivalence intertwines
restriction of chartwise sections with restriction of model sections
(definitionally — the forward map is a projection). -/
theorem chartSectionEquiv_map (c : GluedChart sX d)
    {U V : Opens (TopCat.of (SPoints sX))} (hVU : V ≤ U)
    (hU : ∀ x, x ∈ U → x ∈ c.1.source) (hV : ∀ x, x ∈ V → x ∈ c.1.source) (p : ℕ)
    (s : ToType ((formSheafChartsAb sX d p).obj.obj (op U))) :
    chartSectionEquiv c V hV p
        ((formSheafChartsAb sX d p).obj.map (homOfLE hVU).op s) =
      (formSheafAb d p).obj.map (homOfLE (imageOpen_mono c hVU)).op
        (chartSectionEquiv c U hU p s) :=
  rfl

/-- **The comparison intertwines the differentials** (definitionally: the
chartwise `d` is componentwise `StalkDetect.dSection`). -/
theorem chartSectionEquiv_dSection (c : GluedChart sX d)
    (U : Opens (TopCat.of (SPoints sX))) (hU : ∀ x, x ∈ U → x ∈ c.1.source) (p : ℕ)
    (s : ToType ((formSheafChartsAb sX d p).obj.obj (op U))) :
    chartSectionEquiv c U hU (p + 1)
        ((dSheafFormsCharts sX d p).hom.app (op U) s) =
      (dSheafForms d p).hom.app (op (imageOpen c U))
        (chartSectionEquiv c U hU p s) :=
  rfl

/-- **The comparison intertwines the augmentations** (definitionally: the
`c`-component of the constant family is the constant model section, as in
`StalkDetect.augmentPresheaf`). -/
theorem chartSectionEquiv_augment (c : GluedChart sX d)
    (U : Opens (TopCat.of (SPoints sX))) (hU : ∀ x, x ∈ U → x ∈ c.1.source)
    (z : ULift.{0} ℂ) :
    chartSectionEquiv c U hU 0
        ((augmentPresheafCharts sX d).app (op U) z) =
      (augmentPresheaf d).app (op (imageOpen c U)) z :=
  rfl

end ChartComparison

end HodgePilot.AnalyticFormsCharts

end
