import HodgePilot.LocalChartRealize

/-! # Pointwise assembly of the chartwise forms data over arbitrary opens
# of a ℂ-scheme (proper-scope campaign, rung R3)

Rung R3 of the proper-scope campaign (rungs labelled R1–R4 to avoid
collision with the classical named `Prop`s P1–P6 of
`HodgePilot.HodgePredicate`): the per-chart section realization
over arbitrary Zariski opens of a (not-necessarily-affine) ℂ-scheme, its
restriction naturality, its d-compatibility, and the cross-chart
compatibility (`IsCompat`) of the realized family — the mirror of
`HodgePilot.HodgeFlagAffine` §§9–11 with every `[IsAffine X]` hypothesis
removed.

**Scope reassessment against the landed rung R2** (recorded here because
it changes the design of the assembly memo): the design memo priced this
rung with a two-layer pointwise choice — an affine open through each
point, then a basic open of its ring — with choice-independence within
one ring by the mul-trick and across two rings by the pin's
`exists_basicOpen_le_affine_inter` diamond.  The landed
`HodgePilot.LocalChartRealize` calculus is keyed at ARBITRARY Zariski
opens `U`, so a de Rham section of the section ring of `W` realizes
DIRECTLY through `chartRealizeOpen` at the key `1 : Sec W` — whose
non-vanishing chart locus is (`X.basicOpen 1 = W`) the full
chart-membership locus of `W`.  No pointwise choice is made anywhere in
this file, so there is no choice-independence to prove and no cross-ring
diamond to close: both collapse to restriction compatibility of the
realization (`chartRealizeOpen_res_val`), of which the two-ring agreement
`chartRealizeOpen_res_diamond` is a corollary requiring neither
affineness nor `exists_basicOpen_le_affine_inter`.

No affineness, smoothness, or properness hypothesis appears anywhere in
this file; the statements are per glued chart and quantified over the
charts that exist.  No claim is made that any chart exists, that the
charts cover anything, or that any realized family is nonzero.  Every map
below is a constructed realization of algebraic de Rham data as chartwise
holomorphic forms at exactly the stated scope — and nothing stronger.
**No claim is made anywhere that any map in this file is injective,
surjective, an isomorphism, or a quasi-isomorphism**; no comparison
theorem is stated, implied, or approached.  Nothing here constructs the
proper-scope forms input, and nothing here makes the Hodge conjecture
statable.

## Main definitions

* `mem_nvChartOpen_one` / `mem_imageOpen_of_nvChartOpen_one` /
  `imageOpen_le_nvChartOpen_one` — the membership bridge: the
  non-vanishing chart locus of `1 : Sec W` is the chart image of the
  pullback of `W` to the analytic point-space;
* `chartRealizeOpen_res_val` — **restriction compatibility of the
  chart-local realization**: realizing the restriction of a section to
  any smaller open computes the same values (this single lemma replaces
  the memo's choice-independence and cross-ring diamond;
  `chartRealizeOpen_res_diamond` is the two-open corollary);
* `secRealizeChartOpen c p W x` — **the per-chart section realization at
  scheme generality**: the de Rham section `x` over an arbitrary Zariski
  open `W`, realized as a holomorphic `p`-form section over the chart
  image of the pullback of `W`, with value receipt
  `secRealizeChartOpen_val`, additivity, restriction naturality
  (`secRealizeChartOpen_res`), and d-compatibility
  (`secRealizeChartOpen_d`);
* `chartRealizeOpen_transition` — **the transformation law of
  differential forms** for the chart-local realizations across a chart
  transition, from the chain rule for chart gradients at opens
  (`chartGradOpen_transition`);
* `isCompat_secRealizeChartOpen` — **the realized family is compatible**:
  the chartwise realizations of one algebraic de Rham section satisfy the
  `HodgePilot.AnalyticFormsCharts.IsCompat` cocycle;
* `secRealizeFamilyOpen` / `secRealizeFamilyHom` — the assembled
  compatible family as an element of the compatible-families subgroup,
  and its packaging as an additive map from the de Rham module of the
  section ring of `W` — the pointwise-assembly layer at exactly this
  scope, and nothing more.

## Credits

The assembly pattern mirrored throughout is `HodgePilot.HodgeFlagAffine`
§§9–11 (there keyed at global sections of an affine `X` through the
localization interface); the chart-local calculus at opens is
`HodgePilot.LocalChartRealize`; the evaluation at opens is
`HodgePilot.PointEvalOpen`; the compatible-families layer is
`HodgePilot.AnalyticFormsCharts`; the section-ring interface is
`HodgePilot.DeRhamPresheaf`; the presented de Rham modules are
`HodgePilot.DeRham`.
-/

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 1000000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry

noncomputable section

namespace HodgePilot.ProperFormsAssembly

open HodgePilot HodgePilot.Analytic HodgePilot.DeRham HodgePilot.DeRhamPresheaf
open HodgePilot.DeRhamSheaf HodgePilot.ChartsGlue HodgePilot.ChartsSmoothAffine
open HodgePilot.AnalyticFormsCharts HodgePilot.ComparisonAffine
open HodgePilot.StalkDetect HodgePilot.HodgeFlagAffine HodgePilot.PointEvalOpen
open HodgePilot.LocalChartRealize

/-! ## 1. The membership bridge: the non-vanishing chart locus of `1` is
the chart image of the pullback -/

section MembershipBridge

variable {X : Scheme} {sX : X ⟶ Spec (CommRingCat.of ℂ)} {d : ℕ}

/-- The basic open of `1 : Sec W` is `W` (the section-ring spelling of the
pin's `Scheme.basicOpen_one`). -/
theorem basicOpen_one_sec (W : X.Opens) :
    X.basicOpen (1 : Sec (cRingHom sX) W) = W :=
  Scheme.basicOpen_one X

/-- Points of the chart image of the pullback of `W` lie in the
non-vanishing chart locus of `1 : Sec W`. -/
theorem mem_nvChartOpen_one {c : GluedChart sX d} {W : X.Opens}
    {y : Fin d → ℂ}
    (hy : y ∈ imageOpen c ((Opens.map (sPointsToZariski sX)).obj W)) :
    y ∈ nvChartOpen c (1 : Sec (cRingHom sX) W) := by
  refine ⟨mem_target_of_mem_imageOpen hy, ?_⟩
  rw [basicOpen_one_sec W]
  exact (mem_pullbackOpen (c.1.symm y) W).mp (symm_mem_of_mem_imageOpen hy)

/-- Points of the non-vanishing chart locus of `1 : Sec W` lie in the
chart image of the pullback of `W` (the converse bridge). -/
theorem mem_imageOpen_of_nvChartOpen_one {c : GluedChart sX d} {W : X.Opens}
    {y : Fin d → ℂ} (hy : y ∈ nvChartOpen c (1 : Sec (cRingHom sX) W)) :
    y ∈ imageOpen c ((Opens.map (sPointsToZariski sX)).obj W) := by
  refine (mem_imageOpen_iff c).mpr ⟨nvChartOpen_target hy, ?_⟩
  refine (mem_pullbackOpen (c.1.symm y) W).mpr ?_
  have h := nvChartOpen_mem_basicOpen hy
  rwa [basicOpen_one_sec W] at h

/-- The bridge as an inequality of opens (the spelling consumed by the
section realization below). -/
theorem imageOpen_le_nvChartOpen_one (c : GluedChart sX d) (W : X.Opens) :
    imageOpen c ((Opens.map (sPointsToZariski sX)).obj W) ≤
      nvChartOpen c (1 : Sec (cRingHom sX) W) :=
  fun _ hy => mem_nvChartOpen_one hy

end MembershipBridge

/-! ## 2. Restriction compatibility of the chart-local realization

The single mechanism replacing the assembly memo's two-layer
choice-independence: realizing the restriction of a section computes the
same values, for ANY inclusion of Zariski opens. -/

section RestrictionCompat

variable {X : Scheme} {sX : X ⟶ Spec (CommRingCat.of ℂ)} {d : ℕ}

/-- The chart gradient at opens is unchanged by restricting the section
first, at points lying over the smaller open. -/
theorem chartGradOpen_res_le (c : GluedChart sX d) {V W : X.Opens}
    (hVW : V ≤ W) (b : Sec (cRingHom sX) W) {y : Fin d → ℂ}
    (hyt : y ∈ c.1.target) (hm : toSpace sX (c.1.symm y) ∈ V) :
    chartGradOpen c (res (cRingHom sX) hVW b) y = chartGradOpen c b y := by
  have hev : chartEvOpen c (res (cRingHom sX) hVW b) =ᶠ[nhds y]
      chartEvOpen c b :=
    Filter.eventuallyEq_of_mem ((isOpen_chartMemLocus c V).mem_nhds ⟨hyt, hm⟩)
      (fun w hw => chartEvOpen_res_le c hVW b hw.2)
  show fderiv ℂ (chartEvOpen c (res (cRingHom sX) hVW b)) y =
    fderiv ℂ (chartEvOpen c b) y
  exact hev.fderiv_eq

/-- The chart realization of a presented generator-with-coefficient is
unchanged by restricting all of its data, at points lying over the
smaller open. -/
theorem chartAlgFormOpen_res_le {p : ℕ} (c : GluedChart sX d) {V W : X.Opens}
    (hVW : V ≤ W) (s : Sec (cRingHom sX) W) (t : Fin p → Sec (cRingHom sX) W)
    {y : Fin d → ℂ} (hyt : y ∈ c.1.target)
    (hm : toSpace sX (c.1.symm y) ∈ V) :
    chartAlgFormOpen c (res (cRingHom sX) hVW s)
        (⇑(res (cRingHom sX) hVW) ∘ t) y =
      chartAlgFormOpen c s t y := by
  rw [chartAlgFormOpen_apply, chartAlgFormOpen_apply,
    chartEvOpen_res_le c hVW s hm]
  refine congrArg (fun v => chartEvOpen c s y • v) ?_
  refine congrArg formOfTuple (funext fun j => ?_)
  exact chartGradOpen_res_le c hVW (t j) hyt hm

/-- **Restriction compatibility of the chart-local realization**:
realizing the restriction of a de Rham section to a smaller open computes
the same values on the smaller locus.  This is the whole
choice-independence content of the pointwise assembly at this scope: no
pointwise choice is made, so nothing else needs to agree. -/
theorem chartRealizeOpen_res_val (c : GluedChart sX d) {V W : X.Opens}
    (hVW : V ≤ W) (p : ℕ) (x : DR ℂ (Sec (cRingHom sX) W) p)
    (z : Fin d → ℂ) (hzV : z ∈ nvChartOpen c (1 : Sec (cRingHom sX) V))
    (hzW : z ∈ nvChartOpen c (1 : Sec (cRingHom sX) W)) :
    (chartRealizeOpen c (1 : Sec (cRingHom sX) V) p
        (DeRham.map (res (cRingHom sX) hVW) p x)).1 ⟨z, hzV⟩ =
      (chartRealizeOpen c (1 : Sec (cRingHom sX) W) p x).1 ⟨z, hzW⟩ := by
  obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  induction w using Finsupp.induction_linear with
  | zero =>
      rw [Submodule.Quotient.mk_zero, map_zero, map_zero, map_zero]
      rfl
  | add u v hu hv =>
      rw [Submodule.Quotient.mk_add, map_add, map_add, map_add,
        sections_add_val, sections_add_val, hu, hv]
  | single t s =>
      rw [map_mk_single, chartRealizeOpen_mk_single, chartRealizeOpen_mk_single]
      exact chartAlgFormOpen_res_le c hVW s t (nvChartOpen_target hzV)
        (nvChartOpen_memU hzV)

/-- **The two-open agreement** (the honest residue of the assembly memo's
cross-ring diamond, needing neither affineness nor
`exists_basicOpen_le_affine_inter`): the realizations of the restrictions
of one de Rham section to any two smaller opens agree at common points. -/
theorem chartRealizeOpen_res_diamond (c : GluedChart sX d)
    {V₁ V₂ W : X.Opens} (h₁ : V₁ ≤ W) (h₂ : V₂ ≤ W) (p : ℕ)
    (x : DR ℂ (Sec (cRingHom sX) W) p) (z : Fin d → ℂ)
    (hz₁ : z ∈ nvChartOpen c (1 : Sec (cRingHom sX) V₁))
    (hz₂ : z ∈ nvChartOpen c (1 : Sec (cRingHom sX) V₂))
    (hzW : z ∈ nvChartOpen c (1 : Sec (cRingHom sX) W)) :
    (chartRealizeOpen c (1 : Sec (cRingHom sX) V₁) p
        (DeRham.map (res (cRingHom sX) h₁) p x)).1 ⟨z, hz₁⟩ =
      (chartRealizeOpen c (1 : Sec (cRingHom sX) V₂) p
        (DeRham.map (res (cRingHom sX) h₂) p x)).1 ⟨z, hz₂⟩ :=
  (chartRealizeOpen_res_val c h₁ p x z hz₁ hzW).trans
    (chartRealizeOpen_res_val c h₂ p x z hz₂ hzW).symm

end RestrictionCompat

/-! ## 3. The per-chart section realization at scheme generality
(mirror of `HodgePilot.HodgeFlagAffine` §10, with no choice and no
localization crossing) -/

section SecRealizeOpen

variable {X : Scheme} {sX : X ⟶ Spec (CommRingCat.of ℂ)} {d : ℕ}

/-- **The per-chart section realization at scheme generality**: the de
Rham section of `X` over an arbitrary Zariski open `W`, realized as a
holomorphic `p`-form section over the chart image of the pullback of `W`
— the restriction along the membership bridge of the chart-local
realization at the key `1 : Sec W`.  A constructed section; no claim is
made that the assignment is injective, surjective, or an isomorphism. -/
def secRealizeChartOpen (c : GluedChart sX d) (p : ℕ) (W : X.Opens)
    (x : DR ℂ (Sec (cRingHom sX) W) p) :
    (omegaSheaf d (FormSpace d p)).presheaf.obj
      (op (imageOpen c ((Opens.map (sPointsToZariski sX)).obj W))) :=
  (omegaSheaf d (FormSpace d p)).presheaf.map
    (homOfLE (imageOpen_le_nvChartOpen_one c W)).op
    (chartRealizeOpen c (1 : Sec (cRingHom sX) W) p x)

/-- Value receipt: the per-chart section realization computes the
chart-local realization at the key `1 : Sec W`. -/
theorem secRealizeChartOpen_val (c : GluedChart sX d) (p : ℕ) (W : X.Opens)
    (x : DR ℂ (Sec (cRingHom sX) W) p)
    (y : ↥(imageOpen c ((Opens.map (sPointsToZariski sX)).obj W))) :
    (secRealizeChartOpen c p W x).1 y =
      (chartRealizeOpen c (1 : Sec (cRingHom sX) W) p x).1
        ⟨(y : Fin d → ℂ), mem_nvChartOpen_one y.2⟩ := rfl

/-- Additivity of the per-chart section realization. -/
theorem secRealizeChartOpen_add (c : GluedChart sX d) (p : ℕ) (W : X.Opens)
    (x x' : DR ℂ (Sec (cRingHom sX) W) p) :
    secRealizeChartOpen c p W (x + x') =
      secRealizeChartOpen c p W x + secRealizeChartOpen c p W x' := by
  show (omegaSheaf d (FormSpace d p)).presheaf.map
      (homOfLE (imageOpen_le_nvChartOpen_one c W)).op
      (chartRealizeOpen c (1 : Sec (cRingHom sX) W) p (x + x')) = _
  rw [map_add]
  exact Subtype.ext (funext fun _ => rfl)

/-- **Restriction naturality of the per-chart section realization** (the
input to the presheaf-level assembly of rung R4): realizing the
restriction of a section to `V ≤ W` is restricting the realization. -/
theorem secRealizeChartOpen_res (c : GluedChart sX d) (p : ℕ)
    {V W : X.Opens} (hVW : V ≤ W) (x : DR ℂ (Sec (cRingHom sX) W) p) :
    secRealizeChartOpen c p V (DeRham.map (res (cRingHom sX) hVW) p x) =
      (omegaSheaf d (FormSpace d p)).presheaf.map
        (homOfLE (imageOpen_mono c (pullbackOpen_mono hVW))).op
        (secRealizeChartOpen c p W x) := by
  refine Subtype.ext (funext fun y => ?_)
  exact chartRealizeOpen_res_val c hVW p x (y : Fin d → ℂ)
    (mem_nvChartOpen_one y.2)
    (mem_nvChartOpen_one (imageOpen_mono c (pullbackOpen_mono hVW) y.2))

/-- Value form of the restriction naturality (the pointwise spelling the
rung-P4 naturality squares consume). -/
theorem secRealizeChartOpen_res_val (c : GluedChart sX d) (p : ℕ)
    {V W : X.Opens} (hVW : V ≤ W) (x : DR ℂ (Sec (cRingHom sX) W) p)
    (y : ↥(imageOpen c ((Opens.map (sPointsToZariski sX)).obj V))) :
    (secRealizeChartOpen c p V
        (DeRham.map (res (cRingHom sX) hVW) p x)).1 y =
      (secRealizeChartOpen c p W x).1
        ⟨(y : Fin d → ℂ), imageOpen_mono c (pullbackOpen_mono hVW) y.2⟩ :=
  chartRealizeOpen_res_val c hVW p x (y : Fin d → ℂ)
    (mem_nvChartOpen_one y.2)
    (mem_nvChartOpen_one (imageOpen_mono c (pullbackOpen_mono hVW) y.2))

/-- **The d-square of the per-chart section realization**: realizing then
differentiating is differentiating then realizing (from the chart-local
d-intertwine `dSection_chartRealizeOpen` and the naturality of `dSection`
under restriction). -/
theorem secRealizeChartOpen_d (c : GluedChart sX d) (p : ℕ) (W : X.Opens)
    (x : DR ℂ (Sec (cRingHom sX) W) p) :
    dSection (secRealizeChartOpen c p W x) =
      secRealizeChartOpen c (p + 1) W
        (DeRham.d ℂ (Sec (cRingHom sX) W) p x) := by
  have h := dSection_map (imageOpen_le_nvChartOpen_one c W)
    (chartRealizeOpen c (1 : Sec (cRingHom sX) W) p x)
  rw [dSection_chartRealizeOpen] at h
  exact h

end SecRealizeOpen

/-! ## 4. Cross-chart compatibility: the realized family is compatible

The transformation law of differential forms for the chart-local
realizations at opens: the chain rule and the transition identity of the
chart evaluations give it on presented generators, and the presentation
assembles it (mirror of `HodgePilot.HodgeFlagAffine` §11, with no
denominator to clear — the realizations are direct). -/

section CrossChartOpen

variable {X : Scheme} {sX : X ⟶ Spec (CommRingCat.of ℂ)} {d : ℕ}

/-- **The chain rule for chart gradients at opens across a transition.** -/
theorem chartGradOpen_transition (c₁ c₂ : GluedChart sX d) {U : X.Opens}
    (b : Sec (cRingHom sX) U) {y : Fin d → ℂ} (hyt : y ∈ c₂.1.target)
    (hsrc : c₂.1.symm y ∈ c₁.1.source)
    (hm : toSpace sX (c₂.1.symm y) ∈ U) :
    chartGradOpen c₂ b y =
      (chartGradOpen c₁ b ((⇑c₁.1 ∘ ⇑c₂.1.symm) y)).comp
        (fderiv ℂ (⇑c₁.1 ∘ ⇑c₂.1.symm) y) := by
  have hev : chartEvOpen c₂ b =ᶠ[nhds y]
      (chartEvOpen c₁ b) ∘ (⇑c₁.1 ∘ ⇑c₂.1.symm) :=
    Filter.eventuallyEq_of_mem
      ((c₂.1.isOpen_inter_preimage_symm c₁.1.open_source).mem_nhds ⟨hyt, hsrc⟩)
      (fun z hz => chartEvOpen_transition c₁ c₂ b hz.2)
  have hpt : c₁.1.symm ((⇑c₁.1 ∘ ⇑c₂.1.symm) y) = c₂.1.symm y :=
    c₁.1.left_inv hsrc
  have hm₁ : toSpace sX (c₁.1.symm ((⇑c₁.1 ∘ ⇑c₂.1.symm) y)) ∈ U := by
    rw [hpt]
    exact hm
  show fderiv ℂ (chartEvOpen c₂ b) y = _
  rw [hev.fderiv_eq]
  exact fderiv_comp y
    (analyticAt_chartEvOpen c₁ b (c₁.1.map_source hsrc) hm₁).differentiableAt
    (analyticAt_transFun c₁ c₂ hyt hsrc).differentiableAt

/-- Transition points stay in the non-vanishing chart locus (the two loci
are keyed at the same section over the same open). -/
theorem transition_mem_nvChartOpen {c₁ c₂ : GluedChart sX d} {U : X.Opens}
    {f : Sec (cRingHom sX) U} {y : Fin d → ℂ} (hy : y ∈ nvChartOpen c₂ f)
    (hsrc : c₂.1.symm y ∈ c₁.1.source) :
    (⇑c₁.1 ∘ ⇑c₂.1.symm) y ∈ nvChartOpen c₁ f := by
  refine ⟨c₁.1.map_source hsrc, ?_⟩
  have hpt : c₁.1.symm ((⇑c₁.1 ∘ ⇑c₂.1.symm) y) = c₂.1.symm y :=
    c₁.1.left_inv hsrc
  rw [hpt]
  exact nvChartOpen_mem_basicOpen hy

/-- **The transformation law on presented generators at opens.** -/
theorem chartAlgFormOpen_transition {p : ℕ} (c₁ c₂ : GluedChart sX d)
    {U : X.Opens} (s : Sec (cRingHom sX) U)
    (t : Fin p → Sec (cRingHom sX) U) {y : Fin d → ℂ}
    (hyt : y ∈ c₂.1.target) (hsrc : c₂.1.symm y ∈ c₁.1.source)
    (hm : toSpace sX (c₂.1.symm y) ∈ U) :
    chartAlgFormOpen c₂ s t y =
      (chartAlgFormOpen c₁ s t
          ((⇑c₁.1 ∘ ⇑c₂.1.symm) y)).compContinuousLinearMap
        (fderiv ℂ (⇑c₁.1 ∘ ⇑c₂.1.symm) y) := by
  rw [chartAlgFormOpen_apply, chartAlgFormOpen_apply,
    smul_compContinuousLinearMap, formOfTuple_compContinuousLinearMap,
    chartEvOpen_transition c₁ c₂ s hsrc]
  congr 1
  refine congrArg formOfTuple (funext fun j => ?_)
  exact chartGradOpen_transition c₁ c₂ (t j) hyt hsrc hm

/-- **The transformation law for the chart-local realization at opens**:
the realized form is chart-independent up to the derivative of the
transition map (the transformation law of differential forms). -/
theorem chartRealizeOpen_transition (c₁ c₂ : GluedChart sX d) {U : X.Opens}
    (f : Sec (cRingHom sX) U) (p : ℕ) (x : DR ℂ (Sec (cRingHom sX) U) p)
    {y : Fin d → ℂ} (hy : y ∈ nvChartOpen c₂ f)
    (hsrc : c₂.1.symm y ∈ c₁.1.source) :
    (chartRealizeOpen c₂ f p x).1 ⟨y, hy⟩ =
      ((chartRealizeOpen c₁ f p x).1
          ⟨(⇑c₁.1 ∘ ⇑c₂.1.symm) y,
            transition_mem_nvChartOpen hy hsrc⟩).compContinuousLinearMap
        (fderiv ℂ (⇑c₁.1 ∘ ⇑c₂.1.symm) y) := by
  obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  induction w using Finsupp.induction_linear with
  | zero =>
      rw [Submodule.Quotient.mk_zero, map_zero, map_zero]
      rw [show ((0 : (omegaSheaf d (FormSpace d p)).presheaf.obj
          (op (nvChartOpen c₂ f))).1 ⟨y, hy⟩) = 0 from rfl,
        show ((0 : (omegaSheaf d (FormSpace d p)).presheaf.obj
          (op (nvChartOpen c₁ f))).1 ⟨(⇑c₁.1 ∘ ⇑c₂.1.symm) y,
            transition_mem_nvChartOpen hy hsrc⟩) = 0 from rfl,
        zero_compContinuousLinearMap]
  | add u v hu hv =>
      rw [Submodule.Quotient.mk_add, map_add, map_add, sections_add_val,
        sections_add_val, hu, hv, add_compContinuousLinearMap]
  | single t s =>
      rw [chartRealizeOpen_mk_single, chartRealizeOpen_mk_single]
      exact chartAlgFormOpen_transition c₁ c₂ s t (nvChartOpen_target hy)
        hsrc (nvChartOpen_memU hy)

/-- **The chartwise realizations of one algebraic de Rham section over an
arbitrary Zariski open form a compatible family** in the sense of
`HodgePilot.AnalyticFormsCharts.IsCompat` — the transformation law of
differential forms across every pair of glued charts, at scheme
generality. -/
theorem isCompat_secRealizeChartOpen (p : ℕ) {W : X.Opens}
    (x : DR ℂ (Sec (cRingHom sX) W) p) :
    IsCompat p ((Opens.map (sPointsToZariski sX)).obj W)
      (fun c : GluedChart sX d => secRealizeChartOpen c p W x) := by
  intro c₁ c₂ y hy hsrc
  have hyi : (⇑c₁.1 ∘ ⇑c₂.1.symm) y ∈
      imageOpen c₁ ((Opens.map (sPointsToZariski sX)).obj W) :=
    transition_mem_imageOpen hy hsrc
  rw [sectionExtendV_apply_of_mem _ hy, sectionExtendV_apply_of_mem _ hyi,
    secRealizeChartOpen_val, secRealizeChartOpen_val]
  exact chartRealizeOpen_transition c₁ c₂ (1 : Sec (cRingHom sX) W) p x
    (mem_nvChartOpen_one hy) hsrc

end CrossChartOpen

/-! ## 5. The assembled compatible family

The packaging of the realized family as an element of the
compatible-families subgroup of `HodgePilot.AnalyticFormsCharts`, and as
an additive map in the de Rham section — the deliverable of this rung.
The chain map, the whiskering to the affine site, and every junction- or
flag-shaped consequence are rung R4's and are deliberately NOT here. -/

section FamilyAssembly

variable {X : Scheme} {sX : X ⟶ Spec (CommRingCat.of ℂ)} {d : ℕ}

/-- **The assembled compatible family**: the chartwise realizations of a
de Rham section over an arbitrary Zariski open of a ℂ-scheme, as an
element of the compatible-families subgroup over the pullback of the
open.  A constructed element; no claim is made that the assignment is
injective, surjective, or an isomorphism, and nothing here constructs the
proper-scope forms input. -/
def secRealizeFamilyOpen (p : ℕ) (W : X.Opens)
    (x : DR ℂ (Sec (cRingHom sX) W) p) :
    ↥(compatSubgroup sX d p ((Opens.map (sPointsToZariski sX)).obj W)) :=
  ⟨fun c : GluedChart sX d => secRealizeChartOpen c p W x,
    isCompat_secRealizeChartOpen p x⟩

/-- Component receipt for the assembled family. -/
theorem secRealizeFamilyOpen_val (p : ℕ) (W : X.Opens)
    (x : DR ℂ (Sec (cRingHom sX) W) p) (c : GluedChart sX d) :
    (secRealizeFamilyOpen (d := d) p W x).1 c =
      secRealizeChartOpen c p W x := rfl

/-- **The assembled compatible family as an additive map** (the exact
per-open component shape the rung-P4 presheaf assembly consumes): from
the degree-`p` term of the presented algebraic de Rham complex of the
section ring of `W` to the compatible families over the pullback of `W`.
A constructed additive map; **no claim is made that it is injective,
surjective, or an isomorphism**. -/
def secRealizeFamilyHom (p : ℕ) (W : X.Opens) :
    DR ℂ (Sec (cRingHom sX) W) p →+
      ↥(compatSubgroup sX d p ((Opens.map (sPointsToZariski sX)).obj W)) :=
  AddMonoidHom.mk' (fun x => secRealizeFamilyOpen p W x)
    (fun x x' => by
      refine Subtype.ext (funext fun c => ?_)
      show secRealizeChartOpen c p W (x + x') =
        secRealizeChartOpen c p W x + secRealizeChartOpen c p W x'
      exact secRealizeChartOpen_add c p W x x')

/-- Application receipt for the additive packaging. -/
theorem secRealizeFamilyHom_apply (p : ℕ) (W : X.Opens)
    (x : DR ℂ (Sec (cRingHom sX) W) p) :
    secRealizeFamilyHom (d := d) p W x = secRealizeFamilyOpen p W x := rfl

end FamilyAssembly

end HodgePilot.ProperFormsAssembly
