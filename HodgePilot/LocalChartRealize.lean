import HodgePilot.PointEvalOpen

/-! # The local chart realization calculus: evaluation-realization of
# sections over Zariski opens in glued-chart coordinates

Rung R2 of the proper-scope campaign (rungs labelled R1–R4 to avoid
collision with the classical named `Prop`s P1–P6 of
`HodgePilot.HodgePredicate`): the `HodgePilot.HodgeFlagAffine`
§§2-8 realization calculus, re-keyed at section rings of Zariski opens
(in particular affine opens) of a ℂ-scheme.  The affine file's calculus
evaluates GLOBAL sections in chart coordinates; on a scheme whose global
section ring is small (e.g. a finite field extension of ℂ) that calculus
realizes only constants.  This file replaces the global evaluation by
`HodgePilot.PointEvalOpen.sPointEvalOpen` — the evaluation of sections
over an open `U` at analytic points lying over `U` — and mirrors the
whole chart-local calculus at that evaluation: the non-vanishing chart
locus of a section over `U`, the evaluation module structure, the
chart-local realization of algebraic forms of `Sec U`, its localized
lift through `DeRham.locMap`, and the Leibniz/wedge/d-intertwine pack.

The analytic core is the two-joint factoring proved by the P1 probe:
sections over the patch chart's open image evaluate through the
standard-smooth patch chart (`chartEvOpen_eq_patch`,
`analyticAt_chartEvOpen_patch`); sections over a basic open of that
image factor through the localization as numerator-over-power of
patch-open evaluations (`analyticAt_chartEvOpen_basicOpen`); sections
over an arbitrary open reduce to the basic-open case by shrinking to a
basic open of the patch chart's ring through the point
(`analyticAt_chartEvOpen`).

Every map below is a constructed evaluation or a constructed linear map
between constructed modules of sections, at exactly the stated scope —
sections over Zariski opens of a ℂ-scheme, chart-locally on its analytic
point-space — and nothing stronger.  **No claim is made anywhere that
any map in this file is injective, surjective, an isomorphism, or a
quasi-isomorphism**; no comparison theorem is stated, implied, or
approached.  Nothing here constructs the proper-scope forms input, and
nothing here makes the Hodge conjecture statable.

## Main definitions

* `chartEvOpen c b` / `chartGradOpen c b` — the evaluation of a section
  over a Zariski open `U` in the coordinates of a glued chart `c`
  (junk-valued zero off the locus of points lying over `U`; analytic at
  chart-target points lying over `U`, `analyticAt_chartEvOpen`), and its
  differential;
* `nvChartOpen c f` — the non-vanishing chart locus of a section `f`
  over `U`: the chart-target points lying over the basic open `D(f)`;
* `chartRealizeOpen c f p` — **the chart-local realization of algebraic
  forms of the section ring of `U`** on `nvChartOpen c f`
  (`s • dt₁ ∧ … ∧ dt_p ↦ (ev s) • d(ev t₁) ∧ … ∧ d(ev t_p)`);
* `localizedRealizeChartOpen c f p` — **the chart-local localized
  realization at opens**: the `IsLocalizedModule` lift of
  `chartRealizeOpen` through the de Rham localization `DeRham.locMap` —
  a lift, not a formula — with characterizing identity
  `localizedRealizeChartOpen_locMap` and d-intertwine
  `dSection_localizedRealizeChartOpen`;
* `localizedRealizeChartOpen_mul_compat` — cover-dense naturality within
  one chart across `D(f·g) ≤ D(f)`, by localization uniqueness.

## Credits

The template mirrored throughout is `HodgePilot.HodgeFlagAffine` §§2-8
(itself on `HodgePilot.ComparisonAffine` / `HodgePilot.ComparisonLocalize`);
the evaluation at opens is `HodgePilot.PointEvalOpen`; the charts and the
patch calculus are `HodgePilot.ChartsGlue` / `HodgePilot.ChartsSmoothAffine`
on `HodgePilot.AnalyticGlue`; the section-ring interface and the
localization interface are `HodgePilot.DeRhamPresheaf` /
`HodgePilot.DeRhamSheaf`; `IsLocalizedModule` is Mathlib's.
-/

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 1000000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry

noncomputable section

namespace HodgePilot.LocalChartRealize

open HodgePilot HodgePilot.Analytic HodgePilot.DeRham HodgePilot.DeRhamPresheaf
open HodgePilot.DeRhamSheaf HodgePilot.ChartsGlue HodgePilot.ChartsSmoothAffine
open HodgePilot.AnalyticFormsCharts HodgePilot.ComparisonAffine
open HodgePilot.StalkDetect HodgePilot.HodgeFlagAffine HodgePilot.PointEvalOpen

/-! ## 1. The chart evaluation of sections over opens -/

section ChartEvalOpen

variable {X : Scheme} {sX : X ⟶ Spec (CommRingCat.of ℂ)} {d : ℕ}

/-- The single module-level decidability instance for membership of points
in Zariski opens (one instance, module-level, never per-def
`open Classical`). -/
instance instDecidableMemOpens {Y : Scheme} (x : Y) (U : Y.Opens) :
    Decidable (x ∈ U) :=
  Classical.dec _

/-- **The chart evaluation of a section over a Zariski open `U`** in the
coordinates of a glued chart: read the coordinate point back into the
analytic point-space and evaluate over `U` (`sPointEvalOpen`) when the
underlying Zariski point lies in `U`; junk-valued (zero) otherwise.
Analytic at chart-target points lying over `U`
(`analyticAt_chartEvOpen`). -/
def chartEvOpen (c : GluedChart sX d) {U : X.Opens} (b : Sec (cRingHom sX) U) :
    (Fin d → ℂ) → ℂ :=
  fun y =>
    if h : toSpace sX (c.1.symm y) ∈ U then sPointEvalOpen (c.1.symm y) h b
    else 0

theorem chartEvOpen_apply (c : GluedChart sX d) {U : X.Opens}
    (b : Sec (cRingHom sX) U) (y : Fin d → ℂ) :
    chartEvOpen c b y =
      if h : toSpace sX (c.1.symm y) ∈ U then sPointEvalOpen (c.1.symm y) h b
      else 0 := rfl

theorem chartEvOpen_of_mem (c : GluedChart sX d) {U : X.Opens}
    (b : Sec (cRingHom sX) U) {y : Fin d → ℂ}
    (h : toSpace sX (c.1.symm y) ∈ U) :
    chartEvOpen c b y = sPointEvalOpen (c.1.symm y) h b := by
  rw [chartEvOpen_apply]
  exact dif_pos h

theorem chartEvOpen_of_notMem (c : GluedChart sX d) {U : X.Opens}
    (b : Sec (cRingHom sX) U) {y : Fin d → ℂ}
    (h : ¬ toSpace sX (c.1.symm y) ∈ U) :
    chartEvOpen c b y = 0 := by
  rw [chartEvOpen_apply]
  exact dif_neg h

theorem chartEvOpen_add (c : GluedChart sX d) {U : X.Opens}
    (a b : Sec (cRingHom sX) U) (y : Fin d → ℂ) :
    chartEvOpen c (a + b) y = chartEvOpen c a y + chartEvOpen c b y := by
  by_cases h : toSpace sX (c.1.symm y) ∈ U
  · rw [chartEvOpen_of_mem c (a + b) h, chartEvOpen_of_mem c a h,
      chartEvOpen_of_mem c b h]
    exact map_add (sPointEvalOpen (c.1.symm y) h) a b
  · rw [chartEvOpen_of_notMem c (a + b) h, chartEvOpen_of_notMem c a h,
      chartEvOpen_of_notMem c b h, add_zero]

theorem chartEvOpen_mul (c : GluedChart sX d) {U : X.Opens}
    (a b : Sec (cRingHom sX) U) (y : Fin d → ℂ) :
    chartEvOpen c (a * b) y = chartEvOpen c a y * chartEvOpen c b y := by
  by_cases h : toSpace sX (c.1.symm y) ∈ U
  · rw [chartEvOpen_of_mem c (a * b) h, chartEvOpen_of_mem c a h,
      chartEvOpen_of_mem c b h]
    exact map_mul (sPointEvalOpen (c.1.symm y) h) a b
  · rw [chartEvOpen_of_notMem c (a * b) h, chartEvOpen_of_notMem c a h,
      chartEvOpen_of_notMem c b h, mul_zero]

theorem chartEvOpen_one (c : GluedChart sX d) {U : X.Opens} {y : Fin d → ℂ}
    (h : toSpace sX (c.1.symm y) ∈ U) :
    chartEvOpen c (1 : Sec (cRingHom sX) U) y = 1 := by
  rw [chartEvOpen_of_mem c 1 h]
  exact map_one (sPointEvalOpen (c.1.symm y) h)

theorem chartEvOpen_pow (c : GluedChart sX d) {U : X.Opens}
    (b : Sec (cRingHom sX) U) (k : ℕ) {y : Fin d → ℂ}
    (h : toSpace sX (c.1.symm y) ∈ U) :
    chartEvOpen c (b ^ k) y = chartEvOpen c b y ^ k := by
  rw [chartEvOpen_of_mem c (b ^ k) h, chartEvOpen_of_mem c b h]
  exact map_pow (sPointEvalOpen (c.1.symm y) h) b k

theorem chartEvOpen_algebraMap (c : GluedChart sX d) {U : X.Opens} (z : ℂ)
    {y : Fin d → ℂ} (h : toSpace sX (c.1.symm y) ∈ U) :
    chartEvOpen c (algebraMap ℂ (Sec (cRingHom sX) U) z) y = z := by
  rw [chartEvOpen_of_mem c _ h, AlgHom.commutes, Algebra.algebraMap_self]
  rfl

/-- **The evaluation commutes with restriction along `U ≤ V`**, at points
lying over `U`. -/
theorem chartEvOpen_res_le (c : GluedChart sX d) {U V : X.Opens} (hUV : U ≤ V)
    (b : Sec (cRingHom sX) V) {y : Fin d → ℂ}
    (h : toSpace sX (c.1.symm y) ∈ U) :
    chartEvOpen c (res (cRingHom sX) hUV b) y = chartEvOpen c b y := by
  rw [chartEvOpen_of_mem c _ h, chartEvOpen_of_mem c b (hUV h)]
  exact sPointEvalOpen_res_le (c.1.symm y) hUV h (hUV h) b

/-- Evaluation of a power's base does not vanish where the evaluation of the
base does not vanish. -/
theorem chartEvOpen_powers_ne_zero (c : GluedChart sX d) {U : X.Opens}
    {f : Sec (cRingHom sX) U} {y : Fin d → ℂ}
    (hU : toSpace sX (c.1.symm y) ∈ U) (hy : chartEvOpen c f y ≠ 0)
    (s : Submonoid.powers f) :
    chartEvOpen c (s : Sec (cRingHom sX) U) y ≠ 0 := by
  obtain ⟨k, hk⟩ := s.2
  rw [← hk, chartEvOpen_pow c f k hU]
  exact pow_ne_zero _ hy

/-- **The transition identity for chart evaluations at opens**: two glued
charts evaluate a section over `U` identically at a common underlying
point (both are the evaluation at opens of that point). -/
theorem chartEvOpen_transition (c₁ c₂ : GluedChart sX d) {U : X.Opens}
    (b : Sec (cRingHom sX) U) {y : Fin d → ℂ}
    (hsrc : c₂.1.symm y ∈ c₁.1.source) :
    chartEvOpen c₂ b y = chartEvOpen c₁ b ((⇑c₁.1 ∘ ⇑c₂.1.symm) y) := by
  have hpt : c₁.1.symm ((⇑c₁.1 ∘ ⇑c₂.1.symm) y) = c₂.1.symm y :=
    c₁.1.left_inv hsrc
  rw [chartEvOpen_apply, chartEvOpen_apply, hpt]

end ChartEvalOpen

/-! ## 2. The patch transport: probe points and the probe computation at
the patch chart's open image (the P1 probe's proven pack, shipped) -/

section PatchTransport

variable {X : Scheme} {sX : X ⟶ Spec (CommRingCat.of ℂ)} {d : ℕ}

/-- The `appLE`-to-`appTop` collapse for any morphism out of the one-point
space `Spec ℂ` (the ⊤-transport is invisible; the arbitrary-source mirror
of `PointEvalOpen.appLE_top`). -/
theorem appLE_top_hom {Z : Scheme} (q : Spec (CommRingCat.of ℂ) ⟶ Z)
    (e : (⊤ : (Spec (CommRingCat.of ℂ)).Opens) ≤ q ⁻¹ᵁ (⊤ : Z.Opens))
    (b : Γ(Z, ⊤)) : q.appLE ⊤ ⊤ e b = q.appTop b := by
  show (Spec (CommRingCat.of ℂ)).presheaf.map (homOfLE e).op (q.app ⊤ b) =
    q.appTop b
  have h1 : (Spec (CommRingCat.of ℂ)).presheaf.map (homOfLE e).op =
      𝟙 Γ(Spec (CommRingCat.of ℂ), ⊤) :=
    (congrArg (Spec (CommRingCat.of ℂ)).presheaf.map
      (show (homOfLE e).op = 𝟙 (op (⊤ : (Spec (CommRingCat.of ℂ)).Opens)) from
        rfl)).trans
      ((Spec (CommRingCat.of ℂ)).presheaf.map_id _)
  exact congrArg
    (fun g : Γ(Spec (CommRingCat.of ℂ), ⊤) ⟶ Γ(Spec (CommRingCat.of ℂ), ⊤) =>
      g (q.app ⊤ b)) h1

/-- The transport of a section over a chart's open image into the chart's
coordinate ring (the chart-open mirror of `HodgeFlagAffine.chartRingMap`). -/
def chartRingMapOpen (c : Chart sX) :
    Sec (cRingHom sX) c.hom.opensRange →+* c.A :=
  ((Scheme.ΓSpecIso (CommRingCat.of c.A)).hom.hom.comp
    (c.hom.appLE c.hom.opensRange ⊤ (Scheme.Hom.preimage_opensRange c.hom).ge).hom :
    Sec (cRingHom sX) c.hom.opensRange →+* c.A)

/-- **The probe computation at the chart's open image** (canonicity witness
for the chart evaluations at opens): evaluating a section of the chart's
open image at a probe point is evaluating the chart-ring transport at the
underlying character (mirror of `HodgeFlagAffine.sPointEval_probe`). -/
theorem sPointEvalOpen_probe (c : Chart sX) (φ : CPoints c.A)
    (h : toSpace sX (probe sX c.hom c.over φ) ∈ c.hom.opensRange)
    (b : Sec (cRingHom sX) c.hom.opensRange) :
    sPointEvalOpen (probe sX c.hom c.over φ) h b = φ (chartRingMapOpen c b) := by
  rw [sPointEvalOpen_apply]
  have h1 : (probe sX c.hom c.over φ).1.appLE c.hom.opensRange ⊤
      (preimage_eq_top (probe sX c.hom c.over φ) h).ge b =
      (Spec.map (CommRingCat.ofHom φ.toRingHom)).appLE ⊤ ⊤ le_rfl
        (c.hom.appLE c.hom.opensRange ⊤
          (Scheme.Hom.preimage_opensRange c.hom).ge b) :=
    (congrArg
      (fun g : Γ(X, c.hom.opensRange) ⟶ Γ(Spec (CommRingCat.of ℂ), ⊤) => g b)
      (Scheme.Hom.appLE_comp_appLE (Spec.map (CommRingCat.ofHom φ.toRingHom))
        c.hom c.hom.opensRange ⊤ ⊤
        (Scheme.Hom.preimage_opensRange c.hom).ge le_rfl)).symm
  rw [h1, appLE_top_hom]
  have h2 := Scheme.ΓSpecIso_naturality (CommRingCat.ofHom φ.toRingHom)
  exact congrArg (fun g : Γ(Spec (CommRingCat.of c.A), ⊤) ⟶ CommRingCat.of ℂ =>
    g (c.hom.appLE c.hom.opensRange ⊤
      (Scheme.Hom.preimage_opensRange c.hom).ge b)) h2

/-- Probe points lie over the chart's open image. -/
theorem toSpace_probe_mem (c : Chart sX) (φ : CPoints c.A) :
    toSpace sX (probe sX c.hom c.over φ) ∈ c.hom.opensRange := by
  rw [toSpace_probe sX c.hom c.over φ]
  exact ⟨toZariski φ, rfl⟩

/-- Every value of the inverse of a glued chart lies over the underlying
patch chart's open image (the read-back is a probe point). -/
theorem toSpace_symm_mem (P : SPatch sX d) (c : GluedChart sX d)
    (hP : c.1 = glueChart P) (y : Fin d → ℂ) :
    toSpace sX (c.1.symm y) ∈ P.chart.hom.opensRange := by
  rw [hP, glueChart_symm_apply]
  exact toSpace_probe_mem P.chart ((patchChart P.patch P.center P.ne_zero).symm y)

end PatchTransport

/-! ## 3. The chart-membership locus and the non-vanishing chart locus -/

section ChartLocus

variable {X : Scheme} {sX : X ⟶ Spec (CommRingCat.of ℂ)} {d : ℕ}

/-- The chart-membership locus of a Zariski open is open: the chart-target
points whose read-back lies over the open. -/
theorem isOpen_chartMemLocus (c : GluedChart sX d) (U : X.Opens) :
    IsOpen {y : Fin d → ℂ | y ∈ c.1.target ∧ toSpace sX (c.1.symm y) ∈ U} := by
  have hcont : ContinuousOn (fun y => toSpace sX (c.1.symm y)) c.1.target :=
    (continuous_toSpace sX).comp_continuousOn c.1.continuousOn_symm
  exact hcont.isOpen_inter_preimage c.1.open_target U.2

/-- **The non-vanishing chart locus at an open**: the chart-target points
lying over the basic open `D(f)` of a section `f` over `U`, as an open of
the model space `ℂᵈ`.  On it the read-back lies over `U`
(`nvChartOpen_memU`) and the evaluation of `f` does not vanish
(`nvChartOpen_ne_zero`). -/
def nvChartOpen (c : GluedChart sX d) {U : X.Opens} (f : Sec (cRingHom sX) U) :
    Opens (TopCat.of (Fin d → ℂ)) :=
  ⟨{y | y ∈ c.1.target ∧ toSpace sX (c.1.symm y) ∈ X.basicOpen f},
    isOpen_chartMemLocus c (X.basicOpen f)⟩

theorem mem_nvChartOpen {c : GluedChart sX d} {U : X.Opens}
    {f : Sec (cRingHom sX) U} {y : Fin d → ℂ} :
    y ∈ nvChartOpen c f ↔
      y ∈ c.1.target ∧ toSpace sX (c.1.symm y) ∈ X.basicOpen f := Iff.rfl

theorem nvChartOpen_target {c : GluedChart sX d} {U : X.Opens}
    {f : Sec (cRingHom sX) U} {y : Fin d → ℂ} (hy : y ∈ nvChartOpen c f) :
    y ∈ c.1.target := hy.1

theorem nvChartOpen_mem_basicOpen {c : GluedChart sX d} {U : X.Opens}
    {f : Sec (cRingHom sX) U} {y : Fin d → ℂ} (hy : y ∈ nvChartOpen c f) :
    toSpace sX (c.1.symm y) ∈ X.basicOpen f := hy.2

theorem nvChartOpen_memU {c : GluedChart sX d} {U : X.Opens}
    {f : Sec (cRingHom sX) U} {y : Fin d → ℂ} (hy : y ∈ nvChartOpen c f) :
    toSpace sX (c.1.symm y) ∈ U := X.basicOpen_le f hy.2

theorem nvChartOpen_ne_zero {c : GluedChart sX d} {U : X.Opens}
    {f : Sec (cRingHom sX) U} {y : Fin d → ℂ} (hy : y ∈ nvChartOpen c f) :
    chartEvOpen c f y ≠ 0 := by
  rw [chartEvOpen_of_mem c f (nvChartOpen_memU hy)]
  exact (toSpace_mem_basicOpen_iff_open (c.1.symm y) (nvChartOpen_memU hy) f).mp
    hy.2

theorem nvChartOpen_mul_le_left (c : GluedChart sX d) {U : X.Opens}
    (f g : Sec (cRingHom sX) U) :
    nvChartOpen c (f * g) ≤ nvChartOpen c f := by
  rintro y ⟨hyt, hyb⟩
  exact ⟨hyt, basicOpen_mul_le_left (cRingHom sX) f g hyb⟩

end ChartLocus

/-! ## 4. Analyticity of the chart evaluation (the P2 joint) -/

section ChartEvalAnalytic

variable {X : Scheme} {sX : X ⟶ Spec (CommRingCat.of ℂ)} {d : ℕ}

/-- The chart evaluation of a section over the patch chart's open image,
computed through the standard-smooth patch chart (the characterizing
chart-side identity, powering analyticity; the junk branch never fires
because read-backs are probe points). -/
theorem chartEvOpen_eq_patch (P : SPatch sX d) (c : GluedChart sX d)
    (hP : c.1 = glueChart P) (b : Sec (cRingHom sX) P.chart.hom.opensRange) :
    chartEvOpen c b = fun y =>
      (patchChart P.patch P.center P.ne_zero).symm y
        (chartRingMapOpen P.chart b) := by
  have key : ∀ (pt : SPoints sX) (hpt : toSpace sX pt ∈ P.chart.hom.opensRange)
      (φ : CPoints P.chart.A), pt = probe sX P.chart.hom P.chart.over φ →
      sPointEvalOpen pt hpt b = φ (chartRingMapOpen P.chart b) := by
    rintro pt hpt φ rfl
    exact sPointEvalOpen_probe P.chart φ hpt b
  funext y
  rw [chartEvOpen_of_mem c b (toSpace_symm_mem P c hP y)]
  exact key (c.1.symm y) (toSpace_symm_mem P c hP y)
    ((patchChart P.patch P.center P.ne_zero).symm y)
    (by rw [hP]; exact glueChart_symm_apply P y)

/-- **Patch-open analyticity** (first half of the joint): the chart
evaluation of a section over the patch chart's open image is analytic at
every point of the chart target. -/
theorem analyticAt_chartEvOpen_patch (P : SPatch sX d) (c : GluedChart sX d)
    (hP : c.1 = glueChart P) (b : Sec (cRingHom sX) P.chart.hom.opensRange)
    {y₀ : Fin d → ℂ} (hy₀ : y₀ ∈ c.1.target) :
    AnalyticAt ℂ (chartEvOpen c b) y₀ := by
  rw [chartEvOpen_eq_patch P c hP b]
  rw [hP, glueChart_target] at hy₀
  exact analyticAt_patchChart_symm_apply P.patch P.center P.ne_zero _ hy₀

/-- **Basic-open analyticity** (the second half of the joint): the chart
evaluation of a section over a basic open `D(f)` of the patch chart's open
image is analytic at every chart-target point lying over `D(f)` — factor
the evaluation through the localization as numerator-over-`f`-power of
patch-open evaluations, and divide. -/
theorem analyticAt_chartEvOpen_basicOpen (P : SPatch sX d) (c : GluedChart sX d)
    (hP : c.1 = glueChart P) (f : Sec (cRingHom sX) P.chart.hom.opensRange)
    (b : Sec (cRingHom sX) (X.basicOpen f)) {y₀ : Fin d → ℂ}
    (hy₀ : y₀ ∈ c.1.target) (hm : toSpace sX (c.1.symm y₀) ∈ X.basicOpen f) :
    AnalyticAt ℂ (chartEvOpen c b) y₀ := by
  letI := resAlgebra (cRingHom sX) (X.basicOpen_le f)
  haveI hloc : IsLocalization.Away f (Sec (cRingHom sX) (X.basicOpen f)) :=
    isLocalization_away (cRingHom sX) (isAffineOpen_opensRange P.chart.hom) f
  obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj (Submonoid.powers f) b
  obtain ⟨n, hn⟩ := s.2
  have key : ∀ y : Fin d → ℂ, toSpace sX (c.1.symm y) ∈ X.basicOpen f →
      chartEvOpen c b y = chartEvOpen c a y / chartEvOpen c f y ^ n := by
    intro y hy
    have hyU : toSpace sX (c.1.symm y) ∈ P.chart.hom.opensRange :=
      X.basicOpen_le f hy
    have hf0 : sPointEvalOpen (c.1.symm y) hyU f ≠ 0 :=
      (toSpace_mem_basicOpen_iff_open (c.1.symm y) hyU f).mp hy
    have h1 := congrArg (fun t => sPointEvalOpen (c.1.symm y) hy t) hs
    have h2 : sPointEvalOpen (c.1.symm y) hy
        (algebraMap (Sec (cRingHom sX) P.chart.hom.opensRange)
          (Sec (cRingHom sX) (X.basicOpen f)) s.1) =
        sPointEvalOpen (c.1.symm y) hyU s.1 :=
      sPointEvalOpen_res_le (c.1.symm y) (X.basicOpen_le f) hy hyU s.1
    have h3 : sPointEvalOpen (c.1.symm y) hy
        (algebraMap (Sec (cRingHom sX) P.chart.hom.opensRange)
          (Sec (cRingHom sX) (X.basicOpen f)) a) =
        sPointEvalOpen (c.1.symm y) hyU a :=
      sPointEvalOpen_res_le (c.1.symm y) (X.basicOpen_le f) hy hyU a
    rw [map_mul] at h1
    rw [h2, h3] at h1
    rw [← hn, map_pow] at h1
    rw [chartEvOpen_of_mem c b hy, chartEvOpen_of_mem c a hyU,
      chartEvOpen_of_mem c f hyU, eq_div_iff (pow_ne_zero n hf0)]
    exact h1
  have hev : (fun y => chartEvOpen c a y / chartEvOpen c f y ^ n)
      =ᶠ[nhds y₀] chartEvOpen c b :=
    Filter.eventuallyEq_of_mem
      ((isOpen_chartMemLocus c (X.basicOpen f)).mem_nhds ⟨hy₀, hm⟩)
      (fun y hy => (key y hy.2).symm)
  have hyU₀ : toSpace sX (c.1.symm y₀) ∈ P.chart.hom.opensRange :=
    X.basicOpen_le f hm
  have hf0' : chartEvOpen c f y₀ ^ n ≠ 0 := by
    refine pow_ne_zero n ?_
    rw [chartEvOpen_of_mem c f hyU₀]
    exact (toSpace_mem_basicOpen_iff_open (c.1.symm y₀) hyU₀ f).mp hm
  exact AnalyticAt.congr
    ((analyticAt_chartEvOpen_patch P c hP a hy₀).div
      ((analyticAt_chartEvOpen_patch P c hP f hy₀).pow n) hf0') hev

/-- **Analyticity of the chart evaluation** (the joint at arbitrary opens):
the chart evaluation of a section over ANY Zariski open `U` is analytic at
every chart-target point lying over `U` — shrink to a basic open of the
patch chart's ring inside `U` through the point, restrict, and apply the
basic-open joint. -/
theorem analyticAt_chartEvOpen (c : GluedChart sX d) {U : X.Opens}
    (b : Sec (cRingHom sX) U) {y₀ : Fin d → ℂ} (hy₀ : y₀ ∈ c.1.target)
    (hm : toSpace sX (c.1.symm y₀) ∈ U) :
    AnalyticAt ℂ (chartEvOpen c b) y₀ := by
  obtain ⟨P, hP⟩ := c.2
  obtain ⟨g, hgU, hmg⟩ :=
    (isAffineOpen_opensRange P.chart.hom).exists_basicOpen_le
      (⟨toSpace sX (c.1.symm y₀), hm⟩ : U) (toSpace_symm_mem P c hP y₀)
  have hev : chartEvOpen c (res (cRingHom sX) hgU b) =ᶠ[nhds y₀]
      chartEvOpen c b :=
    Filter.eventuallyEq_of_mem
      ((isOpen_chartMemLocus c (X.basicOpen g)).mem_nhds ⟨hy₀, hmg⟩)
      (fun y hy => chartEvOpen_res_le c hgU b hy.2)
  exact AnalyticAt.congr
    (analyticAt_chartEvOpen_basicOpen P c hP g (res (cRingHom sX) hgU b)
      hy₀ hmg) hev

end ChartEvalAnalytic

/-! ## 5. The evaluation module structure at the non-vanishing chart locus

Mirror of `HodgePilot.HodgeFlagAffine` §3, keyed at the loci
`nvChartOpen c f` so that instance search finds it whenever the open is
spelled that way. -/

section EvalModuleOpen

variable {X : Scheme} {sX : X ⟶ Spec (CommRingCat.of ℂ)} {d : ℕ}

/-- The scalar multiplication of a holomorphic `p`-form section by a section
of `X` over `U`, via the chart evaluation at opens. -/
def chartSMulSectionOpen {p : ℕ} {c : GluedChart sX d} {U : X.Opens}
    {f : Sec (cRingHom sX) U} (s : Sec (cRingHom sX) U)
    (ω : (omegaSheaf d (FormSpace d p)).presheaf.obj (op (nvChartOpen c f))) :
    (omegaSheaf d (FormSpace d p)).presheaf.obj (op (nvChartOpen c f)) :=
  sectionOfAnalyticOnNhdV (U := nvChartOpen c f)
    (g := fun z => chartEvOpen c s z • sectionExtendV ω z)
    (fun z hz =>
      (analyticAt_chartEvOpen c s (nvChartOpen_target hz)
        (nvChartOpen_memU hz)).smul
        (analyticOnNhd_sectionExtendV ω z hz))

instance instSMulChartSectionsOpen (p : ℕ) (c : GluedChart sX d) {U : X.Opens}
    (f : Sec (cRingHom sX) U) :
    SMul (Sec (cRingHom sX) U)
      ((omegaSheaf d (FormSpace d p)).presheaf.obj (op (nvChartOpen c f))) :=
  ⟨chartSMulSectionOpen⟩

/-- **The evaluation module structure at opens**: holomorphic `p`-form
sections over the non-vanishing chart locus of `f` are a module over the
section ring of `U`, via the chart evaluation at opens. -/
instance instModuleChartSectionsOpen (p : ℕ) (c : GluedChart sX d)
    {U : X.Opens} (f : Sec (cRingHom sX) U) :
    Module (Sec (cRingHom sX) U)
      ((omegaSheaf d (FormSpace d p)).presheaf.obj (op (nvChartOpen c f))) :=
  Module.ofMinimalAxioms
    (fun s ω η => Subtype.ext (funext fun y => by
      show chartEvOpen c s (↑y) • sectionExtendV (ω + η) ↑y =
        chartEvOpen c s (↑y) • sectionExtendV ω ↑y +
          chartEvOpen c s (↑y) • sectionExtendV η ↑y
      rw [sectionExtendV_apply_of_mem (ω + η) y.2,
        sectionExtendV_apply_of_mem ω y.2, sectionExtendV_apply_of_mem η y.2]
      show chartEvOpen c s (↑y) • (ω.1 y + η.1 y) =
        chartEvOpen c s (↑y) • ω.1 y + chartEvOpen c s (↑y) • η.1 y
      exact smul_add _ _ _))
    (fun s t ω => Subtype.ext (funext fun y => by
      show chartEvOpen c (s + t) (↑y) • sectionExtendV ω ↑y =
        chartEvOpen c s (↑y) • sectionExtendV ω ↑y +
          chartEvOpen c t (↑y) • sectionExtendV ω ↑y
      rw [chartEvOpen_add]
      exact add_smul (chartEvOpen c s ↑y) (chartEvOpen c t ↑y)
        (sectionExtendV ω ↑y)))
    (fun s t ω => Subtype.ext (funext fun y => by
      show chartEvOpen c (s * t) (↑y) • sectionExtendV ω ↑y =
        chartEvOpen c s (↑y) • sectionExtendV (t • ω) ↑y
      rw [sectionExtendV_apply_of_mem (t • ω) y.2]
      show chartEvOpen c (s * t) (↑y) • sectionExtendV ω ↑y =
        chartEvOpen c s (↑y) • (chartEvOpen c t (↑y) • sectionExtendV ω ↑y)
      rw [chartEvOpen_mul]
      exact mul_smul (α := ℂ) (β := FormSpace d p)
        (chartEvOpen c s ↑y) (chartEvOpen c t ↑y) (sectionExtendV ω ↑y)))
    (fun ω => Subtype.ext (funext fun y => by
      show chartEvOpen c (1 : Sec (cRingHom sX) U) (↑y) • sectionExtendV ω ↑y =
        ω.1 y
      rw [chartEvOpen_one c (nvChartOpen_memU y.2), one_smul,
        sectionExtendV_apply_of_mem ω y.2]))

theorem chartSmulOpen_val {p : ℕ} {c : GluedChart sX d} {U : X.Opens}
    {f : Sec (cRingHom sX) U} (s : Sec (cRingHom sX) U)
    (ω : (omegaSheaf d (FormSpace d p)).presheaf.obj (op (nvChartOpen c f)))
    (y : ↥(nvChartOpen c f)) :
    (s • ω).1 y = chartEvOpen c s (↑y : Fin d → ℂ) • ω.1 y := by
  show chartEvOpen c s (↑y) • sectionExtendV ω ↑y =
    chartEvOpen c s (↑y) • ω.1 y
  rw [sectionExtendV_apply_of_mem ω y.2]

/-- The inverse-evaluation scalar action `(1/g) • ω` on sections over the
non-vanishing chart locus of `g`-dividing data (analytic `1/g`). -/
def invChartSMulSectionOpen {p : ℕ} {c : GluedChart sX d} {U : X.Opens}
    {f : Sec (cRingHom sX) U} (g : Sec (cRingHom sX) U)
    (hg : ∀ z ∈ nvChartOpen c f, chartEvOpen c g z ≠ 0)
    (ω : (omegaSheaf d (FormSpace d p)).presheaf.obj (op (nvChartOpen c f))) :
    (omegaSheaf d (FormSpace d p)).presheaf.obj (op (nvChartOpen c f)) :=
  sectionOfAnalyticOnNhdV (U := nvChartOpen c f)
    (g := fun z => (chartEvOpen c g z)⁻¹ • sectionExtendV ω z)
    (fun z hz =>
      (((analyticAt_chartEvOpen c g (nvChartOpen_target hz)
        (nvChartOpen_memU hz))).inv (hg z hz)).smul
        (analyticOnNhd_sectionExtendV ω z hz))

theorem invChartSMulSectionOpen_val {p : ℕ} {c : GluedChart sX d}
    {U : X.Opens} {f : Sec (cRingHom sX) U} (g : Sec (cRingHom sX) U)
    (hg : ∀ z ∈ nvChartOpen c f, chartEvOpen c g z ≠ 0)
    (ω : (omegaSheaf d (FormSpace d p)).presheaf.obj (op (nvChartOpen c f)))
    (y : ↥(nvChartOpen c f)) :
    (invChartSMulSectionOpen g hg ω).1 y =
      (chartEvOpen c g (↑y : Fin d → ℂ))⁻¹ • ω.1 y := by
  show (chartEvOpen c g ↑y)⁻¹ • sectionExtendV ω ↑y =
    (chartEvOpen c g ↑y)⁻¹ • ω.1 y
  rw [sectionExtendV_apply_of_mem ω y.2]

theorem invChartOpen_smul_cancel {p : ℕ} {c : GluedChart sX d} {U : X.Opens}
    {f : Sec (cRingHom sX) U} (g : Sec (cRingHom sX) U)
    (hg : ∀ z ∈ nvChartOpen c f, chartEvOpen c g z ≠ 0)
    (ω : (omegaSheaf d (FormSpace d p)).presheaf.obj (op (nvChartOpen c f))) :
    invChartSMulSectionOpen g hg (g • ω) = ω := by
  refine Subtype.ext (funext fun y => ?_)
  show (chartEvOpen c g ↑y)⁻¹ • sectionExtendV (g • ω) ↑y = ω.1 y
  rw [sectionExtendV_apply_of_mem (g • ω) y.2]
  show (chartEvOpen c g ↑y)⁻¹ • (chartEvOpen c g ↑y • sectionExtendV ω ↑y) =
    ω.1 y
  rw [inv_smul_smul₀ (hg (↑y : Fin d → ℂ) y.2), sectionExtendV_apply_of_mem ω y.2]

theorem smul_invChartOpen_cancel {p : ℕ} {c : GluedChart sX d} {U : X.Opens}
    {f : Sec (cRingHom sX) U} (g : Sec (cRingHom sX) U)
    (hg : ∀ z ∈ nvChartOpen c f, chartEvOpen c g z ≠ 0)
    (η : (omegaSheaf d (FormSpace d p)).presheaf.obj (op (nvChartOpen c f))) :
    g • invChartSMulSectionOpen g hg η = η := by
  refine Subtype.ext (funext fun y => ?_)
  show chartEvOpen c g ↑y • sectionExtendV (invChartSMulSectionOpen g hg η) ↑y =
    η.1 y
  rw [sectionExtendV_apply_of_mem (invChartSMulSectionOpen g hg η) y.2]
  show chartEvOpen c g ↑y • ((chartEvOpen c g ↑y)⁻¹ • sectionExtendV η ↑y) =
    η.1 y
  rw [smul_inv_smul₀ (hg (↑y : Fin d → ℂ) y.2), sectionExtendV_apply_of_mem η y.2]

/-- **Non-vanishing sections act invertibly**: multiplication by a section
over `U` with no zeros on the locus is a unit of the endomorphism ring of
the sections module. -/
theorem isUnit_algebraMap_end_chartOpen {p : ℕ} {c : GluedChart sX d}
    {U : X.Opens} {f : Sec (cRingHom sX) U} {g : Sec (cRingHom sX) U}
    (hg : ∀ z ∈ nvChartOpen c f, chartEvOpen c g z ≠ 0) :
    IsUnit (algebraMap (Sec (cRingHom sX) U)
      (Module.End (Sec (cRingHom sX) U)
        ((omegaSheaf d (FormSpace d p)).presheaf.obj
          (op (nvChartOpen c f)))) g) := by
  rw [Module.End.isUnit_iff]
  constructor
  · intro ω η h
    have h3 : g • ω = g • η := h
    calc ω = invChartSMulSectionOpen g hg (g • ω) :=
          (invChartOpen_smul_cancel g hg ω).symm
      _ = invChartSMulSectionOpen g hg (g • η) := by rw [h3]
      _ = η := invChartOpen_smul_cancel g hg η
  · intro η
    exact ⟨invChartSMulSectionOpen g hg η, smul_invChartOpen_cancel g hg η⟩

end EvalModuleOpen

/-! ## 6. The chart-local realization of algebraic forms of section rings

Mirror of `HodgePilot.HodgeFlagAffine` §4, with the global evaluation
replaced by the chart evaluation at opens. -/

section ChartRealizeOpen

variable {X : Scheme} {sX : X ⟶ Spec (CommRingCat.of ℂ)} {d : ℕ}

/-- The differential of the chart evaluation at opens. -/
def chartGradOpen (c : GluedChart sX d) {U : X.Opens}
    (b : Sec (cRingHom sX) U) : (Fin d → ℂ) → ((Fin d → ℂ) →L[ℂ] ℂ) :=
  fun y => fderiv ℂ (chartEvOpen c b) y

theorem chartGradOpen_add (c : GluedChart sX d) {U : X.Opens}
    (a b : Sec (cRingHom sX) U) {y : Fin d → ℂ} (hy : y ∈ c.1.target)
    (hm : toSpace sX (c.1.symm y) ∈ U) :
    chartGradOpen c (a + b) y = chartGradOpen c a y + chartGradOpen c b y := by
  have h : chartEvOpen c (a + b) =
      fun z => chartEvOpen c a z + chartEvOpen c b z :=
    funext fun z => chartEvOpen_add c a b z
  show fderiv ℂ (chartEvOpen c (a + b)) y = _
  rw [h, fderiv_fun_add (analyticAt_chartEvOpen c a hy hm).differentiableAt
    (analyticAt_chartEvOpen c b hy hm).differentiableAt]
  rfl

theorem chartGradOpen_mul (c : GluedChart sX d) {U : X.Opens}
    (a b : Sec (cRingHom sX) U) {y : Fin d → ℂ} (hy : y ∈ c.1.target)
    (hm : toSpace sX (c.1.symm y) ∈ U) :
    chartGradOpen c (a * b) y =
      chartEvOpen c a y • chartGradOpen c b y +
        chartEvOpen c b y • chartGradOpen c a y := by
  have h : chartEvOpen c (a * b) =
      fun z => chartEvOpen c a z * chartEvOpen c b z :=
    funext fun z => chartEvOpen_mul c a b z
  show fderiv ℂ (chartEvOpen c (a * b)) y = _
  rw [h, fderiv_fun_mul (analyticAt_chartEvOpen c a hy hm).differentiableAt
    (analyticAt_chartEvOpen c b hy hm).differentiableAt]
  rfl

theorem chartGradOpen_algebraMap (c : GluedChart sX d) {U : X.Opens} (z : ℂ)
    {y : Fin d → ℂ} (hy : y ∈ c.1.target)
    (hm : toSpace sX (c.1.symm y) ∈ U) :
    chartGradOpen c (algebraMap ℂ (Sec (cRingHom sX) U) z) y = 0 := by
  have hev : chartEvOpen c (algebraMap ℂ (Sec (cRingHom sX) U) z)
      =ᶠ[nhds y] fun _ => z :=
    Filter.eventuallyEq_of_mem ((isOpen_chartMemLocus c U).mem_nhds ⟨hy, hm⟩)
      (fun w hw => chartEvOpen_algebraMap c z hw.2)
  show fderiv ℂ (chartEvOpen c (algebraMap ℂ (Sec (cRingHom sX) U) z)) y = 0
  rw [hev.fderiv_eq]
  exact fderiv_const_apply (𝕜 := ℂ) z

/-- **The chart realization of a presented generator-with-coefficient at
opens**: `s • dt₀ ∧ … ∧ dt_{p-1} ↦ (ev s) • d(ev t₀) ∧ … ∧ d(ev t_{p-1})`
in chart coordinates.  Junk off the chart-membership locus; analytic on
it. -/
def chartAlgFormOpen {p : ℕ} (c : GluedChart sX d) {U : X.Opens}
    (s : Sec (cRingHom sX) U) (t : Fin p → Sec (cRingHom sX) U) :
    (Fin d → ℂ) → FormSpace d p :=
  fun y => chartEvOpen c s y • formOfTuple (fun j => chartGradOpen c (t j) y)

theorem chartAlgFormOpen_apply {p : ℕ} (c : GluedChart sX d) {U : X.Opens}
    (s : Sec (cRingHom sX) U) (t : Fin p → Sec (cRingHom sX) U)
    (y : Fin d → ℂ) :
    chartAlgFormOpen c s t y =
      chartEvOpen c s y • formOfTuple (fun j => chartGradOpen c (t j) y) := rfl

/-- Evaluation of a tuple of sections over `U`, as a map into `ℂ^q`. -/
def chartEvalPiOpen {q : ℕ} (c : GluedChart sX d) {U : X.Opens}
    (u : Fin q → Sec (cRingHom sX) U) : (Fin d → ℂ) → (Fin q → ℂ) :=
  fun y k => chartEvOpen c (u k) y

theorem analyticAt_chartEvalPiOpen {q : ℕ} (c : GluedChart sX d) {U : X.Opens}
    (u : Fin q → Sec (cRingHom sX) U) {y : Fin d → ℂ} (hy : y ∈ c.1.target)
    (hm : toSpace sX (c.1.symm y) ∈ U) :
    AnalyticAt ℂ (chartEvalPiOpen c u) y :=
  AnalyticAt.pi fun k => analyticAt_chartEvOpen c (u k) hy hm

theorem hasFDerivAt_chartEvalPiOpen {q : ℕ} (c : GluedChart sX d) {U : X.Opens}
    (u : Fin q → Sec (cRingHom sX) U) {y : Fin d → ℂ} (hy : y ∈ c.1.target)
    (hm : toSpace sX (c.1.symm y) ∈ U) :
    HasFDerivAt (chartEvalPiOpen c u)
      (ContinuousLinearMap.pi fun k => chartGradOpen c (u k) y) y :=
  hasFDerivAt_pi.mpr fun k =>
    (analyticAt_chartEvOpen c (u k) hy hm).differentiableAt.hasFDerivAt

theorem fderiv_chartEvalPiOpen {q : ℕ} (c : GluedChart sX d) {U : X.Opens}
    (u : Fin q → Sec (cRingHom sX) U) {y : Fin d → ℂ} (hy : y ∈ c.1.target)
    (hm : toSpace sX (c.1.symm y) ∈ U) :
    fderiv ℂ (chartEvalPiOpen c u) y =
      ContinuousLinearMap.pi fun k => chartGradOpen c (u k) y :=
  (hasFDerivAt_chartEvalPiOpen c u hy hm).fderiv

/-- **The pullback presentation of the chart realization at opens** (on the
chart-membership locus): `chartAlgFormOpen c s t` is the pullback of the
universal coefficient form of `HodgePilot.ComparisonAffine` along the
evaluation map of the tuple `(s, t)`. -/
theorem chartAlgFormOpen_eq_pullback_at {p : ℕ} (c : GluedChart sX d)
    {U : X.Opens} (s : Sec (cRingHom sX) U) (t : Fin p → Sec (cRingHom sX) U)
    {y : Fin d → ℂ} (hy : y ∈ c.1.target)
    (hm : toSpace sX (c.1.symm y) ∈ U) :
    chartAlgFormOpen c s t y =
      (coeffForm p (chartEvalPiOpen c (Fin.cons s t) y)).compContinuousLinearMap
        (fderiv ℂ (chartEvalPiOpen c (Fin.cons s t)) y) := by
  rw [chartAlgFormOpen_apply, coeffForm, smul_compContinuousLinearMap,
    tailProjForm, formOfTuple_compContinuousLinearMap,
    fderiv_chartEvalPiOpen c _ hy hm]
  congr 1

/-- **The chart realization at opens is analytic on the chart-membership
locus.** -/
theorem analyticOnNhd_chartAlgFormOpen {p : ℕ} (c : GluedChart sX d)
    {U : X.Opens} (s : Sec (cRingHom sX) U)
    (t : Fin p → Sec (cRingHom sX) U) :
    AnalyticOnNhd ℂ (chartAlgFormOpen c s t)
      {y : Fin d → ℂ | y ∈ c.1.target ∧ toSpace sX (c.1.symm y) ∈ U} := by
  have hopen : IsOpen
      {y : Fin d → ℂ | y ∈ c.1.target ∧ toSpace sX (c.1.symm y) ∈ U} :=
    isOpen_chartMemLocus c U
  have hτ : AnalyticOnNhd ℂ (chartEvalPiOpen c (Fin.cons s t))
      {y : Fin d → ℂ | y ∈ c.1.target ∧ toSpace sX (c.1.symm y) ∈ U} :=
    fun y hy => analyticAt_chartEvalPiOpen c _ hy.1 hy.2
  have hτd : AnalyticOnNhd ℂ (fderiv ℂ (chartEvalPiOpen c (Fin.cons s t)))
      {y : Fin d → ℂ | y ∈ c.1.target ∧ toSpace sX (c.1.symm y) ∈ U} :=
    hτ.fderiv_of_isOpen hopen
  refine PolydiscPoincare.analyticOnNhd_of_differentiableOn hopen ?_
  intro y hy
  have hev : chartAlgFormOpen c s t =ᶠ[nhds y] fun z =>
      (coeffForm p (chartEvalPiOpen c (Fin.cons s t) z)).compContinuousLinearMap
        (fderiv ℂ (chartEvalPiOpen c (Fin.cons s t)) z) :=
    Filter.eventuallyEq_of_mem (hopen.mem_nhds hy)
      (fun z hz => chartAlgFormOpen_eq_pullback_at c s t hz.1 hz.2)
  have h0 : (fun z => coeffForm p (chartEvalPiOpen c (Fin.cons s t) z)) =
      fun z =>
      (ContinuousLinearMap.proj (0 : Fin (p + 1)) :
        (Fin (p + 1) → ℂ) →L[ℂ] ℂ) (chartEvalPiOpen c (Fin.cons s t) z) •
        tailProjForm p :=
    rfl
  have h1 : DifferentiableAt ℂ
      (fun z => coeffForm p (chartEvalPiOpen c (Fin.cons s t) z)) y := by
    rw [h0]
    have h2 : (fun z => (ContinuousLinearMap.proj (0 : Fin (p + 1)) :
        (Fin (p + 1) → ℂ) →L[ℂ] ℂ) (chartEvalPiOpen c (Fin.cons s t) z)) =
        chartEvOpen c s :=
      rfl
    refine DifferentiableAt.smul_const ?_ (tailProjForm p)
    rw [h2]
    exact (analyticAt_chartEvOpen c s hy.1 hy.2).differentiableAt
  have h3 : DifferentiableAt ℂ (fun z =>
      (coeffForm p (chartEvalPiOpen c (Fin.cons s t) z)).compContinuousLinearMap
        (fderiv ℂ (chartEvalPiOpen c (Fin.cons s t)) z)) y :=
    h1.continuousAlternatingMapCompContinuousLinearMap
      ((hτd y hy).differentiableAt)
  exact (h3.congr_of_eventuallyEq hev).differentiableWithinAt

/-- The chart realization of a generator at opens, as a linear map in the
coefficient into sections over the non-vanishing chart locus. -/
def chartAlgFormSecOpen {p : ℕ} (c : GluedChart sX d) {U : X.Opens}
    (f : Sec (cRingHom sX) U) (t : Fin p → Sec (cRingHom sX) U) :
    Sec (cRingHom sX) U →ₗ[Sec (cRingHom sX) U]
      (omegaSheaf d (FormSpace d p)).presheaf.obj (op (nvChartOpen c f)) where
  toFun s := sectionOfAnalyticOnNhdV
    ((analyticOnNhd_chartAlgFormOpen c s t).mono
      (fun y hy => ⟨nvChartOpen_target hy, nvChartOpen_memU hy⟩))
  map_add' s s' := by
    refine Subtype.ext (funext fun y => ?_)
    rw [sections_add_val]
    show chartAlgFormOpen c (s + s') t ↑y =
      chartAlgFormOpen c s t ↑y + chartAlgFormOpen c s' t ↑y
    rw [chartAlgFormOpen_apply, chartAlgFormOpen_apply, chartAlgFormOpen_apply,
      chartEvOpen_add]
    exact add_smul (chartEvOpen c s ↑y) (chartEvOpen c s' ↑y)
      (formOfTuple fun j => chartGradOpen c (t j) ↑y)
  map_smul' a s := by
    refine Subtype.ext (funext fun y => ?_)
    rw [RingHom.id_apply, chartSmulOpen_val]
    show chartAlgFormOpen c (a * s) t ↑y =
      chartEvOpen c a ↑y • chartAlgFormOpen c s t ↑y
    rw [chartAlgFormOpen_apply, chartAlgFormOpen_apply, chartEvOpen_mul,
      mul_smul]

theorem chartAlgFormSecOpen_val {p : ℕ} (c : GluedChart sX d) {U : X.Opens}
    (f : Sec (cRingHom sX) U) (t : Fin p → Sec (cRingHom sX) U)
    (s : Sec (cRingHom sX) U) (y : ↥(nvChartOpen c f)) :
    (chartAlgFormSecOpen c f t s).1 y = chartAlgFormOpen c s t ↑y := rfl

/-- The realization on the free module of the presentation. -/
def preRealizeChartOpen (c : GluedChart sX d) {U : X.Opens}
    (f : Sec (cRingHom sX) U) (p : ℕ) :
    DRFree (Sec (cRingHom sX) U) p →ₗ[Sec (cRingHom sX) U]
      (omegaSheaf d (FormSpace d p)).presheaf.obj (op (nvChartOpen c f)) :=
  Finsupp.lsum ℕ fun t => chartAlgFormSecOpen c f t

theorem preRealizeChartOpen_single {p : ℕ} (c : GluedChart sX d) {U : X.Opens}
    (f : Sec (cRingHom sX) U) (t : Fin p → Sec (cRingHom sX) U)
    (s : Sec (cRingHom sX) U) :
    preRealizeChartOpen c f p (Finsupp.single t s) =
      chartAlgFormSecOpen c f t s := by
  rw [preRealizeChartOpen, Finsupp.lsum_single]

/-- Translation of a slot update through the chart gradient at opens. -/
theorem chartGradOpen_comp_update {p : ℕ} (c : GluedChart sX d) {U : X.Opens}
    (t : Fin p → Sec (cRingHom sX) U) (i : Fin p) (b : Sec (cRingHom sX) U)
    (y : Fin d → ℂ) :
    (fun j => chartGradOpen c (Function.update t i b j) y) =
      Function.update (fun j => chartGradOpen c (t j) y) i
        (chartGradOpen c b y) := by
  funext j
  rcases eq_or_ne j i with rfl | hji
  · rw [Function.update_self, Function.update_self]
  · rw [Function.update_of_ne hji, Function.update_of_ne hji]

/-- **The relations die**: the defining relations of the presented de Rham
module of the section ring of `U` are killed by the chart realization at
opens (pointwise, on the non-vanishing chart locus). -/
theorem preRealizeChartOpen_eq_zero_of_mem_relSet {p : ℕ} (c : GluedChart sX d)
    {U : X.Opens} (f : Sec (cRingHom sX) U)
    {w : DRFree (Sec (cRingHom sX) U) p}
    (hw : w ∈ relSet ℂ (Sec (cRingHom sX) U) p) :
    preRealizeChartOpen c f p w = 0 := by
  simp only [relSet, Set.mem_setOf_eq] at hw
  obtain ⟨t, i, x, y, rfl⟩ | ⟨t, i, x, y, rfl⟩ | ⟨t, i, a, rfl⟩ |
    ⟨t, i, j, hij, htij, rfl⟩ := hw
  · -- slot-wise additivity
    rw [map_sub, map_add, preRealizeChartOpen_single, preRealizeChartOpen_single,
      preRealizeChartOpen_single]
    refine Subtype.ext (funext fun z => ?_)
    rw [sections_sub_val, sections_add_val, chartAlgFormSecOpen_val,
      chartAlgFormSecOpen_val, chartAlgFormSecOpen_val]
    show chartAlgFormOpen c 1 (Function.update t i x) ↑z +
        chartAlgFormOpen c 1 (Function.update t i y) ↑z -
        chartAlgFormOpen c 1 (Function.update t i (x + y)) ↑z =
      (0 : (omegaSheaf d (FormSpace d p)).presheaf.obj
        (op (nvChartOpen c f))).1 z
    simp only [chartAlgFormOpen_apply]
    rw [chartEvOpen_one c (nvChartOpen_memU z.2)]
    simp only [one_smul]
    rw [chartGradOpen_comp_update, chartGradOpen_comp_update,
      chartGradOpen_comp_update,
      chartGradOpen_add c x y (nvChartOpen_target z.2) (nvChartOpen_memU z.2),
      formOfTuple_update_add (fun j => chartGradOpen c (t j) ↑z) i
        (chartGradOpen c x ↑z) (chartGradOpen c y ↑z), sub_self]
    rfl
  · -- the Leibniz rule
    rw [map_sub, map_add, preRealizeChartOpen_single, preRealizeChartOpen_single,
      preRealizeChartOpen_single]
    refine Subtype.ext (funext fun z => ?_)
    rw [sections_sub_val, sections_add_val, chartAlgFormSecOpen_val,
      chartAlgFormSecOpen_val, chartAlgFormSecOpen_val]
    show chartAlgFormOpen c x (Function.update t i y) ↑z +
        chartAlgFormOpen c y (Function.update t i x) ↑z -
        chartAlgFormOpen c 1 (Function.update t i (x * y)) ↑z =
      (0 : (omegaSheaf d (FormSpace d p)).presheaf.obj
        (op (nvChartOpen c f))).1 z
    simp only [chartAlgFormOpen_apply]
    rw [chartEvOpen_one c (nvChartOpen_memU z.2)]
    simp only [one_smul]
    rw [chartGradOpen_comp_update, chartGradOpen_comp_update,
      chartGradOpen_comp_update,
      chartGradOpen_mul c x y (nvChartOpen_target z.2) (nvChartOpen_memU z.2),
      formOfTuple_update_add (fun j => chartGradOpen c (t j) ↑z) i
        (chartEvOpen c x ↑z • chartGradOpen c y ↑z)
        (chartEvOpen c y ↑z • chartGradOpen c x ↑z),
      formOfTuple_update_smul (fun j => chartGradOpen c (t j) ↑z) i
        (chartEvOpen c x ↑z) (chartGradOpen c y ↑z),
      formOfTuple_update_smul (fun j => chartGradOpen c (t j) ↑z) i
        (chartEvOpen c y ↑z) (chartGradOpen c x ↑z), sub_self]
    rfl
  · -- constants from ℂ die
    rw [preRealizeChartOpen_single]
    refine Subtype.ext (funext fun z => ?_)
    rw [chartAlgFormSecOpen_val]
    show chartAlgFormOpen c 1
        (Function.update t i (algebraMap ℂ (Sec (cRingHom sX) U) a)) ↑z =
      (0 : (omegaSheaf d (FormSpace d p)).presheaf.obj
        (op (nvChartOpen c f))).1 z
    simp only [chartAlgFormOpen_apply]
    rw [chartEvOpen_one c (nvChartOpen_memU z.2)]
    simp only [one_smul]
    rw [chartGradOpen_comp_update,
      chartGradOpen_algebraMap c a (nvChartOpen_target z.2)
        (nvChartOpen_memU z.2)]
    have h := formOfTuple_update_add (fun j => chartGradOpen c (t j) ↑z) i 0 0
    rw [add_zero] at h
    exact left_eq_add.mp h
  · -- alternation
    rw [preRealizeChartOpen_single]
    refine Subtype.ext (funext fun z => ?_)
    rw [chartAlgFormSecOpen_val]
    show chartAlgFormOpen c 1 t ↑z =
      (0 : (omegaSheaf d (FormSpace d p)).presheaf.obj
        (op (nvChartOpen c f))).1 z
    simp only [chartAlgFormOpen_apply]
    rw [chartEvOpen_one c (nvChartOpen_memU z.2)]
    simp only [one_smul]
    exact formOfTuple_eq_zero_of_eq (fun k => chartGradOpen c (t k) ↑z) i j
      (congrArg (fun b => chartGradOpen c b ↑z) htij) hij

theorem rel_le_ker_preRealizeChartOpen (c : GluedChart sX d) {U : X.Opens}
    (f : Sec (cRingHom sX) U) (p : ℕ) :
    rel ℂ (Sec (cRingHom sX) U) p ≤
      LinearMap.ker (preRealizeChartOpen c f p) := by
  rw [rel, Submodule.span_le]
  intro w hw
  rw [SetLike.mem_coe, LinearMap.mem_ker]
  exact preRealizeChartOpen_eq_zero_of_mem_relSet c f hw

/-- **The chart realization of algebraic forms of the section ring of an
open**: from the degree-`p` term of the presented algebraic de Rham complex
of `Sec U` to holomorphic `p`-form sections over the non-vanishing chart
locus.  A constructed linear map; no claim is made that it is injective,
surjective, or an isomorphism. -/
def chartRealizeOpen (c : GluedChart sX d) {U : X.Opens}
    (f : Sec (cRingHom sX) U) (p : ℕ) :
    DR ℂ (Sec (cRingHom sX) U) p →ₗ[Sec (cRingHom sX) U]
      (omegaSheaf d (FormSpace d p)).presheaf.obj (op (nvChartOpen c f)) :=
  Submodule.liftQ (rel ℂ (Sec (cRingHom sX) U) p) (preRealizeChartOpen c f p)
    (rel_le_ker_preRealizeChartOpen c f p)

theorem chartRealizeOpen_mk {p : ℕ} (c : GluedChart sX d) {U : X.Opens}
    (f : Sec (cRingHom sX) U) (w : DRFree (Sec (cRingHom sX) U) p) :
    chartRealizeOpen c f p (Submodule.Quotient.mk w) =
      preRealizeChartOpen c f p w :=
  rfl

theorem chartRealizeOpen_mk_single {p : ℕ} (c : GluedChart sX d) {U : X.Opens}
    (f : Sec (cRingHom sX) U) (t : Fin p → Sec (cRingHom sX) U)
    (s : Sec (cRingHom sX) U) (y : ↥(nvChartOpen c f)) :
    (chartRealizeOpen c f p (Submodule.Quotient.mk (Finsupp.single t s))).1 y =
      chartAlgFormOpen c s t ↑y := by
  rw [chartRealizeOpen_mk, preRealizeChartOpen_single, chartAlgFormSecOpen_val]

/-- Canonicity witness: the chart realization at opens of the generator
`dt₀ ∧ … ∧ dt_{p-1}` is the wedge of the differentials of the chart
evaluation functions (the characterizing identity of the construction). -/
theorem chartRealizeOpen_gen {p : ℕ} (c : GluedChart sX d) {U : X.Opens}
    (f : Sec (cRingHom sX) U) (t : Fin p → Sec (cRingHom sX) U)
    (y : ↥(nvChartOpen c f)) :
    (chartRealizeOpen c f p (gen ℂ (Sec (cRingHom sX) U) t)).1 y =
      formOfTuple (fun j => chartGradOpen c (t j) ↑y) := by
  rw [gen, chartRealizeOpen_mk_single, chartAlgFormOpen_apply,
    chartEvOpen_one c (nvChartOpen_memU y.2), one_smul]

end ChartRealizeOpen

/-! ## 7. The exterior derivative intertwines the chart realization at
opens (mirror of `HodgePilot.HodgeFlagAffine` §5) -/

section ChartDCompatOpen

variable {X : Scheme} {sX : X ⟶ Spec (CommRingCat.of ℂ)} {d : ℕ}

/-- **The differentials intertwine on generators** (on the chart-membership
locus): the exterior derivative of the realization of `s • dt` is the
realization of `ds ∧ dt` — via the pullback presentation against the
universal coefficient form and `extDeriv_pullback`. -/
theorem extDeriv_chartAlgFormOpen_at {p : ℕ} (c : GluedChart sX d)
    {U : X.Opens} (s : Sec (cRingHom sX) U) (t : Fin p → Sec (cRingHom sX) U)
    {y : Fin d → ℂ} (hy : y ∈ c.1.target)
    (hm : toSpace sX (c.1.symm y) ∈ U) :
    extDeriv (chartAlgFormOpen c s t) y =
      chartAlgFormOpen c 1 (Fin.cons s t) y := by
  have hev : chartAlgFormOpen c s t =ᶠ[nhds y] fun x =>
      ((ContinuousLinearMap.proj (0 : Fin (p + 1)) :
          (Fin (p + 1) → ℂ) →L[ℂ] ℂ) (chartEvalPiOpen c (Fin.cons s t) x) •
        tailProjForm p).compContinuousLinearMap
        (fderiv ℂ (chartEvalPiOpen c (Fin.cons s t)) x) :=
    Filter.eventuallyEq_of_mem ((isOpen_chartMemLocus c U).mem_nhds ⟨hy, hm⟩)
      (fun z hz => chartAlgFormOpen_eq_pullback_at c s t hz.1 hz.2)
  rw [hev.extDeriv_eq]
  rw [extDeriv_pullback (𝕜 := ℂ) (r := minSmoothness ℂ 2)
    (((ContinuousLinearMap.proj (0 : Fin (p + 1)) :
        (Fin (p + 1) → ℂ) →L[ℂ] ℂ).differentiableAt).smul_const (tailProjForm p))
    ((analyticAt_chartEvalPiOpen c (Fin.cons s t) hy hm).contDiffAt) le_rfl]
  rw [extDeriv_coeffForm, formOfTuple_compContinuousLinearMap,
    fderiv_chartEvalPiOpen c _ hy hm, chartAlgFormOpen_apply,
    chartEvOpen_one c hm, one_smul]
  refine congrArg formOfTuple (funext fun k => ?_)
  rw [ContinuousLinearMap.proj_pi]

/-- **The d-square of the chart realization at opens**: realizing then
differentiating is differentiating then realizing, on the non-vanishing
chart locus. -/
theorem dSection_chartRealizeOpen (c : GluedChart sX d) {U : X.Opens}
    (f : Sec (cRingHom sX) U) (p : ℕ) (x : DR ℂ (Sec (cRingHom sX) U) p) :
    dSection (chartRealizeOpen c f p x) =
      chartRealizeOpen c f (p + 1) (DeRham.d ℂ (Sec (cRingHom sX) U) p x) := by
  obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  induction w using Finsupp.induction_linear with
  | zero =>
      rw [Submodule.Quotient.mk_zero, map_zero, map_zero, map_zero]
      refine Subtype.ext (funext fun y => ?_)
      have heq : sectionExtendV
          (0 : (omegaSheaf d (FormSpace d p)).presheaf.obj
            (op (nvChartOpen c f))) =
          fun _ => (0 : FormSpace d p) :=
        funext fun z => sectionExtendV_zero z
      show extDeriv (sectionExtendV
        (0 : (omegaSheaf d (FormSpace d p)).presheaf.obj
          (op (nvChartOpen c f)))) ↑y =
        (0 : (omegaSheaf d (FormSpace d (p + 1))).presheaf.obj
          (op (nvChartOpen c f))).1 y
      rw [heq]
      exact extDeriv_const_eq_zero _ _
  | add u v hu hv =>
      rw [Submodule.Quotient.mk_add, map_add, map_add, map_add, dSection_add,
        hu, hv]
  | single t s =>
      refine Subtype.ext (funext fun y => ?_)
      have hev : sectionExtendV
          (chartRealizeOpen c f p (Submodule.Quotient.mk (Finsupp.single t s)))
          =ᶠ[nhds (↑y : Fin d → ℂ)] chartAlgFormOpen c s t := by
        refine Filter.eventuallyEq_of_mem
          ((nvChartOpen c f).isOpen.mem_nhds y.2) (fun z hz => ?_)
        rw [sectionExtendV_apply_of_mem _ hz]
        exact chartRealizeOpen_mk_single c f t s ⟨z, hz⟩
      show extDeriv (sectionExtendV
        (chartRealizeOpen c f p
          (Submodule.Quotient.mk (Finsupp.single t s)))) ↑y = _
      rw [hev.extDeriv_eq,
        extDeriv_chartAlgFormOpen_at c s t (nvChartOpen_target y.2)
          (nvChartOpen_memU y.2),
        d_mk_single, chartRealizeOpen_gen, chartAlgFormOpen_apply,
        chartEvOpen_one c (nvChartOpen_memU y.2), one_smul]

end ChartDCompatOpen

/-! ## 8. The chart-local localized realization at opens (the lift and its
canonicity; mirror of `HodgePilot.HodgeFlagAffine` §6) -/

section LocalizedRealizeOpen

variable {X : Scheme} {sX : X ⟶ Spec (CommRingCat.of ℂ)} {d : ℕ}

/-- **The chart-local localized realization at opens**: the realization of
localized algebraic `p`-forms of the section ring of `U` as holomorphic
`p`-forms on the non-vanishing chart locus, obtained as the
`IsLocalizedModule` lift of the chart realization at opens through the de
Rham localization `DeRham.locMap` — a lift, not a formula.  Its
characterizing identity is `localizedRealizeChartOpen_locMap` (the
canonicity witness); its d-compatibility is
`dSection_localizedRealizeChartOpen`.  A constructed linear map; **no claim
is made that it is injective, surjective, or an isomorphism**. -/
def localizedRealizeChartOpen (c : GluedChart sX d) {U : X.Opens}
    (f : Sec (cRingHom sX) U) (p : ℕ) :
    DR ℂ (Localization.Away f) p →ₗ[Sec (cRingHom sX) U]
      (omegaSheaf d (FormSpace d p)).presheaf.obj (op (nvChartOpen c f)) :=
  IsLocalizedModule.lift (Submonoid.powers f)
    (locMap ℂ (Sec (cRingHom sX) U) f p) (chartRealizeOpen c f p)
    (fun s => isUnit_algebraMap_end_chartOpen
      (fun _ hz => chartEvOpen_powers_ne_zero c (nvChartOpen_memU hz)
        (nvChartOpen_ne_zero hz) s))

/-- **The characterizing identity** (canonicity witness): on the image of
the localization map, the localized realization at opens is the chart
realization of forms of the section ring. -/
@[simp] theorem localizedRealizeChartOpen_locMap (c : GluedChart sX d)
    {U : X.Opens} (f : Sec (cRingHom sX) U) (p : ℕ)
    (x : DR ℂ (Sec (cRingHom sX) U) p) :
    localizedRealizeChartOpen c f p (locMap ℂ (Sec (cRingHom sX) U) f p x) =
      chartRealizeOpen c f p x :=
  IsLocalizedModule.lift_apply (Submonoid.powers f)
    (locMap ℂ (Sec (cRingHom sX) U) f p) (chartRealizeOpen c f p) _ x

/-- Value form of the cleared characterizing identity. -/
theorem localizedRealizeChartOpen_val_smul_locMap (c : GluedChart sX d)
    {U : X.Opens} (f : Sec (cRingHom sX) U) (p : ℕ)
    {ξ : DR ℂ (Localization.Away f) p} {b : Sec (cRingHom sX) U}
    {x : DR ℂ (Sec (cRingHom sX) U) p}
    (h : b • ξ = locMap ℂ (Sec (cRingHom sX) U) f p x)
    (y : ↥(nvChartOpen c f)) :
    chartEvOpen c b ↑y • (localizedRealizeChartOpen c f p ξ).1 y =
      (chartRealizeOpen c f p x).1 y := by
  have h1 : b • localizedRealizeChartOpen c f p ξ = chartRealizeOpen c f p x :=
    ((LinearMap.map_smul (localizedRealizeChartOpen c f p) b ξ).symm.trans
      (congrArg (localizedRealizeChartOpen c f p) h)).trans
      (localizedRealizeChartOpen_locMap c f p x)
  calc chartEvOpen c b ↑y • (localizedRealizeChartOpen c f p ξ).1 y
      = (b • localizedRealizeChartOpen c f p ξ).1 y :=
        (chartSmulOpen_val b (localizedRealizeChartOpen c f p ξ) y).symm
    _ = (chartRealizeOpen c f p x).1 y := by rw [h1]

end LocalizedRealizeOpen

/-! ## 9. The Leibniz rule, the mixed wedge, and the localized d-intertwine
at opens (mirror of `HodgePilot.HodgeFlagAffine` §7; the generic
abstract-ring pieces `locMap_wedgeP_gen`, `awayMulHom`, `crossMulDRSec` are
consumed as-is from that file). -/

section WedgeInputsOpen

variable {X : Scheme} {sX : X ⟶ Spec (CommRingCat.of ℂ)} {d : ℕ}

/-- **The wedge of forms of the section ring realizes as the analytic
wedge** in chart coordinates. -/
theorem chartRealizeOpen_wedgeP_val (c : GluedChart sX d) {U : X.Opens}
    (f : Sec (cRingHom sX) U) (p : ℕ) (g : Sec (cRingHom sX) U)
    (z : DR ℂ (Sec (cRingHom sX) U) p) (y : ↥(nvChartOpen c f)) :
    (chartRealizeOpen c f (p + 1)
        (wedgeP ℂ (Sec (cRingHom sX) U) p
          (gen ℂ (Sec (cRingHom sX) U) (fun _ => g)) z)).1 y =
      wedge1 (chartGradOpen c g ↑y) ((chartRealizeOpen c f p z).1 y) := by
  obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  induction w using Finsupp.induction_linear with
  | zero =>
      rw [Submodule.Quotient.mk_zero, map_zero, map_zero, map_zero]
      rw [show ((0 : (omegaSheaf d (FormSpace d p)).presheaf.obj
          (op (nvChartOpen c f))).1 y) = 0 from rfl,
        show ((0 : (omegaSheaf d (FormSpace d (p + 1))).presheaf.obj
          (op (nvChartOpen c f))).1 y) = 0 from rfl, wedge1_zero_right]
  | add u v hu hv =>
      rw [Submodule.Quotient.mk_add, map_add, map_add, map_add,
        sections_add_val, sections_add_val, hu, hv, wedge1_add_right]
  | single t s =>
      rw [show gen ℂ (Sec (cRingHom sX) U) (fun _ => g) =
          Submodule.Quotient.mk (Finsupp.single (fun _ : Fin 1 => g) 1)
          from rfl, wedgeP_mk_single, one_mul, ← mk_single_eq_smul_gen,
        chartRealizeOpen_mk_single, chartRealizeOpen_mk_single,
        chartAlgFormOpen_apply, chartAlgFormOpen_apply]
      have hc : (fun j => chartGradOpen c
          (Fin.cons (α := fun _ => Sec (cRingHom sX) U) g t j) ↑y) =
          Fin.cons (chartGradOpen c g ↑y)
            (fun j => chartGradOpen c (t j) ↑y) := by
        funext j
        induction j using Fin.cases with
        | zero => rw [Fin.cons_zero, Fin.cons_zero]
        | succ i => rw [Fin.cons_succ, Fin.cons_succ]
      rw [show formOfTuple
            (fun j => chartGradOpen c
              (Fin.cons (α := fun _ => Sec (cRingHom sX) U) g t j) ↑y) =
          formOfTuple (Fin.cons (chartGradOpen c g ↑y)
            (fun j => chartGradOpen c (t j) ↑y))
          from congrArg formOfTuple hc,
        formOfTuple_cons, wedge1_smul_right]

/-- **The mixed-wedge realization at opens** (value form): the localized
realization of `dg ∧ ξ` (`g` a section over `U`) is the pointwise analytic
wedge of `dg` with the realization of `ξ`.  Proved by clearing
denominators. -/
theorem localizedRealizeChartOpen_wedgeP_val (c : GluedChart sX d)
    {U : X.Opens} (f : Sec (cRingHom sX) U) (p : ℕ) (g : Sec (cRingHom sX) U)
    (ξ : DR ℂ (Localization.Away f) p) (y : ↥(nvChartOpen c f)) :
    (localizedRealizeChartOpen c f (p + 1)
        (wedgeP ℂ (Localization.Away f) p
          (gen ℂ (Localization.Away f)
            (fun _ => algebraMap (Sec (cRingHom sX) U) (Localization.Away f) g))
          ξ)).1 y =
      wedge1 (chartGradOpen c g ↑y)
        ((localizedRealizeChartOpen c f p ξ).1 y) := by
  obtain ⟨⟨x, s⟩, hs⟩ := locMap_surj ℂ (Sec (cRingHom sX) U) f p ξ
  rw [Submonoid.smul_def] at hs
  have hsy : chartEvOpen c (s : Sec (cRingHom sX) U) ↑y ≠ 0 :=
    chartEvOpen_powers_ne_zero c (nvChartOpen_memU y.2)
      (nvChartOpen_ne_zero y.2) s
  have hclear : (s : Sec (cRingHom sX) U) •
      (wedgeP ℂ (Localization.Away f) p
        (gen ℂ (Localization.Away f)
          (fun _ => algebraMap (Sec (cRingHom sX) U) (Localization.Away f) g))
        ξ) =
      locMap ℂ (Sec (cRingHom sX) U) f (p + 1)
        (wedgeP ℂ (Sec (cRingHom sX) U) p
          (gen ℂ (Sec (cRingHom sX) U) (fun _ => g)) x) := by
    calc (s : Sec (cRingHom sX) U) •
        (wedgeP ℂ (Localization.Away f) p
          (gen ℂ (Localization.Away f)
            (fun _ => algebraMap (Sec (cRingHom sX) U) (Localization.Away f) g))
          ξ)
        = wedgeP ℂ (Localization.Away f) p
            (gen ℂ (Localization.Away f)
              (fun _ => algebraMap (Sec (cRingHom sX) U) (Localization.Away f) g))
            ((s : Sec (cRingHom sX) U) • ξ) := by
          rw [← algebraMap_smul (Localization.Away f) (s : Sec (cRingHom sX) U)
              (wedgeP ℂ (Localization.Away f) p
                (gen ℂ (Localization.Away f)
                  (fun _ => algebraMap (Sec (cRingHom sX) U)
                    (Localization.Away f) g)) ξ),
            ← algebraMap_smul (Localization.Away f)
              (s : Sec (cRingHom sX) U) ξ,
            map_smul]
      _ = wedgeP ℂ (Localization.Away f) p
            (gen ℂ (Localization.Away f)
              (fun _ => algebraMap (Sec (cRingHom sX) U) (Localization.Away f) g))
            (locMap ℂ (Sec (cRingHom sX) U) f p x) := by rw [hs]
      _ = locMap ℂ (Sec (cRingHom sX) U) f (p + 1)
            (wedgeP ℂ (Sec (cRingHom sX) U) p
              (gen ℂ (Sec (cRingHom sX) U) (fun _ => g)) x) :=
          locMap_wedgeP_gen f p g x
  have h1 := localizedRealizeChartOpen_val_smul_locMap c f (p + 1) hclear y
  rw [chartRealizeOpen_wedgeP_val] at h1
  have h2 := localizedRealizeChartOpen_val_smul_locMap c f p hs y
  rw [← h2, wedge1_smul_right] at h1
  exact ComparisonLocalize.smul_cancel_of_ne_zero hsy h1

/-- **The differentials intertwine through the localization at opens**: the
exterior derivative of the realization of a localized form is the
realization of its presented differential.  Proof: clear denominators,
compute both sides against the chart realization of a form of the section
ring by the analytic product rule and the presented Leibniz rule
(`ComparisonLocalize.d_smul_wedgeP`), and cancel the nonvanishing factor.
No derivative of `1/f` is computed. -/
theorem dSection_localizedRealizeChartOpen (c : GluedChart sX d) {U : X.Opens}
    (f : Sec (cRingHom sX) U) (p : ℕ) (ξ : DR ℂ (Localization.Away f) p) :
    dSection (localizedRealizeChartOpen c f p ξ) =
      localizedRealizeChartOpen c f (p + 1)
        (DeRham.d ℂ (Localization.Away f) p ξ) := by
  obtain ⟨⟨x, s⟩, hs⟩ := locMap_surj ℂ (Sec (cRingHom sX) U) f p ξ
  rw [Submonoid.smul_def] at hs
  refine Subtype.ext (funext fun ypt => ?_)
  obtain ⟨z, hz⟩ := ypt
  have hsz : chartEvOpen c (s : Sec (cRingHom sX) U) z ≠ 0 :=
    chartEvOpen_powers_ne_zero c (nvChartOpen_memU hz)
      (nvChartOpen_ne_zero hz) s
  -- the eventually-equal cleared function
  have hev : ((fun w => chartEvOpen c (s : Sec (cRingHom sX) U) w) •
      sectionExtendV (localizedRealizeChartOpen c f p ξ))
      =ᶠ[nhds z] sectionExtendV (chartRealizeOpen c f p x) := by
    refine Filter.eventuallyEq_of_mem ((nvChartOpen c f).isOpen.mem_nhds hz)
      (fun w hw => ?_)
    show chartEvOpen c (s : Sec (cRingHom sX) U) w •
      sectionExtendV (localizedRealizeChartOpen c f p ξ) w = _
    rw [sectionExtendV_apply_of_mem _ hw, sectionExtendV_apply_of_mem _ hw]
    exact localizedRealizeChartOpen_val_smul_locMap c f p hs ⟨w, hw⟩
  -- the analytic product rule
  have hder : HasFDerivAt (fun w => chartEvOpen c (s : Sec (cRingHom sX) U) w)
      (chartGradOpen c (s : Sec (cRingHom sX) U) z) z :=
    (analyticAt_chartEvOpen c (s : Sec (cRingHom sX) U)
      (nvChartOpen_target hz) (nvChartOpen_memU hz)).differentiableAt.hasFDerivAt
  have hG : HasFDerivAt (sectionExtendV (localizedRealizeChartOpen c f p ξ))
      (fderiv ℂ (sectionExtendV (localizedRealizeChartOpen c f p ξ)) z) z :=
    ((analyticOnNhd_sectionExtendV (localizedRealizeChartOpen c f p ξ))
      z hz).differentiableAt.hasFDerivAt
  have hprod := hder.smul hG
  have hLHS : extDeriv ((fun w => chartEvOpen c (s : Sec (cRingHom sX) U) w) •
      sectionExtendV (localizedRealizeChartOpen c f p ξ)) z =
      chartEvOpen c (s : Sec (cRingHom sX) U) z •
        extDeriv (sectionExtendV (localizedRealizeChartOpen c f p ξ)) z +
      wedge1 (chartGradOpen c (s : Sec (cRingHom sX) U) z)
        (sectionExtendV (localizedRealizeChartOpen c f p ξ) z) := by
    show ContinuousAlternatingMap.alternatizeUncurryFin
      (fderiv ℂ ((fun w => chartEvOpen c (s : Sec (cRingHom sX) U) w) •
        sectionExtendV (localizedRealizeChartOpen c f p ξ)) z) = _
    rw [hprod.fderiv, ContinuousAlternatingMap.alternatizeUncurryFin_add,
      ContinuousAlternatingMap.alternatizeUncurryFin_smul]
    rfl
  -- both sides of the cleared identity
  have hext : extDeriv ((fun w => chartEvOpen c (s : Sec (cRingHom sX) U) w) •
      sectionExtendV (localizedRealizeChartOpen c f p ξ)) z =
      (chartRealizeOpen c f (p + 1)
        (DeRham.d ℂ (Sec (cRingHom sX) U) p x)).1 ⟨z, hz⟩ := by
    rw [hev.extDeriv_eq]
    show extDeriv (sectionExtendV (chartRealizeOpen c f p x))
      ↑(⟨z, hz⟩ : ↥(nvChartOpen c f)) = _
    exact congrFun (congrArg Subtype.val (dSection_chartRealizeOpen c f p x))
      (⟨z, hz⟩ : ↥(nvChartOpen c f))
  -- the presented Leibniz rule under the realization
  have hd : locMap ℂ (Sec (cRingHom sX) U) f (p + 1)
      (DeRham.d ℂ (Sec (cRingHom sX) U) p x) =
      wedgeP ℂ (Localization.Away f) p
        (gen ℂ (Localization.Away f)
          (fun _ => algebraMap (Sec (cRingHom sX) U) (Localization.Away f)
            (s : Sec (cRingHom sX) U))) ξ +
      (s : Sec (cRingHom sX) U) • DeRham.d ℂ (Localization.Away f) p ξ := by
    rw [← d_locMap, ← hs,
      ← algebraMap_smul (Localization.Away f) (s : Sec (cRingHom sX) U) ξ,
      ComparisonLocalize.d_smul_wedgeP, algebraMap_smul]
  have hval : (chartRealizeOpen c f (p + 1)
      (DeRham.d ℂ (Sec (cRingHom sX) U) p x)).1 ⟨z, hz⟩ =
      wedge1 (chartGradOpen c (s : Sec (cRingHom sX) U) z)
        ((localizedRealizeChartOpen c f p ξ).1
          (⟨z, hz⟩ : ↥(nvChartOpen c f))) +
      chartEvOpen c (s : Sec (cRingHom sX) U) z •
        (localizedRealizeChartOpen c f (p + 1)
          (DeRham.d ℂ (Localization.Away f) p ξ)).1
          (⟨z, hz⟩ : ↥(nvChartOpen c f)) := by
    calc (chartRealizeOpen c f (p + 1)
          (DeRham.d ℂ (Sec (cRingHom sX) U) p x)).1 ⟨z, hz⟩
        = (localizedRealizeChartOpen c f (p + 1)
            (wedgeP ℂ (Localization.Away f) p
              (gen ℂ (Localization.Away f)
                (fun _ => algebraMap (Sec (cRingHom sX) U) (Localization.Away f)
                  (s : Sec (cRingHom sX) U))) ξ) +
           localizedRealizeChartOpen c f (p + 1)
            ((s : Sec (cRingHom sX) U) •
              DeRham.d ℂ (Localization.Away f) p ξ)).1
            ⟨z, hz⟩ := by
          rw [← localizedRealizeChartOpen_locMap c f (p + 1), hd, map_add]
      _ = (localizedRealizeChartOpen c f (p + 1)
            (wedgeP ℂ (Localization.Away f) p
              (gen ℂ (Localization.Away f)
                (fun _ => algebraMap (Sec (cRingHom sX) U) (Localization.Away f)
                  (s : Sec (cRingHom sX) U))) ξ)).1 ⟨z, hz⟩ +
          (localizedRealizeChartOpen c f (p + 1)
            ((s : Sec (cRingHom sX) U) •
              DeRham.d ℂ (Localization.Away f) p ξ)).1
            ⟨z, hz⟩ :=
          sections_add_val _ _ _
      _ = wedge1 (chartGradOpen c (s : Sec (cRingHom sX) U) z)
            ((localizedRealizeChartOpen c f p ξ).1
              (⟨z, hz⟩ : ↥(nvChartOpen c f))) +
          chartEvOpen c (s : Sec (cRingHom sX) U) z •
            (localizedRealizeChartOpen c f (p + 1)
              (DeRham.d ℂ (Localization.Away f) p ξ)).1
              (⟨z, hz⟩ : ↥(nvChartOpen c f)) := by
          rw [localizedRealizeChartOpen_wedgeP_val,
            LinearMap.map_smul (localizedRealizeChartOpen c f (p + 1))
              (s : Sec (cRingHom sX) U)
              (DeRham.d ℂ (Localization.Away f) p ξ)]
          exact congrArg
            (fun v => wedge1 (chartGradOpen c (s : Sec (cRingHom sX) U) z)
              ((localizedRealizeChartOpen c f p ξ).1
                (⟨z, hz⟩ : ↥(nvChartOpen c f))) + v)
            (chartSmulOpen_val (s : Sec (cRingHom sX) U)
              (localizedRealizeChartOpen c f (p + 1)
                (DeRham.d ℂ (Localization.Away f) p ξ)) ⟨z, hz⟩)
  -- combine and cancel
  have hGval : sectionExtendV (localizedRealizeChartOpen c f p ξ) z =
      (localizedRealizeChartOpen c f p ξ).1 (⟨z, hz⟩ : ↥(nvChartOpen c f)) :=
    sectionExtendV_apply_of_mem _ hz
  have h1 := (hLHS.symm.trans hext).trans hval
  rw [hGval] at h1
  have hkey := add_left_cancel ((add_comm _ _).trans h1)
  show extDeriv (sectionExtendV (localizedRealizeChartOpen c f p ξ)) z = _
  exact ComparisonLocalize.smul_cancel_of_ne_zero hsz hkey

end WedgeInputsOpen

/-! ## 10. Restriction compatibility across non-vanishing chart loci at
opens (cover-dense naturality within one chart, by localization
uniqueness; mirror of `HodgePilot.HodgeFlagAffine` §8) -/

section RestrictCompatOpen

variable {X : Scheme} {sX : X ⟶ Spec (CommRingCat.of ℂ)} {d : ℕ}

/-- Restriction of holomorphic form sections from `nvChartOpen c f` to
`nvChartOpen c (f * g)`, bundled linearly over the section ring of `U`. -/
def sectionsResChartOpen (p : ℕ) (c : GluedChart sX d) {U : X.Opens}
    (f g : Sec (cRingHom sX) U) :
    ((omegaSheaf d (FormSpace d p)).presheaf.obj (op (nvChartOpen c f)))
      →ₗ[Sec (cRingHom sX) U]
      ((omegaSheaf d (FormSpace d p)).presheaf.obj
        (op (nvChartOpen c (f * g)))) where
  toFun ω := (omegaSheaf d (FormSpace d p)).presheaf.map
    (homOfLE (nvChartOpen_mul_le_left c f g)).op ω
  map_add' ω η := Subtype.ext (funext fun _ => rfl)
  map_smul' s ω := by
    refine Subtype.ext (funext fun y => ?_)
    show chartEvOpen c s ↑y • sectionExtendV ω ↑y =
      chartEvOpen c ((RingHom.id (Sec (cRingHom sX) U)) s) ↑y •
        sectionExtendV
          ((omegaSheaf d (FormSpace d p)).presheaf.map
            (homOfLE (nvChartOpen_mul_le_left c f g)).op ω) ↑y
    rw [RingHom.id_apply,
      sectionExtendV_map_eq (nvChartOpen_mul_le_left c f g) ω y.2]

/-- The chart realization of a form of the section ring is
restriction-stable across non-vanishing chart loci (values agree at common
points). -/
theorem chartRealizeOpen_mul_val (c : GluedChart sX d) {U : X.Opens}
    (f g : Sec (cRingHom sX) U) (p : ℕ) (x : DR ℂ (Sec (cRingHom sX) U) p)
    (z : Fin d → ℂ) (hz : z ∈ nvChartOpen c (f * g)) :
    (chartRealizeOpen c f p x).1 ⟨z, nvChartOpen_mul_le_left c f g hz⟩ =
      (chartRealizeOpen c (f * g) p x).1 ⟨z, hz⟩ := by
  obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  induction w using Finsupp.induction_linear with
  | zero => rw [Submodule.Quotient.mk_zero, map_zero, map_zero]; rfl
  | add u v hu hv =>
      rw [Submodule.Quotient.mk_add, map_add, map_add, sections_add_val,
        sections_add_val, hu, hv]
  | single t s => rw [chartRealizeOpen_mk_single, chartRealizeOpen_mk_single]

/-- **Cover-dense naturality within one chart, by localization
uniqueness**: restricting the localized realization at opens from the
`f`-locus to the `f * g`-locus is the localized realization away from
`f * g` of the transported form. -/
theorem localizedRealizeChartOpen_mul_compat (c : GluedChart sX d)
    {U : X.Opens} (f g : Sec (cRingHom sX) U) (p : ℕ) :
    (sectionsResChartOpen p c f g).comp (localizedRealizeChartOpen c f p) =
      (localizedRealizeChartOpen c (f * g) p).comp (crossMulDRSec f g p) := by
  refine IsLocalizedModule.ext (Submonoid.powers f)
    (locMap ℂ (Sec (cRingHom sX) U) f p)
    (fun s => isUnit_algebraMap_end_chartOpen (fun z hz =>
      chartEvOpen_powers_ne_zero c (nvChartOpen_memU hz)
        (left_ne_zero_of_mul (by
          have h5 := nvChartOpen_ne_zero hz
          rwa [chartEvOpen_mul] at h5)) s)) ?_
  refine LinearMap.ext fun x => ?_
  show sectionsResChartOpen p c f g
      (localizedRealizeChartOpen c f p
        (locMap ℂ (Sec (cRingHom sX) U) f p x)) =
    localizedRealizeChartOpen c (f * g) p
      (crossMulDRSec f g p (locMap ℂ (Sec (cRingHom sX) U) f p x))
  rw [localizedRealizeChartOpen_locMap, crossMulDRSec_locMap,
    localizedRealizeChartOpen_locMap]
  exact Subtype.ext (funext fun y =>
    chartRealizeOpen_mul_val c f g p x (y : Fin d → ℂ) y.2)

/-- Value form of the cover-dense naturality within one chart. -/
theorem localizedRealizeChartOpen_mul_val (c : GluedChart sX d) {U : X.Opens}
    (f g : Sec (cRingHom sX) U) (p : ℕ)
    (ξ : DR ℂ (Localization.Away f) p) (y : ↥(nvChartOpen c (f * g))) :
    (localizedRealizeChartOpen c f p ξ).1
        ⟨(y : Fin d → ℂ), nvChartOpen_mul_le_left c f g y.2⟩ =
      (localizedRealizeChartOpen c (f * g) p (crossMulDRSec f g p ξ)).1 y := by
  have h := LinearMap.congr_fun (localizedRealizeChartOpen_mul_compat c f g p) ξ
  exact congrFun (congrArg Subtype.val h) y

end RestrictCompatOpen

end HodgePilot.LocalChartRealize
