import HodgePilot.ComparisonLocalize
import HodgePilot.AnalyticFormsCharts

/-! # The smooth-affine flag: the localized realization and the Hodge-class
# predicate on a smooth affine ℂ-scheme

Stage SA.S6 at smooth-affine scope (with the general-affine slice of gaga
GG.S3 as its engine): the localized realization of
`HodgePilot.ComparisonLocalize` is extended from affine `N`-space to a
general affine ℂ-scheme `X`, chartwise through the glued charts of
`HodgePilot.ChartsGlue`, the resulting comparison chain map `u` lands in the
pushforward of the chartwise analytic de Rham complex of
`HodgePilot.AnalyticFormsCharts`, the junction template is instantiated at
it, and the Hodge-class predicate is assembled at smooth-affine scope.

Every constructed map in this file is exactly that — a constructed
morphism.  **No claim is made anywhere that any of these maps is an
isomorphism or a quasi-isomorphism**; no comparison theorem is stated,
implied, or approached.

## Main definitions

* `sPointEval pt` / `sPointsToZariski sX` — the intrinsic evaluation of
  global sections at a scheme-theoretic ℂ-point (a ℂ-algebra character),
  and the continuous comparison map `π : X_an ⟶ X_Zar` (the bundled
  `AnalyticGlue.toSpace`), with the preimage bridge
  `toSpace_mem_basicOpen_iff` (membership in a basic open is
  non-vanishing of the evaluation);
* `chartEv c b` / `chartGrad c b` — the evaluation of a global section in
  the coordinates of a glued chart `c` (analytic on the chart target,
  `analyticAt_chartEv`, through the standard-smooth patch calculus of
  `HodgePilot.ChartsSmoothAffine`), and its differential;
* `chartRealize c f p` — **the chart-local realization of global
  algebraic forms** on the non-vanishing chart locus `nvChart c f`
  (`s • dt₁ ∧ … ∧ dt_p ↦ (ev s) • d(ev t₁) ∧ … ∧ d(ev t_p)`), valued in
  `HodgePilot.StalkDetect.formSheafAb d p` sections verbatim;
* `localizedRealizeChart c f p` — **the chart-local localized realization**
  (deliverable F1; the D5 that `HodgePilot.ComparisonLocalize` skipped, at
  every standard-smooth patch of a general scheme): the `IsLocalizedModule`
  lift of `chartRealize` through the de Rham localization `DeRham.locMap` —
  a lift, not a formula — with characterizing identity
  `localizedRealizeChart_locMap` and d-intertwine
  `dSection_localizedRealizeChart`;
* `secToLocAway f` — for affine `X`, the crossing from the section ring of
  the basic open `D(f)` to the abstract localization, through the shipped
  localization interface of `HodgePilot.DeRhamSheaf` (`cToLoc`);
* `secValChart` / `secRealizeChart` — the pointwise assembly of the
  realization of a de Rham section over an arbitrary Zariski open, chart by
  chart (choice-independence `secValChart_spec` by localization
  uniqueness), and its packaging as a model-space section over the chart
  image of the preimage;
* `isCompat_secRealizeChart` — **the cross-chart compatibility**: the
  chartwise realizations of one algebraic de Rham section form a
  compatible family in the sense of
  `HodgePilot.AnalyticFormsCharts.IsCompat` (the transformation law of
  differential forms, proved by clearing denominators onto the global
  transition identity `chartEv_transition` and the chain rule);
* `comparisonPresheafCharts` / `chartsChainMapN` / `formsInputCharts` —
  **the comparison chain map `u` at affine scope** (deliverable F2): from
  the space-side algebraic de Rham sheaf complex of `X`
  (`DeRhamSheaf.deRhamSheafComplexSpaceN`) to the pushforward along `π` of
  the chartwise analytic de Rham complex
  (`AnalyticFormsCharts.analyticDeRhamComplexChartsZ`) — the exact
  `u`-slot shape of `Junction.deRhamJunction`;
* `junctionCharts` / `junctionChartsFromSite` — the junction template
  instantiated at `formsInputCharts` (deliverable F3): the transport
  `ℍ^n_dR-space(X) →+ ℍ^n(X_an, Ω^•_an-charts)`, and its continuation from
  the site-side de Rham hypercohomology through
  `HodgePilot.DeRhamSpaceAgree`;
* `IsHodgeClassAffine` — **the flag** (deliverable F4): the Hodge-class
  predicate at smooth-affine scope, with `u` constructed
  (`formsInputCharts`), `K := analyticDeRhamComplexChartsZ`, and
  `e := augmentSingleCharts` consumed as a **plain chain map** (no
  quasi-isomorphism claimed, hypothesized, or used — see the rung
  calibration below);
* `hodgeShapeAffineOfInput` — the conjecture shape at this scope, over a
  cycle-class input `cyc` (a free parameter, never an existence-`Prop`).

## The rung (what this file is entitled to claim, in full)

This is rung 2 of the statement-assembly ladder: *the common-target
Hodge-class predicate at smooth-affine scope — for an affine ℂ-scheme `X`
whose structure morphism is smooth of relative dimension `d` — with every
object and every map in the membership constructed: the analytic-side
complex `K` and augmentation `e` from
`HodgePilot.AnalyticFormsCharts`, the comparison chain map `u` constructed
here from the chart-local localized realization, and the junction
assembled from them.*  What is **not** proved, and is used nowhere: that
`e` is a quasi-isomorphism (the several-variable holomorphic Poincaré
statement at `X_an`-scope — P1 of `HodgePilot.HodgePredicate`; proven in
this development only on the model space `ℂⁿ`,
`HodgePilot.PolydiscResolution`, cited at that scope and no broader), that
any junction composite is an isomorphism (P2, the comparison statement),
that the truncation filtration carries the `(p,p)`-decomposition reading
(P6 and P7 of `HodgePilot.HodgePredicate` — needed only for that further
reading, not for the filtration form), and the canonicity reading of the
inputs.  The relation of `IsHodgeClassAffine` to the classical
rational-`F^p` condition — the *filtration form*, which on algebraic
de Rham cohomology is the brutal-truncation image by definition — is
exactly as strong as P1 and P2 plus the canonicity of the constructed
inputs, and no stronger; the decomposition-form reading additionally
costs exactly P6 and P7.  `e` is consumed as a plain chain
map: this file's rung is *inputs constructed, `e` uncertified at this
scope*.  The certification of the chartwise augmentation as a resolution
is `HodgePilot.ChartsResolution.quasiIso_augmentSingleCharts` (committed);
it is deliberately not consumed here, and the sibling
`HodgePilot.HodgeFlagCertified` is the file that consumes it, spelling the
predicate through the certified equivalence.  Nothing here makes the Hodge
conjecture statable.

## Claim discipline

Every map below is a constructed morphism or a constructed additive map
between constructed (hyper)cohomology groups; **none is claimed to be an
isomorphism or a quasi-isomorphism**.  "Resolution" is never claimed at
any scope in this file; the only resolution cited in the rung calibration
above is the model-space statement of `HodgePilot.PolydiscResolution`
(`quasiIso_resolutionMap`, on `ℂⁿ` and nothing broader).  *Betti* is, as
everywhere in this project, a gloss for sheaf cohomology of a constant
sheaf, never singular cohomology.  Smoothness of the structure morphism
is the scope hypothesis of the flag: it guarantees the glued charts cover
the analytic point-space (`ChartsGlue.exists_sPatch_probe_eq`, re-exported
as `AnalyticFormsCharts.exists_gluedChart_mem_source`) — it is carried by
the predicate and used by nothing in its body.  Nothing here makes the
Hodge conjecture statable.

## Credits

The presented de Rham complex, its localization theorem, and the
localization interface on section rings are `HodgePilot.DeRham` /
`HodgePilot.DeRhamLocalize` / `HodgePilot.DeRhamSheaf` (on Andrew Yang's
small affine Zariski site); the affine-`N`-space template mirrored
throughout is `HodgePilot.ComparisonLocalize` on
`HodgePilot.ComparisonAffine`'s realization calculus (the pin's 2025
differential-forms layer, Kudryashov–Lindauer); the charts and their
transition analyticity are `HodgePilot.ChartsGlue` /
`HodgePilot.ChartsSmoothAffine` on `HodgePilot.AnalyticGlue`; the
chartwise analytic de Rham complex is `HodgePilot.AnalyticFormsCharts`;
the junction template is `HodgePilot.Junction` on Joël Riou's
derived-category infrastructure; the site-to-space agreement is
`HodgePilot.DeRhamSpaceAgree`; `IsLocalizedModule` is Mathlib's.
-/

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 1000000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry

noncomputable section

namespace HodgePilot.HodgeFlagAffine

open HodgePilot HodgePilot.Hyper HodgePilot.Betti HodgePilot.StalkDetect
open HodgePilot.ComparisonAffine HodgePilot.Junction HodgePilot.JunctionForms
open HodgePilot.HodgePredicate HodgePilot.DeRham HodgePilot.Analytic
open HodgePilot.DeRhamPresheaf HodgePilot.DeRhamSheaf HodgePilot.ChartsGlue
open HodgePilot.ChartsSmoothAffine HodgePilot.AnalyticFormsCharts

/-! ## 1. Intrinsic evaluation at scheme-theoretic ℂ-points, and the
comparison map to the Zariski space -/

section PointEval

variable {X : Scheme} {sX : X ⟶ Spec (CommRingCat.of ℂ)}

/-- **The intrinsic evaluation of a global section at a scheme-theoretic
ℂ-point**: pull the section back along the point `Spec ℂ ⟶ X` and read the
result through the global-sections identification of `Spec ℂ`.  A ℂ-algebra
character on the global section ring (the ℂ-algebra structure is the one
induced by the structure morphism, `DeRhamPresheaf.Sec`). -/
def sPointEval (pt : SPoints sX) : Sec (cRingHom sX) ⊤ →ₐ[ℂ] ℂ :=
  { ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom.hom.comp pt.1.appTop.hom :
      Sec (cRingHom sX) ⊤ →+* ℂ) with
    commutes' := fun z => by
      show (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom
        (pt.1.appTop (algebraMap ℂ (Sec (cRingHom sX) ⊤) z)) = algebraMap ℂ ℂ z
      rw [algebraMap_sec]
      have h1 : X.presheaf.map (homOfLE (le_top : (⊤ : X.Opens) ≤ ⊤)).op = 𝟙 _ := by
        rw [show homOfLE (le_top : (⊤ : X.Opens) ≤ ⊤) = 𝟙 (⊤ : X.Opens) from rfl, op_id,
          X.presheaf.map_id]
      rw [h1]
      show (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom
        (pt.1.appTop (cRingHom sX z)) = algebraMap ℂ ℂ z
      have h2 : cRingHom sX z = sX.appTop ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv z) :=
        rfl
      rw [h2]
      have h3 : pt.1.appTop (sX.appTop ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv z)) =
          (pt.1 ≫ sX).appTop ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv z) := rfl
      rw [h3, pt.2]
      show (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom
        ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv z) = algebraMap ℂ ℂ z
      rw [CategoryTheory.Iso.inv_hom_id_apply, Algebra.algebraMap_self]
      rfl }

theorem sPointEval_apply (pt : SPoints sX) (b : Sec (cRingHom sX) ⊤) :
    sPointEval pt b = (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom (pt.1.appTop b) := rfl

/-- The transport of a global section into the coordinate ring of an affine
chart (global sections functor of the chart morphism, through the
global-sections identification of the chart). -/
def chartRingMap (c : Chart sX) : Sec (cRingHom sX) ⊤ →+* c.A :=
  ((Scheme.ΓSpecIso (CommRingCat.of c.A)).hom.hom.comp c.hom.appTop.hom :
    Sec (cRingHom sX) ⊤ →+* c.A)

/-- **The probe computation** (canonicity witness for the chart
evaluations): evaluating at a probe point is evaluating the chart-ring
transport at the underlying character. -/
theorem sPointEval_probe (c : Chart sX) (φ : CPoints c.A) (b : Sec (cRingHom sX) ⊤) :
    sPointEval (probe sX c.hom c.over φ) b = φ (chartRingMap c b) := by
  rw [sPointEval_apply]
  have h1 : (probe sX c.hom c.over φ).1.appTop b =
      (Spec.map (CommRingCat.ofHom φ.toRingHom)).appTop (c.hom.appTop b) := by
    rw [probe_coe]
    rfl
  rw [h1]
  have h2 := Scheme.ΓSpecIso_naturality (CommRingCat.ofHom φ.toRingHom)
  have h3 := congrArg
    (fun g : Γ(Spec (CommRingCat.of c.A), ⊤) ⟶ CommRingCat.of ℂ =>
      g (c.hom.appTop b)) h2
  exact h3

/-- **The preimage bridge**: the underlying Zariski point of a ℂ-point lies
in a basic open exactly when the intrinsic evaluation there does not
vanish. -/
theorem toSpace_mem_basicOpen_iff (pt : SPoints sX) (f : Sec (cRingHom sX) ⊤) :
    toSpace sX pt ∈ X.basicOpen f ↔ sPointEval pt f ≠ 0 := by
  have h3 : IsLocalRing.closedPoint ℂ ∈ PrimeSpectrum.basicOpen
      ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom (pt.1.appTop f)) ↔
      sPointEval pt f ≠ 0 := by
    rw [PrimeSpectrum.mem_basicOpen,
      show (IsLocalRing.closedPoint ℂ).asIdeal = ⊥ from IsLocalRing.maximalIdeal_eq_bot]
    exact not_congr (Ideal.mem_bot)
  have h0 : toSpace sX pt ∈ X.basicOpen f ↔
      IsLocalRing.closedPoint ℂ ∈ pt.1 ⁻¹ᵁ X.basicOpen f := Iff.rfl
  have h2 : pt.1 ⁻¹ᵁ X.basicOpen f = PrimeSpectrum.basicOpen
      ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom (pt.1.appTop f)) :=
    (Scheme.preimage_basicOpen_top pt.1 f).trans (basicOpen_eq_of_affine' _)
  have h6 : (IsLocalRing.closedPoint ℂ ∈ pt.1 ⁻¹ᵁ X.basicOpen f) =
      (IsLocalRing.closedPoint ℂ ∈ PrimeSpectrum.basicOpen
        ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom (pt.1.appTop f))) :=
    congrArg (fun V : (Spec (CommRingCat.of ℂ)).Opens =>
      IsLocalRing.closedPoint ℂ ∈ V) h2
  exact (h0.trans (Iff.of_eq h6)).trans h3

/-- The continuous comparison map from the analytic point-space of `X` to
its underlying Zariski space (`AnalyticGlue.toSpace`, bundled) — the `π` of
the junction at this scope. -/
def sPointsToZariski (sX : X ⟶ Spec (CommRingCat.of ℂ)) :
    TopCat.of (SPoints sX) ⟶ (X : TopCat) :=
  TopCat.ofHom ⟨toSpace sX, continuous_toSpace sX⟩

theorem mem_pullbackOpen (pt : SPoints sX) (W : X.Opens) :
    pt ∈ (Opens.map (sPointsToZariski sX)).obj W ↔ toSpace sX pt ∈ W := Iff.rfl

end PointEval

/-! ## 2. Chart evaluations and their analyticity -/

section ChartEval

variable {X : Scheme} {sX : X ⟶ Spec (CommRingCat.of ℂ)} {d : ℕ}

/-- **The chart evaluation** of a global section in the coordinates of a
glued chart: read the coordinate point back into the analytic point-space
and evaluate intrinsically.  Junk-valued (but still character-valued) off
the chart target; analytic on the chart target
(`analyticAt_chartEv`). -/
def chartEv (c : GluedChart sX d) (b : Sec (cRingHom sX) ⊤) : (Fin d → ℂ) → ℂ :=
  fun y => sPointEval (c.1.symm y) b

theorem chartEv_apply (c : GluedChart sX d) (b : Sec (cRingHom sX) ⊤)
    (y : Fin d → ℂ) : chartEv c b y = sPointEval (c.1.symm y) b := rfl

theorem chartEv_add (c : GluedChart sX d) (a b : Sec (cRingHom sX) ⊤)
    (y : Fin d → ℂ) : chartEv c (a + b) y = chartEv c a y + chartEv c b y :=
  map_add (sPointEval (c.1.symm y)) a b

theorem chartEv_mul (c : GluedChart sX d) (a b : Sec (cRingHom sX) ⊤)
    (y : Fin d → ℂ) : chartEv c (a * b) y = chartEv c a y * chartEv c b y :=
  map_mul (sPointEval (c.1.symm y)) a b

theorem chartEv_one (c : GluedChart sX d) (y : Fin d → ℂ) :
    chartEv c (1 : Sec (cRingHom sX) ⊤) y = 1 :=
  map_one (sPointEval (c.1.symm y))

theorem chartEv_pow (c : GluedChart sX d) (b : Sec (cRingHom sX) ⊤) (k : ℕ)
    (y : Fin d → ℂ) : chartEv c (b ^ k) y = chartEv c b y ^ k :=
  map_pow (sPointEval (c.1.symm y)) b k

theorem chartEv_algebraMap (c : GluedChart sX d) (z : ℂ) (y : Fin d → ℂ) :
    chartEv c (algebraMap ℂ (Sec (cRingHom sX) ⊤) z) y = z := by
  show sPointEval (c.1.symm y) (algebraMap ℂ (Sec (cRingHom sX) ⊤) z) = z
  rw [AlgHom.commutes, Algebra.algebraMap_self]
  rfl

/-- The chart evaluation computed through the standard-smooth patch chart
(the characterizing chart-side identity, powering analyticity). -/
theorem chartEv_eq (c : GluedChart sX d) (P : SPatch sX d) (hP : c.1 = glueChart P)
    (b : Sec (cRingHom sX) ⊤) :
    chartEv c b = fun y =>
      (patchChart P.patch P.center P.ne_zero).symm y (chartRingMap P.chart b) := by
  funext y
  show sPointEval (c.1.symm y) b = _
  rw [hP, glueChart_symm_apply, sPointEval_probe]

/-- **Chart evaluations are analytic on the chart target** (through the
standard-smooth patch calculus of `HodgePilot.ChartsSmoothAffine`). -/
theorem analyticAt_chartEv (c : GluedChart sX d) (b : Sec (cRingHom sX) ⊤)
    {y₀ : Fin d → ℂ} (hy₀ : y₀ ∈ c.1.target) : AnalyticAt ℂ (chartEv c b) y₀ := by
  obtain ⟨P, hP⟩ := c.2
  rw [chartEv_eq c P hP b]
  rw [hP, glueChart_target] at hy₀
  exact analyticAt_patchChart_symm_apply P.patch P.center P.ne_zero _ hy₀

/-- **The transition identity for chart evaluations**: two glued charts
evaluate a global section identically at a common underlying point (both
are the intrinsic evaluation). -/
theorem chartEv_transition (c₁ c₂ : GluedChart sX d) (b : Sec (cRingHom sX) ⊤)
    {y : Fin d → ℂ} (hsrc : c₂.1.symm y ∈ c₁.1.source) :
    chartEv c₂ b y = chartEv c₁ b ((⇑c₁.1 ∘ ⇑c₂.1.symm) y) := by
  show sPointEval (c₂.1.symm y) b = sPointEval (c₁.1.symm (c₁.1 (c₂.1.symm y))) b
  rw [c₁.1.left_inv hsrc]

end ChartEval

/-! ## 3. The non-vanishing chart locus and the evaluation module structure

Mirror of `HodgePilot.ComparisonLocalize` §1, with polynomial evaluation
replaced by the chart evaluation and the non-vanishing locus intersected
with the chart target (chart evaluations are analytic only there); the
`SMul`-then-`Module` two-step is keyed at the loci `nvChart c f` so that
instance search finds it whenever the open is spelled that way. -/

section EvalModule

variable {X : Scheme} {sX : X ⟶ Spec (CommRingCat.of ℂ)} {d : ℕ}

/-- The non-vanishing chart locus `{y ∈ target c | (ev f)(y) ≠ 0}` of a
global section, as an open of the model space `ℂᵈ`. -/
def nvChart (c : GluedChart sX d) (f : Sec (cRingHom sX) ⊤) :
    Opens (TopCat.of (Fin d → ℂ)) :=
  ⟨{y | y ∈ c.1.target ∧ chartEv c f y ≠ 0}, by
    rw [isOpen_iff_mem_nhds]
    rintro y ⟨hyt, hyf⟩
    refine Filter.mem_of_superset (Filter.inter_mem
      (c.1.open_target.mem_nhds hyt)
      ((analyticAt_chartEv c f hyt).continuousAt.eventually_ne hyf)) ?_
    exact fun z hz => ⟨hz.1, hz.2⟩⟩

theorem mem_nvChart {c : GluedChart sX d} {f : Sec (cRingHom sX) ⊤}
    {y : Fin d → ℂ} :
    y ∈ nvChart c f ↔ y ∈ c.1.target ∧ chartEv c f y ≠ 0 := Iff.rfl

theorem nvChart_target {c : GluedChart sX d} {f : Sec (cRingHom sX) ⊤}
    {y : Fin d → ℂ} (hy : y ∈ nvChart c f) : y ∈ c.1.target := hy.1

theorem nvChart_ne_zero {c : GluedChart sX d} {f : Sec (cRingHom sX) ⊤}
    {y : Fin d → ℂ} (hy : y ∈ nvChart c f) : chartEv c f y ≠ 0 := hy.2

theorem nvChart_mul_le_left (c : GluedChart sX d) (f g : Sec (cRingHom sX) ⊤) :
    nvChart c (f * g) ≤ nvChart c f := by
  rintro y ⟨hyt, hyfg⟩
  refine ⟨hyt, ?_⟩
  rw [chartEv_mul] at hyfg
  exact left_ne_zero_of_mul hyfg

/-- Evaluation of a power's base does not vanish on the non-vanishing chart
locus. -/
theorem chartEv_powers_ne_zero {c : GluedChart sX d} {f : Sec (cRingHom sX) ⊤}
    {y : Fin d → ℂ} (hy : chartEv c f y ≠ 0) (s : Submonoid.powers f) :
    chartEv c (s : Sec (cRingHom sX) ⊤) y ≠ 0 := by
  obtain ⟨k, hk⟩ := s.2
  rw [← hk, chartEv_pow]
  exact pow_ne_zero _ hy

/-- The scalar multiplication of a holomorphic `p`-form section by a global
section of `X`, via the chart evaluation. -/
def chartSMulSection {p : ℕ} {c : GluedChart sX d} {f : Sec (cRingHom sX) ⊤}
    (s : Sec (cRingHom sX) ⊤)
    (ω : (omegaSheaf d (FormSpace d p)).presheaf.obj (op (nvChart c f))) :
    (omegaSheaf d (FormSpace d p)).presheaf.obj (op (nvChart c f)) :=
  sectionOfAnalyticOnNhdV (U := nvChart c f)
    (g := fun z => chartEv c s z • sectionExtendV ω z)
    (fun z hz =>
      (analyticAt_chartEv c s (nvChart_target hz)).smul
        (analyticOnNhd_sectionExtendV ω z hz))

instance instSMulChartSections (p : ℕ) (c : GluedChart sX d)
    (f : Sec (cRingHom sX) ⊤) :
    SMul (Sec (cRingHom sX) ⊤)
      ((omegaSheaf d (FormSpace d p)).presheaf.obj (op (nvChart c f))) :=
  ⟨chartSMulSection⟩

/-- **The evaluation module structure**: holomorphic `p`-form sections over
the non-vanishing chart locus are a module over the global section ring,
via the chart evaluation. -/
instance instModuleChartSections (p : ℕ) (c : GluedChart sX d)
    (f : Sec (cRingHom sX) ⊤) :
    Module (Sec (cRingHom sX) ⊤)
      ((omegaSheaf d (FormSpace d p)).presheaf.obj (op (nvChart c f))) :=
  Module.ofMinimalAxioms
    (fun s ω η => Subtype.ext (funext fun y => by
      show chartEv c s (↑y) • sectionExtendV (ω + η) ↑y =
        chartEv c s (↑y) • sectionExtendV ω ↑y +
          chartEv c s (↑y) • sectionExtendV η ↑y
      rw [sectionExtendV_apply_of_mem (ω + η) y.2,
        sectionExtendV_apply_of_mem ω y.2, sectionExtendV_apply_of_mem η y.2]
      show chartEv c s (↑y) • (ω.1 y + η.1 y) =
        chartEv c s (↑y) • ω.1 y + chartEv c s (↑y) • η.1 y
      exact smul_add _ _ _))
    (fun s t ω => Subtype.ext (funext fun y => by
      show chartEv c (s + t) (↑y) • sectionExtendV ω ↑y =
        chartEv c s (↑y) • sectionExtendV ω ↑y +
          chartEv c t (↑y) • sectionExtendV ω ↑y
      rw [chartEv_add]
      exact add_smul (chartEv c s ↑y) (chartEv c t ↑y) (sectionExtendV ω ↑y)))
    (fun s t ω => Subtype.ext (funext fun y => by
      show chartEv c (s * t) (↑y) • sectionExtendV ω ↑y =
        chartEv c s (↑y) • sectionExtendV (t • ω) ↑y
      rw [sectionExtendV_apply_of_mem (t • ω) y.2]
      show chartEv c (s * t) (↑y) • sectionExtendV ω ↑y =
        chartEv c s (↑y) • (chartEv c t (↑y) • sectionExtendV ω ↑y)
      rw [chartEv_mul]
      exact mul_smul (α := ℂ) (β := FormSpace d p)
        (chartEv c s ↑y) (chartEv c t ↑y) (sectionExtendV ω ↑y)))
    (fun ω => Subtype.ext (funext fun y => by
      show chartEv c (1 : Sec (cRingHom sX) ⊤) (↑y) • sectionExtendV ω ↑y = ω.1 y
      rw [chartEv_one, one_smul, sectionExtendV_apply_of_mem ω y.2]))

theorem chartSmul_val {p : ℕ} {c : GluedChart sX d} {f : Sec (cRingHom sX) ⊤}
    (s : Sec (cRingHom sX) ⊤)
    (ω : (omegaSheaf d (FormSpace d p)).presheaf.obj (op (nvChart c f)))
    (y : ↥(nvChart c f)) :
    (s • ω).1 y = chartEv c s (↑y : Fin d → ℂ) • ω.1 y := by
  show chartEv c s (↑y) • sectionExtendV ω ↑y = chartEv c s (↑y) • ω.1 y
  rw [sectionExtendV_apply_of_mem ω y.2]

/-- Sections add pointwise (definitional receipt). -/
theorem sections_add_val {p : ℕ} {U : Opens (TopCat.of (Fin d → ℂ))}
    (ω η : (omegaSheaf d (FormSpace d p)).presheaf.obj (op U)) (y : ↥U) :
    (ω + η).1 y = ω.1 y + η.1 y := rfl

theorem sections_sub_val {p : ℕ} {U : Opens (TopCat.of (Fin d → ℂ))}
    (ω η : (omegaSheaf d (FormSpace d p)).presheaf.obj (op U)) (y : ↥U) :
    (ω - η).1 y = ω.1 y - η.1 y := rfl

/-- The inverse-evaluation scalar action `(1/g) • ω` on sections over the
non-vanishing chart locus of `g`-dividing data (analytic `1/g`). -/
def invChartSMulSection {p : ℕ} {c : GluedChart sX d} {f : Sec (cRingHom sX) ⊤}
    (g : Sec (cRingHom sX) ⊤) (hg : ∀ z ∈ nvChart c f, chartEv c g z ≠ 0)
    (ω : (omegaSheaf d (FormSpace d p)).presheaf.obj (op (nvChart c f))) :
    (omegaSheaf d (FormSpace d p)).presheaf.obj (op (nvChart c f)) :=
  sectionOfAnalyticOnNhdV (U := nvChart c f)
    (g := fun z => (chartEv c g z)⁻¹ • sectionExtendV ω z)
    (fun z hz =>
      (((analyticAt_chartEv c g (nvChart_target hz))).inv (hg z hz)).smul
        (analyticOnNhd_sectionExtendV ω z hz))

theorem invChartSMulSection_val {p : ℕ} {c : GluedChart sX d}
    {f : Sec (cRingHom sX) ⊤} (g : Sec (cRingHom sX) ⊤)
    (hg : ∀ z ∈ nvChart c f, chartEv c g z ≠ 0)
    (ω : (omegaSheaf d (FormSpace d p)).presheaf.obj (op (nvChart c f)))
    (y : ↥(nvChart c f)) :
    (invChartSMulSection g hg ω).1 y =
      (chartEv c g (↑y : Fin d → ℂ))⁻¹ • ω.1 y := by
  show (chartEv c g ↑y)⁻¹ • sectionExtendV ω ↑y = (chartEv c g ↑y)⁻¹ • ω.1 y
  rw [sectionExtendV_apply_of_mem ω y.2]

theorem invChart_smul_cancel {p : ℕ} {c : GluedChart sX d}
    {f : Sec (cRingHom sX) ⊤} (g : Sec (cRingHom sX) ⊤)
    (hg : ∀ z ∈ nvChart c f, chartEv c g z ≠ 0)
    (ω : (omegaSheaf d (FormSpace d p)).presheaf.obj (op (nvChart c f))) :
    invChartSMulSection g hg (g • ω) = ω := by
  refine Subtype.ext (funext fun y => ?_)
  show (chartEv c g ↑y)⁻¹ • sectionExtendV (g • ω) ↑y = ω.1 y
  rw [sectionExtendV_apply_of_mem (g • ω) y.2]
  show (chartEv c g ↑y)⁻¹ • (chartEv c g ↑y • sectionExtendV ω ↑y) = ω.1 y
  rw [inv_smul_smul₀ (hg (↑y : Fin d → ℂ) y.2), sectionExtendV_apply_of_mem ω y.2]

theorem smul_invChart_cancel {p : ℕ} {c : GluedChart sX d}
    {f : Sec (cRingHom sX) ⊤} (g : Sec (cRingHom sX) ⊤)
    (hg : ∀ z ∈ nvChart c f, chartEv c g z ≠ 0)
    (η : (omegaSheaf d (FormSpace d p)).presheaf.obj (op (nvChart c f))) :
    g • invChartSMulSection g hg η = η := by
  refine Subtype.ext (funext fun y => ?_)
  show chartEv c g ↑y • sectionExtendV (invChartSMulSection g hg η) ↑y = η.1 y
  rw [sectionExtendV_apply_of_mem (invChartSMulSection g hg η) y.2]
  show chartEv c g ↑y • ((chartEv c g ↑y)⁻¹ • sectionExtendV η ↑y) = η.1 y
  rw [smul_inv_smul₀ (hg (↑y : Fin d → ℂ) y.2), sectionExtendV_apply_of_mem η y.2]

/-- **Non-vanishing sections act invertibly**: multiplication by a global
section with no zeros on the locus is a unit of the endomorphism ring of the
sections module. -/
theorem isUnit_algebraMap_end_chart {p : ℕ} {c : GluedChart sX d}
    {f : Sec (cRingHom sX) ⊤} {g : Sec (cRingHom sX) ⊤}
    (hg : ∀ z ∈ nvChart c f, chartEv c g z ≠ 0) :
    IsUnit (algebraMap (Sec (cRingHom sX) ⊤)
      (Module.End (Sec (cRingHom sX) ⊤)
        ((omegaSheaf d (FormSpace d p)).presheaf.obj (op (nvChart c f)))) g) := by
  rw [Module.End.isUnit_iff]
  constructor
  · intro ω η h
    have h3 : g • ω = g • η := h
    calc ω = invChartSMulSection g hg (g • ω) := (invChart_smul_cancel g hg ω).symm
      _ = invChartSMulSection g hg (g • η) := by rw [h3]
      _ = η := invChart_smul_cancel g hg η
  · intro η
    exact ⟨invChartSMulSection g hg η, smul_invChart_cancel g hg η⟩

end EvalModule

/-! ## 4. The chart-local realization of global algebraic forms

Mirror of `HodgePilot.ComparisonAffine`'s realization calculus, with
`polyGrad` replaced by the differential of the chart evaluation; the
d-intertwine goes through the same pullback presentation against the
universal coefficient form on `ℂ^{p+1}`. -/

section ChartRealize

variable {X : Scheme} {sX : X ⟶ Spec (CommRingCat.of ℂ)} {d : ℕ}

/-- The differential of the chart evaluation. -/
def chartGrad (c : GluedChart sX d) (b : Sec (cRingHom sX) ⊤) :
    (Fin d → ℂ) → ((Fin d → ℂ) →L[ℂ] ℂ) :=
  fun y => fderiv ℂ (chartEv c b) y

theorem chartGrad_add (c : GluedChart sX d) (a b : Sec (cRingHom sX) ⊤)
    {y : Fin d → ℂ} (hy : y ∈ c.1.target) :
    chartGrad c (a + b) y = chartGrad c a y + chartGrad c b y := by
  have h : chartEv c (a + b) = fun z => chartEv c a z + chartEv c b z :=
    funext fun z => chartEv_add c a b z
  show fderiv ℂ (chartEv c (a + b)) y = _
  rw [h, fderiv_fun_add (analyticAt_chartEv c a hy).differentiableAt
    (analyticAt_chartEv c b hy).differentiableAt]
  rfl

theorem chartGrad_mul (c : GluedChart sX d) (a b : Sec (cRingHom sX) ⊤)
    {y : Fin d → ℂ} (hy : y ∈ c.1.target) :
    chartGrad c (a * b) y =
      chartEv c a y • chartGrad c b y + chartEv c b y • chartGrad c a y := by
  have h : chartEv c (a * b) = fun z => chartEv c a z * chartEv c b z :=
    funext fun z => chartEv_mul c a b z
  show fderiv ℂ (chartEv c (a * b)) y = _
  rw [h, fderiv_fun_mul (analyticAt_chartEv c a hy).differentiableAt
    (analyticAt_chartEv c b hy).differentiableAt]
  rfl

theorem chartGrad_algebraMap (c : GluedChart sX d) (z : ℂ) (y : Fin d → ℂ) :
    chartGrad c (algebraMap ℂ (Sec (cRingHom sX) ⊤) z) y = 0 := by
  have h : chartEv c (algebraMap ℂ (Sec (cRingHom sX) ⊤) z) = fun _ => z :=
    funext fun w => chartEv_algebraMap c z w
  show fderiv ℂ (chartEv c (algebraMap ℂ (Sec (cRingHom sX) ⊤) z)) y = 0
  rw [h]
  exact fderiv_const_apply (𝕜 := ℂ) z

/-- **The chart realization of a presented generator-with-coefficient**:
`s • dt₀ ∧ … ∧ dt_{p-1} ↦ (ev s) • d(ev t₀) ∧ … ∧ d(ev t_{p-1})` in chart
coordinates.  Junk off the chart target; analytic on it. -/
def chartAlgForm {p : ℕ} (c : GluedChart sX d) (s : Sec (cRingHom sX) ⊤)
    (t : Fin p → Sec (cRingHom sX) ⊤) : (Fin d → ℂ) → FormSpace d p :=
  fun y => chartEv c s y • formOfTuple (fun j => chartGrad c (t j) y)

theorem chartAlgForm_apply {p : ℕ} (c : GluedChart sX d)
    (s : Sec (cRingHom sX) ⊤) (t : Fin p → Sec (cRingHom sX) ⊤)
    (y : Fin d → ℂ) :
    chartAlgForm c s t y = chartEv c s y • formOfTuple (fun j => chartGrad c (t j) y) :=
  rfl

/-- Evaluation of a tuple of global sections, as a map into `ℂ^q`. -/
def chartEvalPi {q : ℕ} (c : GluedChart sX d) (u : Fin q → Sec (cRingHom sX) ⊤) :
    (Fin d → ℂ) → (Fin q → ℂ) :=
  fun y k => chartEv c (u k) y

theorem analyticAt_chartEvalPi {q : ℕ} (c : GluedChart sX d)
    (u : Fin q → Sec (cRingHom sX) ⊤) {y : Fin d → ℂ} (hy : y ∈ c.1.target) :
    AnalyticAt ℂ (chartEvalPi c u) y :=
  AnalyticAt.pi fun k => analyticAt_chartEv c (u k) hy

theorem hasFDerivAt_chartEvalPi {q : ℕ} (c : GluedChart sX d)
    (u : Fin q → Sec (cRingHom sX) ⊤) {y : Fin d → ℂ} (hy : y ∈ c.1.target) :
    HasFDerivAt (chartEvalPi c u)
      (ContinuousLinearMap.pi fun k => chartGrad c (u k) y) y :=
  hasFDerivAt_pi.mpr fun k =>
    (analyticAt_chartEv c (u k) hy).differentiableAt.hasFDerivAt

theorem fderiv_chartEvalPi {q : ℕ} (c : GluedChart sX d)
    (u : Fin q → Sec (cRingHom sX) ⊤) {y : Fin d → ℂ} (hy : y ∈ c.1.target) :
    fderiv ℂ (chartEvalPi c u) y =
      ContinuousLinearMap.pi fun k => chartGrad c (u k) y :=
  (hasFDerivAt_chartEvalPi c u hy).fderiv

/-- **The pullback presentation of the chart realization** (on the chart
target): `chartAlgForm c s t` is the pullback of the universal coefficient
form of `HodgePilot.ComparisonAffine` along the evaluation map of the tuple
`(s, t)`. -/
theorem chartAlgForm_eq_pullback_at {p : ℕ} (c : GluedChart sX d)
    (s : Sec (cRingHom sX) ⊤) (t : Fin p → Sec (cRingHom sX) ⊤)
    {y : Fin d → ℂ} (hy : y ∈ c.1.target) :
    chartAlgForm c s t y =
      (coeffForm p (chartEvalPi c (Fin.cons s t) y)).compContinuousLinearMap
        (fderiv ℂ (chartEvalPi c (Fin.cons s t)) y) := by
  rw [chartAlgForm_apply, coeffForm, smul_compContinuousLinearMap, tailProjForm,
    formOfTuple_compContinuousLinearMap, fderiv_chartEvalPi c _ hy]
  congr 1

/-- **The chart realization is analytic on the chart target.** -/
theorem analyticOnNhd_chartAlgForm {p : ℕ} (c : GluedChart sX d)
    (s : Sec (cRingHom sX) ⊤) (t : Fin p → Sec (cRingHom sX) ⊤) :
    AnalyticOnNhd ℂ (chartAlgForm c s t) c.1.target := by
  have hτ : AnalyticOnNhd ℂ (chartEvalPi c (Fin.cons s t)) c.1.target :=
    fun y hy => analyticAt_chartEvalPi c _ hy
  have hτd : AnalyticOnNhd ℂ (fderiv ℂ (chartEvalPi c (Fin.cons s t))) c.1.target :=
    hτ.fderiv_of_isOpen c.1.open_target
  refine PolydiscPoincare.analyticOnNhd_of_differentiableOn c.1.open_target ?_
  intro y hy
  have hev : chartAlgForm c s t =ᶠ[nhds y] fun z =>
      (coeffForm p (chartEvalPi c (Fin.cons s t) z)).compContinuousLinearMap
        (fderiv ℂ (chartEvalPi c (Fin.cons s t)) z) :=
    Filter.eventuallyEq_of_mem (c.1.open_target.mem_nhds hy)
      (fun z hz => chartAlgForm_eq_pullback_at c s t hz)
  have h0 : (fun z => coeffForm p (chartEvalPi c (Fin.cons s t) z)) = fun z =>
      (ContinuousLinearMap.proj (0 : Fin (p + 1)) :
        (Fin (p + 1) → ℂ) →L[ℂ] ℂ) (chartEvalPi c (Fin.cons s t) z) • tailProjForm p :=
    rfl
  have h1 : DifferentiableAt ℂ
      (fun z => coeffForm p (chartEvalPi c (Fin.cons s t) z)) y := by
    rw [h0]
    have h2 : (fun z => (ContinuousLinearMap.proj (0 : Fin (p + 1)) :
        (Fin (p + 1) → ℂ) →L[ℂ] ℂ) (chartEvalPi c (Fin.cons s t) z)) = chartEv c s :=
      rfl
    refine DifferentiableAt.smul_const ?_ (tailProjForm p)
    rw [h2]
    exact (analyticAt_chartEv c s hy).differentiableAt
  have h3 : DifferentiableAt ℂ (fun z =>
      (coeffForm p (chartEvalPi c (Fin.cons s t) z)).compContinuousLinearMap
        (fderiv ℂ (chartEvalPi c (Fin.cons s t)) z)) y :=
    h1.continuousAlternatingMapCompContinuousLinearMap ((hτd y hy).differentiableAt)
  exact (h3.congr_of_eventuallyEq hev).differentiableWithinAt

/-- The chart realization of a generator, as a linear map in the coefficient
into sections over the non-vanishing chart locus. -/
def chartAlgFormSec {p : ℕ} (c : GluedChart sX d) (f : Sec (cRingHom sX) ⊤)
    (t : Fin p → Sec (cRingHom sX) ⊤) :
    Sec (cRingHom sX) ⊤ →ₗ[Sec (cRingHom sX) ⊤]
      (omegaSheaf d (FormSpace d p)).presheaf.obj (op (nvChart c f)) where
  toFun s := sectionOfAnalyticOnNhdV
    ((analyticOnNhd_chartAlgForm c s t).mono (fun y hy => nvChart_target hy))
  map_add' s s' := by
    refine Subtype.ext (funext fun y => ?_)
    rw [sections_add_val]
    show chartAlgForm c (s + s') t ↑y = chartAlgForm c s t ↑y + chartAlgForm c s' t ↑y
    rw [chartAlgForm_apply, chartAlgForm_apply, chartAlgForm_apply, chartEv_add]
    exact add_smul (chartEv c s ↑y) (chartEv c s' ↑y)
      (formOfTuple fun j => chartGrad c (t j) ↑y)
  map_smul' a s := by
    refine Subtype.ext (funext fun y => ?_)
    rw [RingHom.id_apply, chartSmul_val]
    show chartAlgForm c (a * s) t ↑y = chartEv c a ↑y • chartAlgForm c s t ↑y
    rw [chartAlgForm_apply, chartAlgForm_apply, chartEv_mul, mul_smul]

theorem chartAlgFormSec_val {p : ℕ} (c : GluedChart sX d)
    (f : Sec (cRingHom sX) ⊤) (t : Fin p → Sec (cRingHom sX) ⊤)
    (s : Sec (cRingHom sX) ⊤) (y : ↥(nvChart c f)) :
    (chartAlgFormSec c f t s).1 y = chartAlgForm c s t ↑y := rfl

/-- The realization on the free module of the presentation. -/
def preRealizeChart (c : GluedChart sX d) (f : Sec (cRingHom sX) ⊤) (p : ℕ) :
    DRFree (Sec (cRingHom sX) ⊤) p →ₗ[Sec (cRingHom sX) ⊤]
      (omegaSheaf d (FormSpace d p)).presheaf.obj (op (nvChart c f)) :=
  Finsupp.lsum ℕ fun t => chartAlgFormSec c f t

theorem preRealizeChart_single {p : ℕ} (c : GluedChart sX d)
    (f : Sec (cRingHom sX) ⊤) (t : Fin p → Sec (cRingHom sX) ⊤)
    (s : Sec (cRingHom sX) ⊤) :
    preRealizeChart c f p (Finsupp.single t s) = chartAlgFormSec c f t s := by
  rw [preRealizeChart, Finsupp.lsum_single]

/-- Translation of a slot update through the chart gradient. -/
theorem chartGrad_comp_update {p : ℕ} (c : GluedChart sX d)
    (t : Fin p → Sec (cRingHom sX) ⊤) (i : Fin p) (b : Sec (cRingHom sX) ⊤)
    (y : Fin d → ℂ) :
    (fun j => chartGrad c (Function.update t i b j) y) =
      Function.update (fun j => chartGrad c (t j) y) i (chartGrad c b y) := by
  funext j
  rcases eq_or_ne j i with rfl | hji
  · rw [Function.update_self, Function.update_self]
  · rw [Function.update_of_ne hji, Function.update_of_ne hji]

/-- **The relations die**: the defining relations of the presented de Rham
module are killed by the chart realization (pointwise, on the non-vanishing
chart locus). -/
theorem preRealizeChart_eq_zero_of_mem_relSet {p : ℕ} (c : GluedChart sX d)
    (f : Sec (cRingHom sX) ⊤) {w : DRFree (Sec (cRingHom sX) ⊤) p}
    (hw : w ∈ relSet ℂ (Sec (cRingHom sX) ⊤) p) :
    preRealizeChart c f p w = 0 := by
  simp only [relSet, Set.mem_setOf_eq] at hw
  obtain ⟨t, i, x, y, rfl⟩ | ⟨t, i, x, y, rfl⟩ | ⟨t, i, a, rfl⟩ |
    ⟨t, i, j, hij, htij, rfl⟩ := hw
  · -- slot-wise additivity
    rw [map_sub, map_add, preRealizeChart_single, preRealizeChart_single,
      preRealizeChart_single]
    refine Subtype.ext (funext fun z => ?_)
    rw [sections_sub_val, sections_add_val, chartAlgFormSec_val,
      chartAlgFormSec_val, chartAlgFormSec_val]
    show chartAlgForm c 1 (Function.update t i x) ↑z +
        chartAlgForm c 1 (Function.update t i y) ↑z -
        chartAlgForm c 1 (Function.update t i (x + y)) ↑z = (0 : (omegaSheaf d (FormSpace d p)).presheaf.obj (op (nvChart c f))).1 z
    simp only [chartAlgForm_apply, chartEv_one, one_smul]
    rw [chartGrad_comp_update, chartGrad_comp_update, chartGrad_comp_update,
      chartGrad_add c x y (nvChart_target z.2),
      formOfTuple_update_add (fun j => chartGrad c (t j) ↑z) i
        (chartGrad c x ↑z) (chartGrad c y ↑z), sub_self]
    rfl
  · -- the Leibniz rule
    rw [map_sub, map_add, preRealizeChart_single, preRealizeChart_single,
      preRealizeChart_single]
    refine Subtype.ext (funext fun z => ?_)
    rw [sections_sub_val, sections_add_val, chartAlgFormSec_val,
      chartAlgFormSec_val, chartAlgFormSec_val]
    show chartAlgForm c x (Function.update t i y) ↑z +
        chartAlgForm c y (Function.update t i x) ↑z -
        chartAlgForm c 1 (Function.update t i (x * y)) ↑z = (0 : (omegaSheaf d (FormSpace d p)).presheaf.obj (op (nvChart c f))).1 z
    simp only [chartAlgForm_apply, chartEv_one, one_smul]
    rw [chartGrad_comp_update, chartGrad_comp_update, chartGrad_comp_update,
      chartGrad_mul c x y (nvChart_target z.2),
      formOfTuple_update_add (fun j => chartGrad c (t j) ↑z) i
        (chartEv c x ↑z • chartGrad c y ↑z) (chartEv c y ↑z • chartGrad c x ↑z),
      formOfTuple_update_smul (fun j => chartGrad c (t j) ↑z) i (chartEv c x ↑z)
        (chartGrad c y ↑z),
      formOfTuple_update_smul (fun j => chartGrad c (t j) ↑z) i (chartEv c y ↑z)
        (chartGrad c x ↑z), sub_self]
    rfl
  · -- constants from ℂ die
    rw [preRealizeChart_single]
    refine Subtype.ext (funext fun z => ?_)
    rw [chartAlgFormSec_val]
    show chartAlgForm c 1 (Function.update t i (algebraMap ℂ (Sec (cRingHom sX) ⊤) a)) ↑z = (0 : (omegaSheaf d (FormSpace d p)).presheaf.obj (op (nvChart c f))).1 z
    simp only [chartAlgForm_apply, chartEv_one, one_smul]
    rw [chartGrad_comp_update, chartGrad_algebraMap]
    have h := formOfTuple_update_add (fun j => chartGrad c (t j) ↑z) i 0 0
    rw [add_zero] at h
    exact left_eq_add.mp h
  · -- alternation
    rw [preRealizeChart_single]
    refine Subtype.ext (funext fun z => ?_)
    rw [chartAlgFormSec_val]
    show chartAlgForm c 1 t ↑z = (0 : (omegaSheaf d (FormSpace d p)).presheaf.obj (op (nvChart c f))).1 z
    simp only [chartAlgForm_apply, chartEv_one, one_smul]
    exact formOfTuple_eq_zero_of_eq (fun k => chartGrad c (t k) ↑z) i j
      (congrArg (fun b => chartGrad c b ↑z) htij) hij

theorem rel_le_ker_preRealizeChart (c : GluedChart sX d)
    (f : Sec (cRingHom sX) ⊤) (p : ℕ) :
    rel ℂ (Sec (cRingHom sX) ⊤) p ≤ LinearMap.ker (preRealizeChart c f p) := by
  rw [rel, Submodule.span_le]
  intro w hw
  rw [SetLike.mem_coe, LinearMap.mem_ker]
  exact preRealizeChart_eq_zero_of_mem_relSet c f hw

/-- **The chart realization of global algebraic forms**: from the degree-`p`
term of the presented algebraic de Rham complex of the global section ring
to holomorphic `p`-form sections over the non-vanishing chart locus.  A
constructed linear map; no claim is made that it is injective, surjective,
or an isomorphism. -/
def chartRealize (c : GluedChart sX d) (f : Sec (cRingHom sX) ⊤) (p : ℕ) :
    DR ℂ (Sec (cRingHom sX) ⊤) p →ₗ[Sec (cRingHom sX) ⊤]
      (omegaSheaf d (FormSpace d p)).presheaf.obj (op (nvChart c f)) :=
  Submodule.liftQ (rel ℂ (Sec (cRingHom sX) ⊤) p) (preRealizeChart c f p)
    (rel_le_ker_preRealizeChart c f p)

theorem chartRealize_mk {p : ℕ} (c : GluedChart sX d) (f : Sec (cRingHom sX) ⊤)
    (w : DRFree (Sec (cRingHom sX) ⊤) p) :
    chartRealize c f p (Submodule.Quotient.mk w) = preRealizeChart c f p w :=
  rfl

theorem chartRealize_mk_single {p : ℕ} (c : GluedChart sX d)
    (f : Sec (cRingHom sX) ⊤) (t : Fin p → Sec (cRingHom sX) ⊤)
    (s : Sec (cRingHom sX) ⊤) (y : ↥(nvChart c f)) :
    (chartRealize c f p (Submodule.Quotient.mk (Finsupp.single t s))).1 y =
      chartAlgForm c s t ↑y := by
  rw [chartRealize_mk, preRealizeChart_single, chartAlgFormSec_val]

/-- Canonicity witness: the chart realization of the generator
`dt₀ ∧ … ∧ dt_{p-1}` is the wedge of the differentials of the chart
evaluation functions (the characterizing identity of the construction). -/
theorem chartRealize_gen {p : ℕ} (c : GluedChart sX d) (f : Sec (cRingHom sX) ⊤)
    (t : Fin p → Sec (cRingHom sX) ⊤) (y : ↥(nvChart c f)) :
    (chartRealize c f p (gen ℂ (Sec (cRingHom sX) ⊤) t)).1 y =
      formOfTuple (fun j => chartGrad c (t j) ↑y) := by
  rw [gen, chartRealize_mk_single, chartAlgForm_apply, chartEv_one, one_smul]

end ChartRealize

/-! ## 5. The exterior derivative intertwines the chart realization -/

section ChartDCompat

variable {X : Scheme} {sX : X ⟶ Spec (CommRingCat.of ℂ)} {d : ℕ}

/-- **The differentials intertwine on generators** (on the chart target):
the exterior derivative of the realization of `s • dt` is the realization
of `ds ∧ dt` — via the pullback presentation against the universal
coefficient form and `extDeriv_pullback`. -/
theorem extDeriv_chartAlgForm_at {p : ℕ} (c : GluedChart sX d)
    (s : Sec (cRingHom sX) ⊤) (t : Fin p → Sec (cRingHom sX) ⊤)
    {y : Fin d → ℂ} (hy : y ∈ c.1.target) :
    extDeriv (chartAlgForm c s t) y = chartAlgForm c 1 (Fin.cons s t) y := by
  have hev : chartAlgForm c s t =ᶠ[nhds y] fun x =>
      ((ContinuousLinearMap.proj (0 : Fin (p + 1)) :
          (Fin (p + 1) → ℂ) →L[ℂ] ℂ) (chartEvalPi c (Fin.cons s t) x) •
        tailProjForm p).compContinuousLinearMap
        (fderiv ℂ (chartEvalPi c (Fin.cons s t)) x) :=
    Filter.eventuallyEq_of_mem (c.1.open_target.mem_nhds hy)
      (fun z hz => chartAlgForm_eq_pullback_at c s t hz)
  rw [hev.extDeriv_eq]
  rw [extDeriv_pullback (𝕜 := ℂ) (r := minSmoothness ℂ 2)
    (((ContinuousLinearMap.proj (0 : Fin (p + 1)) :
        (Fin (p + 1) → ℂ) →L[ℂ] ℂ).differentiableAt).smul_const (tailProjForm p))
    ((analyticAt_chartEvalPi c (Fin.cons s t) hy).contDiffAt) le_rfl]
  rw [extDeriv_coeffForm, formOfTuple_compContinuousLinearMap,
    fderiv_chartEvalPi c _ hy, chartAlgForm_apply, chartEv_one, one_smul]
  refine congrArg formOfTuple (funext fun k => ?_)
  rw [ContinuousLinearMap.proj_pi]

/-- **The d-square of the chart realization**: realizing then
differentiating is differentiating then realizing, on the non-vanishing
chart locus. -/
theorem dSection_chartRealize (c : GluedChart sX d) (f : Sec (cRingHom sX) ⊤)
    (p : ℕ) (x : DR ℂ (Sec (cRingHom sX) ⊤) p) :
    dSection (chartRealize c f p x) =
      chartRealize c f (p + 1) (DeRham.d ℂ (Sec (cRingHom sX) ⊤) p x) := by
  obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  induction w using Finsupp.induction_linear with
  | zero =>
      rw [Submodule.Quotient.mk_zero, map_zero, map_zero, map_zero]
      refine Subtype.ext (funext fun y => ?_)
      have heq : sectionExtendV
          (0 : (omegaSheaf d (FormSpace d p)).presheaf.obj (op (nvChart c f))) =
          fun _ => (0 : FormSpace d p) :=
        funext fun z => sectionExtendV_zero z
      show extDeriv (sectionExtendV
        (0 : (omegaSheaf d (FormSpace d p)).presheaf.obj (op (nvChart c f)))) ↑y =
        (0 : (omegaSheaf d (FormSpace d (p + 1))).presheaf.obj
          (op (nvChart c f))).1 y
      rw [heq]
      exact extDeriv_const_eq_zero _ _
  | add u v hu hv =>
      rw [Submodule.Quotient.mk_add, map_add, map_add, map_add, dSection_add,
        hu, hv]
  | single t s =>
      refine Subtype.ext (funext fun y => ?_)
      have hev : sectionExtendV
          (chartRealize c f p (Submodule.Quotient.mk (Finsupp.single t s)))
          =ᶠ[nhds (↑y : Fin d → ℂ)] chartAlgForm c s t := by
        refine Filter.eventuallyEq_of_mem ((nvChart c f).isOpen.mem_nhds y.2)
          (fun z hz => ?_)
        rw [sectionExtendV_apply_of_mem _ hz]
        exact chartRealize_mk_single c f t s ⟨z, hz⟩
      show extDeriv (sectionExtendV
        (chartRealize c f p (Submodule.Quotient.mk (Finsupp.single t s)))) ↑y = _
      rw [hev.extDeriv_eq,
        extDeriv_chartAlgForm_at c s t (nvChart_target y.2), d_mk_single,
        chartRealize_gen, chartAlgForm_apply, chartEv_one, one_smul]

end ChartDCompat

/-! ## 6. The chart-local localized realization (deliverable F1: the lift
and its canonicity) -/

section LocalizedRealize

variable {X : Scheme} {sX : X ⟶ Spec (CommRingCat.of ℂ)} {d : ℕ}

/-- **The chart-local localized realization** (deliverable F1): the
realization of localized algebraic `p`-forms of the global section ring as
holomorphic `p`-forms on the non-vanishing chart locus, obtained as the
`IsLocalizedModule` lift of the chart realization through the de Rham
localization `DeRham.locMap` — a lift, not a formula.  Its characterizing
identity is `localizedRealizeChart_locMap` (the canonicity witness); its
d-compatibility is `dSection_localizedRealizeChart`.  A constructed linear
map; **no claim is made that it is injective, surjective, or an
isomorphism**. -/
def localizedRealizeChart (c : GluedChart sX d) (f : Sec (cRingHom sX) ⊤)
    (p : ℕ) :
    DR ℂ (Localization.Away f) p →ₗ[Sec (cRingHom sX) ⊤]
      (omegaSheaf d (FormSpace d p)).presheaf.obj (op (nvChart c f)) :=
  IsLocalizedModule.lift (Submonoid.powers f)
    (locMap ℂ (Sec (cRingHom sX) ⊤) f p) (chartRealize c f p)
    (fun s => isUnit_algebraMap_end_chart
      (fun _ hz => chartEv_powers_ne_zero (nvChart_ne_zero hz) s))

/-- **The characterizing identity** (canonicity witness): on the image of
the localization map, the localized realization is the chart realization of
global forms. -/
@[simp] theorem localizedRealizeChart_locMap (c : GluedChart sX d)
    (f : Sec (cRingHom sX) ⊤) (p : ℕ) (x : DR ℂ (Sec (cRingHom sX) ⊤) p) :
    localizedRealizeChart c f p (locMap ℂ (Sec (cRingHom sX) ⊤) f p x) =
      chartRealize c f p x :=
  IsLocalizedModule.lift_apply (Submonoid.powers f)
    (locMap ℂ (Sec (cRingHom sX) ⊤) f p) (chartRealize c f p) _ x

/-- Value form of the cleared characterizing identity. -/
theorem localizedRealizeChart_val_smul_locMap (c : GluedChart sX d)
    (f : Sec (cRingHom sX) ⊤) (p : ℕ)
    {ξ : DR ℂ (Localization.Away f) p} {b : Sec (cRingHom sX) ⊤}
    {x : DR ℂ (Sec (cRingHom sX) ⊤) p}
    (h : b • ξ = locMap ℂ (Sec (cRingHom sX) ⊤) f p x) (y : ↥(nvChart c f)) :
    chartEv c b ↑y • (localizedRealizeChart c f p ξ).1 y =
      (chartRealize c f p x).1 y := by
  have h1 : b • localizedRealizeChart c f p ξ = chartRealize c f p x :=
    ((LinearMap.map_smul (localizedRealizeChart c f p) b ξ).symm.trans
      (congrArg (localizedRealizeChart c f p) h)).trans
      (localizedRealizeChart_locMap c f p x)
  calc chartEv c b ↑y • (localizedRealizeChart c f p ξ).1 y
      = (b • localizedRealizeChart c f p ξ).1 y :=
        (chartSmul_val b (localizedRealizeChart c f p ξ) y).symm
    _ = (chartRealize c f p x).1 y := by rw [h1]

end LocalizedRealize

/-! ## 7. The Leibniz rule, the mixed wedge, and the localized d-intertwine

Mirror of `HodgePilot.ComparisonLocalize` §§3–4; the module Leibniz rule
`ComparisonLocalize.d_smul_wedgeP` is already generic and is consumed
as-is. -/

section WedgeInputs

variable {X : Scheme} {sX : X ⟶ Spec (CommRingCat.of ℂ)} {d : ℕ}

/-- The localization map intertwines the wedge by a one-form generator
(generic base algebra). -/
theorem locMap_wedgeP_gen {B' : Type} [CommRing B'] [Algebra ℂ B'] (f : B')
    (p : ℕ) (g : B') (z : DR ℂ B' p) :
    wedgeP ℂ (Localization.Away f) p
        (gen ℂ (Localization.Away f)
          (fun _ => algebraMap B' (Localization.Away f) g))
        (locMap ℂ B' f p z) =
      locMap ℂ B' f (p + 1)
        (wedgeP ℂ B' p (gen ℂ B' (fun _ => g)) z) := by
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv =>
      rw [Submodule.Quotient.mk_add, map_add, map_add, hu, hv, map_add,
        map_add]
  | single t s =>
      rw [locMap_mk_single,
        show gen ℂ (Localization.Away f)
            (fun _ => algebraMap B' (Localization.Away f) g) =
          Submodule.Quotient.mk (Finsupp.single
            (fun _ : Fin 1 => algebraMap B' (Localization.Away f) g) 1)
          from rfl,
        show gen ℂ B' (fun _ => g) =
          Submodule.Quotient.mk (Finsupp.single (fun _ : Fin 1 => g) 1)
          from rfl,
        wedgeP_mk_single, wedgeP_mk_single, one_mul, one_mul, map_smul,
        locMap_gen, algebraMap_smul]
      refine congrArg (fun w => s • w)
        (congrArg (gen ℂ (Localization.Away f)) (funext fun j => ?_))
      induction j using Fin.cases with
      | zero => rw [Fin.cons_zero, Fin.cons_zero]
      | succ i => rw [Fin.cons_succ, Fin.cons_succ]

/-- **The global wedge realizes as the analytic wedge** in chart
coordinates. -/
theorem chartRealize_wedgeP_val (c : GluedChart sX d) (f : Sec (cRingHom sX) ⊤)
    (p : ℕ) (g : Sec (cRingHom sX) ⊤) (z : DR ℂ (Sec (cRingHom sX) ⊤) p)
    (y : ↥(nvChart c f)) :
    (chartRealize c f (p + 1)
        (wedgeP ℂ (Sec (cRingHom sX) ⊤) p
          (gen ℂ (Sec (cRingHom sX) ⊤) (fun _ => g)) z)).1 y =
      wedge1 (chartGrad c g ↑y) ((chartRealize c f p z).1 y) := by
  obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  induction w using Finsupp.induction_linear with
  | zero =>
      rw [Submodule.Quotient.mk_zero, map_zero, map_zero, map_zero]
      rw [show ((0 : (omegaSheaf d (FormSpace d p)).presheaf.obj
          (op (nvChart c f))).1 y) = 0 from rfl,
        show ((0 : (omegaSheaf d (FormSpace d (p + 1))).presheaf.obj
          (op (nvChart c f))).1 y) = 0 from rfl, wedge1_zero_right]
  | add u v hu hv =>
      rw [Submodule.Quotient.mk_add, map_add, map_add, map_add,
        sections_add_val, sections_add_val, hu, hv, wedge1_add_right]
  | single t s =>
      rw [show gen ℂ (Sec (cRingHom sX) ⊤) (fun _ => g) =
          Submodule.Quotient.mk (Finsupp.single (fun _ : Fin 1 => g) 1)
          from rfl, wedgeP_mk_single, one_mul, ← mk_single_eq_smul_gen,
        chartRealize_mk_single, chartRealize_mk_single, chartAlgForm_apply,
        chartAlgForm_apply]
      have hc : (fun j => chartGrad c
          (Fin.cons (α := fun _ => Sec (cRingHom sX) ⊤) g t j) ↑y) =
          Fin.cons (chartGrad c g ↑y) (fun j => chartGrad c (t j) ↑y) := by
        funext j
        induction j using Fin.cases with
        | zero => rw [Fin.cons_zero, Fin.cons_zero]
        | succ i => rw [Fin.cons_succ, Fin.cons_succ]
      rw [show formOfTuple
            (fun j => chartGrad c
              (Fin.cons (α := fun _ => Sec (cRingHom sX) ⊤) g t j) ↑y) =
          formOfTuple (Fin.cons (chartGrad c g ↑y)
            (fun j => chartGrad c (t j) ↑y))
          from congrArg formOfTuple hc,
        formOfTuple_cons, wedge1_smul_right]

/-- **The mixed-wedge realization** (value form): the localized realization
of `dg ∧ ξ` (`g` a global section) is the pointwise analytic wedge of `dg`
with the realization of `ξ`.  Proved by clearing denominators. -/
theorem localizedRealizeChart_wedgeP_val (c : GluedChart sX d)
    (f : Sec (cRingHom sX) ⊤) (p : ℕ) (g : Sec (cRingHom sX) ⊤)
    (ξ : DR ℂ (Localization.Away f) p) (y : ↥(nvChart c f)) :
    (localizedRealizeChart c f (p + 1)
        (wedgeP ℂ (Localization.Away f) p
          (gen ℂ (Localization.Away f)
            (fun _ => algebraMap (Sec (cRingHom sX) ⊤) (Localization.Away f) g))
          ξ)).1 y =
      wedge1 (chartGrad c g ↑y) ((localizedRealizeChart c f p ξ).1 y) := by
  obtain ⟨⟨x, s⟩, hs⟩ := locMap_surj ℂ (Sec (cRingHom sX) ⊤) f p ξ
  rw [Submonoid.smul_def] at hs
  have hsy : chartEv c (s : Sec (cRingHom sX) ⊤) ↑y ≠ 0 :=
    chartEv_powers_ne_zero (nvChart_ne_zero y.2) s
  have hclear : (s : Sec (cRingHom sX) ⊤) •
      (wedgeP ℂ (Localization.Away f) p
        (gen ℂ (Localization.Away f)
          (fun _ => algebraMap (Sec (cRingHom sX) ⊤) (Localization.Away f) g))
        ξ) =
      locMap ℂ (Sec (cRingHom sX) ⊤) f (p + 1)
        (wedgeP ℂ (Sec (cRingHom sX) ⊤) p
          (gen ℂ (Sec (cRingHom sX) ⊤) (fun _ => g)) x) := by
    calc (s : Sec (cRingHom sX) ⊤) •
        (wedgeP ℂ (Localization.Away f) p
          (gen ℂ (Localization.Away f)
            (fun _ => algebraMap (Sec (cRingHom sX) ⊤) (Localization.Away f) g))
          ξ)
        = wedgeP ℂ (Localization.Away f) p
            (gen ℂ (Localization.Away f)
              (fun _ => algebraMap (Sec (cRingHom sX) ⊤) (Localization.Away f) g))
            ((s : Sec (cRingHom sX) ⊤) • ξ) := by
          rw [← algebraMap_smul (Localization.Away f) (s : Sec (cRingHom sX) ⊤)
              (wedgeP ℂ (Localization.Away f) p
                (gen ℂ (Localization.Away f)
                  (fun _ => algebraMap (Sec (cRingHom sX) ⊤)
                    (Localization.Away f) g)) ξ),
            ← algebraMap_smul (Localization.Away f) (s : Sec (cRingHom sX) ⊤) ξ,
            map_smul]
      _ = wedgeP ℂ (Localization.Away f) p
            (gen ℂ (Localization.Away f)
              (fun _ => algebraMap (Sec (cRingHom sX) ⊤) (Localization.Away f) g))
            (locMap ℂ (Sec (cRingHom sX) ⊤) f p x) := by rw [hs]
      _ = locMap ℂ (Sec (cRingHom sX) ⊤) f (p + 1)
            (wedgeP ℂ (Sec (cRingHom sX) ⊤) p
              (gen ℂ (Sec (cRingHom sX) ⊤) (fun _ => g)) x) :=
          locMap_wedgeP_gen f p g x
  have h1 := localizedRealizeChart_val_smul_locMap c f (p + 1) hclear y
  rw [chartRealize_wedgeP_val] at h1
  have h2 := localizedRealizeChart_val_smul_locMap c f p hs y
  rw [← h2, wedge1_smul_right] at h1
  exact ComparisonLocalize.smul_cancel_of_ne_zero hsy h1

/-- **The differentials intertwine through the localization** (F1 complete):
the exterior derivative of the realization of a localized form is the
realization of its presented differential.  Proof: clear denominators,
compute both sides against the chart realization of a global form by the
analytic product rule and the presented Leibniz rule
(`ComparisonLocalize.d_smul_wedgeP`), and cancel the nonvanishing factor.
No derivative of `1/f` is computed. -/
theorem dSection_localizedRealizeChart (c : GluedChart sX d)
    (f : Sec (cRingHom sX) ⊤) (p : ℕ) (ξ : DR ℂ (Localization.Away f) p) :
    dSection (localizedRealizeChart c f p ξ) =
      localizedRealizeChart c f (p + 1)
        (DeRham.d ℂ (Localization.Away f) p ξ) := by
  obtain ⟨⟨x, s⟩, hs⟩ := locMap_surj ℂ (Sec (cRingHom sX) ⊤) f p ξ
  rw [Submonoid.smul_def] at hs
  refine Subtype.ext (funext fun ypt => ?_)
  obtain ⟨z, hz⟩ := ypt
  have hsz : chartEv c (s : Sec (cRingHom sX) ⊤) z ≠ 0 :=
    chartEv_powers_ne_zero (nvChart_ne_zero hz) s
  -- the eventually-equal cleared function
  have hev : ((fun w => chartEv c (s : Sec (cRingHom sX) ⊤) w) •
      sectionExtendV (localizedRealizeChart c f p ξ))
      =ᶠ[nhds z] sectionExtendV (chartRealize c f p x) := by
    refine Filter.eventuallyEq_of_mem ((nvChart c f).isOpen.mem_nhds hz)
      (fun w hw => ?_)
    show chartEv c (s : Sec (cRingHom sX) ⊤) w •
      sectionExtendV (localizedRealizeChart c f p ξ) w = _
    rw [sectionExtendV_apply_of_mem _ hw, sectionExtendV_apply_of_mem _ hw]
    exact localizedRealizeChart_val_smul_locMap c f p hs ⟨w, hw⟩
  -- the analytic product rule
  have hder : HasFDerivAt (fun w => chartEv c (s : Sec (cRingHom sX) ⊤) w)
      (chartGrad c (s : Sec (cRingHom sX) ⊤) z) z :=
    (analyticAt_chartEv c (s : Sec (cRingHom sX) ⊤)
      (nvChart_target hz)).differentiableAt.hasFDerivAt
  have hG : HasFDerivAt (sectionExtendV (localizedRealizeChart c f p ξ))
      (fderiv ℂ (sectionExtendV (localizedRealizeChart c f p ξ)) z) z :=
    ((analyticOnNhd_sectionExtendV (localizedRealizeChart c f p ξ))
      z hz).differentiableAt.hasFDerivAt
  have hprod := hder.smul hG
  have hLHS : extDeriv ((fun w => chartEv c (s : Sec (cRingHom sX) ⊤) w) •
      sectionExtendV (localizedRealizeChart c f p ξ)) z =
      chartEv c (s : Sec (cRingHom sX) ⊤) z •
        extDeriv (sectionExtendV (localizedRealizeChart c f p ξ)) z +
      wedge1 (chartGrad c (s : Sec (cRingHom sX) ⊤) z)
        (sectionExtendV (localizedRealizeChart c f p ξ) z) := by
    show ContinuousAlternatingMap.alternatizeUncurryFin
      (fderiv ℂ ((fun w => chartEv c (s : Sec (cRingHom sX) ⊤) w) •
        sectionExtendV (localizedRealizeChart c f p ξ)) z) = _
    rw [hprod.fderiv, ContinuousAlternatingMap.alternatizeUncurryFin_add,
      ContinuousAlternatingMap.alternatizeUncurryFin_smul]
    rfl
  -- both sides of the cleared identity
  have hext : extDeriv ((fun w => chartEv c (s : Sec (cRingHom sX) ⊤) w) •
      sectionExtendV (localizedRealizeChart c f p ξ)) z =
      (chartRealize c f (p + 1)
        (DeRham.d ℂ (Sec (cRingHom sX) ⊤) p x)).1 ⟨z, hz⟩ := by
    rw [hev.extDeriv_eq]
    show extDeriv (sectionExtendV (chartRealize c f p x))
      ↑(⟨z, hz⟩ : ↥(nvChart c f)) = _
    exact congrFun (congrArg Subtype.val (dSection_chartRealize c f p x))
      (⟨z, hz⟩ : ↥(nvChart c f))
  -- the presented Leibniz rule under the realization
  have hd : locMap ℂ (Sec (cRingHom sX) ⊤) f (p + 1)
      (DeRham.d ℂ (Sec (cRingHom sX) ⊤) p x) =
      wedgeP ℂ (Localization.Away f) p
        (gen ℂ (Localization.Away f)
          (fun _ => algebraMap (Sec (cRingHom sX) ⊤) (Localization.Away f)
            (s : Sec (cRingHom sX) ⊤))) ξ +
      (s : Sec (cRingHom sX) ⊤) • DeRham.d ℂ (Localization.Away f) p ξ := by
    rw [← d_locMap, ← hs,
      ← algebraMap_smul (Localization.Away f) (s : Sec (cRingHom sX) ⊤) ξ,
      ComparisonLocalize.d_smul_wedgeP, algebraMap_smul]
  have hval : (chartRealize c f (p + 1)
      (DeRham.d ℂ (Sec (cRingHom sX) ⊤) p x)).1 ⟨z, hz⟩ =
      wedge1 (chartGrad c (s : Sec (cRingHom sX) ⊤) z)
        ((localizedRealizeChart c f p ξ).1 (⟨z, hz⟩ : ↥(nvChart c f))) +
      chartEv c (s : Sec (cRingHom sX) ⊤) z •
        (localizedRealizeChart c f (p + 1)
          (DeRham.d ℂ (Localization.Away f) p ξ)).1
          (⟨z, hz⟩ : ↥(nvChart c f)) := by
    calc (chartRealize c f (p + 1) (DeRham.d ℂ (Sec (cRingHom sX) ⊤) p x)).1
          ⟨z, hz⟩
        = (localizedRealizeChart c f (p + 1)
            (wedgeP ℂ (Localization.Away f) p
              (gen ℂ (Localization.Away f)
                (fun _ => algebraMap (Sec (cRingHom sX) ⊤) (Localization.Away f)
                  (s : Sec (cRingHom sX) ⊤))) ξ) +
           localizedRealizeChart c f (p + 1)
            ((s : Sec (cRingHom sX) ⊤) •
              DeRham.d ℂ (Localization.Away f) p ξ)).1
            ⟨z, hz⟩ := by
          rw [← localizedRealizeChart_locMap c f (p + 1), hd, map_add]
      _ = (localizedRealizeChart c f (p + 1)
            (wedgeP ℂ (Localization.Away f) p
              (gen ℂ (Localization.Away f)
                (fun _ => algebraMap (Sec (cRingHom sX) ⊤) (Localization.Away f)
                  (s : Sec (cRingHom sX) ⊤))) ξ)).1 ⟨z, hz⟩ +
          (localizedRealizeChart c f (p + 1)
            ((s : Sec (cRingHom sX) ⊤) •
              DeRham.d ℂ (Localization.Away f) p ξ)).1
            ⟨z, hz⟩ :=
          sections_add_val _ _ _
      _ = wedge1 (chartGrad c (s : Sec (cRingHom sX) ⊤) z)
            ((localizedRealizeChart c f p ξ).1 (⟨z, hz⟩ : ↥(nvChart c f))) +
          chartEv c (s : Sec (cRingHom sX) ⊤) z •
            (localizedRealizeChart c f (p + 1)
              (DeRham.d ℂ (Localization.Away f) p ξ)).1
              (⟨z, hz⟩ : ↥(nvChart c f)) := by
          rw [localizedRealizeChart_wedgeP_val,
            LinearMap.map_smul (localizedRealizeChart c f (p + 1))
              (s : Sec (cRingHom sX) ⊤)
              (DeRham.d ℂ (Localization.Away f) p ξ)]
          exact congrArg
            (fun v => wedge1 (chartGrad c (s : Sec (cRingHom sX) ⊤) z)
              ((localizedRealizeChart c f p ξ).1
                (⟨z, hz⟩ : ↥(nvChart c f))) + v)
            (chartSmul_val (s : Sec (cRingHom sX) ⊤)
              (localizedRealizeChart c f (p + 1)
                (DeRham.d ℂ (Localization.Away f) p ξ)) ⟨z, hz⟩)
  -- combine and cancel
  have hGval : sectionExtendV (localizedRealizeChart c f p ξ) z =
      (localizedRealizeChart c f p ξ).1 (⟨z, hz⟩ : ↥(nvChart c f)) :=
    sectionExtendV_apply_of_mem _ hz
  have h1 := (hLHS.symm.trans hext).trans hval
  rw [hGval] at h1
  have hkey := add_left_cancel ((add_comm _ _).trans h1)
  show extDeriv (sectionExtendV (localizedRealizeChart c f p ξ)) z = _
  exact ComparisonLocalize.smul_cancel_of_ne_zero hsz hkey

end WedgeInputs

/-! ## 8. Restriction compatibility across non-vanishing chart loci
(cover-dense naturality within one chart, by localization uniqueness) -/

section RestrictCompat

variable {X : Scheme} {sX : X ⟶ Spec (CommRingCat.of ℂ)} {d : ℕ}

/-- Restriction of holomorphic form sections from `nvChart c f` to
`nvChart c (f * g)`, bundled linearly over the global section ring. -/
def sectionsResChart (p : ℕ) (c : GluedChart sX d)
    (f g : Sec (cRingHom sX) ⊤) :
    ((omegaSheaf d (FormSpace d p)).presheaf.obj (op (nvChart c f)))
      →ₗ[Sec (cRingHom sX) ⊤]
      ((omegaSheaf d (FormSpace d p)).presheaf.obj (op (nvChart c (f * g)))) where
  toFun ω := (omegaSheaf d (FormSpace d p)).presheaf.map
    (homOfLE (nvChart_mul_le_left c f g)).op ω
  map_add' ω η := Subtype.ext (funext fun _ => rfl)
  map_smul' s ω := by
    refine Subtype.ext (funext fun y => ?_)
    show chartEv c s ↑y • sectionExtendV ω ↑y =
      chartEv c ((RingHom.id (Sec (cRingHom sX) ⊤)) s) ↑y •
        sectionExtendV
          ((omegaSheaf d (FormSpace d p)).presheaf.map
            (homOfLE (nvChart_mul_le_left c f g)).op ω) ↑y
    rw [RingHom.id_apply, sectionExtendV_map_eq (nvChart_mul_le_left c f g) ω y.2]

/-- `f` maps to a unit of the localization away from `f * g` (generic). -/
theorem isUnit_algebraMap_away_mul_left {B' : Type} [CommRing B'] (f g : B') :
    IsUnit (algebraMap B' (Localization.Away (f * g)) f) := by
  have h := IsLocalization.Away.algebraMap_isUnit
    (S := Localization.Away (f * g)) (f * g)
  rw [map_mul] at h
  exact isUnit_of_mul_isUnit_left h

/-- The canonical `ℂ`-algebra map between localizations away from `f` and
away from `f * g` (generic). -/
def awayMulHom {B' : Type} [CommRing B'] [Algebra ℂ B'] (f g : B') :
    Localization.Away f →ₐ[ℂ] Localization.Away (f * g) :=
  { Localization.awayLift (algebraMap B' (Localization.Away (f * g))) f
      (isUnit_algebraMap_away_mul_left f g) with
    commutes' := fun z => by
      show Localization.awayLift
        (algebraMap B' (Localization.Away (f * g))) f
        (isUnit_algebraMap_away_mul_left f g)
        (algebraMap ℂ (Localization.Away f) z) = _
      rw [IsScalarTower.algebraMap_apply ℂ B' (Localization.Away f) z,
        IsLocalization.Away.lift_eq,
        ← IsScalarTower.algebraMap_apply ℂ B' (Localization.Away (f * g)) z] }

theorem awayMulHom_algebraMap {B' : Type} [CommRing B'] [Algebra ℂ B']
    (f g t : B') :
    awayMulHom f g (algebraMap B' (Localization.Away f) t) =
      algebraMap B' (Localization.Away (f * g)) t :=
  IsLocalization.Away.lift_eq f (isUnit_algebraMap_away_mul_left f g) t

/-- The de Rham functoriality of `awayMulHom`, bundled linearly over the
base ring (generic). -/
def crossMulDRSec {B' : Type} [CommRing B'] [Algebra ℂ B'] (f g : B') (p : ℕ) :
    DR ℂ (Localization.Away f) p →ₗ[B']
      DR ℂ (Localization.Away (f * g)) p where
  toFun := DeRham.map (awayMulHom f g) p
  map_add' x x' := map_add _ x x'
  map_smul' b x := by
    rw [RingHom.id_apply, ← algebraMap_smul (Localization.Away f) b x,
      DeRhamSheaf.map_smul_alg ℂ (awayMulHom f g) p,
      awayMulHom_algebraMap, algebraMap_smul]

theorem crossMulDRSec_locMap {B' : Type} [CommRing B'] [Algebra ℂ B']
    (f g : B') (p : ℕ) (x : DR ℂ B' p) :
    crossMulDRSec f g p (locMap ℂ B' f p x) = locMap ℂ B' (f * g) p x := by
  have hcomp : (awayMulHom f g).comp
      (IsScalarTower.toAlgHom ℂ B' (Localization.Away f)) =
      IsScalarTower.toAlgHom ℂ B' (Localization.Away (f * g)) :=
    AlgHom.ext fun t => awayMulHom_algebraMap f g t
  show DeRham.map (awayMulHom f g) p (locMap ℂ B' f p x) = _
  rw [locMap_eq_map, locMap_eq_map, ← LinearMap.comp_apply,
    ← DeRham.map_comp, hcomp]

/-- The chart realization of a global form is restriction-stable across
non-vanishing chart loci (values agree at common points). -/
theorem chartRealize_mul_val (c : GluedChart sX d)
    (f g : Sec (cRingHom sX) ⊤) (p : ℕ) (x : DR ℂ (Sec (cRingHom sX) ⊤) p)
    (z : Fin d → ℂ) (hz : z ∈ nvChart c (f * g)) :
    (chartRealize c f p x).1 ⟨z, nvChart_mul_le_left c f g hz⟩ =
      (chartRealize c (f * g) p x).1 ⟨z, hz⟩ := by
  obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  induction w using Finsupp.induction_linear with
  | zero => rw [Submodule.Quotient.mk_zero, map_zero, map_zero]; rfl
  | add u v hu hv =>
      rw [Submodule.Quotient.mk_add, map_add, map_add, sections_add_val,
        sections_add_val, hu, hv]
  | single t s => rw [chartRealize_mk_single, chartRealize_mk_single]

/-- **Cover-dense naturality within one chart, by localization
uniqueness**: restricting the localized realization from the `f`-locus to
the `f * g`-locus is the localized realization away from `f * g` of the
transported form. -/
theorem localizedRealizeChart_mul_compat (c : GluedChart sX d)
    (f g : Sec (cRingHom sX) ⊤) (p : ℕ) :
    (sectionsResChart p c f g).comp (localizedRealizeChart c f p) =
      (localizedRealizeChart c (f * g) p).comp (crossMulDRSec f g p) := by
  refine IsLocalizedModule.ext (Submonoid.powers f)
    (locMap ℂ (Sec (cRingHom sX) ⊤) f p)
    (fun s => isUnit_algebraMap_end_chart (fun z hz =>
      chartEv_powers_ne_zero
        (left_ne_zero_of_mul (by
          have h5 := nvChart_ne_zero hz
          rwa [chartEv_mul] at h5)) s)) ?_
  refine LinearMap.ext fun x => ?_
  show sectionsResChart p c f g
      (localizedRealizeChart c f p (locMap ℂ (Sec (cRingHom sX) ⊤) f p x)) =
    localizedRealizeChart c (f * g) p
      (crossMulDRSec f g p (locMap ℂ (Sec (cRingHom sX) ⊤) f p x))
  rw [localizedRealizeChart_locMap, crossMulDRSec_locMap,
    localizedRealizeChart_locMap]
  exact Subtype.ext (funext fun y => chartRealize_mul_val c f g p x (y : Fin d → ℂ) y.2)

/-- Value form of the cover-dense naturality within one chart. -/
theorem localizedRealizeChart_mul_val (c : GluedChart sX d)
    (f g : Sec (cRingHom sX) ⊤) (p : ℕ)
    (ξ : DR ℂ (Localization.Away f) p) (y : ↥(nvChart c (f * g))) :
    (localizedRealizeChart c f p ξ).1
        ⟨(y : Fin d → ℂ), nvChart_mul_le_left c f g y.2⟩ =
      (localizedRealizeChart c (f * g) p (crossMulDRSec f g p ξ)).1 y := by
  have h := LinearMap.congr_fun (localizedRealizeChart_mul_compat c f g p) ξ
  exact congrFun (congrArg Subtype.val h) y

end RestrictCompat

/-! ## 9. The scheme boundary at affine `X`: basic opens and their section
rings (through the shipped localization interface of
`HodgePilot.DeRhamSheaf`) -/

section SchemeBoundary

variable {X : Scheme} {sX : X ⟶ Spec (CommRingCat.of ℂ)} {d : ℕ}

/-- The crossing from the section ring of the basic open `D(f)` of an
affine `X` to the abstract localization (`DeRhamSheaf.cToLoc` at the
shipped `IsLocalization` interface). -/
def secToLocAway [IsAffine X] (f : Sec (cRingHom sX) ⊤) :
    Sec (cRingHom sX) (X.basicOpen f) →ₐ[ℂ] Localization.Away f :=
  letI := resAlgebra (cRingHom sX) (X.basicOpen_le f)
  haveI := isScalarTower_res (cRingHom sX) (X.basicOpen_le f)
  haveI : IsLocalization.Away f (Sec (cRingHom sX) (X.basicOpen f)) :=
    isLocalization_away (cRingHom sX) (isAffineOpen_top X) f
  cToLoc ℂ (Sec (cRingHom sX) ⊤) f (Sec (cRingHom sX) (X.basicOpen f))

/-- **The characterizing identity of `secToLocAway`**: on restrictions of
global sections it is the localization algebra map. -/
theorem secToLocAway_res [IsAffine X] (f : Sec (cRingHom sX) ⊤)
    (t : Sec (cRingHom sX) ⊤) :
    secToLocAway f (res (cRingHom sX) (X.basicOpen_le f) t) =
      algebraMap (Sec (cRingHom sX) ⊤) (Localization.Away f) t := by
  letI := resAlgebra (cRingHom sX) (X.basicOpen_le f)
  haveI := isScalarTower_res (cRingHom sX) (X.basicOpen_le f)
  haveI : IsLocalization.Away f (Sec (cRingHom sX) (X.basicOpen f)) :=
    isLocalization_away (cRingHom sX) (isAffineOpen_top X) f
  exact cToLoc_algebraMap ℂ (Sec (cRingHom sX) ⊤) f
    (Sec (cRingHom sX) (X.basicOpen f)) t

/-- The compatibility of `secToLocAway` across `D(fg) ≤ D(f)` (localization
uniqueness at the ring level). -/
theorem secToLocAway_res_mul [IsAffine X] (f g : Sec (cRingHom sX) ⊤) :
    (awayMulHom f g).comp (secToLocAway f) =
      (secToLocAway (f * g)).comp
        (res (cRingHom sX) (basicOpen_mul_le_left (cRingHom sX) f g)) := by
  letI := resAlgebra (cRingHom sX) (X.basicOpen_le f)
  haveI := isScalarTower_res (cRingHom sX) (X.basicOpen_le f)
  haveI : IsLocalization.Away f (Sec (cRingHom sX) (X.basicOpen f)) :=
    isLocalization_away (cRingHom sX) (isAffineOpen_top X) f
  have hR : ((awayMulHom f g).comp (secToLocAway f)).toRingHom =
      ((secToLocAway (f * g)).comp
        (res (cRingHom sX) (basicOpen_mul_le_left (cRingHom sX) f g))).toRingHom := by
    refine IsLocalization.ringHom_ext (Submonoid.powers f) ?_
    refine RingHom.ext fun t => ?_
    show awayMulHom f g (secToLocAway f
        (res (cRingHom sX) (X.basicOpen_le f) t)) =
      secToLocAway (f * g)
        (res (cRingHom sX) (basicOpen_mul_le_left (cRingHom sX) f g)
          (res (cRingHom sX) (X.basicOpen_le f) t))
    rw [secToLocAway_res, awayMulHom_algebraMap,
      res_res (cRingHom sX) (basicOpen_mul_le_left (cRingHom sX) f g)
        (X.basicOpen_le f) t, secToLocAway_res]
  exact AlgHom.coe_ringHom_injective hR

/-- Basic opens of global sections refine every open of an affine `X`. -/
theorem exists_basicOpen_le_of_mem [IsAffine X]
    (sX : X ⟶ Spec (CommRingCat.of ℂ)) {W : X.Opens} {ξ : X}
    (hξ : ξ ∈ W) :
    ∃ f : Sec (cRingHom sX) ⊤, ξ ∈ X.basicOpen f ∧ X.basicOpen f ≤ W := by
  obtain ⟨f, h1, h2⟩ := (isAffineOpen_top X).exists_basicOpen_le
    (⟨ξ, hξ⟩ : W) (by trivial)
  exact ⟨f, h2, h1⟩

/-- The realization stack over a basic open inside `W`, at a glued chart:
restrict the de Rham section to `D(f)`, cross to the abstract localization,
realize on the non-vanishing chart locus. -/
def basicSecChart [IsAffine X] (c : GluedChart sX d) (f : Sec (cRingHom sX) ⊤)
    (p : ℕ) {W : X.Opens} (h : X.basicOpen f ≤ W)
    (x : DR ℂ (Sec (cRingHom sX) W) p) :
    (omegaSheaf d (FormSpace d p)).presheaf.obj (op (nvChart c f)) :=
  localizedRealizeChart c f p (DeRham.map (secToLocAway f) p
    (DeRham.map (res (cRingHom sX) h) p x))

/-- Transport of `basicSecChart` along an equality of the defining
section. -/
theorem basicSecChart_congr [IsAffine X] (c : GluedChart sX d)
    {f₁ f₂ : Sec (cRingHom sX) ⊤} (hf : f₁ = f₂) (p : ℕ) {W : X.Opens}
    (h₁ : X.basicOpen f₁ ≤ W) (h₂ : X.basicOpen f₂ ≤ W)
    (x : DR ℂ (Sec (cRingHom sX) W) p) (z : Fin d → ℂ)
    (hz₁ : z ∈ nvChart c f₁) (hz₂ : z ∈ nvChart c f₂) :
    (basicSecChart c f₁ p h₁ x).1 ⟨z, hz₁⟩ =
      (basicSecChart c f₂ p h₂ x).1 ⟨z, hz₂⟩ := by
  cases hf
  rfl

/-- **The overlap identity within one chart**: the `D(f)`-realization and
the `D(fg)`-realization of the same de Rham section agree at points of the
smaller non-vanishing chart locus. -/
theorem basicSecChart_mul [IsAffine X] (c : GluedChart sX d)
    (f g : Sec (cRingHom sX) ⊤) (p : ℕ) {W : X.Opens}
    (hf : X.basicOpen f ≤ W) (hfg : X.basicOpen (f * g) ≤ W)
    (x : DR ℂ (Sec (cRingHom sX) W) p) (z : Fin d → ℂ)
    (hz : z ∈ nvChart c (f * g)) :
    (basicSecChart c f p hf x).1 ⟨z, nvChart_mul_le_left c f g hz⟩ =
      (basicSecChart c (f * g) p hfg x).1 ⟨z, hz⟩ := by
  have h2 : crossMulDRSec f g p (DeRham.map (secToLocAway f) p
      (DeRham.map (res (cRingHom sX) hf) p x)) =
      DeRham.map (secToLocAway (f * g)) p
        (DeRham.map (res (cRingHom sX) hfg) p x) := by
    calc crossMulDRSec f g p (DeRham.map (secToLocAway f) p
        (DeRham.map (res (cRingHom sX) hf) p x))
        = DeRham.map ((awayMulHom f g).comp (secToLocAway f)) p
            (DeRham.map (res (cRingHom sX) hf) p x) :=
          (LinearMap.congr_fun
            (DeRham.map_comp (secToLocAway f) (awayMulHom f g) p) _).symm
      _ = DeRham.map ((secToLocAway (f * g)).comp
            (res (cRingHom sX) (basicOpen_mul_le_left (cRingHom sX) f g))) p
            (DeRham.map (res (cRingHom sX) hf) p x) := by
          rw [secToLocAway_res_mul]
      _ = DeRham.map (secToLocAway (f * g)) p
            (DeRham.map (res (cRingHom sX)
              (basicOpen_mul_le_left (cRingHom sX) f g)) p
              (DeRham.map (res (cRingHom sX) hf) p x)) :=
          LinearMap.congr_fun (DeRham.map_comp
            (res (cRingHom sX) (basicOpen_mul_le_left (cRingHom sX) f g))
            (secToLocAway (f * g)) p) _
      _ = DeRham.map (secToLocAway (f * g)) p
            (DeRham.map (res (cRingHom sX) hfg) p x) :=
          congrArg (DeRham.map (secToLocAway (f * g)) p)
            (map_res_map_res (cRingHom sX)
              (basicOpen_mul_le_left (cRingHom sX) f g) hf p x)
  have h1 := localizedRealizeChart_mul_val c f g p
    (DeRham.map (secToLocAway f) p (DeRham.map (res (cRingHom sX) hf) p x))
    ⟨z, hz⟩
  rw [h2] at h1
  exact h1

end SchemeBoundary

/-! ## 10. The section realization over arbitrary Zariski opens, per chart
(pointwise assembly; choice-independence by the cover-dense naturality) -/

section SecRealize

variable {X : Scheme} {sX : X ⟶ Spec (CommRingCat.of ℂ)} {d : ℕ}

theorem toSpace_symm_mem {c : GluedChart sX d} {W : X.Opens} {y : Fin d → ℂ}
    (hy : y ∈ imageOpen c ((Opens.map (sPointsToZariski sX)).obj W)) :
    toSpace sX (c.1.symm y) ∈ W :=
  symm_mem_of_mem_imageOpen hy

theorem mem_nvChart_of_basicOpen {c : GluedChart sX d}
    {f : Sec (cRingHom sX) ⊤} {y : Fin d → ℂ} (hyt : y ∈ c.1.target)
    (hf : toSpace sX (c.1.symm y) ∈ X.basicOpen f) : y ∈ nvChart c f :=
  ⟨hyt, (toSpace_mem_basicOpen_iff _ f).mp hf⟩

theorem nvChart_subset_imageOpen (c : GluedChart sX d)
    {f : Sec (cRingHom sX) ⊤} {W : X.Opens} (h2 : X.basicOpen f ≤ W) :
    (nvChart c f : Set (Fin d → ℂ)) ⊆
      (imageOpen c ((Opens.map (sPointsToZariski sX)).obj W) :
        Set (Fin d → ℂ)) := by
  intro w hw
  refine (mem_imageOpen_iff c).mpr ⟨hw.1, ?_⟩
  exact h2 ((toSpace_mem_basicOpen_iff _ f).mpr hw.2)

/-- The pointwise value of the chartwise realization of a de Rham section
over an arbitrary Zariski open, through a chosen basic open at the
point. -/
def secValChart [IsAffine X] (c : GluedChart sX d) (p : ℕ) {W : X.Opens}
    (x : DR ℂ (Sec (cRingHom sX) W) p) (y : Fin d → ℂ)
    (hy : y ∈ imageOpen c ((Opens.map (sPointsToZariski sX)).obj W)) :
    FormSpace d p :=
  (basicSecChart c
      (Classical.choose (exists_basicOpen_le_of_mem sX (toSpace_symm_mem hy))) p
      (Classical.choose_spec (exists_basicOpen_le_of_mem sX (toSpace_symm_mem hy))).2
      x).1
    ⟨y, mem_nvChart_of_basicOpen (mem_target_of_mem_imageOpen hy)
      (Classical.choose_spec (exists_basicOpen_le_of_mem sX (toSpace_symm_mem hy))).1⟩

/-- **Choice-independence of the pointwise value**: `secValChart` agrees
with the `D(f)`-realization for every basic open `D(f) ≤ W` through the
point (localization uniqueness, through the overlap identity at the
product). -/
theorem secValChart_spec [IsAffine X] (c : GluedChart sX d) (p : ℕ)
    {W : X.Opens} (x : DR ℂ (Sec (cRingHom sX) W) p) {y : Fin d → ℂ}
    (hy : y ∈ imageOpen c ((Opens.map (sPointsToZariski sX)).obj W))
    (f : Sec (cRingHom sX) ⊤) (h1 : toSpace sX (c.1.symm y) ∈ X.basicOpen f)
    (h2 : X.basicOpen f ≤ W) :
    secValChart c p x y hy = (basicSecChart c f p h2 x).1
      ⟨y, mem_nvChart_of_basicOpen (mem_target_of_mem_imageOpen hy) h1⟩ := by
  have hgs := Classical.choose_spec (exists_basicOpen_le_of_mem sX
    (toSpace_symm_mem hy))
  have hyt : y ∈ c.1.target := mem_target_of_mem_imageOpen hy
  have hzg : chartEv c
      (Classical.choose (exists_basicOpen_le_of_mem sX (toSpace_symm_mem hy)))
      y ≠ 0 :=
    (toSpace_mem_basicOpen_iff _ _).mp hgs.1
  have hzf : chartEv c f y ≠ 0 :=
    (toSpace_mem_basicOpen_iff _ f).mp h1
  have hzgf : y ∈ nvChart c
      (Classical.choose (exists_basicOpen_le_of_mem sX (toSpace_symm_mem hy))
        * f) :=
    ⟨hyt, by rw [chartEv_mul]; exact mul_ne_zero hzg hzf⟩
  have hzfg : y ∈ nvChart c
      (f * Classical.choose
        (exists_basicOpen_le_of_mem sX (toSpace_symm_mem hy))) :=
    ⟨hyt, by rw [chartEv_mul]; exact mul_ne_zero hzf hzg⟩
  have hgf_le : X.basicOpen
      (Classical.choose (exists_basicOpen_le_of_mem sX (toSpace_symm_mem hy))
        * f) ≤ W :=
    (basicOpen_mul_le_left (cRingHom sX) _ f).trans hgs.2
  have hfg_le : X.basicOpen
      (f * Classical.choose
        (exists_basicOpen_le_of_mem sX (toSpace_symm_mem hy))) ≤ W :=
    (basicOpen_mul_le_left (cRingHom sX) f _).trans h2
  have e1 := basicSecChart_mul c
    (Classical.choose (exists_basicOpen_le_of_mem sX (toSpace_symm_mem hy)))
    f p hgs.2 hgf_le x y hzgf
  have e2 := basicSecChart_mul c f
    (Classical.choose (exists_basicOpen_le_of_mem sX (toSpace_symm_mem hy)))
    p h2 hfg_le x y hzfg
  exact e1.trans ((basicSecChart_congr c
    (mul_comm (Classical.choose
      (exists_basicOpen_le_of_mem sX (toSpace_symm_mem hy))) f) p
    hgf_le hfg_le x y hzgf hzfg).trans e2.symm)

/-- Additivity of the pointwise values. -/
theorem secValChart_add [IsAffine X] (c : GluedChart sX d) (p : ℕ)
    {W : X.Opens} (x x' : DR ℂ (Sec (cRingHom sX) W) p) (y : Fin d → ℂ)
    (hy : y ∈ imageOpen c ((Opens.map (sPointsToZariski sX)).obj W)) :
    secValChart c p (x + x') y hy =
      secValChart c p x y hy + secValChart c p x' y hy := by
  obtain ⟨f, h1, h2⟩ := exists_basicOpen_le_of_mem sX (toSpace_symm_mem hy)
  rw [secValChart_spec c p (x + x') hy f h1 h2,
    secValChart_spec c p x hy f h1 h2, secValChart_spec c p x' hy f h1 h2]
  rw [show basicSecChart c f p h2 (x + x') =
      basicSecChart c f p h2 x + basicSecChart c f p h2 x' from by
    show localizedRealizeChart c f p (DeRham.map (secToLocAway f) p
        (DeRham.map (res (cRingHom sX) h2) p (x + x'))) = _
    rw [map_add, map_add, map_add]
    rfl]
  exact sections_add_val _ _ _

theorem pullbackOpen_mono {V W : X.Opens} (hVW : V ≤ W) :
    (Opens.map (sPointsToZariski sX)).obj V ≤
      (Opens.map (sPointsToZariski sX)).obj W :=
  fun _ hpt => hVW hpt

/-- Naturality of the pointwise values in the open. -/
theorem secValChart_res [IsAffine X] (c : GluedChart sX d) (p : ℕ)
    {V W : X.Opens} (hVW : V ≤ W) (x : DR ℂ (Sec (cRingHom sX) W) p)
    {y : Fin d → ℂ}
    (hyV : y ∈ imageOpen c ((Opens.map (sPointsToZariski sX)).obj V)) :
    secValChart c p (DeRham.map (res (cRingHom sX) hVW) p x) y hyV =
      secValChart c p x y (imageOpen_mono c (pullbackOpen_mono hVW) hyV) := by
  obtain ⟨f, h1, h2⟩ := exists_basicOpen_le_of_mem sX (toSpace_symm_mem hyV)
  rw [secValChart_spec c p (DeRham.map (res (cRingHom sX) hVW) p x) hyV f h1 h2,
    secValChart_spec c p x (imageOpen_mono c (pullbackOpen_mono hVW) hyV) f h1
      (h2.trans hVW)]
  show (localizedRealizeChart c f p (DeRham.map (secToLocAway f) p
      (DeRham.map (res (cRingHom sX) h2) p
        (DeRham.map (res (cRingHom sX) hVW) p x)))).1 _ =
    (localizedRealizeChart c f p (DeRham.map (secToLocAway f) p
      (DeRham.map (res (cRingHom sX) (h2.trans hVW)) p x))).1 _
  rw [map_res_map_res]

/-- Module-level decidability of image-open membership for the
extension-by-zero (one uniform classical instance). -/
noncomputable instance instDecidableMemImageOpen (c : GluedChart sX d)
    (V : Opens (TopCat.of (SPoints sX))) (y : Fin d → ℂ) :
    Decidable (y ∈ imageOpen c V) :=
  Classical.dec _

/-- The extension-by-zero of the pointwise realization values. -/
noncomputable def secValExtChart [IsAffine X] (c : GluedChart sX d) (p : ℕ)
    {W : X.Opens} (x : DR ℂ (Sec (cRingHom sX) W) p) :
    (Fin d → ℂ) → FormSpace d p :=
  fun y =>
    if hy : y ∈ imageOpen c ((Opens.map (sPointsToZariski sX)).obj W) then
      secValChart c p x y hy else 0

/-- On the non-vanishing chart locus of a basic open inside `W`, the
extended value function is the extended `D(f)`-realization. -/
theorem secValExtChart_eq_on [IsAffine X] (c : GluedChart sX d) (p : ℕ)
    {W : X.Opens} (x : DR ℂ (Sec (cRingHom sX) W) p)
    {f : Sec (cRingHom sX) ⊤} (h2 : X.basicOpen f ≤ W) :
    ∀ w ∈ nvChart c f, secValExtChart c p x w =
      sectionExtendV (basicSecChart c f p h2 x) w := by
  intro w hw
  have hwi : w ∈ imageOpen c ((Opens.map (sPointsToZariski sX)).obj W) :=
    nvChart_subset_imageOpen c h2 hw
  have h1w : toSpace sX (c.1.symm w) ∈ X.basicOpen f :=
    (toSpace_mem_basicOpen_iff _ f).mpr (nvChart_ne_zero hw)
  show (if hz : w ∈ imageOpen c ((Opens.map (sPointsToZariski sX)).obj W) then
      secValChart c p x w hz else 0) = _
  rw [dif_pos hwi, secValChart_spec c p x hwi f h1w h2,
    sectionExtendV_apply_of_mem (basicSecChart c f p h2 x) hw]

/-- The extended value function is analytic on the chart image of the
preimage of `W`. -/
theorem analyticOnNhd_secValExtChart [IsAffine X] (c : GluedChart sX d)
    (p : ℕ) {W : X.Opens} (x : DR ℂ (Sec (cRingHom sX) W) p) :
    AnalyticOnNhd ℂ (secValExtChart c p x)
      ((imageOpen c ((Opens.map (sPointsToZariski sX)).obj W) :
        Opens (TopCat.of (Fin d → ℂ))) : Set (Fin d → ℂ)) := by
  intro y₀ hy₀
  obtain ⟨f, h1, h2⟩ := exists_basicOpen_le_of_mem sX (toSpace_symm_mem hy₀)
  have hy₀f : y₀ ∈ nvChart c f :=
    mem_nvChart_of_basicOpen (mem_target_of_mem_imageOpen hy₀) h1
  refine (analyticOnNhd_sectionExtendV (basicSecChart c f p h2 x) y₀
    hy₀f).congr ?_
  refine Filter.eventuallyEq_of_mem ((nvChart c f).isOpen.mem_nhds hy₀f)
    (fun w hw => ?_)
  exact (secValExtChart_eq_on c p x h2 w hw).symm

/-- **The per-chart section realization**: the de Rham section of `X` over
an arbitrary Zariski open `W`, realized as a holomorphic `p`-form section
over the chart image of the preimage of `W`. -/
noncomputable def secRealizeChart [IsAffine X] (c : GluedChart sX d) (p : ℕ)
    (W : X.Opens) (x : DR ℂ (Sec (cRingHom sX) W) p) :
    (omegaSheaf d (FormSpace d p)).presheaf.obj
      (op (imageOpen c ((Opens.map (sPointsToZariski sX)).obj W))) :=
  sectionOfAnalyticOnNhdV (analyticOnNhd_secValExtChart c p x)

theorem secRealizeChart_val [IsAffine X] (c : GluedChart sX d) (p : ℕ)
    (W : X.Opens) (x : DR ℂ (Sec (cRingHom sX) W) p)
    (y : ↥(imageOpen c ((Opens.map (sPointsToZariski sX)).obj W))) :
    (secRealizeChart c p W x).1 y = secValChart c p x (y : Fin d → ℂ) y.2 := by
  show (if hz : (y : Fin d → ℂ) ∈
      imageOpen c ((Opens.map (sPointsToZariski sX)).obj W) then
      secValChart c p x (y : Fin d → ℂ) hz else 0) = _
  rw [dif_pos]

/-- **The d-square of the per-chart section realization** (from the
localized d-intertwine, chosen-basic-open-locally). -/
theorem secRealizeChart_d [IsAffine X] (c : GluedChart sX d) (p : ℕ)
    (W : X.Opens) (x : DR ℂ (Sec (cRingHom sX) W) p) :
    dSection (secRealizeChart c p W x) =
      secRealizeChart c (p + 1) W (DeRham.d ℂ (Sec (cRingHom sX) W) p x) := by
  refine Subtype.ext (funext fun ypt => ?_)
  obtain ⟨z, hz⟩ := ypt
  obtain ⟨f, h1, h2⟩ := exists_basicOpen_le_of_mem sX
    (toSpace_symm_mem
      (show z ∈ imageOpen c ((Opens.map (sPointsToZariski sX)).obj W) from hz))
  have hzf : z ∈ nvChart c f :=
    mem_nvChart_of_basicOpen (mem_target_of_mem_imageOpen hz) h1
  have hsub := nvChart_subset_imageOpen c (f := f) (W := W) h2
  -- the two junk-extensions agree near `z`
  have hev : sectionExtendV (secRealizeChart c p W x) =ᶠ[nhds z]
      sectionExtendV (basicSecChart c f p h2 x) := by
    refine Filter.eventuallyEq_of_mem ((nvChart c f).isOpen.mem_nhds hzf)
      (fun w hw => ?_)
    rw [sectionExtendV_apply_of_mem (secRealizeChart c p W x) (hsub hw),
      sectionExtendV_apply_of_mem (basicSecChart c f p h2 x) hw,
      secRealizeChart_val]
    have h1w : toSpace sX (c.1.symm w) ∈ X.basicOpen f :=
      (toSpace_mem_basicOpen_iff _ f).mpr (nvChart_ne_zero hw)
    exact secValChart_spec c p x (hsub hw) f h1w h2
  -- the d-intertwine at the chosen basic open
  have hds : dSection (basicSecChart c f p h2 x) =
      basicSecChart c f (p + 1) h2 (DeRham.d ℂ (Sec (cRingHom sX) W) p x) := by
    show dSection (localizedRealizeChart c f p (DeRham.map (secToLocAway f) p
      (DeRham.map (res (cRingHom sX) h2) p x))) = _
    rw [dSection_localizedRealizeChart]
    have e1 : DeRham.d ℂ (Localization.Away f) p
        (DeRham.map (secToLocAway f) p
          (DeRham.map (res (cRingHom sX) h2) p x)) =
        DeRham.map (secToLocAway f) (p + 1)
          (DeRham.d ℂ (Sec (cRingHom sX) (X.basicOpen f)) p
            (DeRham.map (res (cRingHom sX) h2) p x)) :=
      LinearMap.congr_fun (d_comp_map (secToLocAway f) p) _
    have e2 : DeRham.d ℂ (Sec (cRingHom sX) (X.basicOpen f)) p
        (DeRham.map (res (cRingHom sX) h2) p x) =
        DeRham.map (res (cRingHom sX) h2) (p + 1)
          (DeRham.d ℂ (Sec (cRingHom sX) W) p x) :=
      LinearMap.congr_fun (d_comp_map (res (cRingHom sX) h2) p) x
    rw [e1, e2]
    rfl
  -- assemble the two value computations
  show extDeriv (sectionExtendV (secRealizeChart c p W x)) z = _
  rw [hev.extDeriv_eq]
  have hL : extDeriv (sectionExtendV (basicSecChart c f p h2 x)) z =
      (basicSecChart c f (p + 1) h2
        (DeRham.d ℂ (Sec (cRingHom sX) W) p x)).1 ⟨z, hzf⟩ := by
    calc extDeriv (sectionExtendV (basicSecChart c f p h2 x)) z
        = (dSection (basicSecChart c f p h2 x)).1 ⟨z, hzf⟩ := rfl
      _ = (basicSecChart c f (p + 1) h2
            (DeRham.d ℂ (Sec (cRingHom sX) W) p x)).1 ⟨z, hzf⟩ := by rw [hds]
  rw [hL, secRealizeChart_val]
  have h1z : toSpace sX (c.1.symm z) ∈ X.basicOpen f :=
    (toSpace_mem_basicOpen_iff _ f).mpr (nvChart_ne_zero hzf)
  exact (secValChart_spec c (p + 1) (DeRham.d ℂ (Sec (cRingHom sX) W) p x)
    hz f h1z h2).symm

end SecRealize

/-! ## 11. Cross-chart compatibility: the realized family is compatible

The transformation law of differential forms for the chartwise
realizations: the chain rule and the transition identity of the chart
evaluations give it on global forms; clearing denominators extends it to
the localized realizations; choice-independence assembles it for the
pointwise values. -/

section CrossChart

variable {X : Scheme} {sX : X ⟶ Spec (CommRingCat.of ℂ)} {d : ℕ}

/-- **The chain rule for chart gradients across a transition.** -/
theorem chartGrad_transition (c₁ c₂ : GluedChart sX d)
    (b : Sec (cRingHom sX) ⊤) {y : Fin d → ℂ} (hyt : y ∈ c₂.1.target)
    (hsrc : c₂.1.symm y ∈ c₁.1.source) :
    chartGrad c₂ b y =
      (chartGrad c₁ b ((⇑c₁.1 ∘ ⇑c₂.1.symm) y)).comp
        (fderiv ℂ (⇑c₁.1 ∘ ⇑c₂.1.symm) y) := by
  have hev : chartEv c₂ b =ᶠ[nhds y]
      (chartEv c₁ b) ∘ (⇑c₁.1 ∘ ⇑c₂.1.symm) :=
    Filter.eventuallyEq_of_mem
      ((c₂.1.isOpen_inter_preimage_symm c₁.1.open_source).mem_nhds ⟨hyt, hsrc⟩)
      (fun z hz => chartEv_transition c₁ c₂ b hz.2)
  show fderiv ℂ (chartEv c₂ b) y = _
  rw [hev.fderiv_eq]
  exact fderiv_comp y
    (analyticAt_chartEv c₁ b (c₁.1.map_source hsrc)).differentiableAt
    (analyticAt_transFun c₁ c₂ hyt hsrc).differentiableAt

theorem transition_mem_nvChart {c₁ c₂ : GluedChart sX d}
    {f : Sec (cRingHom sX) ⊤} {y : Fin d → ℂ} (hy : y ∈ nvChart c₂ f)
    (hsrc : c₂.1.symm y ∈ c₁.1.source) :
    (⇑c₁.1 ∘ ⇑c₂.1.symm) y ∈ nvChart c₁ f := by
  refine ⟨c₁.1.map_source hsrc, ?_⟩
  rw [← chartEv_transition c₁ c₂ f hsrc]
  exact nvChart_ne_zero hy

/-- **The transformation law on generators.** -/
theorem chartAlgForm_transition {p : ℕ} (c₁ c₂ : GluedChart sX d)
    (s : Sec (cRingHom sX) ⊤) (t : Fin p → Sec (cRingHom sX) ⊤)
    {y : Fin d → ℂ} (hyt : y ∈ c₂.1.target)
    (hsrc : c₂.1.symm y ∈ c₁.1.source) :
    chartAlgForm c₂ s t y =
      (chartAlgForm c₁ s t ((⇑c₁.1 ∘ ⇑c₂.1.symm) y)).compContinuousLinearMap
        (fderiv ℂ (⇑c₁.1 ∘ ⇑c₂.1.symm) y) := by
  rw [chartAlgForm_apply, chartAlgForm_apply, smul_compContinuousLinearMap,
    formOfTuple_compContinuousLinearMap, chartEv_transition c₁ c₂ s hsrc]
  congr 1
  refine congrArg formOfTuple (funext fun j => ?_)
  exact chartGrad_transition c₁ c₂ (t j) hyt hsrc

/-- **The transformation law for the chart realization of global forms.** -/
theorem chartRealize_transition (c₁ c₂ : GluedChart sX d)
    (f : Sec (cRingHom sX) ⊤) (p : ℕ) (x : DR ℂ (Sec (cRingHom sX) ⊤) p)
    {y : Fin d → ℂ} (hy : y ∈ nvChart c₂ f)
    (hsrc : c₂.1.symm y ∈ c₁.1.source) :
    (chartRealize c₂ f p x).1 ⟨y, hy⟩ =
      ((chartRealize c₁ f p x).1
          ⟨(⇑c₁.1 ∘ ⇑c₂.1.symm) y,
            transition_mem_nvChart hy hsrc⟩).compContinuousLinearMap
        (fderiv ℂ (⇑c₁.1 ∘ ⇑c₂.1.symm) y) := by
  obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  induction w using Finsupp.induction_linear with
  | zero =>
      rw [Submodule.Quotient.mk_zero, map_zero, map_zero]
      rw [show ((0 : (omegaSheaf d (FormSpace d p)).presheaf.obj
          (op (nvChart c₂ f))).1 ⟨y, hy⟩) = 0 from rfl,
        show ((0 : (omegaSheaf d (FormSpace d p)).presheaf.obj
          (op (nvChart c₁ f))).1 ⟨(⇑c₁.1 ∘ ⇑c₂.1.symm) y,
            transition_mem_nvChart hy hsrc⟩) = 0 from rfl,
        zero_compContinuousLinearMap]
  | add u v hu hv =>
      rw [Submodule.Quotient.mk_add, map_add, map_add, sections_add_val,
        sections_add_val, hu, hv, add_compContinuousLinearMap]
  | single t s =>
      rw [chartRealize_mk_single, chartRealize_mk_single]
      exact chartAlgForm_transition c₁ c₂ s t (nvChart_target hy) hsrc

/-- **The transformation law for the localized realization** (by clearing
denominators onto the global case). -/
theorem localizedRealizeChart_transition (c₁ c₂ : GluedChart sX d)
    (f : Sec (cRingHom sX) ⊤) (p : ℕ) (ξ : DR ℂ (Localization.Away f) p)
    {y : Fin d → ℂ} (hy : y ∈ nvChart c₂ f)
    (hsrc : c₂.1.symm y ∈ c₁.1.source) :
    (localizedRealizeChart c₂ f p ξ).1 ⟨y, hy⟩ =
      ((localizedRealizeChart c₁ f p ξ).1
          ⟨(⇑c₁.1 ∘ ⇑c₂.1.symm) y,
            transition_mem_nvChart hy hsrc⟩).compContinuousLinearMap
        (fderiv ℂ (⇑c₁.1 ∘ ⇑c₂.1.symm) y) := by
  obtain ⟨⟨x, s⟩, hs⟩ := locMap_surj ℂ (Sec (cRingHom sX) ⊤) f p ξ
  rw [Submonoid.smul_def] at hs
  have hsy : chartEv c₂ (s : Sec (cRingHom sX) ⊤) y ≠ 0 :=
    chartEv_powers_ne_zero (nvChart_ne_zero hy) s
  have e2 := localizedRealizeChart_val_smul_locMap c₂ f p hs
    (⟨y, hy⟩ : ↥(nvChart c₂ f))
  have e1 := localizedRealizeChart_val_smul_locMap c₁ f p hs
    (⟨(⇑c₁.1 ∘ ⇑c₂.1.symm) y, transition_mem_nvChart hy hsrc⟩ :
      ↥(nvChart c₁ f))
  have e1' := congrArg
    (fun φ : FormSpace d p =>
      φ.compContinuousLinearMap (fderiv ℂ (⇑c₁.1 ∘ ⇑c₂.1.symm) y)) e1
  simp only at e1'
  rw [smul_compContinuousLinearMap,
    ← chartRealize_transition c₁ c₂ f p x hy hsrc,
    ← chartEv_transition c₁ c₂ (s : Sec (cRingHom sX) ⊤) hsrc, ← e2] at e1'
  exact (ComparisonLocalize.smul_cancel_of_ne_zero hsy e1').symm

/-- **The transformation law for the basic-open realizations** (the
localized algebraic form is chart-independent). -/
theorem basicSecChart_transition [IsAffine X] (c₁ c₂ : GluedChart sX d)
    (f : Sec (cRingHom sX) ⊤) (p : ℕ) {W : X.Opens}
    (h : X.basicOpen f ≤ W) (x : DR ℂ (Sec (cRingHom sX) W) p)
    {y : Fin d → ℂ} (hy : y ∈ nvChart c₂ f)
    (hsrc : c₂.1.symm y ∈ c₁.1.source) :
    (basicSecChart c₂ f p h x).1 ⟨y, hy⟩ =
      ((basicSecChart c₁ f p h x).1
          ⟨(⇑c₁.1 ∘ ⇑c₂.1.symm) y,
            transition_mem_nvChart hy hsrc⟩).compContinuousLinearMap
        (fderiv ℂ (⇑c₁.1 ∘ ⇑c₂.1.symm) y) :=
  localizedRealizeChart_transition c₁ c₂ f p _ hy hsrc

/-- **The chartwise realizations of one algebraic de Rham section form a
compatible family** in the sense of
`HodgePilot.AnalyticFormsCharts.IsCompat` — the transformation law of
differential forms across every pair of glued charts. -/
theorem isCompat_secRealizeChart [IsAffine X] (p : ℕ) {W : X.Opens}
    (x : DR ℂ (Sec (cRingHom sX) W) p) :
    IsCompat p ((Opens.map (sPointsToZariski sX)).obj W)
      (fun c : GluedChart sX d => secRealizeChart c p W x) := by
  intro c₁ c₂ y hy hsrc
  have hyi : (⇑c₁.1 ∘ ⇑c₂.1.symm) y ∈
      imageOpen c₁ ((Opens.map (sPointsToZariski sX)).obj W) :=
    transition_mem_imageOpen hy hsrc
  rw [sectionExtendV_apply_of_mem _ hy, sectionExtendV_apply_of_mem _ hyi,
    secRealizeChart_val, secRealizeChart_val]
  obtain ⟨f, h1, h2⟩ := exists_basicOpen_le_of_mem sX (toSpace_symm_mem hy)
  have hy₂ : y ∈ nvChart c₂ f :=
    mem_nvChart_of_basicOpen (mem_target_of_mem_imageOpen hy) h1
  have hread : c₁.1.symm ((⇑c₁.1 ∘ ⇑c₂.1.symm) y) = c₂.1.symm y :=
    c₁.1.left_inv hsrc
  have h1' : toSpace sX (c₁.1.symm ((⇑c₁.1 ∘ ⇑c₂.1.symm) y)) ∈
      X.basicOpen f := by
    rw [hread]
    exact h1
  rw [secValChart_spec c₂ p x hy f h1 h2,
    secValChart_spec c₁ p x hyi f h1' h2]
  exact basicSecChart_transition c₁ c₂ f p h2 x hy₂ hsrc

end CrossChart

/-! ## 12. The comparison chain map on the de Rham sheaf complex
(deliverable F2) -/

section ChainMap

variable {X : Scheme} (sX : X ⟶ Spec (CommRingCat.of ℂ)) (d : ℕ) [IsAffine X]

/-- The pushforward along the comparison map is additive (the generic
instance `Junction.instAdditivePushforwardAb`, re-keyed at this `π` — the
generic instance is synthesis-opaque here, GG-G1 species). -/
noncomputable instance instAdditivePushforwardSPoints :
    (pushforwardAb (sPointsToZariski sX)).Additive :=
  Junction.instAdditivePushforwardAb (sPointsToZariski sX)

/-- **The presheaf-level comparison on all Zariski opens**: from the de
Rham presheaf of the scheme (as abelian groups) to the inverse image of the
chartwise-forms presheaf — over each open `W`, the compatible family of
per-chart section realizations.  A constructed morphism of presheaves; no
claim is made that it is an isomorphism. -/
noncomputable def comparisonPresheafCharts (p : ℕ) :
    (presheafOpens (cRingHom sX) p ⋙
        forget₂ (ModuleCat.{0} ℂ) AddCommGrpCat.{0}) ⟶
      (Opens.map (sPointsToZariski sX)).op ⋙ formPresheafChartsAb sX d p where
  app U := AddCommGrpCat.ofHom (AddMonoidHom.mk'
    (fun x => ⟨fun c : GluedChart sX d => secRealizeChart c p (unop U) x,
      isCompat_secRealizeChart p x⟩)
    (fun x x' => by
      refine Subtype.ext (funext fun c => ?_)
      show secRealizeChart c p (unop U) (x + x') =
        secRealizeChart c p (unop U) x + secRealizeChart c p (unop U) x'
      refine Subtype.ext (funext fun y => ?_)
      rw [sections_add_val, secRealizeChart_val, secRealizeChart_val,
        secRealizeChart_val]
      exact secValChart_add c p x x' (y : Fin d → ℂ) y.2))
  naturality U V i := by
    ext x
    refine Subtype.ext (funext fun c => ?_)
    refine Subtype.ext (funext fun y => ?_)
    have hmem : (y : Fin d → ℂ) ∈
        imageOpen c ((Opens.map (sPointsToZariski sX)).obj (unop U)) :=
      imageOpen_mono c (pullbackOpen_mono i.unop.le) y.2
    show (secRealizeChart c p (unop V)
        (DeRham.map (res (cRingHom sX) i.unop.le) p x)).1 y =
      (secRealizeChart c p (unop U) x).1 ⟨(y : Fin d → ℂ), hmem⟩
    rw [secRealizeChart_val, secRealizeChart_val, secValChart_res]

/-- The site-level comparison: the de Rham sheaf on the small affine
Zariski site into the site restriction of the pushforward of the chartwise
forms sheaf. -/
noncomputable def comparisonSiteCharts (p : ℕ) :
    deRhamSheafAb (cRingHom sX) p ⟶
      (Scheme.AffineZariskiSite.sheafEquiv (X := X)
          (A := AddCommGrpCat.{0})).inverse.obj
        ((pushforwardAb (sPointsToZariski sX)).obj (formSheafChartsAb sX d p)) :=
  ⟨Functor.whiskerLeft (Scheme.AffineZariskiSite.toOpensFunctor X).op
    (comparisonPresheafCharts sX d p)⟩

/-- The d-square of the presheaf-level comparison (from
`secRealizeChart_d`). -/
theorem comparisonPresheafCharts_square (p : ℕ) :
    Functor.whiskerRight (dOpens (cRingHom sX) p)
        (forget₂ (ModuleCat.{0} ℂ) AddCommGrpCat.{0}) ≫
        comparisonPresheafCharts sX d (p + 1) =
      comparisonPresheafCharts sX d p ≫
        Functor.whiskerLeft (Opens.map (sPointsToZariski sX)).op
          (dPresheafChartsAb sX d p) := by
  ext U x
  refine Subtype.ext (funext fun c => ?_)
  show secRealizeChart c (p + 1) (unop U)
      (DeRham.d ℂ (Sec (cRingHom sX) (unop U)) p x) =
    dSection (secRealizeChart c p (unop U) x)
  exact (secRealizeChart_d c p (unop U) x).symm

/-- The d-square of the site-level comparison. -/
theorem comparisonSiteCharts_square (p : ℕ) :
    dSheafAb (cRingHom sX) p ≫ comparisonSiteCharts sX d (p + 1) =
      comparisonSiteCharts sX d p ≫
        (Scheme.AffineZariskiSite.sheafEquiv (X := X)
            (A := AddCommGrpCat.{0})).inverse.map
          ((pushforwardAb (sPointsToZariski sX)).map (dSheafFormsCharts sX d p)) := by
  apply Sheaf.hom_ext
  have h := congrArg
    (Functor.whiskerLeft (Scheme.AffineZariskiSite.toOpensFunctor X).op)
    (comparisonPresheafCharts_square sX d p)
  rw [Functor.whiskerLeft_comp, Functor.whiskerLeft_comp] at h
  exact h

/-- The sheaf-level comparison on the space side, by the dense-subsite
adjunction: from the transported de Rham sheaf to the pushforward of the
chartwise forms sheaf.  A constructed morphism of sheaves; no claim is made
that it is an isomorphism. -/
noncomputable def comparisonSheafCharts (p : ℕ) :
    (Scheme.AffineZariskiSite.sheafEquiv (X := X)
        (A := AddCommGrpCat.{0})).functor.obj (deRhamSheafAb (cRingHom sX) p) ⟶
      (pushforwardAb (sPointsToZariski sX)).obj (formSheafChartsAb sX d p) :=
  ((Scheme.AffineZariskiSite.sheafEquiv (X := X)
      (A := AddCommGrpCat.{0})).toAdjunction.homEquiv _ _).symm
    (comparisonSiteCharts sX d p)

/-- **The comparison chain map on the algebraic de Rham sheaf complex**
(ℕ-indexed): from the space-side de Rham sheaf complex of `X` to the
pushforward of the chartwise analytic de Rham complex along the comparison
map `π`.  A constructed morphism of complexes; **no claim is made that it
is (or induces) an isomorphism or a quasi-isomorphism.** -/
noncomputable def chartsChainMapN :
    deRhamSheafComplexSpaceN (cRingHom sX) ⟶
      ((pushforwardAb (sPointsToZariski sX)).mapHomologicalComplex
        (ComplexShape.up ℕ)).obj (analyticDeRhamComplexChartsN sX d) where
  f p := comparisonSheafCharts sX d p
  comm' p q hpq := by
    obtain rfl : p + 1 = q := hpq
    have hsrc : (deRhamSheafComplexSpaceN (cRingHom sX)).d p (p + 1) =
        (Scheme.AffineZariskiSite.sheafEquiv (X := X)
          (A := AddCommGrpCat.{0})).functor.map (dSheafAb (cRingHom sX) p) := by
      show (Scheme.AffineZariskiSite.sheafEquiv (X := X)
          (A := AddCommGrpCat.{0})).functor.map
          ((deRhamSheafComplexN (cRingHom sX)).d p (p + 1)) = _
      rw [deRhamSheafComplexN_d]
      rfl
    have htgt : ((((pushforwardAb (sPointsToZariski sX)).mapHomologicalComplex
          (ComplexShape.up ℕ)).obj (analyticDeRhamComplexChartsN sX d)).d p
          (p + 1)) =
        (pushforwardAb (sPointsToZariski sX)).map (dSheafFormsCharts sX d p) := by
      show (pushforwardAb (sPointsToZariski sX)).map
          ((analyticDeRhamComplexChartsN sX d).d p (p + 1)) = _
      rw [analyticDeRhamComplexChartsN_d]
      rfl
    have h1 := (Adjunction.homEquiv_naturality_left_symm
      (adj := (Scheme.AffineZariskiSite.sheafEquiv (X := X)
        (A := AddCommGrpCat.{0})).toAdjunction)
      (dSheafAb (cRingHom sX) p) (comparisonSiteCharts sX d (p + 1))).symm
    have h2 := congrArg
      ((Scheme.AffineZariskiSite.sheafEquiv (X := X)
        (A := AddCommGrpCat.{0})).toAdjunction.homEquiv _ _).symm
      (comparisonSiteCharts_square sX d p)
    have h3 := Adjunction.homEquiv_naturality_right_symm
      (adj := (Scheme.AffineZariskiSite.sheafEquiv (X := X)
        (A := AddCommGrpCat.{0})).toAdjunction)
      (comparisonSiteCharts sX d p)
      ((pushforwardAb (sPointsToZariski sX)).map (dSheafFormsCharts sX d p))
    rw [hsrc, htgt]
    exact (h1.trans (h2.trans h3)).symm

/-- **The forms input at affine scope** (deliverable F2, the exact `u`-slot
of `Junction.deRhamJunction`): the ℤ-reindexed comparison chain map on the
de Rham sheaf complex, in the pushforward form the junction template
consumes.  A constructed morphism of complexes; no claim is made that it is
an isomorphism or a quasi-isomorphism. -/
noncomputable def formsInputCharts :
    Hyper.reindexZ (deRhamSheafComplexSpaceN (cRingHom sX)) ⟶
      ((pushforwardAb (sPointsToZariski sX)).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj (analyticDeRhamComplexChartsZ sX d) :=
  Hyper.reindexZMap (chartsChainMapN sX d) ≫
    reindexZCompatHom (pushforwardAb (sPointsToZariski sX))
      (analyticDeRhamComplexChartsN sX d)

end ChainMap

/-! ## 13. The junction at affine scope (deliverable F3) -/

section JunctionAffine

variable {X : Scheme} (sX : X ⟶ Spec (CommRingCat.of ℂ)) (d : ℕ) [IsAffine X]

/-- **The de Rham junction at affine scope, on the chartwise analytic
target** (deliverable F3): `Junction.deRhamJunction` instantiated at the
constructed forms input `formsInputCharts` — the transport
`ℍ^n_dR-space(X) →+ ℍ^n(X_an, Ω^•_an-charts)`
from the space-side algebraic de Rham hypercohomology of `X` to the
hypercohomology of the chartwise analytic de Rham complex on the analytic
point-space.  The forms input that `HodgePilot.Junction.deRhamJunction`
carries as a hypothesis is here **constructed**, at affine scope.  A
constructed additive map; **no claim is made that it is an isomorphism**,
and no comparison theorem is stated or implied. -/
noncomputable def junctionCharts (n : ℤ) :
    DeRhamSheaf.hyperHdRSpace (cRingHom sX) n →+
      spaceHyperH (TopCat.of (SPoints sX)) (zConstSheaf _)
        (analyticDeRhamComplexChartsZ sX d) n :=
  deRhamJunction (cRingHom sX) (sPointsToZariski sX)
    (analyticDeRhamComplexChartsZ sX d) (formsInputCharts sX d) n

/-- The junction at affine scope, from **the site-level de Rham
hypercohomology** (THE de Rham cohomology of this development,
`DeRhamSheaf.hyperHdR`): the composite of `junctionCharts` with the
site-to-space agreement equivalence of `HodgePilot.DeRhamSpaceAgree`
(P3, retired there).  A constructed additive map; **no claim is made that
it is an isomorphism**, and no comparison theorem is stated or implied. -/
noncomputable def junctionChartsFromSite (n : ℤ) :
    DeRhamSheaf.hyperHdR (cRingHom sX) n →+
      spaceHyperH (TopCat.of (SPoints sX)) (zConstSheaf _)
        (analyticDeRhamComplexChartsZ sX d) n :=
  (junctionCharts sX d n).comp
    (DeRhamSpaceAgree.hyperHdRSpaceEquiv (cRingHom sX) n).toAddMonoidHom

end JunctionAffine

/-! ## 14. The flag: the Hodge-class predicate at smooth-affine scope
(deliverable F4) -/

section Flag

variable {X : Scheme} (sX : X ⟶ Spec (CommRingCat.of ℂ)) (d : ℕ)

/-- **The Hodge-class predicate at smooth-affine scope** — rung 2 of the
statement-assembly ladder: for an affine ℂ-scheme `X` whose structure
morphism is smooth of relative dimension `d`, a rational class
`c : H^{2p}(X_an, ℚ)` (sheaf-Betti carrier on the analytic point-space)
satisfies `IsHodgeClassAffine sX d p c` iff its image under the Betti-side
leg `HodgePredicate.uLegSpace` — taken at the **constructed** analytic-side
complex `K := AnalyticFormsCharts.analyticDeRhamComplexChartsZ` and the
**constructed** augmentation `e := AnalyticFormsCharts.augmentSingleCharts`,
consumed as a **plain chain map** — lies in the image, under the junction
at the **constructed** forms input (`junctionCharts`, on
`formsInputCharts`), of the space-side naive (brutal-truncation) filtration
`HodgePredicate.dRSpaceFiltrationC` cut at `(p : ℤ)`, in cohomological
degree `((2 * p : ℕ) : ℤ)`.

This is the shape of `HodgePredicate.IsHodgeClassOfInputsProper`'s
membership with the affine hypotheses in place of the proper ones and with
**every input slot constructed**: `T := X_an`, `π := sPointsToZariski`,
`K`, `e`, `u` all built.  Under the smoothness hypothesis the glued charts
cover the analytic point-space
(`AnalyticFormsCharts.exists_gluedChart_mem_source`), which is what the
chartwise carrier of `K` sees; the hypothesis is carried by the definition
and used by nothing in its body.

This definition is **not** the classical Hodge condition as stated: its
relation to the classical rational-`F^p` condition on weight-`2p`
classes — the *filtration form*, which on algebraic de Rham cohomology
is the brutal-truncation image by definition (Grothendieck 1966; Deligne
LNM 900 §1) — is exactly as strong as the named unproved `Prop`s P1 and
P2 of `HodgePilot.HodgePredicate` (P3 is proved in
`HodgePilot.DeRhamSpaceAgree` and not used here) plus the canonicity of
the constructed inputs, and no stronger; its further reading as the
Clay-text `(p,p)`-*decomposition* condition is additionally exactly as
strong as P6 and P7, and no stronger.  In particular **no claim is
made *in this file* that `e` is a quasi-isomorphism (the model-space
resolution is the statement of `HodgePilot.PolydiscResolution`, on `ℂⁿ`;
the chartwise certification at this scope is
`HodgePilot.ChartsResolution.quasiIso_augmentSingleCharts`, committed and
consumed by the sibling `HodgePilot.HodgeFlagCertified`, not here), and
**no claim is made that any of the maps involved is an isomorphism**.
Nothing here makes the Hodge conjecture statable.

**Legacy v1 (untwisted)** — per the 2026-07-15 Tate-twist rebase (outside
review #8), the official-convention family lives in
`HodgePilot.TwistedPredicate` (certified affine twin:
`IsHodgeClassAffineCertifiedTwisted`); this untwisted spelling is kept
verbatim as the historical variant. -/
def IsHodgeClassAffine [IsAffine X] [SmoothOfRelativeDimension d sX] (p : ℕ)
    (c : bettiQ (TopCat.of (SPoints sX)) (2 * p)) : Prop :=
  uLegSpace (TopCat.of (SPoints sX)) (analyticDeRhamComplexChartsZ sX d)
      (augmentSingleCharts sX d) (2 * p) c ∈
    (dRSpaceFiltrationC sX (p : ℤ) ((2 * p : ℕ) : ℤ)).map
      (junctionCharts sX d ((2 * p : ℕ) : ℤ))

/-- Definitional receipt: `IsHodgeClassAffine` is literally the stated
membership — the `uLegSpace`-image of `c` lies in the image of the naive
filtration under the junction on the constructed forms input. -/
theorem isHodgeClassAffine_def [IsAffine X] [SmoothOfRelativeDimension d sX]
    (p : ℕ) (c : bettiQ (TopCat.of (SPoints sX)) (2 * p)) :
    IsHodgeClassAffine sX d p c ↔
      uLegSpace (TopCat.of (SPoints sX)) (analyticDeRhamComplexChartsZ sX d)
          (augmentSingleCharts sX d) (2 * p) c ∈
        (dRSpaceFiltrationC sX (p : ℤ) ((2 * p : ℕ) : ℤ)).map
          (junctionCharts sX d ((2 * p : ℕ) : ℤ)) :=
  Iff.rfl

/-- **The conjecture shape at smooth-affine scope, over a cycle-class
input** — *this definition is parameterized over the cycle-class input
`cyc` and is NOT the Hodge conjecture; no instantiation of it is claimed
to exist.*

Given a *cycle-class input* `cyc : CH^p(X) →+ H^{2p}(X_an, ℚ)` (a free
parameter, deliberately never an existence-`Prop`, and **not**
`HodgePilot.Scheme.cycleClass` — see `HodgePilot.HodgePredicate`), the
shape asserts that every class accepted by `IsHodgeClassAffine` is, after
clearing denominators, in the image of `cyc`: the **denominator-cleared
ℚ-span** form `∃ m ≠ 0, ∃ z, m • c = cyc z`.  The span clause must never
be "simplified" to `∃ z, c = cyc z` — on these additive-only carriers that
would render the *integral* analogue of the classical statement, which is
classically false (Atiyah–Hirzebruch; see the quantifier discipline of
`HodgePilot.HodgePredicate`; the proven-equivalent ℚ-span reading on the
ℚ-module structure is `HodgePilot.BettiQModule`).  The Noetherian
hypothesis of the Chow carrier is carried explicitly, as in the proper
shapes of `HodgePilot.HodgePredicate`. -/
def hodgeShapeAffineOfInput [IsAffine X] [SmoothOfRelativeDimension d sX]
    [AlgebraicGeometry.IsNoetherian X] (p : ℕ)
    (cyc : Scheme.ChowGroup X (p : ℕ∞) →+
      bettiQ (TopCat.of (SPoints sX)) (2 * p)) : Prop :=
  ∀ c : bettiQ (TopCat.of (SPoints sX)) (2 * p), IsHodgeClassAffine sX d p c →
    ∃ (m : ℤ) (z : Scheme.ChowGroup X (p : ℕ∞)), m ≠ 0 ∧ m • c = cyc z

end Flag

end HodgePilot.HodgeFlagAffine

end
