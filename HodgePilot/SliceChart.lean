import HodgePilot.JacobianBridge
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Analytic.Linear

/-!
# Slice charts at ℂ-points via the analytic inverse function theorem

For a presubmersive presentation `P` of a ℂ-algebra `S` (finite variables `ι`,
finite relations `σ`, injection `P.map : σ → ι`) and a ℂ-point
`φ₀ : CPoints S` at which the algebraic Jacobian of `P` is invertible,
`HodgePilot.JacobianBridge` provides the extended polynomial map
`extendedMap P : ℂ^ι → ℂ^σ × ℂ^κ` (relations paired with the complementary
coordinates `κ = Kappa P`) together with a continuous linear *equivalence* as
its strict Fréchet derivative at the ambient coordinates of `φ₀` — exactly the
input of Mathlib's inverse function theorem.  This file feeds it to the IFT
and assembles the resulting local analytic isomorphism into a chart on the
ℂ-points:

* `iftChart` — the `OpenPartialHomeomorph ℂ^ι (ℂ^σ × ℂ^κ)` produced by
  `HasStrictFDerivAt.toOpenPartialHomeomorph` from the extended map.
* `sliceChart P φ₀ h : OpenPartialHomeomorph (CPoints S) (Kappa P → ℂ)` —
  **the slice chart** through `φ₀`: the chart map records the complementary
  coordinates of a ℂ-point (`sliceChart_apply`), the source is the pullback
  of the IFT source (`sliceChart_source`, containing `φ₀`:
  `mem_sliceChart_source`), and the inverse reads the ℂ-point off
  `(iftChart).symm (0, y)` — which lies in the zero locus of the relations
  automatically (`symm_mem_range_ambient`), hence is the ambient image of a
  unique ℂ-point.  Every `PartialEquiv` field is a named standalone lemma.
* `analyticAt_iftChart_symm`, `analyticAt_symm_section`,
  `analyticAt_eval_symm_section` — the local inverse, read in ambient
  coordinates through the section `y ↦ (0, y)`, is ℂ-analytic at the chart
  image of the center, as is the evaluation of any polynomial through it;
  `..._of_mem` variants hold at *every* point of the chart target when the
  Jacobian is invertible at every ℂ-point (in particular for a submersive
  presentation).
* `analyticAt_sliceChart_symm_apply` — **the transition engine**: for every
  `s : S`, evaluation `y ↦ (sliceChart P φ₀ h).symm y s` is ℂ-analytic on the
  chart target.  All chart-transition analyticity in later stages reduces to
  this single presentation-free statement.
* `sliceChartOfSubmersive` — the instantiation at a submersive presentation,
  where the Jacobian hypothesis holds at every ℂ-point automatically.

This file constructs individual charts only.  No `ChartedSpace` structure, no
atlas, no manifold (`IsManifold`) instance, and no compatibility statement
between charts at different points or different presentations is made here —
that is the next stage.  No dimension statement is made beyond the indexing
of the chart codomain by the complementary variables `Kappa P` (whose
cardinality is the `Presentation.dimension`, the rank of the Kähler module
Ω¹; no Krull-dimension claim).  No analytic-space structure, no comparison
statement, and nothing about non-affine varieties is claimed.
-/

open MvPolynomial Topology HodgePilot.Analytic HodgePilot.JacobianBridge

noncomputable section

universe u v t

namespace HodgePilot.SliceChart

section Evaluation

variable {S : Type u} [CommRing S] [Algebra ℂ S] {ι : Type v} {σ : Type t}

/-- Evaluating a ℂ-point on the image under `aeval` of a polynomial is
evaluating the polynomial at the ambient coordinates (restatement of
`ambient_algebraMap` through `Generators.algebraMap_apply`). -/
lemma apply_aeval (G : Algebra.Generators ℂ S ι) (φ : CPoints S)
    (q : MvPolynomial ι ℂ) :
    φ (aeval G.val q) = eval (ambient G φ) q := by
  rw [← G.algebraMap_apply]
  exact ambient_algebraMap G φ q

/-- The relations of a presentation vanish at the ambient coordinates of
every ℂ-point. -/
lemma eval_relation_ambient (Pr : Algebra.Presentation ℂ S ι σ)
    (φ : CPoints S) (j : σ) :
    eval (ambient Pr.toGenerators φ) (Pr.relation j) = 0 := by
  rw [← apply_aeval, Pr.aeval_val_relation, map_zero]

end Evaluation

section Chart

variable {S : Type u} [CommRing S] [Algebra ℂ S] {ι : Type v} {σ : Type t}
variable [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]
variable (P : Algebra.PreSubmersivePresentation ℂ S ι σ) (φ₀ : CPoints S)
variable (h : IsUnit (φ₀ P.jacobian))

/-! ## The ambient local analytic isomorphism from the IFT -/

/-- The local analytic isomorphism at the ambient coordinates of `φ₀`
produced by the inverse function theorem from the extended map of the
presentation (whose strict derivative there is a continuous linear
equivalence, by invertibility of the algebraic Jacobian at `φ₀`). -/
def iftChart : OpenPartialHomeomorph (ι → ℂ) ((σ → ℂ) × (Kappa P → ℂ)) :=
  (hasStrictFDerivAt_extendedMap_equiv P φ₀ h).toOpenPartialHomeomorph
    (extendedMap P)

lemma iftChart_coe : ⇑(iftChart P φ₀ h) = extendedMap P :=
  (hasStrictFDerivAt_extendedMap_equiv P φ₀ h).toOpenPartialHomeomorph_coe

lemma mem_iftChart_source :
    ambient P.toGenerators φ₀ ∈ (iftChart P φ₀ h).source :=
  (hasStrictFDerivAt_extendedMap_equiv P φ₀ h).mem_toOpenPartialHomeomorph_source

/-! ## The chart data -/

/-- The chart map: a ℂ-point goes to its complementary ambient coordinates
(the coordinates not selected by `P.map`). -/
def chartFun : CPoints S → (Kappa P → ℂ) := fun φ k => φ (P.val k.val)

omit [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ] in
@[simp]
lemma chartFun_apply (φ : CPoints S) (k : Kappa P) :
    chartFun P φ k = φ (P.val k.val) := rfl

/-- At the ambient coordinates of a ℂ-point, the extended map (as packaged by
the IFT) has vanishing relation components and records the chart value. -/
lemma iftChart_ambient (φ : CPoints S) :
    iftChart P φ₀ h (ambient P.toGenerators φ) = ((0 : σ → ℂ), chartFun P φ) := by
  have hc := congrFun (iftChart_coe P φ₀ h) (ambient P.toGenerators φ)
  rw [hc, extendedMap_apply]
  refine Prod.ext ?_ rfl
  funext j
  simpa using eval_relation_ambient P.toPresentation φ j

/-- The chart source: ℂ-points whose ambient coordinates lie in the IFT
source. -/
def chartSource : Set (CPoints S) :=
  ambient P.toGenerators ⁻¹' (iftChart P φ₀ h).source

lemma mem_chartSource_iff {φ : CPoints S} :
    φ ∈ chartSource P φ₀ h ↔
      ambient P.toGenerators φ ∈ (iftChart P φ₀ h).source := Iff.rfl

lemma mem_chartSource_self : φ₀ ∈ chartSource P φ₀ h :=
  mem_iftChart_source P φ₀ h

lemma isOpen_chartSource : IsOpen (chartSource P φ₀ h) :=
  (iftChart P φ₀ h).open_source.preimage
    (isEmbedding_ambient P.toGenerators).continuous

/-- The chart target: points `y ∈ ℂ^κ` such that `(0, y)` lies in the IFT
target. -/
def chartTarget : Set (Kappa P → ℂ) :=
  (fun y : Kappa P → ℂ => ((0 : σ → ℂ), y)) ⁻¹' (iftChart P φ₀ h).target

lemma mem_chartTarget_iff {y : Kappa P → ℂ} :
    y ∈ chartTarget P φ₀ h ↔
      ((0 : σ → ℂ), y) ∈ (iftChart P φ₀ h).target := Iff.rfl

lemma isOpen_chartTarget : IsOpen (chartTarget P φ₀ h) :=
  (iftChart P φ₀ h).open_target.preimage (Continuous.prodMk_right _)

/-- The chart inverse: the unique ℂ-point whose ambient coordinates are
`(iftChart P φ₀ h).symm (0, y)` (junk value outside the chart target). -/
def chartInv : (Kappa P → ℂ) → CPoints S := fun y =>
  haveI : Nonempty (CPoints S) := ⟨φ₀⟩
  Function.invFun (ambient P.toGenerators) ((iftChart P φ₀ h).symm ((0 : σ → ℂ), y))

/-- For `y` in the chart target, the ambient point `(iftChart).symm (0, y)`
lies in the zero locus of the relations, i.e. comes from a ℂ-point: the IFT
inverse lands in the variety automatically. -/
lemma symm_mem_range_ambient {y : Kappa P → ℂ} (hy : y ∈ chartTarget P φ₀ h) :
    (iftChart P φ₀ h).symm ((0 : σ → ℂ), y) ∈ Set.range (ambient P.toGenerators) := by
  rw [range_ambient P.toPresentation]
  simp only [Set.mem_setOf_eq]
  intro j
  have hr := (iftChart P φ₀ h).right_inv ((mem_chartTarget_iff P φ₀ h).mp hy)
  have hc := congrFun (iftChart_coe P φ₀ h)
    ((iftChart P φ₀ h).symm ((0 : σ → ℂ), y))
  rw [hc, extendedMap_apply] at hr
  simpa using congrFun (congrArg Prod.fst hr) j

/-- On the chart target, `chartInv` inverts the ambient coordinates. -/
lemma ambient_chartInv {y : Kappa P → ℂ} (hy : y ∈ chartTarget P φ₀ h) :
    ambient P.toGenerators (chartInv P φ₀ h y)
      = (iftChart P φ₀ h).symm ((0 : σ → ℂ), y) := by
  haveI : Nonempty (CPoints S) := ⟨φ₀⟩
  exact Function.invFun_eq (Set.mem_range.mp (symm_mem_range_ambient P φ₀ h hy))

/-! ## The `PartialEquiv` fields, as named lemmas -/

lemma chartFun_mem_chartTarget {φ : CPoints S} (hφ : φ ∈ chartSource P φ₀ h) :
    chartFun P φ ∈ chartTarget P φ₀ h := by
  rw [mem_chartTarget_iff, ← iftChart_ambient P φ₀ h φ]
  exact (iftChart P φ₀ h).map_source ((mem_chartSource_iff P φ₀ h).mp hφ)

lemma chartInv_mem_chartSource {y : Kappa P → ℂ} (hy : y ∈ chartTarget P φ₀ h) :
    chartInv P φ₀ h y ∈ chartSource P φ₀ h := by
  rw [mem_chartSource_iff, ambient_chartInv P φ₀ h hy]
  exact (iftChart P φ₀ h).map_target ((mem_chartTarget_iff P φ₀ h).mp hy)

lemma chartInv_chartFun {φ : CPoints S} (hφ : φ ∈ chartSource P φ₀ h) :
    chartInv P φ₀ h (chartFun P φ) = φ := by
  refine (isEmbedding_ambient P.toGenerators).injective ?_
  rw [ambient_chartInv P φ₀ h (chartFun_mem_chartTarget P φ₀ h hφ),
    ← iftChart_ambient P φ₀ h φ]
  exact (iftChart P φ₀ h).left_inv ((mem_chartSource_iff P φ₀ h).mp hφ)

lemma chartFun_chartInv {y : Kappa P → ℂ} (hy : y ∈ chartTarget P φ₀ h) :
    chartFun P (chartInv P φ₀ h y) = y := by
  have hr := (iftChart P φ₀ h).right_inv ((mem_chartTarget_iff P φ₀ h).mp hy)
  have hc := congrFun (iftChart_coe P φ₀ h)
    ((iftChart P φ₀ h).symm ((0 : σ → ℂ), y))
  rw [hc, extendedMap_apply] at hr
  funext k
  calc chartFun P (chartInv P φ₀ h y) k
      = ambient P.toGenerators (chartInv P φ₀ h y) k.val := rfl
    _ = (iftChart P φ₀ h).symm ((0 : σ → ℂ), y) k.val := by
        rw [ambient_chartInv P φ₀ h hy]
    _ = y k := congrFun (congrArg Prod.snd hr) k

/-! ## Continuity -/

omit [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ] in
lemma continuous_chartFun : Continuous (chartFun P) :=
  continuous_pi fun k => continuous_ev (P.val k.val)

lemma continuousOn_chartInv :
    ContinuousOn (chartInv P φ₀ h) (chartTarget P φ₀ h) := by
  rw [(isEmbedding_ambient P.toGenerators).continuousOn_iff]
  have h1 : ContinuousOn (fun y : Kappa P → ℂ => (iftChart P φ₀ h).symm ((0 : σ → ℂ), y))
      (chartTarget P φ₀ h) :=
    (iftChart P φ₀ h).continuousOn_symm.comp
      (Continuous.prodMk_right _).continuousOn fun _ hy =>
        (mem_chartTarget_iff P φ₀ h).mp hy
  exact h1.congr fun y hy => ambient_chartInv P φ₀ h hy

/-! ## The slice chart -/

/-- The slice chart through `φ₀` as a partial equivalence between the
ℂ-points and the complementary coordinate space `ℂ^κ`. -/
def sliceChartPartialEquiv : PartialEquiv (CPoints S) (Kappa P → ℂ) where
  toFun := chartFun P
  invFun := chartInv P φ₀ h
  source := chartSource P φ₀ h
  target := chartTarget P φ₀ h
  map_source' _ hφ := chartFun_mem_chartTarget P φ₀ h hφ
  map_target' _ hy := chartInv_mem_chartSource P φ₀ h hy
  left_inv' _ hφ := chartInv_chartFun P φ₀ h hφ
  right_inv' _ hy := chartFun_chartInv P φ₀ h hy

/-- **The slice chart** through a ℂ-point `φ₀` at which the algebraic
Jacobian of the presubmersive presentation `P` is invertible: an
`OpenPartialHomeomorph` from the ℂ-points of `S` to the complementary
coordinate space `ℂ^κ`, `κ = Kappa P`, obtained by feeding the extended map
of `P` to the analytic inverse function theorem.  This is a single chart; no
atlas or manifold structure is constructed here. -/
def sliceChart : OpenPartialHomeomorph (CPoints S) (Kappa P → ℂ) where
  toPartialEquiv := sliceChartPartialEquiv P φ₀ h
  open_source := isOpen_chartSource P φ₀ h
  open_target := isOpen_chartTarget P φ₀ h
  continuousOn_toFun := (continuous_chartFun P).continuousOn
  continuousOn_invFun := continuousOn_chartInv P φ₀ h

@[simp]
lemma sliceChart_apply (φ : CPoints S) :
    sliceChart P φ₀ h φ = chartFun P φ := rfl

@[simp]
lemma sliceChart_symm_apply (y : Kappa P → ℂ) :
    (sliceChart P φ₀ h).symm y = chartInv P φ₀ h y := rfl

@[simp]
lemma sliceChart_source :
    (sliceChart P φ₀ h).source = chartSource P φ₀ h := rfl

@[simp]
lemma sliceChart_target :
    (sliceChart P φ₀ h).target = chartTarget P φ₀ h := rfl

/-- The chart is a chart *at* `φ₀`: the center belongs to the source. -/
lemma mem_sliceChart_source : φ₀ ∈ (sliceChart P φ₀ h).source :=
  mem_chartSource_self P φ₀ h

/-- The inverse of the slice chart, read in ambient coordinates, is the IFT
local inverse along the section `y ↦ (0, y)`. -/
lemma ambient_sliceChart_symm {y : Kappa P → ℂ}
    (hy : y ∈ (sliceChart P φ₀ h).target) :
    ambient P.toGenerators ((sliceChart P φ₀ h).symm y)
      = (iftChart P φ₀ h).symm ((0 : σ → ℂ), y) :=
  ambient_chartInv P φ₀ h hy

/-! ## Analyticity of the inverse in ambient coordinates -/

/-- The IFT local inverse is ℂ-analytic at the image `(0, chartFun P φ₀)` of
the chart center. -/
theorem analyticAt_iftChart_symm :
    AnalyticAt ℂ (iftChart P φ₀ h).symm ((0 : σ → ℂ), chartFun P φ₀) := by
  have hcoe := iftChart_coe P φ₀ h
  have h1 : AnalyticAt ℂ (iftChart P φ₀ h) (ambient P.toGenerators φ₀) := by
    rw [hcoe]
    exact analyticAt_extendedMap P _
  have h2 : fderiv ℂ (iftChart P φ₀ h) (ambient P.toGenerators φ₀)
      = (extendedDerivEquiv P φ₀ h :
          (ι → ℂ) →L[ℂ] (σ → ℂ) × (Kappa P → ℂ)) := by
    rw [hcoe, (hasStrictFDerivAt_extendedMap P _).hasFDerivAt.fderiv,
      coe_extendedDerivEquiv]
  have h3 := (iftChart P φ₀ h).analyticAt_symm'
    (mem_iftChart_source P φ₀ h) h1 h2
  rwa [iftChart_ambient P φ₀ h φ₀] at h3

/-- If the algebraic Jacobian of `P` is invertible at *every* ℂ-point (as for
a submersive presentation), the IFT local inverse is ℂ-analytic at `(0, y)`
for every `y` in the chart target — because `(iftChart).symm (0, y)` is
itself the ambient image of a ℂ-point. -/
theorem analyticAt_iftChart_symm_of_mem
    (hall : ∀ ψ : CPoints S, IsUnit (ψ P.jacobian))
    {y : Kappa P → ℂ} (hy : y ∈ chartTarget P φ₀ h) :
    AnalyticAt ℂ (iftChart P φ₀ h).symm ((0 : σ → ℂ), y) := by
  have hcoe := iftChart_coe P φ₀ h
  have h1 : AnalyticAt ℂ (iftChart P φ₀ h)
      ((iftChart P φ₀ h).symm ((0 : σ → ℂ), y)) := by
    rw [hcoe]
    exact analyticAt_extendedMap P _
  have h2 : fderiv ℂ (iftChart P φ₀ h) ((iftChart P φ₀ h).symm ((0 : σ → ℂ), y))
      = (extendedDerivEquiv P (chartInv P φ₀ h y) (hall _) :
          (ι → ℂ) →L[ℂ] (σ → ℂ) × (Kappa P → ℂ)) := by
    rw [hcoe, (hasStrictFDerivAt_extendedMap P _).hasFDerivAt.fderiv,
      coe_extendedDerivEquiv, ambient_chartInv P φ₀ h hy]
  exact (iftChart P φ₀ h).analyticAt_symm
    ((mem_chartTarget_iff P φ₀ h).mp hy) h1 h2

/-- The inverse of the slice chart read in ambient coordinates,
`y ↦ (iftChart).symm (0, y)`, is ℂ-analytic at the chart image of the
center. -/
theorem analyticAt_symm_section :
    AnalyticAt ℂ (fun y : Kappa P → ℂ => (iftChart P φ₀ h).symm ((0 : σ → ℂ), y))
      (chartFun P φ₀) := by
  have hinr : AnalyticAt ℂ (fun y : Kappa P → ℂ => ((0 : σ → ℂ), y))
      (chartFun P φ₀) := analyticAt_const.prod analyticAt_id
  exact (analyticAt_iftChart_symm P φ₀ h).comp hinr

/-- `y ↦ (iftChart).symm (0, y)` is ℂ-analytic at every point of the chart
target, when the Jacobian is invertible at every ℂ-point. -/
theorem analyticAt_symm_section_of_mem
    (hall : ∀ ψ : CPoints S, IsUnit (ψ P.jacobian))
    {y : Kappa P → ℂ} (hy : y ∈ chartTarget P φ₀ h) :
    AnalyticAt ℂ (fun y' : Kappa P → ℂ => (iftChart P φ₀ h).symm ((0 : σ → ℂ), y'))
      y := by
  have hinr : AnalyticAt ℂ (fun y' : Kappa P → ℂ => ((0 : σ → ℂ), y')) y :=
    analyticAt_const.prod analyticAt_id
  exact (analyticAt_iftChart_symm_of_mem P φ₀ h hall hy).comp hinr

/-- Evaluation of any polynomial through the chart inverse (read in ambient
coordinates) is ℂ-analytic at the chart image of the center. -/
theorem analyticAt_eval_symm_section (q : MvPolynomial ι ℂ) :
    AnalyticAt ℂ
      (fun y : Kappa P → ℂ => eval ((iftChart P φ₀ h).symm ((0 : σ → ℂ), y)) q)
      (chartFun P φ₀) :=
  (analyticAt_eval q _).comp (analyticAt_symm_section P φ₀ h)

/-- Evaluation of any polynomial through the chart inverse is ℂ-analytic at
every point of the chart target, when the Jacobian is invertible at every
ℂ-point. -/
theorem analyticAt_eval_symm_section_of_mem
    (hall : ∀ ψ : CPoints S, IsUnit (ψ P.jacobian))
    {y : Kappa P → ℂ} (hy : y ∈ chartTarget P φ₀ h) (q : MvPolynomial ι ℂ) :
    AnalyticAt ℂ
      (fun y' : Kappa P → ℂ => eval ((iftChart P φ₀ h).symm ((0 : σ → ℂ), y')) q)
      y :=
  (analyticAt_eval q _).comp (analyticAt_symm_section_of_mem P φ₀ h hall hy)

/-! ## Evaluation of algebra elements through the inverse chart -/

/-- Evaluating the inverse chart on the image of a polynomial `q` under the
presentation is evaluating `q` at the IFT local inverse: the algebraic and
the analytic descriptions of the inverse chart agree.  Every element of `S`
is of the form `aeval P.val q` (`Generators.aeval_val_surjective`); the
statement quantifies over the polynomial, not over a choice of preimage. -/
theorem sliceChart_symm_apply_eq_eval {y : Kappa P → ℂ}
    (hy : y ∈ (sliceChart P φ₀ h).target) (q : MvPolynomial ι ℂ) :
    (sliceChart P φ₀ h).symm y (aeval P.val q)
      = eval ((iftChart P φ₀ h).symm ((0 : σ → ℂ), y)) q := by
  rw [sliceChart_symm_apply, apply_aeval P.toGenerators (chartInv P φ₀ h y) q,
    ambient_chartInv P φ₀ h hy]

/-- **The transition engine, at the chart center**: for every `s : S`,
evaluation of the inverse chart at `s` is ℂ-analytic at the chart image of
the center. -/
theorem analyticAt_sliceChart_symm_apply_center (s : S) :
    AnalyticAt ℂ (fun y => (sliceChart P φ₀ h).symm y s)
      (sliceChart P φ₀ h φ₀) := by
  obtain ⟨q, rfl⟩ := P.toGenerators.aeval_val_surjective s
  have h1 := analyticAt_eval_symm_section P φ₀ h q
  refine h1.congr ?_
  have hy₀ : chartFun P φ₀ ∈ chartTarget P φ₀ h :=
    chartFun_mem_chartTarget P φ₀ h (mem_chartSource_self P φ₀ h)
  filter_upwards [(isOpen_chartTarget P φ₀ h).mem_nhds hy₀] with y hy
  exact (sliceChart_symm_apply_eq_eval P φ₀ h hy q).symm

/-- **The transition engine**: when the algebraic Jacobian of `P` is
invertible at every ℂ-point (as for a submersive presentation), evaluation of
the inverse chart at any `s : S` is ℂ-analytic at every point of the chart
target.  All chart-transition analyticity reduces to this statement. -/
theorem analyticAt_sliceChart_symm_apply
    (hall : ∀ ψ : CPoints S, IsUnit (ψ P.jacobian)) (s : S)
    {y₀ : Kappa P → ℂ} (hy₀ : y₀ ∈ (sliceChart P φ₀ h).target) :
    AnalyticAt ℂ (fun y => (sliceChart P φ₀ h).symm y s) y₀ := by
  obtain ⟨q, rfl⟩ := P.toGenerators.aeval_val_surjective s
  have h1 := analyticAt_eval_symm_section_of_mem P φ₀ h hall hy₀ q
  refine h1.congr ?_
  filter_upwards [(isOpen_chartTarget P φ₀ h).mem_nhds hy₀] with y hy
  exact (sliceChart_symm_apply_eq_eval P φ₀ h hy q).symm

end Chart

section Submersive

variable {S : Type u} [CommRing S] [Algebra ℂ S] {ι : Type v} {σ : Type t}
variable [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]
variable (Q : Algebra.SubmersivePresentation ℂ S ι σ) (φ₀ : CPoints S)

/-- The slice chart of a *submersive* presentation through any ℂ-point: the
Jacobian-invertibility hypothesis holds automatically at every ℂ-point
(`isUnit_apply_jacobian`). -/
def sliceChartOfSubmersive :
    OpenPartialHomeomorph (CPoints S) (Kappa Q.toPreSubmersivePresentation → ℂ) :=
  sliceChart Q.toPreSubmersivePresentation φ₀ (isUnit_apply_jacobian Q φ₀)

lemma sliceChartOfSubmersive_def :
    sliceChartOfSubmersive Q φ₀
      = sliceChart Q.toPreSubmersivePresentation φ₀ (isUnit_apply_jacobian Q φ₀) :=
  rfl

lemma mem_sliceChartOfSubmersive_source :
    φ₀ ∈ (sliceChartOfSubmersive Q φ₀).source :=
  mem_sliceChart_source Q.toPreSubmersivePresentation φ₀ _

/-- The transition engine for a submersive presentation: evaluation of the
inverse chart at any `s : S` is ℂ-analytic at every point of the chart
target, with no pointwise Jacobian hypothesis. -/
theorem analyticAt_sliceChartOfSubmersive_symm_apply (s : S)
    {y₀ : Kappa Q.toPreSubmersivePresentation → ℂ}
    (hy₀ : y₀ ∈ (sliceChartOfSubmersive Q φ₀).target) :
    AnalyticAt ℂ (fun y => (sliceChartOfSubmersive Q φ₀).symm y s) y₀ :=
  analyticAt_sliceChart_symm_apply Q.toPreSubmersivePresentation φ₀ _
    (fun ψ => isUnit_apply_jacobian Q ψ) s hy₀

end Submersive

end HodgePilot.SliceChart
