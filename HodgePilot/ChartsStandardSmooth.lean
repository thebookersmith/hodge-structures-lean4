import HodgePilot.SliceChart
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.OpenPartialHomeomorph.Constructions
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.SetTheory.Cardinal.NatCard

/-!
# The manifold flag: ℂ-points of a standard smooth presentation form a complex manifold

Let `S` be a commutative ℂ-algebra with a global submersive presentation `Q`
(`Algebra.SubmersivePresentation`: finitely many variables `ι`, finitely many
relations `σ`, unit Jacobian) — the Lean form of a *standard smooth* affine
presentation.  `HodgePilot.SliceChart` provides a holomorphic slice chart
through every ℂ-point (the unit Jacobian makes the chart hypothesis automatic
everywhere).  All these charts read off the *same* globally defined
complementary coordinates — only their domains depend on the center — so any
two of them compose to the identity on their overlap, and reindexing the
complementary variables by an equivalence `e : κ ≃ Fin d` assembles them into
an atlas modeled on `ℂᵈ`:

* `finChart` — the slice chart through a ℂ-point, reindexed to land in
  `Fin d → ℂ`; `finChart_apply_symm` — **the transition identity**: any chart
  applied after any other chart's inverse is the identity on the overlap.
* `chartedSpaceCPoints : ChartedSpace (Fin d → ℂ) (CPoints S)` — the atlas of
  slice charts at all ℂ-points.
* `isManifold_cpoints` — **the manifold flag**: with respect to this atlas,
  `IsManifold 𝓘(ℂ, Fin d → ℂ) ω (CPoints S)` — the analytic space of ℂ-points
  of a standard smooth affine presentation is a ℂ-analytic (`ω`, holomorphic
  in the sense of Mathlib's analytic-manifold machinery) manifold modeled
  on `ℂᵈ`.
* `nat_card_kappa`, `kappaEquivFin`, `chartedSpaceCPointsDimension`,
  `isManifold_cpoints_dimension` — the canonical model: the number of chart
  coordinates equals the *relative dimension* of the presentation
  (`Algebra.Presentation.dimension`, `#variables − #relations`, which for a
  submersive presentation is the rank of the Kähler module Ω¹,
  `Algebra.SubmersivePresentation.rank_kaehlerDifferential`).  No
  Krull-dimension statement is made or claimed anywhere in this file.
* Anchors, instantiated as instances: affine `n`-space `𝔸ⁿ`
  (`affinePresentation`; `instIsManifoldAffine :
  IsManifold 𝓘(ℂ, Fin n → ℂ) ω (CPoints (MvPolynomial (Fin n) ℂ))`) and the
  multiplicative group `𝔾ₘ` with coordinate ring `ℂ[x, y] ⧸ (x·y − 1)`
  (`gmPresentation`; `instIsManifoldGm`), of relative dimensions `n` and `1`.

Scope discipline.  The input is one global submersive presentation ("standard
smooth"); the smooth affine case glued from localizations is a later stage and
nothing about it is stated here.  The charted-space structures and `IsManifold`
instances are the only structures constructed: no analytic-space or
structure-sheaf refinement, no statement about non-affine varieties, and no
relation of these manifolds to any cohomological structure is made or claimed.
Dimension vocabulary is the relative dimension of the presentation (the rank
of Ω¹) throughout; no Krull-dimension claim.
-/

open MvPolynomial Topology Algebra HodgePilot.Analytic HodgePilot.JacobianBridge
  HodgePilot.SliceChart
open scoped Manifold ContDiff

noncomputable section

universe u v t

namespace HodgePilot.ChartsStandardSmooth

/-! ## Relative dimension and the complementary variables -/

section Dimension

variable {S : Type u} [CommRing S] [Algebra ℂ S] {ι : Type v} {σ : Type t}
variable [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]

omit [DecidableEq σ] in
/-- The number of complementary (chart) coordinates of a presubmersive
presentation is its *relative dimension* `Algebra.Presentation.dimension`
(`#variables − #relations`; for a submersive presentation this is the rank of
the Kähler module Ω¹).  This is the only dimension vocabulary used in this
file; no Krull-dimension statement is made. -/
theorem nat_card_kappa (P : PreSubmersivePresentation ℂ S ι σ) :
    Nat.card (Kappa P) = P.dimension := by
  have h := Nat.card_congr (sumEquiv P)
  rw [Nat.card_sum] at h
  rw [show P.dimension = Nat.card ι - Nat.card σ from rfl]
  omega

/-- The canonical equivalence from the complementary variables of a submersive
presentation to `Fin d`, where `d` is the relative dimension of the
presentation. -/
def kappaEquivFin (Q : SubmersivePresentation ℂ S ι σ) :
    Kappa Q.toPreSubmersivePresentation ≃ Fin Q.dimension :=
  Finite.equivFinOfCardEq (nat_card_kappa Q.toPreSubmersivePresentation)

end Dimension

/-! ## The reindexed slice charts and their transition identity -/

section Charts

variable {S : Type u} [CommRing S] [Algebra ℂ S] {ι : Type v} {σ : Type t}
variable [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]
variable (Q : SubmersivePresentation ℂ S ι σ)
variable {d : ℕ} (e : Kappa Q.toPreSubmersivePresentation ≃ Fin d)

/-- Reindexing of the complementary coordinate space by an equivalence
`κ ≃ Fin d`, as a homeomorphism `ℂ^κ ≃ₜ ℂᵈ`. -/
def reindexHomeomorph : (Kappa Q.toPreSubmersivePresentation → ℂ) ≃ₜ (Fin d → ℂ) :=
  Homeomorph.piCongrLeft (Y := fun _ => ℂ) e

/-- The slice chart of a submersive presentation through a ℂ-point, reindexed
to land in the model space `Fin d → ℂ`. -/
def finChart (φ₀ : CPoints S) : OpenPartialHomeomorph (CPoints S) (Fin d → ℂ) :=
  (sliceChartOfSubmersive Q φ₀).transHomeomorph (reindexHomeomorph Q e)

/-- The chart map records the reindexed complementary coordinates of a ℂ-point;
it does not depend on the chart center. -/
lemma finChart_apply (φ₀ φ : CPoints S) :
    finChart Q e φ₀ φ
      = reindexHomeomorph Q e (chartFun Q.toPreSubmersivePresentation φ) := rfl

/-- The inverse of the reindexed chart is the slice-chart inverse at the
un-reindexed coordinates. -/
lemma finChart_symm_apply (φ₀ : CPoints S) (y : Fin d → ℂ) :
    (finChart Q e φ₀).symm y
      = chartInv Q.toPreSubmersivePresentation φ₀ (isUnit_apply_jacobian Q φ₀)
          ((reindexHomeomorph Q e).symm y) := rfl

lemma finChart_source (φ₀ : CPoints S) :
    (finChart Q e φ₀).source = (sliceChartOfSubmersive Q φ₀).source := rfl

lemma finChart_target (φ₀ : CPoints S) :
    (finChart Q e φ₀).target
      = ⇑(reindexHomeomorph Q e).symm ⁻¹' (sliceChartOfSubmersive Q φ₀).target := rfl

/-- The reindexed chart is a chart *at* its center. -/
lemma mem_finChart_source (φ₀ : CPoints S) : φ₀ ∈ (finChart Q e φ₀).source := by
  rw [finChart_source]
  exact mem_sliceChartOfSubmersive_source Q φ₀

lemma mem_finChart_target (φ₀ : CPoints S) {y : Fin d → ℂ}
    (hy : y ∈ (finChart Q e φ₀).target) :
    (reindexHomeomorph Q e).symm y
      ∈ chartTarget Q.toPreSubmersivePresentation φ₀ (isUnit_apply_jacobian Q φ₀) := by
  rw [finChart_target] at hy
  have h1 : (reindexHomeomorph Q e).symm y
      ∈ (sliceChartOfSubmersive Q φ₀).target := hy
  rwa [sliceChartOfSubmersive_def, sliceChart_target] at h1

/-- **The transition identity.**  The chart map is center-independent, so
applying any chart after any other chart's inverse is the identity on the
overlap: all transitions of the slice-chart atlas are (restrictions of) the
identity of `ℂᵈ`. -/
theorem finChart_apply_symm (φ₀ φ₁ : CPoints S) {y : Fin d → ℂ}
    (hy : y ∈ (finChart Q e φ₀).target) :
    finChart Q e φ₁ ((finChart Q e φ₀).symm y) = y := by
  rw [finChart_apply, finChart_symm_apply,
    chartFun_chartInv Q.toPreSubmersivePresentation φ₀ (isUnit_apply_jacobian Q φ₀)
      (mem_finChart_target Q e φ₀ hy)]
  exact (reindexHomeomorph Q e).apply_symm_apply y

/-! ## The charted-space structure and the manifold flag -/

/-- The ℂ-points of a ℂ-algebra with a submersive presentation of relative
dimension `d` form a charted space modeled on `ℂᵈ`: the atlas consists of the
reindexed slice charts at all ℂ-points.  Not registered as an instance: the
presentation and the reindexing are data. -/
@[reducible]
def chartedSpaceCPoints : ChartedSpace (Fin d → ℂ) (CPoints S) where
  atlas := {f | ∃ φ₀ : CPoints S, f = finChart Q e φ₀}
  chartAt φ := finChart Q e φ
  mem_chart_source φ := mem_finChart_source Q e φ
  chart_mem_atlas φ := ⟨φ, rfl⟩

lemma mem_atlas_chartedSpaceCPoints {c : OpenPartialHomeomorph (CPoints S) (Fin d → ℂ)} :
    c ∈ (chartedSpaceCPoints Q e).atlas ↔ ∃ φ₀ : CPoints S, c = finChart Q e φ₀ :=
  Iff.rfl

/-- **The manifold flag**: the analytic space of ℂ-points of a ℂ-algebra with
a (standard smooth) submersive presentation, charted by the reindexed slice
charts, is a ℂ-analytic (`ω`) manifold modeled on `ℂᵈ`, where `d` is the
relative dimension of the presentation.  The transitions are identities on
their overlaps (`finChart_apply_symm`), hence `ω`. -/
theorem isManifold_cpoints :
    @IsManifold ℂ _ (Fin d → ℂ) _ _ (Fin d → ℂ) _ 𝓘(ℂ, Fin d → ℂ) ω (CPoints S) _
      (chartedSpaceCPoints Q e) := by
  letI := chartedSpaceCPoints Q e
  refine isManifold_of_contDiffOn 𝓘(ℂ, Fin d → ℂ) ω (CPoints S) ?_
  rintro c₁ c₂ ⟨φ₁, rfl⟩ ⟨φ₂, rfl⟩
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.comp_id,
    Function.id_comp, Set.preimage_id, Set.range_id, Set.inter_univ]
  refine contDiffOn_id.congr fun y hy => ?_
  rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source] at hy
  rw [OpenPartialHomeomorph.trans_apply, id_eq]
  exact finChart_apply_symm Q e φ₁ φ₂ hy.1

/-- The charted-space structure with the canonical model: `ℂᵈ` for `d` the
relative dimension of the presentation. -/
@[reducible]
def chartedSpaceCPointsDimension : ChartedSpace (Fin Q.dimension → ℂ) (CPoints S) :=
  chartedSpaceCPoints Q (kappaEquivFin Q)

/-- The manifold flag with the canonical model: the ℂ-points of a standard
smooth presentation of relative dimension `d = Q.dimension` (the rank of Ω¹)
form a ℂ-analytic manifold modeled on `ℂᵈ`. -/
theorem isManifold_cpoints_dimension :
    @IsManifold ℂ _ (Fin Q.dimension → ℂ) _ _ (Fin Q.dimension → ℂ) _
      𝓘(ℂ, Fin Q.dimension → ℂ) ω (CPoints S) _ (chartedSpaceCPointsDimension Q) :=
  isManifold_cpoints Q (kappaEquivFin Q)

end Charts

/-! ## Anchor: affine space 𝔸ⁿ -/

section Affine

variable (n : ℕ)

/-- The tautological submersive presentation of affine `n`-space over ℂ: the
polynomial ring `ℂ[x₁, …, xₙ]` presented by `n` generators and no relations
(the Jacobian is the determinant of the empty matrix, `1`). -/
def affinePresentation :
    SubmersivePresentation ℂ (MvPolynomial (Fin n) ℂ) (Fin n) (Fin 0) where
  __ := Generators.mvPolynomial ℂ (Fin n)
  relation := Fin.elim0
  span_range_relation_eq_ker := by
    rw [Set.range_eq_empty, Ideal.span_empty, Generators.ker_mvPolynomial]
  map := Fin.elim0
  map_inj a := a.elim0
  jacobian_isUnit := by
    rw [PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det, Matrix.det_isEmpty,
      map_one]
    exact isUnit_one

/-- Affine space has relative dimension `n`. -/
lemma affinePresentation_dimension : (affinePresentation n).dimension = n := by
  show Nat.card (Fin n) - Nat.card (Fin 0) = n
  simp [Nat.card_eq_fintype_card]

/-- With no relations, every variable is a complementary (chart) variable. -/
def affineKappaEquiv :
    Kappa (affinePresentation n).toPreSubmersivePresentation ≃ Fin n :=
  Equiv.subtypeUnivEquiv fun _ => by rintro ⟨j, -⟩; exact j.elim0

/-- The ℂ-points of affine `n`-space are a charted space modeled on `ℂⁿ`. -/
instance instChartedSpaceAffine :
    ChartedSpace (Fin n → ℂ) (CPoints (MvPolynomial (Fin n) ℂ)) :=
  chartedSpaceCPoints (affinePresentation n) (affineKappaEquiv n)

/-- **Anchor 𝔸ⁿ**: the analytic space of ℂ-points of affine `n`-space is a
ℂ-analytic manifold modeled on `ℂⁿ`. -/
instance instIsManifoldAffine :
    IsManifold 𝓘(ℂ, Fin n → ℂ) ω (CPoints (MvPolynomial (Fin n) ℂ)) :=
  isManifold_cpoints (affinePresentation n) (affineKappaEquiv n)

end Affine

/-! ## Anchor: the multiplicative group 𝔾ₘ -/

section Gm

/-- The defining relation `x·y − 1` of the multiplicative group, in `ℂ[x, y]`. -/
def gmRelation : Fin 1 → MvPolynomial (Fin 2) ℂ := fun _ => X 0 * X 1 - 1

/-- The coordinate ring `ℂ[x, y] ⧸ (x·y − 1)` of the multiplicative group `𝔾ₘ`
over ℂ. -/
abbrev GmRing : Type := MvPolynomial (Fin 2) ℂ ⧸ Ideal.span (Set.range gmRelation)

/-- The naive presubmersive presentation of `𝔾ₘ`: two variables, one relation
`x·y − 1`, selected variable `x`. -/
def gmPre : PreSubmersivePresentation ℂ GmRing (Fin 2) (Fin 1) :=
  PreSubmersivePresentation.naive (v := gmRelation) (fun _ => 0)
    (fun a b _ => Subsingleton.elim a b)

lemma gmPre_jacobiMatrix (i j : Fin 1) :
    gmPre.jacobiMatrix i j = pderiv (0 : Fin 2) (gmRelation j) :=
  PreSubmersivePresentation.jacobiMatrix_naive _ _ _ _ i j

/-- The Jacobian of the `𝔾ₘ` presentation is the class of `y` — a unit, since
`x·y = 1` in the coordinate ring. -/
lemma gmPre_jacobian :
    gmPre.jacobian = Ideal.Quotient.mk (Ideal.span (Set.range gmRelation)) (X 1) := by
  rw [PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det, Matrix.det_fin_one,
    gmPre_jacobiMatrix]
  have h1 : pderiv (0 : Fin 2) (gmRelation 0) = X 1 := by
    show pderiv (0 : Fin 2) ((X 0 : MvPolynomial (Fin 2) ℂ) * X 1 - 1) = X 1
    rw [map_sub, pderiv_one, sub_zero, pderiv_mul, pderiv_X_self,
      pderiv_X_of_ne (show (1 : Fin 2) ≠ 0 by decide), one_mul, mul_zero, add_zero]
  rw [h1, Generators.algebraMap_apply, aeval_X]
  rfl

lemma isUnit_gmPre_jacobian : IsUnit gmPre.jacobian := by
  rw [gmPre_jacobian]
  refine IsUnit.of_mul_eq_one (Ideal.Quotient.mk _ (X 0)) ?_
  rw [← map_mul, ← map_one (Ideal.Quotient.mk (Ideal.span (Set.range gmRelation))),
    Ideal.Quotient.mk_eq_mk_iff_sub_mem]
  refine Ideal.subset_span ⟨0, ?_⟩
  show (X 0 : MvPolynomial (Fin 2) ℂ) * X 1 - 1 = X 1 * X 0 - 1
  rw [mul_comm (X 0) (X 1)]

/-- The standard smooth presentation of the multiplicative group `𝔾ₘ` over ℂ:
coordinate ring `ℂ[x, y] ⧸ (x·y − 1)`, two variables, one relation, unit
Jacobian `y`. -/
def gmPresentation : SubmersivePresentation ℂ GmRing (Fin 2) (Fin 1) where
  __ := gmPre
  jacobian_isUnit := isUnit_gmPre_jacobian

/-- `𝔾ₘ` has relative dimension `1`. -/
lemma gmPresentation_dimension : gmPresentation.dimension = 1 := by
  show Nat.card (Fin 2) - Nat.card (Fin 1) = 1
  simp [Nat.card_eq_fintype_card]

/-- The single complementary variable of the `𝔾ₘ` presentation. -/
def gmKappaEquiv : Kappa gmPresentation.toPreSubmersivePresentation ≃ Fin 1 :=
  Finite.equivFinOfCardEq (by
    rw [nat_card_kappa]
    show Nat.card (Fin 2) - Nat.card (Fin 1) = 1
    simp [Nat.card_eq_fintype_card])

/-- The ℂ-points of `𝔾ₘ` are a charted space modeled on `ℂ¹`. -/
instance instChartedSpaceGm : ChartedSpace (Fin 1 → ℂ) (CPoints GmRing) :=
  chartedSpaceCPoints gmPresentation gmKappaEquiv

/-- **Anchor 𝔾ₘ**: the analytic space of ℂ-points of the multiplicative group
(coordinate ring `ℂ[x, y] ⧸ (x·y − 1)`, relative dimension `1`) is a
ℂ-analytic manifold modeled on `ℂ¹`. -/
instance instIsManifoldGm : IsManifold 𝓘(ℂ, Fin 1 → ℂ) ω (CPoints GmRing) :=
  isManifold_cpoints gmPresentation gmKappaEquiv

end Gm

end HodgePilot.ChartsStandardSmooth
