import HodgePilot.JunctionEvaluation
import HodgePilot.Rigidity
import HodgePilot.ZHodge

/-! # The Tate-twist layer: the adopted `(2πi)`-normalization convention,
# recorded as bookkeeping

**The normalization ruling (2026-07-15, project-lead delegated):** the
Tate-twist convention is adopted globally — the `dlog`-normalized de Rham
cycle class corresponds to `(2πi)^p` times the rational (ℚ) Betti class
(the classical integral statement is modelled rationally here — the
carriers are `bettiQ`→`bettiC`; no integral lattice is constructed), with
the factor carried by the twist.  Consequently the `2πi`-twisted
junction-evaluation receipt `JunctionEvaluation.DinfJunctionEvaluationTwisted`
is the OFFICIAL computational goal of the acceptance campaign
(re-exported below as `OfficialJunctionEvaluation`), and the untwisted
receipt `PredicateAcceptance.DinfJunctionEvaluation` is HISTORICAL — kept,
never edited, documenting the discovery of the fork (re-exported below as
`HistoricalUntwistedJunctionEvaluation`).  This module is the entire
formal footprint of the ruling: it records the convention as bookkeeping
and pins the receipt layer's scale factor to the abstract Tate
structures' defining data.  It proves NO new junction value and revises
NO predicate (the predicate tower still consumes the untwisted spelling;
its revision is a separate, explicitly reserved wave).

What this module provides:

* **The scale-factor family** (`officialScaleFactor p := (2πi)^p`): the
  `p`-indexed family whose `p = 1` member is the literal `twoPiI` of the
  twisted receipt (`officialScaleFactor_one`) and whose `p = 0` member is
  `1` (`officialScaleFactor_zero` — consistent with the banked degree-0
  evaluation receipt `(2πi)^0 = 1`), multiplicative in the index
  (`officialScaleFactor_add`).
* **The classical twist carriers** (`tateCarrierQ m`, the ℚ-span of
  `(2πi)^m` inside `ℂ` — the classical carrier of `ℚ(m)`): nonzero, unit
  at `m = 0` (`tateCarrierQ_zero`), spanned by the official scale factor
  at natural index (`tateCarrierQ_natCast`), multiplying by twist
  ADDITION (`tateCarrierQ_mul`), and shifted one twist up by
  multiplication by `2πi` (`map_mulLeft_tateCarrierQ`) — the
  coefficient-level echo of `scaleTwoPiI`.  `tateRealization m` realizes
  the abstract Tate carrier `ℚ` (the underlying module of `tate m`)
  inside `ℂ` with image `tateCarrierQ m`, injectively
  (`tateCarrierEquiv`), and the receipt layer's literal coefficient
  homomorphism `twoPiCoeffHom` carries the realization of index `m` to
  the realization of index `m + 1` (`twoPiCoeffHom_tateRealization`).
* **`p = 1` pins of the abstract Tate structures**: the library's
  `tate 1` (`ℚ(1)`) is concentrated in bidegree `(-1, -1)`
  (`tate_one_H_pair`, `tate_one_H_of_ne`, negative control
  `tate_one_H_zero`), re-indexed to its literal weight `-2` as `tateOne`;
  the integral `zTate 1` likewise; `QHodgeStructure.twist` at `m = 1`
  and `hodgeUnit` re-pinned.  The twist INDEX `1` of these structures is
  the same index at which the scale-factor family produces the twisted
  receipt's literal `2πi` — that shared index, and nothing stronger, is
  the recorded correspondence.
* **The coefficient-hom power family** (`twoPiPowCoeffHom p`,
  `scalePowTwoPiI X n p`): the `(2πi)^p`-scaling on complex-coefficient
  sheaf cohomology, of which the twisted receipt's `scaleTwoPiI` is the
  `p = 1` member (`scalePowTwoPiI_one`), composing additively in `p`
  (`scalePowTwoPiI_add_apply`) — the carrier-level mirror of
  `tateCarrierQ_mul`.
* **The official-convention declarations** (`OfficialJunctionEvaluation`,
  `HistoricalUntwistedJunctionEvaluation`): registry-style re-exports
  recording the ruling, consumed by nothing.
* **Drift-guard falsifiers**: `rfl`-pins to the literal `twoPiI`,
  `scaleTwoPiI` and the full literal spelling of
  `DinfJunctionEvaluationTwisted`.
* **The ℤ-span of the official receipt**
  (`officialJunctionEvaluation_zsmul`): under the (unproved, explicitly
  hypothesized) twisted receipt, the junction value at every ℤ-multiple
  of the space-side witness is the twist-scaled image of the ℂ-image of
  the same multiple of the Betti edge class — the twisted analogue of the
  shipped untwisted ℤ-span corollary; additivity bookkeeping only.

## What is and is not proved (entitlement, in full)

PROVED: coefficient-level and span-level algebra of the `(2πi)^p` family
(`pow`/`zpow` bookkeeping over `ℚ` and `ℂ`); the `p = 1` bidegree pins of
`tate`/`zTate`; hom-level receipts for the `(2πi)^p` coefficient
homomorphisms and their induced scalings on constant-sheaf cohomology;
`rfl` drift guards; and the conditional ℤ-span equality above.  NOT
PROVED, NOT CLAIMED: `DinfJunctionEvaluationTwisted` (the official goal
is STATED as a goal, not established); `DinfJunctionEvaluation` (the
historical receipt) in any spelling; any junction value in the analytic
carrier; nonvanishing of `bettiEdgeClass` or of its `ℂ`-image (the named
gap `PredicateAcceptance.BettiEdgeNonvanishing` — untouched here, never
assumed, never used; since 2026-07-15 PROVED unconditionally at
`AnalyticWallB.bettiEdgeNonvanishing`); any acceptance statement beyond those already
shipped (the predicate still consumes the untwisted spelling — this
module does NOT rebase it, and `OfficialJunctionEvaluation` yields no
acceptance); any identification of `tateCarrierQ`/`tateRealization`/
`tate`/`zTate` with any cohomology carrier or cycle class — no map is
constructed between the abstract Tate structures and any geometric
carrier, and the shared twist index recorded here is bookkeeping, not a
comparison; any comparison theorem (*Betti* is, as everywhere in this
project, a gloss for sheaf cohomology of a constant sheaf); that any
junction map is an isomorphism or quasi-isomorphism (exactly P2 of
`HodgePilot.HodgePredicate`).  The classical fact that the cycle class
map is `(2πi)^p`-twisted is MOTIVATION recorded in docstrings, not a
theorem, premise, or axiom of this development.  Nothing here makes the
Hodge conjecture statable.

## Credits

The twisted receipt, `twoPiI`, `scaleTwoPiI` and the fork trichotomy are
`HodgePilot.JunctionEvaluation`; the receipt `Prop`s, the edge class and
the acceptance shape are `HodgePilot.PredicateAcceptance` /
`HodgePilot.AcceptanceReceipts`; the abstract Tate structures are
`HodgePilot.Tier7` (`tate`), `HodgePilot.ZHodge` (`zTate`) and
`HodgePilot.Rigidity` (`QHodgeStructure.twist`, `hodgeUnit`, on
`HodgePilot.Dual`/`HodgePilot.Tensor`); the constant-sheaf cohomology and
`Sheaf.H` are Joël Riou's Mathlib work via `HodgePilot.Betti`; the
junction template rests on Joël Riou's `Ext`/derived-category and Andrew
Yang's small affine Zariski site infrastructure. -/

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 1000000

noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry
open scoped Pointwise

attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgePilot

namespace TateTwistLayer

open HodgePilot.Hyper HodgePilot.DeRhamSheaf HodgePilot.DeRhamPresheaf
open HodgePilot.Junction HodgePilot.Analytic HodgePilot.AnalyticFormsCharts
open HodgePilot.ChartsResolution HodgePilot.HodgeFlagAffine
open HodgePilot.HodgeFlagProper
open HodgePilot.ProjectiveLine HodgePilot.Betti HodgePilot.HodgePredicate
open HodgePilot.JunctionEvaluation

/-! ## 1. The scale-factor family `(2πi)^p` -/

section ScaleFactor

/-- The receipt layer's scale factor is nonzero: `2πi ≠ 0`. -/
theorem twoPiI_ne_zero : twoPiI ≠ 0 :=
  mul_ne_zero
    (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    Complex.I_ne_zero

/-- **The official scale-factor family of the adopted convention**:
`(2πi)^p`, the factor by which — per the recorded convention, NOT a
theorem of this development — the `dlog`-normalized de Rham class of a
codimension-`p` cycle corresponds to the rational (ℚ) Betti class.  Only its
`p = 1` member touches any shipped receipt (`officialScaleFactor_one`
and the `scaleTwoPiI` pins below).  (`Betti class` here is the rational
(ℚ) Betti carrier; no integral structure is constructed.) -/
def officialScaleFactor (p : ℕ) : ℂ := twoPiI ^ p

/-- Drift guard (definitional receipt). -/
theorem officialScaleFactor_def (p : ℕ) : officialScaleFactor p = twoPiI ^ p :=
  rfl

/-- Degree-0 consistency: `(2πi)^0 = 1` — the banked degree-0 junction
evaluation is consistent with the convention at `p = 0`. -/
theorem officialScaleFactor_zero : officialScaleFactor 0 = 1 := pow_zero _

/-- **The `p = 1` scale factor is the twisted receipt's literal `2πi`.** -/
theorem officialScaleFactor_one : officialScaleFactor 1 = twoPiI := pow_one _

/-- The family is multiplicative in the index — twists add. -/
theorem officialScaleFactor_add (p q : ℕ) :
    officialScaleFactor (p + q) = officialScaleFactor p * officialScaleFactor q :=
  pow_add _ p q

theorem officialScaleFactor_ne_zero (p : ℕ) : officialScaleFactor p ≠ 0 :=
  pow_ne_zero p twoPiI_ne_zero

end ScaleFactor

/-! ## 2. The classical twist carriers `ℚ(m) ⊆ ℂ` and the realization of
the abstract Tate carrier

`tateCarrierQ m` is the ℚ-span of `(2πi)^m` inside `ℂ` — the classical
underlying ℚ-vector space of the Tate twist `ℚ(m)`.  It is a
coefficient-level construction: no map to or from any cohomology carrier
is built, and no comparison is claimed. -/

section Carrier

theorem zpow_twoPiI_ne_zero (m : ℤ) : twoPiI ^ m ≠ 0 :=
  zpow_ne_zero m twoPiI_ne_zero

/-- **The classical twist carrier `ℚ(m)`**: the ℚ-span of `(2πi)^m`
inside `ℂ`.  Pure coefficient algebra; not related by any constructed
map to any cohomology object of this development. -/
def tateCarrierQ (m : ℤ) : Submodule ℚ ℂ := Submodule.span ℚ {twoPiI ^ m}

/-- Drift guard (definitional receipt). -/
theorem tateCarrierQ_def (m : ℤ) :
    tateCarrierQ m = Submodule.span ℚ {twoPiI ^ m} := rfl

theorem mem_tateCarrierQ_self (m : ℤ) : twoPiI ^ m ∈ tateCarrierQ m :=
  Submodule.mem_span_singleton_self _

theorem tateCarrierQ_ne_bot (m : ℤ) : tateCarrierQ m ≠ ⊥ := fun h =>
  zpow_twoPiI_ne_zero m ((Submodule.eq_bot_iff _).mp h _ (mem_tateCarrierQ_self m))

/-- The `m = 0` carrier is the unit submodule — the classical mirror of
the abstract unit `ℚ(0)` (`hodgeUnit_H_eq` below). -/
theorem tateCarrierQ_zero : tateCarrierQ 0 = 1 := by
  show Submodule.span ℚ {twoPiI ^ (0 : ℤ)} = 1
  rw [zpow_zero]
  exact (Submodule.one_eq_span).symm

/-- The `m = 1` carrier is spanned by the twisted receipt's literal
`2πi`. -/
theorem tateCarrierQ_one : tateCarrierQ 1 = Submodule.span ℚ {twoPiI} := by
  show Submodule.span ℚ {twoPiI ^ (1 : ℤ)} = _
  rw [zpow_one]

/-- **The carrier at natural index `p` is spanned by the official scale
factor at exponent `p`** — the twist index and the scale exponent are the
same index. -/
theorem tateCarrierQ_natCast (p : ℕ) :
    tateCarrierQ p = Submodule.span ℚ {officialScaleFactor p} := by
  show Submodule.span ℚ {twoPiI ^ (p : ℤ)} = _
  rw [zpow_natCast]
  rfl

/-- **Twists add**: the carriers multiply by addition of indices
(`ℚ(a) · ℚ(b) = ℚ(a + b)` inside `ℂ`). -/
theorem tateCarrierQ_mul (a b : ℤ) :
    tateCarrierQ a * tateCarrierQ b = tateCarrierQ (a + b) := by
  show Submodule.span ℚ {twoPiI ^ a} * Submodule.span ℚ {twoPiI ^ b} =
    Submodule.span ℚ {twoPiI ^ (a + b)}
  rw [Submodule.span_mul_span, Set.singleton_mul_singleton,
    ← zpow_add₀ twoPiI_ne_zero]

/-- **Multiplication by `2πi` shifts the carrier one twist up** — the
coefficient-level echo of the receipt layer's `scaleTwoPiI`: scaling by
the official factor carries the classical `ℚ(m)` onto `ℚ(m + 1)`. -/
theorem map_mulLeft_tateCarrierQ (m : ℤ) :
    (tateCarrierQ m).map (LinearMap.mulLeft ℚ twoPiI) = tateCarrierQ (m + 1) := by
  show (Submodule.span ℚ {twoPiI ^ m}).map (LinearMap.mulLeft ℚ twoPiI) =
    Submodule.span ℚ {twoPiI ^ (m + 1)}
  rw [Submodule.map_span, Set.image_singleton, LinearMap.mulLeft_apply,
    mul_comm twoPiI (twoPiI ^ m), ← zpow_add_one₀ twoPiI_ne_zero]

/-- **The classical realization of the abstract Tate carrier**: the
underlying module of the library's `tate m` is `ℚ`; this is its
realization inside `ℂ`, `c ↦ c • (2πi)^m`, with image the classical
carrier `tateCarrierQ m`.  A ℚ-linear map of coefficient modules; no
cohomological content. -/
def tateRealization (m : ℤ) : ℚ →ₗ[ℚ] ℂ :=
  LinearMap.toSpanSingleton ℚ ℂ (twoPiI ^ m)

/-- Evaluation receipt. -/
theorem tateRealization_apply (m : ℤ) (c : ℚ) :
    tateRealization m c = c • twoPiI ^ m := rfl

/-- Evaluation receipt, multiplicative spelling. -/
theorem tateRealization_apply_eq_mul (m : ℤ) (c : ℚ) :
    tateRealization m c = (c : ℂ) * twoPiI ^ m := by
  rw [tateRealization_apply, Rat.smul_def]

/-- The realization sends the abstract generator `1` to the classical
generator `(2πi)^m`. -/
theorem tateRealization_one (m : ℤ) : tateRealization m 1 = twoPiI ^ m :=
  LinearMap.toSpanSingleton_apply_one ℚ ℂ _

theorem tateRealization_injective (m : ℤ) :
    Function.Injective (tateRealization m) := by
  intro a b hab
  have h : (a : ℂ) * twoPiI ^ m = (b : ℂ) * twoPiI ^ m := by
    rw [← tateRealization_apply_eq_mul, ← tateRealization_apply_eq_mul]
    exact hab
  exact_mod_cast mul_right_cancel₀ (zpow_twoPiI_ne_zero m) h

/-- The image of the realization is the classical carrier. -/
theorem tateRealization_range (m : ℤ) :
    LinearMap.range (tateRealization m) = tateCarrierQ m :=
  LinearMap.range_toSpanSingleton (twoPiI ^ m)

/-- **The classical carrier is one-dimensional**: `ℚ ≃ₗ[ℚ] ℚ(m)` via the
realization — matching the one-dimensionality of the abstract `tate m`.
A linear equivalence of coefficient modules; no cohomological content. -/
def tateCarrierEquiv (m : ℤ) : ℚ ≃ₗ[ℚ] ↥(tateCarrierQ m) :=
  (LinearEquiv.ofInjective (tateRealization m) (tateRealization_injective m)).trans
    (LinearEquiv.ofEq _ _ (tateRealization_range m))

/-- **Multiplication by `2πi` intertwines the realizations one index
apart** — the element-level version of `map_mulLeft_tateCarrierQ`. -/
theorem twoPiI_mul_tateRealization (m : ℤ) (c : ℚ) :
    twoPiI * tateRealization m c = tateRealization (m + 1) c := by
  rw [tateRealization_apply_eq_mul, tateRealization_apply_eq_mul,
    zpow_add_one₀ twoPiI_ne_zero]
  ring

/-- **The receipt layer's literal coefficient homomorphism shifts the
realized twist index by one**: `twoPiCoeffHom` (the `z ↦ 2πi·z` of the
twisted receipt) carries the classical realization of the abstract
`ℚ(m)`-carrier to that of `ℚ(m + 1)`.  This is the honest connection
between the twisted receipt's scale factor and the abstract Tate twist's
defining data; nothing beyond coefficient algebra is claimed. -/
theorem twoPiCoeffHom_tateRealization (m : ℤ) (c : ℚ) :
    (twoPiCoeffHom.{0}).hom (ULift.up (tateRealization m c)) =
      ULift.up (tateRealization (m + 1) c) := by
  rw [JunctionEvaluation.twoPiCoeffHom_apply, twoPiI_mul_tateRealization]

end Carrier

/-! ## 3. `p = 1` pins of the abstract Tate structures

The library's Tate objects at the twist index of the shipped receipt:
`tate 1 = ℚ(1)` (weight `-(2·1)`, concentrated in bidegree `(-1, -1)`),
its integral mirror `zTate 1 = ℤ(1)`, the twist functor at `m = 1`, and
the unit.  The index `1` here and the exponent `1` of
`officialScaleFactor_one` are the same index — that shared bookkeeping,
and nothing stronger, is what this section records. -/

section AbstractPins

/-- **The abstract `ℚ(1)` is concentrated in bidegree `(-1, -1)`** — the
defining datum of the `p = 1` Tate twist. -/
theorem tate_one_H_pair : (tate 1).H (-1, -1) = ⊤ := by
  simp [tate]

/-- Away from `(-1, -1)` the abstract `ℚ(1)` vanishes. -/
theorem tate_one_H_of_ne {pq : ℤ × ℤ} (h : pq ≠ (-1, -1)) :
    (tate 1).H pq = ⊥ := by
  simp [tate, h]

/-- Negative control: `ℚ(1)` has no `(0, 0)`-piece (it is NOT the unit —
the twist is genuinely nontrivial bookkeeping). -/
theorem tate_one_H_zero : (tate 1).H (0, 0) = ⊥ := by
  simp [tate]

/-- **The `p = 1` twist carrier at its literal weight**: `ℚ(1)`,
re-indexed to weight `-2` (the `hodgeUnit` idiom one twist up). -/
def tateOne : QHodgeStructure (-2) ℚ := (tate 1).weightCast (by norm_num)

/-- Drift guard: re-indexing leaves the Hodge data untouched. -/
theorem tateOne_H : tateOne.H = (tate 1).H := rfl

/-- **The integral `ℤ(1)` is concentrated in bidegree `(-1, -1)`** — the
integral mirror of `tate_one_H_pair`. -/
theorem zTate_one_H_pair : (zTate 1).H (-1, -1) = ⊤ := by
  simp [zTate]

/-- Away from `(-1, -1)` the integral `ℤ(1)` vanishes. -/
theorem zTate_one_H_of_ne {pq : ℤ × ℤ} (h : pq ≠ (-1, -1)) :
    (zTate 1).H pq = ⊥ := by
  simp [zTate, h]

/-- The twist functor at the receipt's index: `h(1) = h ⊗ ℚ(1)`
(re-pin of `QHodgeStructure.twist_H` at `m = 1`). -/
theorem twist_one_H {n : ℤ} {V : Type*} [AddCommGroup V] [Module ℚ V]
    [Module.Finite ℚ V] (h : QHodgeStructure n V) :
    (h.twist 1).H = tensorPiece h (tate 1) :=
  QHodgeStructure.twist_H h 1

/-- The unit is the zero twist: `hodgeUnit` carries the Hodge data of
`tate 0` on the nose — the abstract mirror of `tateCarrierQ_zero`. -/
theorem hodgeUnit_H_eq : hodgeUnit.H = (tate 0).H := rfl

end AbstractPins

/-! ## 4. The coefficient-hom power family and the `(2πi)^p`-scaling on
constant-sheaf cohomology

`scaleTwoPiI` (the twisted receipt's scaling) is the `p = 1` member of a
`p`-indexed family that composes additively in `p` — the carrier-level
mirror of `tateCarrierQ_mul`.  Constructed additive maps on the
constant-sheaf carrier; nothing is claimed about them beyond their
construction. -/

section PowerFamily

universe u

/-- The coefficient homomorphism `z ↦ (2πi)^p·z` on `ULift ℂ`
(the `twoPiCoeffHom` pattern at the `p`-th power). -/
def twoPiPowCoeffHom (p : ℕ) :
    AddCommGrpCat.of (ULift.{u} ℂ) ⟶ AddCommGrpCat.of (ULift.{u} ℂ) :=
  AddCommGrpCat.ofHom
    (AddEquiv.ulift.symm.toAddMonoidHom.comp
      ((AddMonoidHom.mulLeft (twoPiI ^ p)).comp AddEquiv.ulift.toAddMonoidHom))

/-- Evaluation receipt. -/
theorem twoPiPowCoeffHom_apply (p : ℕ) (z : ℂ) :
    (twoPiPowCoeffHom.{u} p).hom (ULift.up z) = ULift.up (twoPiI ^ p * z) := rfl

/-- The `p = 0` member is the identity. -/
theorem twoPiPowCoeffHom_zero :
    twoPiPowCoeffHom.{u} 0 = 𝟙 (AddCommGrpCat.of (ULift.{u} ℂ)) := by
  refine AddCommGrpCat.hom_ext (AddMonoidHom.ext fun z => ?_)
  obtain ⟨z⟩ := z
  show ULift.up (twoPiI ^ 0 * z) = ULift.up z
  rw [pow_zero, one_mul]

/-- **The `p = 1` member is the twisted receipt's literal coefficient
homomorphism.** -/
theorem twoPiPowCoeffHom_one : twoPiPowCoeffHom.{u} 1 = twoPiCoeffHom.{u} := by
  refine AddCommGrpCat.hom_ext (AddMonoidHom.ext fun z => ?_)
  obtain ⟨z⟩ := z
  show ULift.up (twoPiI ^ 1 * z) = ULift.up (twoPiI * z)
  rw [pow_one]

/-- The family composes additively in the exponent. -/
theorem twoPiPowCoeffHom_add (p q : ℕ) :
    twoPiPowCoeffHom.{u} (p + q) = twoPiPowCoeffHom.{u} p ≫ twoPiPowCoeffHom.{u} q := by
  refine AddCommGrpCat.hom_ext (AddMonoidHom.ext fun z => ?_)
  obtain ⟨z⟩ := z
  show ULift.up (twoPiI ^ (p + q) * z) = ULift.up (twoPiI ^ q * (twoPiI ^ p * z))
  exact congrArg ULift.up (by rw [pow_add]; ring)

/-- **The `(2πi)^p`-scaling on complex-coefficient sheaf cohomology**
(the `scaleTwoPiI` construction pattern at the `p`-th power): a
constructed additive map on the constant-sheaf carrier; nothing is
claimed about it beyond its construction. -/
def scalePowTwoPiI (X : TopCat.{u}) (n : ℕ) (p : ℕ) : bettiC X n →+ bettiC X n :=
  Sheaf.H.map ((constantSheaf _ _).map (twoPiPowCoeffHom.{u} p)) n

/-- Drift guard (definitional receipt). -/
theorem scalePowTwoPiI_def (X : TopCat.{u}) (n : ℕ) (p : ℕ) :
    scalePowTwoPiI X n p =
      Sheaf.H.map ((constantSheaf _ _).map (twoPiPowCoeffHom.{u} p)) n := rfl

/-- **The `p = 1` scaling is the twisted receipt's literal
`scaleTwoPiI`.** -/
theorem scalePowTwoPiI_one (X : TopCat.{u}) (n : ℕ) :
    scalePowTwoPiI X n 1 = scaleTwoPiI X n :=
  congrArg (fun h => Sheaf.H.map ((constantSheaf _ _).map h) n)
    twoPiPowCoeffHom_one

/-- The `p = 0` scaling is the identity. -/
theorem scalePowTwoPiI_zero_apply (X : TopCat.{u}) (n : ℕ) (x : bettiC X n) :
    scalePowTwoPiI X n 0 x = x := by
  show Sheaf.H.map ((constantSheaf _ _).map (twoPiPowCoeffHom.{u} 0)) n x = x
  rw [twoPiPowCoeffHom_zero, CategoryTheory.Functor.map_id]
  exact Sheaf.H.map_id_apply x

/-- **The scalings compose additively in the exponent** — the
carrier-level mirror of `tateCarrierQ_mul` (twists add). -/
theorem scalePowTwoPiI_add_apply (X : TopCat.{u}) (n : ℕ) (p q : ℕ)
    (x : bettiC X n) :
    scalePowTwoPiI X n (p + q) x = scalePowTwoPiI X n q (scalePowTwoPiI X n p x) := by
  show Sheaf.H.map ((constantSheaf _ _).map (twoPiPowCoeffHom.{u} (p + q))) n x = _
  rw [twoPiPowCoeffHom_add p q, CategoryTheory.Functor.map_comp]
  exact Sheaf.H.map_comp_apply _ _ _

/-- One application of the receipt's `scaleTwoPiI` raises the exponent by
one. -/
theorem scalePowTwoPiI_succ_apply (X : TopCat.{u}) (n : ℕ) (p : ℕ)
    (x : bettiC X n) :
    scalePowTwoPiI X n (p + 1) x = scaleTwoPiI X n (scalePowTwoPiI X n p x) := by
  rw [scalePowTwoPiI_add_apply, scalePowTwoPiI_one]

end PowerFamily

/-! ## 5. The official convention (the 2026-07-15 normalization ruling)

Registry-style declarations recording the ruling; consumed by nothing. -/

section Official

set_option backward.isDefEq.respectTransparency false in
/-- **THE OFFICIAL COMPUTATIONAL GOAL of the acceptance campaign** (the
2026-07-15 normalization ruling): the `2πi`-twisted junction-evaluation
receipt, verbatim `JunctionEvaluation.DinfJunctionEvaluationTwisted`.
The adopted convention: the `dlog`-normalized de Rham cycle class
corresponds to `(2πi)^p` times the rational (ℚ) Betti class, the factor
carried by the twist — so the honest evaluation target is the twisted
spelling.  The untwisted `PredicateAcceptance.DinfJunctionEvaluation` is
HISTORICAL (see `HistoricalUntwistedJunctionEvaluation`).  Stated as a
goal, NOT proved, NOT assumed; it yields no acceptance statement (the
predicate tower still consumes the untwisted spelling; its revision is a
separate, reserved wave).  Nothing here makes the Hodge conjecture
statable. -/
def OfficialJunctionEvaluation : Prop :=
  JunctionEvaluation.DinfJunctionEvaluationTwisted

set_option backward.isDefEq.respectTransparency false in
/-- Drift guard: the official goal is the twisted receipt, verbatim. -/
theorem officialJunctionEvaluation_def :
    OfficialJunctionEvaluation = JunctionEvaluation.DinfJunctionEvaluationTwisted :=
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- **HISTORICAL — the untwisted junction-evaluation receipt** (the
pre-ruling spelling, `PredicateAcceptance.DinfJunctionEvaluation`
verbatim).  Kept because it documents the discovery: the machinery
surfaced the `2πi` normalization fork from first principles.  Per the
ruling it is no longer the computational goal; per the classical
bookkeeping recorded (as motivation, not theorem) in
`HodgePilot.JunctionEvaluation`, it is expected provable only in the
degenerate case.  This deprecation note lives HERE because the ruling
wave is additive-only: `JunctionEvaluation.lean` and
`PredicateAcceptance.lean` are untouched, and the predicate still
consumes the untwisted spelling until the reserved revision wave.
Stated, not proved, not assumed, not consumed. -/
def HistoricalUntwistedJunctionEvaluation : Prop :=
  PredicateAcceptance.DinfJunctionEvaluation

set_option backward.isDefEq.respectTransparency false in
/-- Drift guard: the historical receipt is the untwisted spelling,
verbatim. -/
theorem historicalUntwistedJunctionEvaluation_def :
    HistoricalUntwistedJunctionEvaluation =
      PredicateAcceptance.DinfJunctionEvaluation := rfl

/-- The twisted receipt's coefficient homomorphism multiplies by the
official scale factor at exponent `1` — the convention's scale, spelled
through the family. -/
theorem twoPiCoeffHom_officialScaleFactor (z : ℂ) :
    (twoPiCoeffHom.{0}).hom (ULift.up z) = ULift.up (officialScaleFactor 1 * z) := by
  rw [officialScaleFactor_one]
  exact JunctionEvaluation.twoPiCoeffHom_apply z

end Official

/-! ## 6. Drift-guard falsifiers at the imported literals -/

section Falsifiers

/-- Falsifier: the scale constant, at its literal spelling. -/
theorem twoPiI_pin : JunctionEvaluation.twoPiI = 2 * Real.pi * Complex.I := rfl

/-- Falsifier: the cohomology scaling, at its literal spelling. -/
theorem scaleTwoPiI_pin (X : TopCat.{0}) (n : ℕ) :
    JunctionEvaluation.scaleTwoPiI X n =
      Sheaf.H.map ((constantSheaf _ _).map (JunctionEvaluation.twoPiCoeffHom.{0})) n :=
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Falsifier: the official goal at its FULL literal spelling — the
junction at the constructed forms input on the space-side witness,
against the `2πi`-scaled certified-equivalence image of the `ℚ → ℂ`
image of the Betti edge class.  (A drift in any constituent breaks this
`rfl`.) -/
theorem officialJunctionEvaluation_receipt :
    OfficialJunctionEvaluation =
      (deRhamJunction (cRingHom ProjectiveLine.structMor)
          (sPointsToZariski ProjectiveLine.structMor)
          (analyticDeRhamComplexChartsZ ProjectiveLine.structMor 1)
          (formsInputProper ProjectiveLine.structMor 1) ((2 * 1 : ℕ) : ℤ)
          PredicateAcceptance.dinfCycleClassSpace =
        analyticDeRhamChartsEquiv ProjectiveLine.structMor 1 (2 * 1)
          (scaleTwoPiI (TopCat.of (SPoints ProjectiveLine.structMor)) (2 * 1)
            (toComplexCoeffs (TopCat.of (SPoints ProjectiveLine.structMor)) (2 * 1)
              PredicateAcceptance.bettiEdgeClass))) := rfl

end Falsifiers

/-! ## 7. The ℤ-span of the official receipt (the twisted analogue of the
shipped untwisted ℤ-span corollary) -/

section ZSpan

set_option backward.isDefEq.respectTransparency false in
/-- **The official receipt propagates to the full ℤ-span at the twisted
spelling**: under the (unproved, explicitly hypothesized) twisted
receipt, the junction value at `k • dinfCycleClassSpace` is the
`2πi`-scaled certified-equivalence image of the `ℚ → ℂ` image of
`k • bettiEdgeClass`, for every `k : ℤ` — additivity of every map
involved, mirroring the shipped untwisted corollary
(`JunctionEvaluation.isHodgeClassProper_bettiEdge_zsmul_of_junctionEvaluation`).
It does NOT assert the receipt, yields NO acceptance statement (the
predicate consumes the untwisted spelling), asserts NO class nonzero,
and nothing here makes the Hodge conjecture statable. -/
theorem officialJunctionEvaluation_zsmul
    (htw : JunctionEvaluation.DinfJunctionEvaluationTwisted) (k : ℤ) :
    deRhamJunction (cRingHom ProjectiveLine.structMor)
        (sPointsToZariski ProjectiveLine.structMor)
        (analyticDeRhamComplexChartsZ ProjectiveLine.structMor 1)
        (formsInputProper ProjectiveLine.structMor 1) ((2 * 1 : ℕ) : ℤ)
        (k • PredicateAcceptance.dinfCycleClassSpace) =
      analyticDeRhamChartsEquiv ProjectiveLine.structMor 1 (2 * 1)
        (scaleTwoPiI (TopCat.of (SPoints ProjectiveLine.structMor)) (2 * 1)
          (toComplexCoeffs (TopCat.of (SPoints ProjectiveLine.structMor)) (2 * 1)
            (k • PredicateAcceptance.bettiEdgeClass))) := by
  refine (map_zsmul (deRhamJunction (cRingHom ProjectiveLine.structMor)
      (sPointsToZariski ProjectiveLine.structMor)
      (analyticDeRhamComplexChartsZ ProjectiveLine.structMor 1)
      (formsInputProper ProjectiveLine.structMor 1) ((2 * 1 : ℕ) : ℤ)) k
      PredicateAcceptance.dinfCycleClassSpace).trans ?_
  refine (congrArg (fun t => k • t) htw).trans ?_
  refine (map_zsmul (analyticDeRhamChartsEquiv ProjectiveLine.structMor 1 (2 * 1))
      k (scaleTwoPiI (TopCat.of (SPoints ProjectiveLine.structMor)) (2 * 1)
        (toComplexCoeffs (TopCat.of (SPoints ProjectiveLine.structMor)) (2 * 1)
          PredicateAcceptance.bettiEdgeClass))).symm.trans ?_
  refine congrArg (analyticDeRhamChartsEquiv ProjectiveLine.structMor 1 (2 * 1)) ?_
  refine (map_zsmul (scaleTwoPiI (TopCat.of (SPoints ProjectiveLine.structMor))
      (2 * 1)) k
      (toComplexCoeffs (TopCat.of (SPoints ProjectiveLine.structMor)) (2 * 1)
        PredicateAcceptance.bettiEdgeClass)).symm.trans ?_
  exact congrArg (scaleTwoPiI (TopCat.of (SPoints ProjectiveLine.structMor)) (2 * 1))
    (map_zsmul (toComplexCoeffs (TopCat.of (SPoints ProjectiveLine.structMor))
      (2 * 1)) k PredicateAcceptance.bettiEdgeClass).symm

end ZSpan

end TateTwistLayer

end HodgePilot

end
