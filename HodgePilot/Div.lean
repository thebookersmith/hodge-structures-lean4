import HodgePilot.Cycle
import Mathlib.AlgebraicGeometry.Stalk
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
import Mathlib.RingTheory.OrderOfVanishing.Basic
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal

/-!
# The divisor of a rational function

This file defines, for a point `w` of a scheme `X` and a "rational function"
`f ∈ κ(w)` (an element of the residue field at `w`), the **divisor** of `f`:
the cycle

`div w f = ∑_{x ⋖ w} ord_x(f) · [x]`,

where the sum ranges over the points `x` covered by `w` in the specialization
order (the codimension-one subvarieties of the integral closed subscheme
`W = closure {w}`), and `ord_x(f)` is the order of vanishing of `f` at `x`:
the length-based order function `Ring.ordFrac` (Stacks 02MD) of the
one-dimensional local ring `𝒪_{X,x} ⧸ q` — the local ring of `W` at `x` —
where `q` is the prime of the stalk corresponding to the generization `w`.

Following Fulton §1.3 and Stacks 31.26, but fully point-based: `κ(w)` **is**
the function field `K(W)` of the reduced closed subscheme with generic point
`w`, so no subscheme is ever constructed.

## Main definitions and results

* `HodgePilot.Scheme.generizationPt`: for a generization `w ⤳ x`, the point
  of `Spec 𝒪_{X,x}` over `w` — constructed explicitly via
  `Spec.map (stalkSpecializes h)`, no choice involved — with
  `fromSpecStalk_generizationPt : X.fromSpecStalk x (generizationPt h) = w`;
* `HodgePilot.krullDimLE_one_quotient`: in a local ring, if the primes
  containing a prime `q` are only `q` and the maximal ideal, then `R ⧸ q` has
  Krull dimension at most one;
* `HodgePilot.Scheme.krullDimLE_one_stalkQuotient`: **the interval-dimension
  theorem** — for a covering pair `x ⋖ w` of points of a locally Noetherian
  scheme, the stalk quotient `𝒪_{X,x} ⧸ q` is a (Noetherian, local, domain)
  ring of Krull dimension at most one, so Mathlib's order-of-vanishing
  machinery applies to it;
* `HodgePilot.Scheme.residueFieldEquivGenerization`: the identification
  `κ(w) ≃+* κ(q)` of the residue field at `w` with the residue field of the
  prime `q` of the stalk at `x` (equivalently, the fraction field of
  `𝒪_{X,x} ⧸ q`);
* `HodgePilot.Scheme.ordAt (h : x ⋖ w) : κ(w) →*₀ ℤᵐ⁰`: the order of
  vanishing at `x` of rational functions on `W`, as a monoid-with-zero
  homomorphism (multiplicative by construction);
* `HodgePilot.Scheme.divFun w f : X → ℤ`: the coefficient function
  `x ↦ WithZero.log (ordAt h f)` (and `0` at non-covered points), with its
  pointwise pack: `divFun_mul`, `divFun_inv`, `divFun_one`, support bounds;
* `HodgePilot.Scheme.div w f hfin : Cycle X ℤ`: **the divisor of `f`** as an
  algebraic cycle, carrying an explicit finiteness hypothesis `hfin` for its
  support (see the handoff note below), with additivity
  (`div_mul : div (f*g) = div f + div g` for `f, g ≠ 0`) and the exact
  support characterization
  `support_div : support (div w f hfin) = {x | ∃ h : x ⋖ w, ordAt h f ≠ 1}`.

## The finiteness handoff

`Cycle X ℤ` requires locally finite support, and the local finiteness of the
divisor of a nonzero rational function (Stacks 31.26.4: on an integral
Noetherian scheme the support of `div w f` is finite) is a genuine theorem —
it is NOT proved in this file. `div` therefore carries the finiteness of
`Function.support (divFun w f)` as an explicit hypothesis. The follow-up run
proves, for `X` integral Noetherian, `w : X`, and `f ≠ 0`, the statement
`(Function.support (divFun w f)).Finite`, and can then define the
unconditional divisor `div w f (support_divFun_finite …)` and package
`fun f => div w f …` as a homomorphism `κ(w)ˣ →+ Cycle X ℤ`
(additivity is already provided here by `div_mul`).

## Conventions

* Order direction on points: `x ≤ y ↔ y ⤳ x` — generic points at the top, so
  `x ⋖ w` says exactly that `closure {x}` is a maximal proper irreducible
  closed subset of `closure {w}` (a "codimension-one subvariety of `W`").
* Sign of `ord`: `Ring.ordFrac` sends a uniformizer of a DVR to
  `WithZero.exp 1` (it is the *inverse* of the normalized valuation in
  Mathlib's convention — `Ring.ordFrac_eq_valuation_inv`), so
  `WithZero.log ∘ ordAt` is nonnegative on functions vanishing at `x`,
  matching Fulton's `ord_V`.
* `div` is defined for every `f : κ(w)` (junk: `div w 0 hfin = 0`, since
  `ordAt h 0 = 0` and `WithZero.log 0 = 0`); lemmas that need `f ≠ 0` take it
  as a hypothesis.
* No grading claim is made for `div`: without catenary hypotheses (absent
  from Mathlib), `x ⋖ w` does not force `codim x = codim w + 1`. The divisor
  lives in the ambient cycle group; codimension-`p` rational equivalence is
  cut out by intersecting with `cyclesOfCodim` downstream (design memo §5).

## Attribution

The order-of-vanishing infrastructure this file consumes (`Ring.ord`,
`Ring.ordFrac`, Stacks 02MD) is due to **Raphael Douglas Giles**, and the
cycle carrier is his `Function.locallyFinsupp` design (with Stefan Kebekus);
see `HodgePilot/Cycle.lean`. A scheme-level order of vanishing for elements of
the function field of a locally Noetherian *integral* scheme at
codimension-one points (`AlgebraicGeometry.Scheme.ord`, PR #29774) was merged
2026-07-02, after this file shipped; `ordAt` here is the covering-pair/
subvariety generalization (rational functions in `κ(w)` for arbitrary `w`,
arbitrary Noetherian ambient scheme), built on the same `Ring.ordFrac`.
-/

open AlgebraicGeometry CategoryTheory Order TopologicalSpace
open scoped WithZero

noncomputable section

namespace HodgePilot

universe u

attribute [local instance] Classical.propDecidable

/-- In a local ring `R`, if every prime containing a prime `q` is either `q`
itself or the maximal ideal, then `R ⧸ q` has Krull dimension at most `1`.
(The abstract form of the interval-dimension lemma: the primes of `R ⧸ q`
form a two-element chain.) -/
theorem krullDimLE_one_quotient {R : Type u} [CommRing R] [IsLocalRing R]
    (q : Ideal R) [q.IsPrime]
    (hcov : ∀ p : PrimeSpectrum R, q ≤ p.asIdeal →
      p.asIdeal = q ∨ p.asIdeal = IsLocalRing.maximalIdeal R) :
    Ring.KrullDimLE 1 (R ⧸ q) := by
  rw [Ring.krullDimLE_iff, ringKrullDim_quotient]
  have h1 : ((1 : ℕ) : WithBot ℕ∞) = (1 : WithBot ℕ∞) := by norm_cast
  rw [h1, Order.krullDim_le_one_iff]
  rintro ⟨p, hp⟩
  have hqp : q ≤ p.asIdeal := by
    rw [PrimeSpectrum.mem_zeroLocus] at hp
    exact hp
  rcases hcov p hqp with h | h
  · left
    rintro ⟨p', hp'⟩ _
    rw [Subtype.mk_le_mk, ← PrimeSpectrum.asIdeal_le_asIdeal, h]
    rw [PrimeSpectrum.mem_zeroLocus] at hp'
    exact hp'
  · right
    rintro ⟨p', hp'⟩ _
    rw [Subtype.mk_le_mk, ← PrimeSpectrum.asIdeal_le_asIdeal, h]
    exact IsLocalRing.le_maximalIdeal_of_isPrime p'.asIdeal

namespace Scheme

variable {X : Scheme.{u}}

/-!
## Points of the scheme and points of `Spec` of a stalk

Scheme points carry only a `Preorder` (specialization); antisymmetry holds
because schemes are T0, but is not an instance — the next lemma is the
Preorder-safe substitute.
-/

/-- Specialization-order antisymmetry for scheme points (schemes are T0). -/
lemma point_le_antisymm {x y : X} (h1 : x ≤ y) (h2 : y ≤ x) : x = y :=
  ((AlgebraicGeometry.Scheme.le_iff_specializes.mp h2).antisymm
    (AlgebraicGeometry.Scheme.le_iff_specializes.mp h1)).eq

/-- A covering pair `x ⋖ w` in particular has `w` as a generization of `x`. -/
lemma specializes_of_covby {x w : X} (h : x ⋖ w) : w ⤳ x :=
  AlgebraicGeometry.Scheme.le_iff_specializes.mp h.lt.le

/-- The point of `Spec 𝒪_{X,x}` corresponding to a generization `w` of `x`:
the image of the closed point of `Spec 𝒪_{X,w}` under
`Spec.map (stalkSpecializes h)`. Its prime ideal `(generizationPt h).asIdeal`
is the kernel-prime `q` such that `𝒪_{X,x} ⧸ q` is the local ring at `x` of
the integral closed subscheme `closure {w}`. Explicit — no choice from
`range_fromSpecStalk` is involved. -/
def generizationPt {x w : X} (h : w ⤳ x) : Spec (X.presheaf.stalk x) :=
  Spec.map (X.presheaf.stalkSpecializes h)
    (IsLocalRing.closedPoint (X.presheaf.stalk w))

/-- `generizationPt h` indeed lies over `w`. -/
@[simp]
lemma fromSpecStalk_generizationPt {x w : X} (h : w ⤳ x) :
    X.fromSpecStalk x (generizationPt h) = w := by
  have hc := AlgebraicGeometry.Scheme.SpecMap_stalkSpecializes_fromSpecStalk (X := X) h
  calc X.fromSpecStalk x (generizationPt h)
      = (Spec.map (X.presheaf.stalkSpecializes h) ≫ X.fromSpecStalk x)
          (IsLocalRing.closedPoint (X.presheaf.stalk w)) :=
        (Scheme.Hom.comp_apply _ _ _).symm
    _ = X.fromSpecStalk w (IsLocalRing.closedPoint (X.presheaf.stalk w)) := by rw [hc]
    _ = w := Scheme.fromSpecStalk_closedPoint

/-- Every point of `Spec 𝒪_{X,x}` maps to a generization of `x` — order
transport, downward bound. -/
lemma le_fromSpecStalk_apply {x : X} (p : Spec (X.presheaf.stalk x)) :
    x ≤ X.fromSpecStalk x p := by
  rw [AlgebraicGeometry.Scheme.le_iff_specializes]
  have h1 : p ⤳ IsLocalRing.closedPoint (X.presheaf.stalk x) :=
    IsLocalRing.specializes_closedPoint p
  have h2 := h1.map (X.fromSpecStalk x).continuous
  rwa [Scheme.fromSpecStalk_closedPoint] at h2

/-- Order transport, upward bound: a prime of the stalk containing the prime
of the generization `w` maps to a point below `w`. -/
lemma fromSpecStalk_apply_le {x w : X} (h : w ⤳ x) (p : Spec (X.presheaf.stalk x))
    (hp : (generizationPt h).asIdeal ≤ p.asIdeal) :
    X.fromSpecStalk x p ≤ w := by
  rw [AlgebraicGeometry.Scheme.le_iff_specializes, ← fromSpecStalk_generizationPt h]
  exact ((X.fromSpecStalk x).isEmbedding.toIsInducing.specializes_iff).mpr
    ((PrimeSpectrum.le_iff_specializes _ _).mp
      ((PrimeSpectrum.asIdeal_le_asIdeal _ _).mpr hp))

/-- **The interval dictionary at a covering pair**: if `x ⋖ w`, the only
points of `Spec 𝒪_{X,x}` whose prime contains `q = (generizationPt _).asIdeal`
are that point itself and the closed point. -/
lemma eq_generizationPt_or_eq_closedPoint {x w : X} (h : x ⋖ w)
    (p : Spec (X.presheaf.stalk x))
    (hp : (generizationPt (specializes_of_covby h)).asIdeal ≤ p.asIdeal) :
    p = generizationPt (specializes_of_covby h) ∨
      p = IsLocalRing.closedPoint (X.presheaf.stalk x) := by
  have hinj : Function.Injective (X.fromSpecStalk x) :=
    (X.fromSpecStalk x).isEmbedding.injective
  have hxy : x ≤ X.fromSpecStalk x p := le_fromSpecStalk_apply p
  have hyw : X.fromSpecStalk x p ≤ w :=
    fromSpecStalk_apply_le (specializes_of_covby h) p hp
  by_cases hyx : X.fromSpecStalk x p ≤ x
  · right
    apply hinj
    rw [Scheme.fromSpecStalk_closedPoint]
    exact point_le_antisymm hyx hxy
  · left
    apply hinj
    rw [fromSpecStalk_generizationPt]
    have hlt : x < X.fromSpecStalk x p := lt_iff_le_not_ge.mpr ⟨hxy, hyx⟩
    have hnlt : ¬ X.fromSpecStalk x p < w := h.2 hlt
    rw [lt_iff_le_not_ge, not_and, not_not] at hnlt
    exact point_le_antisymm hyw (hnlt hyw)

/-- **The interval-dimension theorem**: for a covering pair `x ⋖ w` on a
locally Noetherian scheme, the local ring `𝒪_{X,x} ⧸ q` of `closure {w}` at
`x` has Krull dimension at most one. This is what makes Mathlib's
order-of-vanishing function `Ring.ordFrac` applicable at `x`. -/
theorem krullDimLE_one_stalkQuotient {x w : X} (h : x ⋖ w) :
    Ring.KrullDimLE 1
      (X.presheaf.stalk x ⧸ (generizationPt (specializes_of_covby h)).asIdeal) := by
  apply krullDimLE_one_quotient
  intro p hp
  rcases eq_generizationPt_or_eq_closedPoint h p hp with h' | h'
  · left; rw [h']
  · right; rw [h']; rfl

/-!
## The residue field at `w` as the fraction field of the stalk quotient
-/

/-- The residue field map of a morphism that is surjective on stalks is
bijective. (Generalizes `residueFieldMap_surjective` of `HodgePilot/Cycle.lean`
from closed immersions; the proof is the same.) -/
lemma _root_.HodgePilot.Scheme.Hom.residueFieldMap_bijective_of_surjectiveOnStalks
    {X Y : Scheme.{u}} (f : X ⟶ Y) [SurjectiveOnStalks f] (p : X) :
    Function.Bijective (f.residueFieldMap p) := by
  constructor
  · exact (f.residueFieldMap p).hom.injective
  · intro y
    obtain ⟨a, ha⟩ := X.residue_surjective p y
    obtain ⟨b, hb⟩ := f.stalkMap_surjective p a
    refine ⟨Y.residue (f p) b, ?_⟩
    have h2 := congrArg CommRingCat.Hom.hom
      (AlgebraicGeometry.Scheme.residue_residueFieldMap (f := f) (x := p))
    rw [CommRingCat.hom_comp, CommRingCat.hom_comp] at h2
    have h3 := RingHom.congr_fun h2 b
    simp only [RingHom.coe_comp, Function.comp_apply] at h3
    rw [← ha, ← hb]
    exact h3

/-- The residue field `κ(w)` of a generization `w` of `x`, identified with the
residue field of the corresponding prime `q` of the stalk `𝒪_{X,x}` — that
is, with the fraction field of `𝒪_{X,x} ⧸ q` (Mathlib's
`IsFractionRing (R ⧸ q) q.ResidueField` instance). This is the "K(W) = κ(w)"
dictionary: rational functions on the subvariety `closure {w}` are elements
of `κ(w)`, and they can be evaluated in the one-dimensional local ring at any
covering point. -/
def residueFieldEquivGenerization {x w : X} (h : w ⤳ x) :
    (X.residueField w) ≃+* ((generizationPt h).asIdeal).ResidueField :=
  ((X.residueFieldCongr (fromSpecStalk_generizationPt h).symm).commRingCatIsoToRingEquiv).trans
    ((RingEquiv.ofBijective ((X.fromSpecStalk x).residueFieldMap (generizationPt h)).hom
      (Scheme.Hom.residueFieldMap_bijective_of_surjectiveOnStalks
        (X.fromSpecStalk x) (generizationPt h))).trans
      (Scheme.Spec.residueFieldIso (X.presheaf.stalk x) (generizationPt h)).commRingCatIsoToRingEquiv)

/-!
## The order of vanishing at a covering point
-/

variable [IsLocallyNoetherian X]

/-- The **order of vanishing** at `x` of rational functions on the
codimension-one-bigger subvariety `closure {w}`, for a covering pair
`x ⋖ w`: Mathlib's length-based `Ring.ordFrac` (Stacks 02MD) of the
one-dimensional Noetherian local domain `𝒪_{X,x} ⧸ q`, transported to `κ(w)`
along `residueFieldEquivGenerization`. A monoid-with-zero homomorphism, so
multiplicativity (`map_mul`) and `ordAt h 0 = 0` (`map_zero`) are free. -/
def ordAt {x w : X} (h : x ⋖ w) : (X.residueField w) →*₀ ℤᵐ⁰ :=
  haveI := krullDimLE_one_stalkQuotient h
  (Ring.ordFrac
      (X.presheaf.stalk x ⧸ (generizationPt (specializes_of_covby h)).asIdeal)).comp
    (residueFieldEquivGenerization (specializes_of_covby h)).toRingHom.toMonoidWithZeroHom

/-- Unfolding lemma (definitional): `ordAt` is `Ring.ordFrac` of the stalk
quotient, evaluated through the `κ(w) ≃ κ(q)` dictionary. Downstream runs
compute with this. -/
lemma ordAt_apply {x w : X} (h : x ⋖ w) (f : X.residueField w) :
    ordAt h f =
      haveI := krullDimLE_one_stalkQuotient h
      Ring.ordFrac
        (X.presheaf.stalk x ⧸ (generizationPt (specializes_of_covby h)).asIdeal)
        (residueFieldEquivGenerization (specializes_of_covby h) f) :=
  rfl

/-- The order of vanishing of a nonzero rational function is a unit of
`ℤᵐ⁰` (i.e. nonzero): `κ(w)` is a field. -/
lemma ordAt_ne_zero {x w : X} (h : x ⋖ w) {f : X.residueField w} (hf : f ≠ 0) :
    ordAt h f ≠ 0 := by
  have hu : IsUnit f := isUnit_iff_ne_zero.mpr hf
  rw [← isUnit_iff_ne_zero]
  exact hu.map (ordAt h)

/-!
## The divisor coefficient function
-/

/-- The coefficient function of the divisor of `f ∈ κ(w)`: at a point `x`
covered by `w`, the (ℤ-valued, `WithZero.log`-extracted) order of vanishing
of `f` at `x`; elsewhere `0`. Junk values: `divFun w 0 = 0` (log of `0`). -/
def divFun (w : X) (f : X.residueField w) : X → ℤ :=
  fun x => if h : x ⋖ w then WithZero.log (ordAt h f) else 0

lemma divFun_apply_of_covby {x w : X} (h : x ⋖ w) (f : X.residueField w) :
    divFun w f x = WithZero.log (ordAt h f) :=
  dif_pos h

lemma divFun_apply_of_not_covby {x w : X} (h : ¬ x ⋖ w) (f : X.residueField w) :
    divFun w f x = 0 :=
  dif_neg h

/-- The divisor of `f` is supported on the points covered by `w` — the
codimension-one subvarieties of `closure {w}`. -/
lemma support_divFun_subset (w : X) (f : X.residueField w) :
    Function.support (divFun w f) ⊆ {x | x ⋖ w} := by
  intro x hx
  by_contra h
  exact hx (divFun_apply_of_not_covby h f)

@[simp]
lemma divFun_zero (w : X) : divFun w (0 : X.residueField w) = 0 := by
  funext x
  simp only [divFun, Pi.zero_apply]
  split_ifs with h
  · rw [map_zero, WithZero.log_zero]
  · rfl

@[simp]
lemma divFun_one (w : X) : divFun w (1 : X.residueField w) = 0 := by
  funext x
  simp only [divFun, Pi.zero_apply]
  split_ifs with h
  · rw [map_one, WithZero.log_one]
  · rfl

/-- Additivity of the divisor coefficients: `div(fg) = div(f) + div(g)`
pointwise, for nonzero `f`, `g`. -/
lemma divFun_mul {w : X} {f g : X.residueField w} (hf : f ≠ 0) (hg : g ≠ 0) :
    divFun w (f * g) = divFun w f + divFun w g := by
  funext x
  simp only [divFun, Pi.add_apply]
  split_ifs with h
  · rw [map_mul, WithZero.log_mul (ordAt_ne_zero h hf) (ordAt_ne_zero h hg)]
  · rw [add_zero]

/-- `div(f⁻¹) = -div(f)` pointwise (unconditionally: `WithZero.log_inv` has no
nonvanishing hypothesis). -/
lemma divFun_inv (w : X) (f : X.residueField w) :
    divFun w f⁻¹ = -divFun w f := by
  funext x
  simp only [divFun, Pi.neg_apply]
  split_ifs with h
  · rw [map_inv₀, WithZero.log_inv]
  · rw [neg_zero]

/-- At a covering point, the divisor coefficient of a nonzero function is
nonzero iff the order of vanishing is nontrivial. -/
lemma divFun_ne_zero_iff {x w : X} (h : x ⋖ w) {f : X.residueField w}
    (hf : f ≠ 0) :
    divFun w f x ≠ 0 ↔ ordAt h f ≠ 1 := by
  rw [divFun_apply_of_covby h]
  constructor
  · intro hne h1
    exact hne (by rw [h1, WithZero.log_one])
  · intro hne hlog
    exact hne (by rw [← WithZero.exp_log (ordAt_ne_zero h hf), hlog, WithZero.exp_zero])

/-- `div(f/g) = div(f) - div(g)` pointwise, for nonzero `f`, `g` — the shape
in which rational functions are fed to the local-finiteness theorem
(`f = a/b` with `a`, `b` in a coordinate ring). -/
lemma divFun_div {w : X} {f g : X.residueField w} (hf : f ≠ 0) (hg : g ≠ 0) :
    divFun w (f / g) = divFun w f - divFun w g := by
  rw [div_eq_mul_inv, divFun_mul hf (inv_ne_zero hg), divFun_inv, sub_eq_add_neg]

/-- `div(fⁿ) = n · div(f)` pointwise (unconditional: for `f = 0` and `n > 0`
both sides vanish, and `f ^ 0 = 1`). -/
lemma divFun_pow (w : X) (f : X.residueField w) (n : ℕ) :
    divFun w (f ^ n) = n • divFun w f := by
  funext x
  simp only [divFun, Pi.smul_apply]
  split_ifs with h
  · rw [map_pow, WithZero.log_pow]
  · rw [smul_zero]

/-- The support of the mul-divisor is contained in the union of the two
supports (used to discharge the finiteness hypothesis of `div_mul`). -/
lemma finite_support_divFun_mul {w : X} {f g : X.residueField w}
    (hf : f ≠ 0) (hg : g ≠ 0)
    (h1 : (Function.support (divFun w f)).Finite)
    (h2 : (Function.support (divFun w g)).Finite) :
    (Function.support (divFun w (f * g))).Finite := by
  rw [divFun_mul hf hg]
  exact (h1.union h2).subset (Function.support_add _ _)

/-- Finiteness transfer to quotients `f / g` (the follow-up run reduces the
local-finiteness theorem to numerator and denominator through this). -/
lemma finite_support_divFun_div {w : X} {f g : X.residueField w}
    (hf : f ≠ 0) (hg : g ≠ 0)
    (h1 : (Function.support (divFun w f)).Finite)
    (h2 : (Function.support (divFun w g)).Finite) :
    (Function.support (divFun w (f / g))).Finite := by
  rw [div_eq_mul_inv]
  apply finite_support_divFun_mul hf (inv_ne_zero hg) h1
  rw [divFun_inv]
  exact h2.subset fun x hx => by
    simp only [Function.mem_support, Pi.neg_apply, ne_eq, neg_eq_zero] at hx
    exact hx

/-!
## The divisor as a cycle
-/

/-- **The divisor of a rational function**, as an algebraic cycle:

`div w f = ∑_{x ⋖ w} ord_x(f) · [x]`.

The local finiteness of the support (Stacks 31.26.4: finite, for integral
Noetherian `X` and `f ≠ 0`) is a genuine theorem, carried here as the
explicit hypothesis `hfin` — the follow-up run proves it and instantiates
this definition unconditionally (see the module docstring). -/
def div (w : X) (f : X.residueField w)
    (hfin : (Function.support (divFun w f)).Finite) : Scheme.Cycle X ℤ where
  toFun := divFun w f
  supportWithinDomain' := Set.subset_univ _
  supportLocallyFiniteWithinDomain' := fun _ _ =>
    ⟨Set.univ, Filter.univ_mem, hfin.inter_of_right _⟩

@[simp]
lemma div_apply (w : X) (f : X.residueField w)
    (hfin : (Function.support (divFun w f)).Finite) (x : X) :
    div w f hfin x = divFun w f x :=
  rfl

/-- The defining formula: the coefficient of `div w f` at a point `x ⋖ w` is
the order of vanishing of `f` at `x`. -/
lemma div_apply_of_covby {x w : X} (h : x ⋖ w) (f : X.residueField w)
    (hfin : (Function.support (divFun w f)).Finite) :
    div w f hfin x = WithZero.log (ordAt h f) :=
  divFun_apply_of_covby h f

lemma div_apply_of_not_covby {x w : X} (h : ¬ x ⋖ w) (f : X.residueField w)
    (hfin : (Function.support (divFun w f)).Finite) :
    div w f hfin x = 0 :=
  divFun_apply_of_not_covby h f

/-- The divisor of the zero "function" is the zero cycle (junk-value
honesty). -/
@[simp]
lemma div_zero_fun (w : X) (hfin : (Function.support (divFun w (0 : X.residueField w))).Finite) :
    div w (0 : X.residueField w) hfin = 0 := by
  ext x
  rw [div_apply, divFun_zero]
  rfl

/-- The divisor of the constant function `1` is the zero cycle. -/
@[simp]
lemma div_one (w : X) (hfin : (Function.support (divFun w (1 : X.residueField w))).Finite) :
    div w (1 : X.residueField w) hfin = 0 := by
  ext x
  rw [div_apply, divFun_one]
  rfl

/-- **Additivity of the divisor**: `div (f * g) = div f + div g` for nonzero
`f`, `g`. (This is the statement that makes `f ↦ div w f` a homomorphism
`κ(w)ˣ →+ Cycle X ℤ` once the finiteness hypothesis is discharged.) -/
lemma div_mul {w : X} {f g : X.residueField w} (hf : f ≠ 0) (hg : g ≠ 0)
    (h1 : (Function.support (divFun w f)).Finite)
    (h2 : (Function.support (divFun w g)).Finite)
    (h12 : (Function.support (divFun w (f * g))).Finite) :
    div w (f * g) h12 = div w f h1 + div w g h2 := by
  ext x
  rw [Function.locallyFinsuppWithin.coe_add, Pi.add_apply, div_apply, div_apply, div_apply,
    divFun_mul hf hg, Pi.add_apply]

/-- `div (f / g) = div f - div g` for nonzero `f`, `g`. -/
lemma div_div {w : X} {f g : X.residueField w} (hf : f ≠ 0) (hg : g ≠ 0)
    (h1 : (Function.support (divFun w f)).Finite)
    (h2 : (Function.support (divFun w g)).Finite)
    (h12 : (Function.support (divFun w (f / g))).Finite) :
    div w (f / g) h12 = div w f h1 - div w g h2 := by
  ext x
  rw [Function.locallyFinsuppWithin.coe_sub, Pi.sub_apply, div_apply, div_apply, div_apply,
    divFun_div hf hg, Pi.sub_apply]

/-- `div f⁻¹ = -(div f)`, unconditionally. -/
lemma div_inv {w : X} (f : X.residueField w)
    (h1 : (Function.support (divFun w f⁻¹)).Finite)
    (h2 : (Function.support (divFun w f)).Finite) :
    div w f⁻¹ h1 = -(div w f h2) := by
  ext x
  rw [Function.locallyFinsuppWithin.coe_neg, Pi.neg_apply, div_apply, div_apply,
    divFun_inv, Pi.neg_apply]

/-- The support of the divisor, exactly: the points covered by `w` at which
the order of vanishing of `f` is nontrivial. In particular
`support (div w f hfin) ⊆ {x | x ⋖ w}`. -/
lemma support_div {w : X} {f : X.residueField w} (hf : f ≠ 0)
    (hfin : (Function.support (divFun w f)).Finite) :
    Function.support ⇑(div w f hfin) = {x | ∃ h : x ⋖ w, ordAt h f ≠ 1} := by
  ext x
  simp only [Function.mem_support, Set.mem_setOf_eq, div_apply]
  constructor
  · intro hx
    have hcov : x ⋖ w := support_divFun_subset w f hx
    exact ⟨hcov, (divFun_ne_zero_iff hcov hf).mp hx⟩
  · rintro ⟨hcov, hord⟩
    exact (divFun_ne_zero_iff hcov hf).mpr hord

/-- The divisor is supported on points covered by `w`. -/
lemma support_div_subset (w : X) (f : X.residueField w)
    (hfin : (Function.support (divFun w f)).Finite) :
    Function.support ⇑(div w f hfin) ⊆ {x | x ⋖ w} :=
  support_divFun_subset w f

end Scheme

end HodgePilot
