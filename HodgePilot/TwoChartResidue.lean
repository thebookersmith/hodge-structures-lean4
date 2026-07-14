import HodgePilot.ContentAnchor

/-! # Two-chart residue: the residue functional on the chart-triple of rings
`A[z]`, `A[w]`, `A[z][1/z]`

This module is the ring-level Step 1 of the ℙ¹ golden-path W3 campaign: the
residue functional on the two-chart picture of degree-1 Kähler forms,
extending the Laurent-residue pattern of `HodgePilot.ContentAnchor` from one
ring to the chart triple.  Everything here is module theory over a fixed
commutative base ring `A` (headline instantiations at `A = ℂ`), on exactly
three named rings:

* the first chart polynomial ring `A[X]` (coordinate `z`),
* the second chart polynomial ring `A[X]` (coordinate `w`; classically
  `w = 1/z`, realized here only through the embedding below),
* the overlap ring `A[T;T⁻¹]` — the Laurent polynomial algebra
  (classically `A[z][1/z]`).

The two chart embeddings are the evaluation maps `chartEmbed A 1 : X ↦ T`
(so `z ↦ z`) and `chartEmbed A (-1) : X ↦ T⁻¹` (so `w ↦ 1/z`; the receipt
`chartEmbed_transition` records `z·w = 1` in the overlap ring).  The
restriction maps on presented degree-1 de Rham forms are the de Rham
functoriality maps of these embeddings (`chartRes`, via
`HodgePilot.DeRham.map`); the general localization theorem for the presented
de Rham terms is `HodgePilot.DeRhamLocalize` (`locMap_isLocalizedModule`) —
**no identification of `A[T;T⁻¹]` with a `Localization.Away` is used or
claimed here**.

## Main definitions and results

* `chartOneForms A` / `overlapOneForms A` — the presented degree-1 de Rham
  terms (`HodgePilot.DeRham.DR _ _ 1`) of the chart polynomial ring and of
  the overlap Laurent ring;
* `chartEmbed A d`, `chartRes A d` — the chart embedding `X ↦ T d` and the
  induced map on 1-forms (`d = 1`: the `z`-chart; `d = -1`: the `w`-chart);
* `residueLin A : overlapOneForms A →ₗ[A] A` — **the residue functional**,
  `HodgePilot.ContentAnchor.residue` (the `T⁰`-coefficient of the Euler
  lift) packaged as an `A`-linear functional, keyed so that `dz/z` has
  residue `1` (`residueLin_dlog_tUnit`); `residue_mk_single` is the explicit
  generator formula;
* `residueLin_zChart` / `residueLin_wChart` / `residueLin_chartRes` — **a
  1-form extending to either chart has residue zero** (the polynomial-tail
  argument, sign-uniform in the chart exponent `d`);
* `chartDifference A : chartOneForms A × chartOneForms A →ₗ[A]
  overlapOneForms A` — the difference map `(a, b) ↦ res₀ a − res₁ b` of the
  two restriction maps;
* `dlog_tUnit_not_mem_range_chartDifference` — **the Step-1 theorem**: the
  residue functional kills the image of the difference map
  (`residueLin_chartDifference`), and therefore `dz/z`
  (`HodgePilot.DLog.dlog` at the coordinate unit `tUnit`) is **not** in the
  image of the difference map, over every nontrivial commutative base;
* `residueCokernel` / `edgeClass` / `edgeClass_ne_zero` /
  `nontrivial_edgeCokernel` — the induced functional on the cokernel of the
  difference map, with the class of `dz/z` a nonzero element of the
  cokernel (value `1` under the induced functional);
* instantiations at the tower's base field `ℂ`
  (`dlog_not_mem_range_chartDifferenceC`, `edgeClassC_ne_zero`).

## What this is, and what it is not

Everything in this module is a ring-level statement about the presented
degree-1 Kähler forms of the three named rings above and about explicit
`A`-linear maps between them.  The three rings are classically the two
affine chart coordinate rings of the projective line and their overlap, and
the difference map is classically the degree-1 edge of a two-chart
Mayer–Vietoris comparison — **but no scheme, no ℙ¹ object, no sheaf, no
site, no hypercohomology, and no Mayer–Vietoris statement of any kind is
constructed, stated, or claimed here**.  The nonvanishing statements are
about the presented module of 1-forms and about the cokernel of an explicit
linear map; **no nonvanishing of any cohomology group is claimed**.  This
module is exactly the ring-level input that a future graded-level rung
would consume; that rung does not exist in this development.  No comparison
with any other cohomology theory is stated or implied.  Nothing here makes
the Hodge conjecture statable.

## Credits

The presented de Rham complex and its degree-≤1 identifications are
`HodgePilot.DeRham` (on Mathlib's Kähler-differential presentation by
A. Cavalleri and A. Yang); the Euler derivation, the residue and the
`dz/z`-calibration are `HodgePilot.ContentAnchor`; `dlog` is
`HodgePilot.DLog`; the Laurent polynomial API is the pinned Mathlib's
(`Mathlib.Algebra.Polynomial.Laurent`, D. Testa and others).  The residue
argument is classical (a 1-form regular at `0` or at `∞` has zero residue,
executed as finite support combinatorics on Laurent coefficients).
-/

noncomputable section

namespace HodgePilot

namespace TwoChartResidue

open LaurentPolynomial KaehlerDifferential HodgePilot.DeRham HodgePilot.ContentAnchor
open scoped Polynomial

universe u

variable (A : Type u) [CommRing A]

/-! ## 1. The chart triple and its degree-1 de Rham data

The two charts share the coordinate ring spelling `A[X]`; they are
distinguished by their embeddings into the overlap ring: `chartEmbed A 1`
sends the chart coordinate to `z = T`, `chartEmbed A (-1)` sends it to
`w = T⁻¹`. -/

/-- Degree-1 presented de Rham forms of a chart polynomial ring `A[X]`
(`Ω¹_{A[z]/A}`, and, through the second embedding, `Ω¹_{A[w]/A}`). -/
abbrev chartOneForms : Type u := DR A A[X] 1

/-- Degree-1 presented de Rham forms of the overlap Laurent ring
`A[T;T⁻¹]` (classically `Ω¹` of `A[z][1/z]`). -/
abbrev overlapOneForms : Type u := DR A A[T;T⁻¹] 1

/-- The chart embedding `A[X] →ₐ[A] A[T;T⁻¹]`, `X ↦ T^d`.  At `d = 1` this
is the first (`z`-)chart inclusion, at `d = -1` the second (`w`-)chart
inclusion `w ↦ 1/z`. -/
def chartEmbed (d : ℤ) : A[X] →ₐ[A] A[T;T⁻¹] :=
  Polynomial.aeval (T d)

theorem chartEmbed_X (d : ℤ) : chartEmbed A d Polynomial.X = T d := by
  show Polynomial.aeval (T d) Polynomial.X = T d
  rw [Polynomial.aeval_X]

/-- Transition receipt: the images of the two chart coordinates multiply to
`1` in the overlap ring — `z · w = 1`, i.e. `w = 1/z`. -/
theorem chartEmbed_transition :
    chartEmbed A 1 Polynomial.X * chartEmbed A (-1) Polynomial.X = 1 := by
  rw [chartEmbed_X, chartEmbed_X, ← T_add, show (1 : ℤ) + -1 = 0 by norm_num,
    T_zero]

/-- The restriction map on degree-1 forms induced by the chart embedding:
the de Rham functoriality map of `chartEmbed A d`.  At `d = 1` this is the
restriction from the `z`-chart to the overlap, at `d = -1` from the
`w`-chart. -/
def chartRes (d : ℤ) : chartOneForms A →ₗ[A] overlapOneForms A :=
  DeRham.map (chartEmbed A d) 1

/-! ## 2. Support bounds: chart images have one-sided Laurent tails

The image of `A[X]` under `chartEmbed A d` is supported in the exponents
`{k·d : k ∈ ℕ}` — nonnegative degrees for the `z`-chart, nonpositive for
the `w`-chart, uniformly in the sign. -/

theorem chartEmbed_support (d : ℤ) (p : A[X]) :
    ∀ m ∈ (chartEmbed A d p).support, ∃ k : ℕ, m = (k : ℤ) * d := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
      intro m hm
      rw [map_add] at hm
      rcases Finset.mem_union.mp (Finsupp.support_add hm) with h | h
      · exact hp m h
      · exact hq m h
  | monomial n a =>
      intro m hm
      have he : chartEmbed A d ((Polynomial.monomial n) a) =
          AddMonoidAlgebra.single ((n : ℤ) * d) a := by
        show Polynomial.aeval (T d) ((Polynomial.monomial n) a) = _
        rw [Polynomial.aeval_monomial, T_pow, ← C_eq_algebraMap,
          ← single_eq_C_mul_T]
      rw [he] at hm
      have h1 := Finsupp.support_single_subset hm
      rw [Finset.mem_singleton] at h1
      exact ⟨n, h1⟩

/-! ## 3. The Euler weighting pointwise, and the coefficient-kill lemma -/

/-- The Euler weighting acts diagonally on coefficients:
`(θ f)ₘ = m · fₘ`. -/
theorem eulerFun_apply (f : A[T;T⁻¹]) (m : ℤ) :
    eulerFun A f m = (m : A) * f m := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero =>
      rw [eulerFun_zero]
      show (0 : A) = (m : A) * (0 : A)
      rw [mul_zero]
  | add f g hf hg =>
      rw [eulerFun_add]
      have h1 : (eulerFun A f + eulerFun A g) m =
          eulerFun A f m + eulerFun A g m := Finsupp.add_apply _ _ _
      have h2 : (f + g) m = f m + g m := Finsupp.add_apply _ _ _
      rw [h1, h2, hf, hg, mul_add]
  | single n a =>
      rw [eulerFun_single]
      rcases eq_or_ne n m with rfl | hn
      · rw [Finsupp.single_eq_same, Finsupp.single_eq_same]
      · rw [Finsupp.single_eq_of_ne' hn, Finsupp.single_eq_of_ne' hn, mul_zero]

/-- **The coefficient-kill lemma**, sign-uniform in the chart exponent `d`:
if `x` and `y` are both supported in `{k·d : k ∈ ℕ}` for some nonzero `d`,
then `x · θ(y)` has vanishing `T⁰`-coefficient (its support avoids `0`,
because the Euler weighting kills the degree-0 slot and the remaining
exponents all point strictly to one side). -/
theorem mul_eulerFun_apply_zero {d : ℤ} (hd : d ≠ 0) (x y : A[T;T⁻¹])
    (hx : ∀ m ∈ x.support, ∃ k : ℕ, m = (k : ℤ) * d)
    (hy : ∀ m ∈ y.support, ∃ k : ℕ, m = (k : ℤ) * d) :
    (x * eulerFun A y) 0 = 0 := by
  by_contra h
  have h0 : (0 : ℤ) ∈ (x * eulerFun A y).support := Finsupp.mem_support_iff.mpr h
  rcases Finset.mem_add.mp (AddMonoidAlgebra.support_mul x (eulerFun A y) h0)
    with ⟨p, hp, q, hq, hpq⟩
  have hq0 : q ≠ 0 := by
    rintro rfl
    exact Finsupp.mem_support_iff.mp hq (eulerFun_apply_zero A y)
  have hqy : q ∈ y.support := by
    rw [Finsupp.mem_support_iff] at hq ⊢
    intro hy0
    exact hq (by rw [eulerFun_apply, hy0, mul_zero])
  obtain ⟨kp, rfl⟩ := hx p hp
  obtain ⟨kq, hkq⟩ := hy q hqy
  have hsum : ((kp : ℤ) + (kq : ℤ)) * d = 0 := by
    rw [add_mul, ← hkq]
    exact hpq
  rcases mul_eq_zero.mp hsum with hk | hd'
  · have hkq0 : (kq : ℤ) = 0 := by omega
    exact hq0 (by rw [hkq, hkq0, zero_mul])
  · exact hd hd'

/-! ## 4. The residue functional, packaged as an `A`-linear functional -/

/-- Additivity of the residue of `HodgePilot.ContentAnchor`. -/
theorem residue_add (x y : overlapOneForms A) :
    ContentAnchor.residue A (x + y) =
      ContentAnchor.residue A x + ContentAnchor.residue A y := by
  show (eulerDerivation A).liftKaehlerDifferential
      (drOneEquiv A A[T;T⁻¹] (x + y)) 0 =
    ContentAnchor.residue A x + ContentAnchor.residue A y
  rw [map_add, map_add]
  exact Finsupp.add_apply _ _ _

/-- `A`-homogeneity of the residue of `HodgePilot.ContentAnchor`. -/
theorem residue_smul (c : A) (ω : overlapOneForms A) :
    ContentAnchor.residue A (c • ω) = c * ContentAnchor.residue A ω := by
  have hC : algebraMap A A[T;T⁻¹] c = AddMonoidAlgebra.single (0 : ℤ) c := by
    rw [← C_eq_algebraMap, single_eq_C_mul_T, T_zero, mul_one]
  show (eulerDerivation A).liftKaehlerDifferential
      (drOneEquiv A A[T;T⁻¹] (c • ω)) 0 = c * ContentAnchor.residue A ω
  rw [← algebraMap_smul A[T;T⁻¹] c ω, map_smul, map_smul, smul_eq_mul, hC,
    AddMonoidAlgebra.single_zero_mul_apply]
  rfl

/-- **The residue functional** on degree-1 forms of the overlap ring, as an
`A`-linear functional: `HodgePilot.ContentAnchor.residue` (the
`T⁰`-coefficient of the Euler lift), keyed so that `dz/z` has residue `1`
(`residueLin_dlog_tUnit`). -/
def residueLin : overlapOneForms A →ₗ[A] A where
  toFun := ContentAnchor.residue A
  map_add' := residue_add A
  map_smul' c ω := by
    rw [RingHom.id_apply, smul_eq_mul]
    exact residue_smul A c ω

@[simp] theorem residueLin_apply (ω : overlapOneForms A) :
    residueLin A ω = ContentAnchor.residue A ω := rfl

/-- The calibration key: `residueLin (dz/z) = 1` (restating
`HodgePilot.ContentAnchor.residue_dlog_tUnit` at the linear packaging). -/
theorem residueLin_dlog_tUnit :
    residueLin A (DLog.dlog A A[T;T⁻¹] (tUnit A)) = 1 :=
  residue_dlog_tUnit A

/-- The explicit generator formula for the residue: on the presented class
of `single t s` (that is, `s • d(t 0)`), the residue is the
`T⁰`-coefficient of `s · θ(t 0)`. -/
theorem residue_mk_single (t : Fin 1 → A[T;T⁻¹]) (s : A[T;T⁻¹]) :
    ContentAnchor.residue A (Submodule.Quotient.mk (Finsupp.single t s)) =
      (s * eulerFun A (t 0)) 0 := by
  show (eulerDerivation A).liftKaehlerDifferential
      (drOneEquiv A A[T;T⁻¹] (Submodule.Quotient.mk (Finsupp.single t s))) 0 =
    (s * eulerFun A (t 0)) 0
  rw [drOneEquiv_mk_single, map_smul, Derivation.liftKaehlerDifferential_comp_D,
    eulerDerivation_apply, smul_eq_mul]

/-! ## 5. Forms extending to a chart have residue zero -/

/-- **A 1-form extending to a chart has residue zero**, uniformly in the
chart exponent: the residue functional vanishes on the image of
`chartRes A d` for every nonzero `d`.  This is the classical
polynomial-tail argument in each chart variable, executed as support
combinatorics. -/
theorem residueLin_chartRes (d : ℤ) (hd : d ≠ 0) (ω : chartOneForms A) :
    residueLin A (chartRes A d ω) = 0 := by
  obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ ω
  induction w using Finsupp.induction_linear with
  | zero => rw [Submodule.Quotient.mk_zero, map_zero, map_zero]
  | add f g hf hg =>
      rw [Submodule.Quotient.mk_add, map_add, map_add, hf, hg, add_zero]
  | single t s =>
      show ContentAnchor.residue A (DeRham.map (chartEmbed A d) 1
        (Submodule.Quotient.mk (Finsupp.single t s))) = 0
      rw [map_mk_single, residue_mk_single]
      have hcomp : (⇑(chartEmbed A d) ∘ t) 0 = chartEmbed A d (t 0) := rfl
      rw [hcomp]
      exact mul_eulerFun_apply_zero A hd _ _
        (chartEmbed_support A d s) (chartEmbed_support A d (t 0))

/-- A 1-form extending to the `z`-chart (regular at `0`, classically) has
residue zero. -/
theorem residueLin_zChart (ω : chartOneForms A) :
    residueLin A (chartRes A 1 ω) = 0 :=
  residueLin_chartRes A 1 one_ne_zero ω

/-- A 1-form extending to the `w`-chart (regular at `∞`, classically) has
residue zero. -/
theorem residueLin_wChart (ω : chartOneForms A) :
    residueLin A (chartRes A (-1) ω) = 0 :=
  residueLin_chartRes A (-1) (neg_ne_zero.mpr one_ne_zero) ω

/-! ## 6. The two-chart difference map and the Step-1 theorem -/

/-- **The two-chart difference map** on degree-1 forms,
`(a, b) ↦ res₀ a − res₁ b`: the difference of the two restriction maps into
the overlap.  (Classically this is the degree-1 edge of a two-chart
Mayer–Vietoris comparison; no Mayer–Vietoris statement is made in this
development — this is a plain `A`-linear map between presented modules.) -/
def chartDifference :
    chartOneForms A × chartOneForms A →ₗ[A] overlapOneForms A :=
  LinearMap.coprod (chartRes A 1) (- chartRes A (-1))

theorem chartDifference_apply (a b : chartOneForms A) :
    chartDifference A (a, b) = chartRes A 1 a - chartRes A (-1) b := by
  show LinearMap.coprod (chartRes A 1) (- chartRes A (-1)) (a, b) =
    chartRes A 1 a - chartRes A (-1) b
  rw [LinearMap.coprod_apply, LinearMap.neg_apply, ← sub_eq_add_neg]

/-- **The residue functional kills the image of the difference map**: both
components extend to a chart, so both residues vanish. -/
theorem residueLin_chartDifference (x : chartOneForms A × chartOneForms A) :
    residueLin A (chartDifference A x) = 0 := by
  obtain ⟨a, b⟩ := x
  rw [chartDifference_apply, map_sub, residueLin_zChart, residueLin_wChart,
    sub_zero]

/-- **The Step-1 theorem**: over every nontrivial commutative base, `dz/z`
is not in the image of the two-chart difference map — its residue is `1`,
while every form in the image has residue `0`.  (This is the ring-level
input a future graded-level rung would consume; no cohomological statement
is made here.) -/
theorem dlog_tUnit_not_mem_range_chartDifference [Nontrivial A] :
    DLog.dlog A A[T;T⁻¹] (tUnit A) ∉ LinearMap.range (chartDifference A) := by
  rintro ⟨x, hx⟩
  have h := residueLin_chartDifference A x
  rw [hx, residueLin_apply, residue_dlog_tUnit] at h
  exact one_ne_zero h

/-! ## 7. The induced functional on the cokernel of the difference map -/

/-- The cokernel of the two-chart difference map, as an `A`-module: the
overlap 1-forms modulo those extending to a chart (difference form).  This
is a named quotient of presented modules; **no cohomology group is
constructed or claimed**. -/
abbrev edgeCokernel : Type u :=
  overlapOneForms A ⧸ LinearMap.range (chartDifference A)

theorem range_chartDifference_le_ker_residueLin :
    LinearMap.range (chartDifference A) ≤ LinearMap.ker (residueLin A) := by
  rintro x ⟨y, rfl⟩
  exact LinearMap.mem_ker.mpr (residueLin_chartDifference A y)

/-- **The induced residue functional on the cokernel** of the two-chart
difference map. -/
def residueCokernel : edgeCokernel A →ₗ[A] A :=
  Submodule.liftQ _ (residueLin A) (range_chartDifference_le_ker_residueLin A)

/-- The class of `dz/z` in the cokernel of the two-chart difference map. -/
def edgeClass : edgeCokernel A :=
  Submodule.Quotient.mk (DLog.dlog A A[T;T⁻¹] (tUnit A))

/-- The nonvanishing receipt: the induced functional takes the value `1` on
the class of `dz/z`. -/
theorem residueCokernel_edgeClass : residueCokernel A (edgeClass A) = 1 := by
  show residueLin A (DLog.dlog A A[T;T⁻¹] (tUnit A)) = 1
  exact residueLin_dlog_tUnit A

/-- The class of `dz/z` in the cokernel of the two-chart difference map is
nonzero, over every nontrivial commutative base. -/
theorem edgeClass_ne_zero [Nontrivial A] : edgeClass A ≠ 0 := by
  intro h0
  have h := residueCokernel_edgeClass A
  rw [h0, map_zero] at h
  exact one_ne_zero h.symm

/-- The cokernel of the two-chart difference map is a nontrivial `A`-module
(witness: the class of `dz/z`). -/
theorem nontrivial_edgeCokernel [Nontrivial A] :
    Nontrivial (edgeCokernel A) :=
  nontrivial_of_ne _ _ (edgeClass_ne_zero A)

/-! ## 8. Instantiation at the tower's base field `ℂ` -/

/-- Over `ℂ`: `dz/z` is not in the image of the two-chart difference map on
degree-1 Kähler forms of `ℂ[z]`, `ℂ[w]`, `ℂ[z][1/z]`. -/
theorem dlog_not_mem_range_chartDifferenceC :
    DLog.dlog ℂ ℂ[T;T⁻¹] (tUnit ℂ) ∉ LinearMap.range (chartDifference ℂ) :=
  dlog_tUnit_not_mem_range_chartDifference ℂ

/-- Over `ℂ`: the class of `dz/z` in the cokernel of the two-chart
difference map is nonzero. -/
theorem edgeClassC_ne_zero : edgeClass ℂ ≠ 0 :=
  edgeClass_ne_zero ℂ

end TwoChartResidue

end HodgePilot
