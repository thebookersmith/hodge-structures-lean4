import HodgePilot.DLog
import HodgePilot.CoeffAnchors
import HodgePilot.ChartsStandardSmooth

/-! # The content anchor: `H¹_dR` of the multiplicative group is nontrivial,
with `dz/z` a nonzero witness

This module closes the positive-degree calibration gap of the statement
tower (finding NEEDS-ANCHOR-A of the 2026-07-13 program-level audit): it
instantiates the constructed algebraic de Rham theory on a **named
variety** — the multiplicative group `𝔾ₘ`, with coordinate ring the Laurent
polynomial algebra `A[T;T⁻¹]` (the pin's coordinate Hopf algebra of `𝔾ₘ`,
the Tate-anchor target of `HodgePilot.CoeffAnchors`) — and proves a
**nontriviality theorem in positive degree**: the first algebraic de Rham
cohomology `H¹_dR(𝔾ₘ/A)` is nonzero, with the logarithmic differential
`dz/z = dlog T` (`HodgePilot.DLog.dlog` at the unit `T`) a nonzero witness
class.  The proof is the classical algebraic residue, executed as finite
combinatorics on Laurent coefficients: the coefficient-extraction functional
`ω ↦ (θ-lift of ω)₀` — with `θ = T·d/dT` the Euler derivation — kills every
exact 1-form and sends `dz/z` to `1`.  No analysis, no integration, no
topology appears anywhere.

## Main definitions and results

* `HodgePilot.ContentAnchor.eulerDerivation` — the Euler derivation
  `θ = T·d/dT : a·Tⁿ ↦ n·a·Tⁿ` on `A[T;T⁻¹]`, an `A`-derivation;
* `HodgePilot.ContentAnchor.residue` — the residue functional on degree-1
  presented de Rham forms `Ω¹_{A[T;T⁻¹]/A}` (`DeRham.DR A A[T;T⁻¹] 1`):
  the `T⁰`-coefficient of the image under the Kähler lift of `θ`
  (classically, this computes the `a₋₁`-coefficient functional `f dg ↦
  (f·g')₋₁`; only the Lean definition is claimed), with `residue_d`
  (exact forms have residue zero) and
  `residue_dlog_tUnit` (`residue (dz/z) = 1`);
* `HodgePilot.ContentAnchor.dlog_tUnit_not_exact` — **non-exactness**:
  `dz/z ∈ Ω¹_{A[T;T⁻¹]/A}` is closed (`HodgePilot.DLog.d_dlog`) and is not
  the differential of any 0-form, over every nontrivial commutative base;
* `HodgePilot.ContentAnchor.unitCohomologyClass` — for any commutative
  `A`-algebra `B` and unit `u : Bˣ`, the class of `dlog u` in
  `H¹_dR(B/A) = HodgePilot.deRhamCohomology A B 1`, through the explicit
  kernel-mod-image presentation of the homology of the de Rham complex;
  `unitCohomologyClass_ne_zero` derives its nonvanishing from ring-level
  non-exactness of `dlog u`;
* `HodgePilot.ContentAnchor.laurentAnchorClass` /
  `laurentAnchorClass_ne_zero` / `nontrivial_laurentH1` — **the anchor**:
  the class of `dz/z` in `H¹_dR(𝔾ₘ/A)` is nonzero and `H¹_dR(𝔾ₘ/A)` is
  nontrivial, for every nontrivial commutative ring `A`; instantiated at
  `A = ℚ` and at the tower's base `A = ℂ`
  (`laurentAnchorClassRat_ne_zero`, `laurentAnchorClassC_ne_zero`).

The `𝔾ₘ` coordinate ring appears in this development in two named
presentations, and the anchor reaches both: the Laurent Hopf algebra above
(the `HodgePilot.CoeffAnchors` Tate-anchor target), and — in the
`GmRing` section below — the standard-smooth chart presentation
`ℂ[x,y]/(x·y−1)` of `HodgePilot.ChartsStandardSmooth` (the tower's manifold
anchor `𝔾ₘ`), transported along the coordinate identification
`ℂ[x,y]/(x·y−1) ≃ₐ[ℂ] ℂ[T;T⁻¹]` constructed here.

## What this anchors, and what it does not

The carrier `HodgePilot.deRhamCohomology A B 1` is the cohomology of the
ring-level de Rham complex `HodgePilot.deRhamComplex` — the exact object
from which the tower's de Rham **sheaf** on the small affine Zariski site is
built section-by-section (`HodgePilot.DeRhamPresheaf.presheafOpens` has
`U ↦ DR R (Sec φ U) p` definitionally, and
`HodgePilot.DeRhamSheaf.deRhamSheaf` is that presheaf with its sheaf
condition proved).  This theorem therefore calibrates the tower's de Rham
carriers at the level where they are constructed: on `𝔾ₘ` the tower's
degree-1 forms contain a closed, non-exact class in cohomological degree 1,
so the constructed de Rham theory is **not degenerately trivial in positive
degree** on the schemes the construction actually reaches.

**Not claimed, anywhere:** no statement is made about the scheme-level
hypercohomology `HodgePilot.DeRhamSheaf.hyperHdR` of `𝔾ₘ` (relating the
cohomology of global sections to hypercohomology is an affine-descent
statement — compare the S5 acyclicity engine of the P4-`Prop`
(`SingularSheafComparison`) campaign — and is
untouched here); no Betti-side or constant-sheaf-cohomology statement is
made; no comparison theorem with any other cohomology theory is stated,
implied, or approached; no degeneration statement is made; no Hodge-
theoretic statement of any kind is made.  Nothing here makes the Hodge
conjecture statable.

## Credits

The presented de Rham complex and its degree-≤1 identifications are
`HodgePilot.DeRham` (on Mathlib's Kähler-differential presentation by
A. Cavalleri and A. Yang); `dlog` is `HodgePilot.DLog`; the Laurent
polynomial API and its Hopf structure are the pinned Mathlib's
(`Mathlib.Algebra.Polynomial.Laurent`, D. Testa and others); the universal
property of Kähler differentials (`Derivation.liftKaehlerDifferential`) is
Mathlib's; the homology presentation of `ModuleCat`-valued short complexes
is J. Riou's.  The residue argument itself is classical (the algebraic
residue on `𝔾ₘ`).
-/

noncomputable section

namespace HodgePilot

namespace ContentAnchor

open LaurentPolynomial KaehlerDifferential HodgePilot.DeRham

universe u v

/-! ## 1. The Euler derivation `θ = T·d/dT` on Laurent polynomials

On the additive monoid algebra `A[T;T⁻¹] = AddMonoidAlgebra A ℤ` the Euler
derivation is diagonal: it multiplies the coefficient of `Tⁿ` by `n`.  All
coefficient arithmetic below is written with the integer cast `(n : A)`
and ring multiplication — no `ℤ`-scalar action on the algebra appears, so
no scalar-action diamonds can arise. -/

section Euler

variable (A : Type u) [CommRing A]

/-- The Euler weighting `θ = T·d/dT` on Laurent polynomials, as a bare
function: `a·Tⁿ ↦ (n·a)·Tⁿ` coefficientwise. -/
def eulerFun (f : A[T;T⁻¹]) : A[T;T⁻¹] :=
  f.sum fun n a => AddMonoidAlgebra.single n ((n : A) * a)

theorem eulerFun_zero : eulerFun A 0 = 0 :=
  Finsupp.sum_zero_index

theorem eulerFun_single (n : ℤ) (a : A) :
    eulerFun A (AddMonoidAlgebra.single n a) =
      AddMonoidAlgebra.single n ((n : A) * a) :=
  AddMonoidAlgebra.sum_single_index
    (by rw [mul_zero, AddMonoidAlgebra.single_zero])

theorem eulerFun_add (f g : A[T;T⁻¹]) :
    eulerFun A (f + g) = eulerFun A f + eulerFun A g :=
  Finsupp.sum_add_index'
    (fun n => by rw [mul_zero, AddMonoidAlgebra.single_zero])
    (fun n a b => by rw [mul_add, AddMonoidAlgebra.single_add])

theorem eulerFun_smul (c : A) (f : A[T;T⁻¹]) :
    eulerFun A (c • f) = c • eulerFun A f := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => rw [smul_zero, eulerFun_zero, smul_zero]
  | add f g hf hg =>
      rw [smul_add, eulerFun_add, hf, hg, eulerFun_add, smul_add]
  | single m a =>
      rw [AddMonoidAlgebra.smul_single, eulerFun_single, eulerFun_single,
        AddMonoidAlgebra.smul_single]
      congr 1
      rw [smul_eq_mul, smul_eq_mul]
      ring

/-- The Leibniz rule for the Euler weighting on a product of monomials:
pure coefficient combinatorics (`(m+n)·ab = a·(n·b) + b·(m·a)`). -/
theorem eulerFun_single_mul_single (m n : ℤ) (a b : A) :
    eulerFun A (AddMonoidAlgebra.single m a * AddMonoidAlgebra.single n b) =
      AddMonoidAlgebra.single m a * eulerFun A (AddMonoidAlgebra.single n b) +
        AddMonoidAlgebra.single n b * eulerFun A (AddMonoidAlgebra.single m a) := by
  rw [AddMonoidAlgebra.single_mul_single, eulerFun_single, eulerFun_single,
    eulerFun_single, AddMonoidAlgebra.single_mul_single,
    AddMonoidAlgebra.single_mul_single, show n + m = m + n from add_comm n m,
    ← AddMonoidAlgebra.single_add]
  congr 1
  push_cast
  ring

theorem eulerFun_mul_single (n : ℤ) (b : A) (f : A[T;T⁻¹]) :
    eulerFun A (f * AddMonoidAlgebra.single n b) =
      f * eulerFun A (AddMonoidAlgebra.single n b) +
        AddMonoidAlgebra.single n b * eulerFun A f := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => rw [zero_mul, eulerFun_zero, zero_mul, mul_zero, add_zero]
  | add f g hf hg =>
      rw [add_mul, eulerFun_add, hf, hg, eulerFun_add]
      ring
  | single m a => exact eulerFun_single_mul_single A m n a b

/-- The Leibniz rule for the Euler weighting. -/
theorem eulerFun_mul (f g : A[T;T⁻¹]) :
    eulerFun A (f * g) = f * eulerFun A g + g * eulerFun A f := by
  induction g using AddMonoidAlgebra.induction_linear with
  | zero => rw [mul_zero, eulerFun_zero, mul_zero, zero_mul, add_zero]
  | add g₁ g₂ h₁ h₂ =>
      rw [mul_add, eulerFun_add, h₁, h₂, eulerFun_add]
      ring
  | single n b => exact eulerFun_mul_single A n b f

/-- The Euler weighting as an `A`-linear endomorphism of `A[T;T⁻¹]`. -/
def eulerLin : A[T;T⁻¹] →ₗ[A] A[T;T⁻¹] where
  toFun := eulerFun A
  map_add' := eulerFun_add A
  map_smul' c f := by rw [RingHom.id_apply]; exact eulerFun_smul A c f

/-- **The Euler derivation** `θ = T·d/dT` on the Laurent polynomial algebra:
the `A`-derivation of `A[T;T⁻¹]` with `θ(a·Tⁿ) = (n·a)·Tⁿ`. -/
def eulerDerivation : Derivation A A[T;T⁻¹] A[T;T⁻¹] where
  toLinearMap := eulerLin A
  map_one_eq_zero' := by
    show eulerFun A 1 = 0
    rw [AddMonoidAlgebra.one_def, eulerFun_single, Int.cast_zero, zero_mul,
      AddMonoidAlgebra.single_zero]
  leibniz' f g := by
    show eulerFun A (f * g) = f • eulerFun A g + g • eulerFun A f
    rw [smul_eq_mul, smul_eq_mul]
    exact eulerFun_mul A f g

theorem eulerDerivation_apply (f : A[T;T⁻¹]) :
    eulerDerivation A f = eulerFun A f := rfl

/-- The Euler weighting has vanishing `T⁰`-coefficient: the degree-0 slot
gets weight `0`.  This single computation is what makes every exact 1-form
residue-free. -/
theorem eulerFun_apply_zero (f : A[T;T⁻¹]) : eulerFun A f 0 = 0 := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => rw [eulerFun_zero]; rfl
  | add f g hf hg =>
      have hadd : (eulerFun A f + eulerFun A g) 0 = eulerFun A f 0 + eulerFun A g 0 :=
        Finsupp.add_apply _ _ _
      rw [eulerFun_add, hadd, hf, hg, add_zero]
  | single n a =>
      rw [eulerFun_single]
      rcases eq_or_ne n 0 with rfl | hn
      · rw [Int.cast_zero, zero_mul, AddMonoidAlgebra.single_zero]; rfl
      · exact Finsupp.single_eq_of_ne' hn

end Euler

/-! ## 2. The residue functional on degree-1 de Rham forms

Composing the Kähler lift of the Euler derivation with the
`T⁰`-coefficient gives the classical algebraic residue: for `ω = f·dg` one
has `residue ω = (f·T·g')₀ = (f·g')₋₁`.  It kills every exact form
(`residue_d`) because the Euler weighting has no `T⁰`-coefficient, and it
takes the value `1` on `dz/z` (`residue_dlog_tUnit`). -/

section Residue

variable (A : Type u) [CommRing A]

/-- The unit `T` of the Laurent polynomial algebra (the coordinate `z` of
`𝔾ₘ`), with inverse `T⁻¹`. -/
def tUnit : (A[T;T⁻¹])ˣ where
  val := T 1
  inv := T (-1)
  val_inv := by
    rw [← T_add, show (1 : ℤ) + -1 = 0 by norm_num, T_zero]
  inv_val := by
    rw [← T_add, show (-1 : ℤ) + 1 = 0 by norm_num, T_zero]

@[simp] theorem tUnit_val : ((tUnit A : (A[T;T⁻¹])ˣ) : A[T;T⁻¹]) = T 1 := rfl

/-- **The residue functional** on presented degree-1 de Rham forms of the
Laurent polynomial algebra: the `T⁰`-coefficient of the image under the
Kähler lift of the Euler derivation.  (Classically this computes `f·dg ↦`
the `T⁻¹`-coefficient of `f·g'`; only the Lean definition is claimed.) -/
def residue (ω : DR A A[T;T⁻¹] 1) : A :=
  (eulerDerivation A).liftKaehlerDifferential (drOneEquiv A A[T;T⁻¹] ω) 0

/-- **Exact forms have residue zero.** -/
theorem residue_d (x : DR A A[T;T⁻¹] 0) :
    residue A (DeRham.d A A[T;T⁻¹] 0 x) = 0 := by
  show (eulerDerivation A).liftKaehlerDifferential
      (drOneEquiv A A[T;T⁻¹] (DeRham.d A A[T;T⁻¹] 0 x)) 0 = 0
  rw [drOneEquiv_d, Derivation.liftKaehlerDifferential_comp_D]
  exact eulerFun_apply_zero A _

/-- The Euler derivation fixes the coordinate: `θ(T) = T`. -/
theorem eulerDerivation_T_one : eulerDerivation A (T 1) = (T 1 : A[T;T⁻¹]) := by
  show eulerFun A (AddMonoidAlgebra.single (1 : ℤ) (1 : A)) = T 1
  rw [eulerFun_single, Int.cast_one, one_mul]
  rfl

/-- **The residue of `dz/z` is `1`.** -/
theorem residue_dlog_tUnit :
    residue A (DLog.dlog A A[T;T⁻¹] (tUnit A)) = 1 := by
  show (eulerDerivation A).liftKaehlerDifferential
      (drOneEquiv A A[T;T⁻¹] (DLog.dlog A A[T;T⁻¹] (tUnit A))) 0 = 1
  have h1 : DLog.dlog A A[T;T⁻¹] (tUnit A) =
      (T (-1) : A[T;T⁻¹]) •
        DeRham.gen A A[T;T⁻¹] (DLog.konst A[T;T⁻¹] (T 1)) := rfl
  have h2 : drOneEquiv A A[T;T⁻¹]
      (DeRham.gen A A[T;T⁻¹] (DLog.konst A[T;T⁻¹] (T 1))) =
        D A A[T;T⁻¹] (T 1) := by
    have h := drOneEquiv_mk_single A A[T;T⁻¹] (DLog.konst A[T;T⁻¹] (T 1)) 1
    rw [one_smul] at h
    exact h
  rw [h1, map_smul, h2, map_smul, Derivation.liftKaehlerDifferential_comp_D,
    eulerDerivation_T_one, smul_eq_mul, ← T_add,
    show (-1 : ℤ) + 1 = 0 by norm_num, T_zero]
  exact Finsupp.single_eq_same

/-- **Non-exactness of `dz/z`**: over a nontrivial commutative base, the
closed 1-form `dlog T = dz/z` (closedness is `HodgePilot.DLog.d_dlog`) is
not the differential of any 0-form.  The classical content: `dz/z` has
residue `1`, exact forms have residue `0`. -/
theorem dlog_tUnit_not_exact [Nontrivial A] :
    DLog.dlog A A[T;T⁻¹] (tUnit A) ∉
      LinearMap.range (DeRham.d A A[T;T⁻¹] 0) := by
  rintro ⟨x, hx⟩
  have h := residue_d A x
  rw [hx, residue_dlog_tUnit] at h
  exact one_ne_zero h

end Residue

/-! ## 3. From non-exactness to a nonzero cohomology class

Generic packaging, for any commutative `A`-algebra `B` and unit `u : Bˣ`:
`dlog u` is a cycle of the de Rham complex (`HodgePilot.DLog.d_dlog`), its
class in the explicit kernel-mod-image presentation of
`H¹_dR(B/A) = HodgePilot.deRhamCohomology A B 1` is constructed, and its
nonvanishing reduces to ring-level non-exactness of `dlog u`. -/

section H1Class

open CategoryTheory

variable (A : Type u) [CommRing A] (B : Type v) [CommRing B] [Algebra A B]

theorem deRhamSc'_f :
    ((deRhamComplex A B).sc' 0 1 2).f = ModuleCat.ofHom (DeRham.d A B 0) :=
  deRhamComplex_d A B 0

theorem deRhamSc'_g :
    ((deRhamComplex A B).sc' 0 1 2).g = ModuleCat.ofHom (DeRham.d A B 1) :=
  deRhamComplex_d A B 1

/-- `dlog u` as a cycle of the de Rham complex in degree 1. -/
def unitCycle (u : Bˣ) :
    LinearMap.ker ((deRhamComplex A B).sc' 0 1 2).g.hom :=
  ⟨DLog.dlog A B u, by
    rw [LinearMap.mem_ker]
    have hgd := congrArg
      (fun q : ((deRhamComplex A B).sc' 0 1 2).X₂ ⟶
          ((deRhamComplex A B).sc' 0 1 2).X₃ => q.hom (DLog.dlog A B u))
      (deRhamSc'_g A B)
    exact hgd.trans (DLog.d_dlog A B u)⟩

/-- The class of `dlog u` in the explicit kernel-mod-image presentation of
the degree-1 homology of the de Rham complex. -/
abbrev unitClass (u : Bˣ) :
    ((deRhamComplex A B).sc' 0 1 2).moduleCatLeftHomologyData.H :=
  Submodule.Quotient.mk (unitCycle A B u)

/-- If `dlog u` is not exact at ring level, its explicit homology class is
nonzero. -/
theorem unitClass_ne_zero (u : Bˣ)
    (h : DLog.dlog A B u ∉ LinearMap.range (DeRham.d A B 0)) :
    unitClass A B u ≠ 0 := by
  intro h0
  have h0' : (Submodule.Quotient.mk (unitCycle A B u) :
      _ ⧸ LinearMap.range ((deRhamComplex A B).sc' 0 1 2).moduleCatToCycles) = 0 := h0
  rw [Submodule.Quotient.mk_eq_zero] at h0'
  obtain ⟨x, hx⟩ := h0'
  apply h
  have hval : ((deRhamComplex A B).sc' 0 1 2).f.hom x = DLog.dlog A B u :=
    congrArg Subtype.val hx
  have hfd := congrArg
    (fun q : ((deRhamComplex A B).sc' 0 1 2).X₁ ⟶
        ((deRhamComplex A B).sc' 0 1 2).X₂ => q.hom x)
    (deRhamSc'_f A B)
  exact ⟨x, hfd.symm.trans hval⟩

/-- The degree-1 de Rham cohomology, identified with the explicit
kernel-mod-image presentation. -/
def h1Iso :
    deRhamCohomology A B 1 ≅
      ((deRhamComplex A B).sc' 0 1 2).moduleCatLeftHomologyData.H :=
  (deRhamComplex A B).homologyIsoSc' 0 1 2 (CochainComplex.prev_nat_succ 0)
      ((ComplexShape.up ℕ).next_eq' rfl) ≪≫
    ShortComplex.moduleCatHomologyIso _

/-- The `h1Iso` identification as an `A`-linear equivalence. -/
def h1Equiv :
    deRhamCohomology A B 1 ≃ₗ[A]
      ((deRhamComplex A B).sc' 0 1 2).moduleCatLeftHomologyData.H :=
  (h1Iso A B).toLinearEquiv

/-- **The class of `dlog u` in `H¹_dR(B/A)`** (transported from the
explicit presentation along `h1Equiv`). -/
def unitCohomologyClass (u : Bˣ) : deRhamCohomology A B 1 :=
  (h1Equiv A B).symm (unitClass A B u)

/-- If `dlog u` is not exact at ring level, its class in `H¹_dR(B/A)` is
nonzero. -/
theorem unitCohomologyClass_ne_zero (u : Bˣ)
    (h : DLog.dlog A B u ∉ LinearMap.range (DeRham.d A B 0)) :
    unitCohomologyClass A B u ≠ 0 := fun h0 =>
  unitClass_ne_zero A B u h ((h1Equiv A B).symm.map_eq_zero_iff.mp h0)

/-- If some unit has non-exact `dlog`, then `H¹_dR(B/A)` is nontrivial. -/
theorem nontrivial_deRhamCohomology_one (u : Bˣ)
    (h : DLog.dlog A B u ∉ LinearMap.range (DeRham.d A B 0)) :
    Nontrivial (deRhamCohomology A B 1) :=
  nontrivial_of_ne _ _ (unitCohomologyClass_ne_zero A B u h)

end H1Class

/-! ## 4. The anchor: `H¹_dR(𝔾ₘ/A) ≠ 0` with `dz/z` a nonzero witness -/

section Anchor

variable (A : Type u) [CommRing A]

/-- **The anchor class**: the class of `dz/z` in `H¹_dR(𝔾ₘ/A)`, the first
algebraic de Rham cohomology of the multiplicative group over `A`. -/
def laurentAnchorClass : deRhamCohomology A A[T;T⁻¹] 1 :=
  unitCohomologyClass A A[T;T⁻¹] (tUnit A)

/-- **The content anchor** (positive-degree calibration): over every
nontrivial commutative ring `A`, the class of `dz/z` in `H¹_dR(𝔾ₘ/A)` is
nonzero. -/
theorem laurentAnchorClass_ne_zero [Nontrivial A] :
    laurentAnchorClass A ≠ 0 :=
  unitCohomologyClass_ne_zero A A[T;T⁻¹] (tUnit A) (dlog_tUnit_not_exact A)

/-- **`H¹_dR(𝔾ₘ/A)` is nontrivial** for every nontrivial commutative ring
`A`: the first positive-degree nonvanishing of the constructed de Rham
theory on a named variety. -/
theorem nontrivial_laurentH1 [Nontrivial A] :
    Nontrivial (deRhamCohomology A A[T;T⁻¹] 1) :=
  nontrivial_deRhamCohomology_one A A[T;T⁻¹] (tUnit A)
    (dlog_tUnit_not_exact A)

/-- The anchor at the arithmetic base: `H¹_dR(𝔾ₘ/ℚ)` has the nonzero class
`dz/z`. -/
theorem laurentAnchorClassRat_ne_zero : laurentAnchorClass ℚ ≠ 0 :=
  laurentAnchorClass_ne_zero ℚ

/-- The anchor at the tower's base field: `H¹_dR(𝔾ₘ/ℂ)` has the nonzero
class `dz/z`. -/
theorem laurentAnchorClassC_ne_zero : laurentAnchorClass ℂ ≠ 0 :=
  laurentAnchorClass_ne_zero ℂ

end Anchor

/-! ## 5. The same anchor on the chart presentation `ℂ[x,y]/(x·y−1)` of `𝔾ₘ`

The multiplicative group appears in this development in a second named
presentation: the standard-smooth chart coordinate ring
`HodgePilot.ChartsStandardSmooth.GmRing = ℂ[x,y] ⧸ (x·y−1)`, the tower's
manifold anchor `𝔾ₘ` (`ChartsStandardSmooth.instIsManifoldGm`).  The
coordinate `x` is a unit there, its `dlog` is a closed 1-form, and pushing
forward along the coordinate evaluation `x ↦ T, y ↦ T⁻¹` into the Laurent
algebra and applying the residue shows it is not exact; the generic
packaging then produces a nonzero class in `H¹_dR` of the chart ring.  The
full coordinate identification `ℂ[x,y]/(x·y−1) ≃ₐ[ℂ] ℂ[T;T⁻¹]` — the two
named `𝔾ₘ` presentations are the same affine variety — closes the
section. -/

section GmChart

open MvPolynomial HodgePilot.ChartsStandardSmooth

/-- The coordinate `x` of the chart presentation `ℂ[x,y]/(x·y−1)` of `𝔾ₘ`,
as a unit (inverse: the coordinate `y`). -/
def gmUnit : GmRingˣ where
  val := Ideal.Quotient.mk (Ideal.span (Set.range gmRelation)) (X 0)
  inv := Ideal.Quotient.mk (Ideal.span (Set.range gmRelation)) (X 1)
  val_inv := by
    rw [← map_mul, ← map_one (Ideal.Quotient.mk (Ideal.span (Set.range gmRelation))),
      Ideal.Quotient.mk_eq_mk_iff_sub_mem]
    exact Ideal.subset_span ⟨0, rfl⟩
  inv_val := by
    rw [← map_mul, ← map_one (Ideal.Quotient.mk (Ideal.span (Set.range gmRelation))),
      Ideal.Quotient.mk_eq_mk_iff_sub_mem, mul_comm]
    exact Ideal.subset_span ⟨0, rfl⟩

/-- The defining relation of the chart presentation dies under the
coordinate evaluation `x ↦ T`, `y ↦ T⁻¹`. -/
theorem gmChart_aeval_vanish :
    ∀ a ∈ Ideal.span (Set.range gmRelation),
      aeval (R := ℂ) (S₁ := ℂ[T;T⁻¹]) ![T 1, T (-1)] a = 0 := fun a ha => by
  have hker : Ideal.span (Set.range gmRelation) ≤
      RingHom.ker (aeval (R := ℂ) (S₁ := ℂ[T;T⁻¹]) ![T 1, T (-1)]) := by
    rw [Ideal.span_le]
    rintro q ⟨i, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker]
    show aeval ![T 1, T (-1)] ((X 0 : MvPolynomial (Fin 2) ℂ) * X 1 - 1) = 0
    rw [map_sub, map_mul, map_one, aeval_X, aeval_X, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_zero, ← T_add,
      show (1 : ℤ) + -1 = 0 by norm_num, T_zero, sub_self]
  exact RingHom.mem_ker.mp (hker ha)

/-- The coordinate evaluation `x ↦ T`, `y ↦ T⁻¹` from the chart ring of
`𝔾ₘ` to the Laurent algebra. -/
def gmChartToLaurent : GmRing →ₐ[ℂ] ℂ[T;T⁻¹] :=
  Ideal.Quotient.liftₐ (Ideal.span (Set.range gmRelation))
    (aeval ![T 1, T (-1)]) gmChart_aeval_vanish

theorem gmChartToLaurent_mk (q : MvPolynomial (Fin 2) ℂ) :
    gmChartToLaurent (Ideal.Quotient.mk (Ideal.span (Set.range gmRelation)) q) =
      aeval ![T 1, T (-1)] q :=
  AlgHom.congr_fun
    (Ideal.Quotient.liftₐ_comp (Ideal.span (Set.range gmRelation))
      (aeval ![T 1, T (-1)]) gmChart_aeval_vanish) q

/-- The coordinate evaluation sends the unit `x` to the coordinate `T` of
the Laurent presentation. -/
theorem gmChartToLaurent_x :
    gmChartToLaurent ((gmUnit : GmRingˣ) : GmRing) = T 1 := by
  show gmChartToLaurent
    (Ideal.Quotient.mk (Ideal.span (Set.range gmRelation)) (X 0)) = T 1
  rw [gmChartToLaurent_mk, aeval_X, Matrix.cons_val_zero]

theorem unitsMap_gmUnit :
    Units.map (gmChartToLaurent : GmRing →* ℂ[T;T⁻¹]) gmUnit = tUnit ℂ :=
  Units.ext gmChartToLaurent_x

/-- **Non-exactness on the chart ring**: `dlog x` is a closed 1-form on
`ℂ[x,y]/(x·y−1)` (closedness is `HodgePilot.DLog.d_dlog`) that is not the
differential of any 0-form — pushed to the Laurent algebra by the
coordinate evaluation it becomes `dz/z`, whose residue is `1`. -/
theorem dlog_gmUnit_not_exact :
    DLog.dlog ℂ GmRing gmUnit ∉ LinearMap.range (DeRham.d ℂ GmRing 0) := by
  rintro ⟨x, hx⟩
  apply dlog_tUnit_not_exact ℂ
  refine ⟨DeRham.map gmChartToLaurent 0 x, ?_⟩
  calc DeRham.d ℂ (ℂ[T;T⁻¹]) 0 (DeRham.map gmChartToLaurent 0 x)
      = DeRham.map gmChartToLaurent 1 (DeRham.d ℂ GmRing 0 x) :=
        LinearMap.congr_fun (DeRham.d_comp_map gmChartToLaurent 0) x
    _ = DeRham.map gmChartToLaurent 1 (DLog.dlog ℂ GmRing gmUnit) := by
        rw [hx]
    _ = DLog.dlog ℂ (ℂ[T;T⁻¹])
          (Units.map (gmChartToLaurent : GmRing →* ℂ[T;T⁻¹]) gmUnit) :=
        DLog.map_dlog ℂ GmRing gmChartToLaurent gmUnit
    _ = DLog.dlog ℂ (ℂ[T;T⁻¹]) (tUnit ℂ) := by rw [unitsMap_gmUnit]

/-- **The anchor class on the chart presentation**: the class of `dlog x`
in `H¹_dR` of the tower's manifold-anchor coordinate ring
`ℂ[x,y]/(x·y−1)`. -/
def gmChartAnchorClass : deRhamCohomology ℂ GmRing 1 :=
  unitCohomologyClass ℂ GmRing gmUnit

theorem gmChartAnchorClass_ne_zero : gmChartAnchorClass ≠ 0 :=
  unitCohomologyClass_ne_zero ℂ GmRing gmUnit dlog_gmUnit_not_exact

/-- `H¹_dR` of the chart presentation `ℂ[x,y]/(x·y−1)` of `𝔾ₘ` is
nontrivial. -/
theorem nontrivial_gmChartH1 : Nontrivial (deRhamCohomology ℂ GmRing 1) :=
  nontrivial_deRhamCohomology_one ℂ GmRing gmUnit dlog_gmUnit_not_exact

/-- Evaluation of Laurent polynomials at the unit `x` of the chart ring
(`T ↦ x`, `T⁻¹ ↦ y`): `HodgePilot.laurentEvalAlgHom` at `gmUnit`. -/
def laurentToGmChart : ℂ[T;T⁻¹] →ₐ[ℂ] GmRing :=
  laurentEvalAlgHom (R := ℂ) gmUnit

theorem gmChart_laurent_roundtrip :
    gmChartToLaurent.comp laurentToGmChart = AlgHom.id ℂ (ℂ[T;T⁻¹]) :=
  algHom_laurent_ext (by
    rw [AlgHom.comp_apply, AlgHom.id_apply]
    have h1 : laurentToGmChart (T 1) = ((gmUnit : GmRingˣ) : GmRing) := by
      show laurentEvalAlgHom (R := ℂ) gmUnit (T 1) = _
      rw [laurentEvalAlgHom_T, zpow_one]
    rw [h1, gmChartToLaurent_x])

theorem laurent_gmChart_roundtrip :
    laurentToGmChart.comp gmChartToLaurent = AlgHom.id ℂ GmRing := by
  apply Ideal.Quotient.algHom_ext
  refine MvPolynomial.algHom_ext fun i => ?_
  rw [AlgHom.comp_apply, AlgHom.comp_apply, AlgHom.comp_apply, AlgHom.id_apply]
  induction i using Fin.cases with
  | zero =>
      show laurentToGmChart (gmChartToLaurent
          (Ideal.Quotient.mk (Ideal.span (Set.range gmRelation)) (X 0))) =
        Ideal.Quotient.mk (Ideal.span (Set.range gmRelation)) (X 0)
      rw [gmChartToLaurent_mk, aeval_X, Matrix.cons_val_zero]
      show laurentEvalAlgHom (R := ℂ) gmUnit (T 1) = _
      rw [laurentEvalAlgHom_T, zpow_one]
      rfl
  | succ i =>
      obtain rfl : i = 0 := Subsingleton.elim i 0
      show laurentToGmChart (gmChartToLaurent
          (Ideal.Quotient.mk (Ideal.span (Set.range gmRelation)) (X 1))) =
        Ideal.Quotient.mk (Ideal.span (Set.range gmRelation)) (X 1)
      rw [gmChartToLaurent_mk, aeval_X, Matrix.cons_val_one, Matrix.cons_val_zero]
      show laurentEvalAlgHom (R := ℂ) gmUnit (T (-1)) = _
      rw [laurentEvalAlgHom_T, zpow_neg_one]
      rfl

/-- **The two named `𝔾ₘ` presentations are the same variety**: the
coordinate identification between the standard-smooth chart ring
`ℂ[x,y]/(x·y−1)` of `HodgePilot.ChartsStandardSmooth` and the Laurent
Hopf algebra (`x ↦ T`, `y ↦ T⁻¹`). -/
def gmChartLaurentEquiv : GmRing ≃ₐ[ℂ] ℂ[T;T⁻¹] :=
  AlgEquiv.ofAlgHom gmChartToLaurent laurentToGmChart
    gmChart_laurent_roundtrip laurent_gmChart_roundtrip

end GmChart

/-! ## 6. The anchor through the tower's scheme-level section carrier:
global sections of the de Rham presheaf on `Spec 𝔾ₘ`

The tower's de Rham sheaf on a scheme `X` with base input
`φ : R →+* Γ(X, ⊤)` has sections `U ↦ DR R (Sec φ U) p` *definitionally*
(`HodgePilot.DeRhamPresheaf.presheafOpens_obj`; the sheaf condition is
`HodgePilot.DeRhamSheaf.isSheaf_presheafSite`).  Instantiating at
`X = Spec ℂ[T;T⁻¹]` and `U = ⊤`, the degree-1 cohomology of the tower's
own global-sections carrier is proven nontrivial, with the `dlog` of the
transported coordinate unit as the nonzero witness.  **No hypercohomology
statement is made**: relating this global-sections cohomology to
`HodgePilot.DeRhamSheaf.hyperHdR` is an affine-descent statement that is
untouched here. -/

section SpecSections

open CategoryTheory AlgebraicGeometry

/-- `𝔾ₘ` as a scheme: `Spec` of the Laurent algebra. -/
abbrev gmScheme : Scheme := Spec (CommRingCat.of (ℂ[T;T⁻¹]))

/-- The base ring map `ℂ → Γ(𝔾ₘ, ⊤)` — the tower's `φ`-input for the
de Rham presheaf/sheaf apparatus on `Spec 𝔾ₘ` — through the
global-sections identification of `Spec`. -/
def gmBase : ℂ →+* Γ(gmScheme, ⊤) :=
  (Scheme.ΓSpecIso (CommRingCat.of (ℂ[T;T⁻¹]))).inv.hom.comp
    (algebraMap ℂ (ℂ[T;T⁻¹]))

theorem gmScheme_presheaf_map_top (y : Γ(gmScheme, ⊤)) :
    gmScheme.presheaf.map
      (homOfLE (le_top : (⊤ : gmScheme.Opens) ≤ ⊤)).op y = y := by
  have key : gmScheme.presheaf.map
      (homOfLE (le_top : (⊤ : gmScheme.Opens) ≤ ⊤)).op = 𝟙 Γ(gmScheme, ⊤) := by
    rw [show homOfLE (le_top : (⊤ : gmScheme.Opens) ≤ ⊤) = 𝟙 (⊤ : gmScheme.Opens)
        from rfl, op_id, gmScheme.presheaf.map_id]
  exact congrArg (fun g => g.hom y) key

theorem gammaSpec_roundtrip (x : ℂ[T;T⁻¹]) :
    (Scheme.ΓSpecIso (CommRingCat.of (ℂ[T;T⁻¹]))).hom.hom
      ((Scheme.ΓSpecIso (CommRingCat.of (ℂ[T;T⁻¹]))).inv.hom x) = x := by
  have h := congrArg
    (fun q : CommRingCat.of (ℂ[T;T⁻¹]) ⟶ CommRingCat.of (ℂ[T;T⁻¹]) => q.hom x)
    (Scheme.ΓSpecIso (CommRingCat.of (ℂ[T;T⁻¹]))).inv_hom_id
  exact h

/-- The Laurent algebra maps into the tower's global-sections carrier
`Sec gmBase ⊤` on `Spec 𝔾ₘ`, as a `ℂ`-algebra map. -/
def laurentToSections : ℂ[T;T⁻¹] →ₐ[ℂ] DeRhamPresheaf.Sec gmBase ⊤ where
  toRingHom := (Scheme.ΓSpecIso (CommRingCat.of (ℂ[T;T⁻¹]))).inv.hom
  commutes' r := by
    show gmBase r = algebraMap ℂ (DeRhamPresheaf.Sec gmBase ⊤) r
    rw [DeRhamPresheaf.algebraMap_sec]
    exact (gmScheme_presheaf_map_top (gmBase r)).symm

/-- The tower's global-sections carrier on `Spec 𝔾ₘ` maps back to the
Laurent algebra, as a `ℂ`-algebra map. -/
def sectionsToLaurent : DeRhamPresheaf.Sec gmBase ⊤ →ₐ[ℂ] ℂ[T;T⁻¹] where
  toRingHom := (Scheme.ΓSpecIso (CommRingCat.of (ℂ[T;T⁻¹]))).hom.hom
  commutes' r := by
    show (Scheme.ΓSpecIso (CommRingCat.of (ℂ[T;T⁻¹]))).hom.hom
        (algebraMap ℂ (DeRhamPresheaf.Sec gmBase ⊤) r) =
      algebraMap ℂ (ℂ[T;T⁻¹]) r
    rw [DeRhamPresheaf.algebraMap_sec, gmScheme_presheaf_map_top]
    exact gammaSpec_roundtrip (algebraMap ℂ (ℂ[T;T⁻¹]) r)

/-- The coordinate `z` of `𝔾ₘ`, as a unit of the tower's global-sections
carrier on `Spec 𝔾ₘ`. -/
def gmSectionsUnit : (DeRhamPresheaf.Sec gmBase ⊤)ˣ :=
  Units.map (laurentToSections : ℂ[T;T⁻¹] →* DeRhamPresheaf.Sec gmBase ⊤)
    (tUnit ℂ)

theorem unitsMap_gmSectionsUnit :
    Units.map (sectionsToLaurent : DeRhamPresheaf.Sec gmBase ⊤ →* ℂ[T;T⁻¹])
      gmSectionsUnit = tUnit ℂ :=
  Units.ext (gammaSpec_roundtrip (T 1))

/-- **Non-exactness on the tower's global-sections carrier**: `dlog z` is
a closed, non-exact 1-form on `Γ(Spec 𝔾ₘ, ⊤)` with its `gmBase`-algebra
structure. -/
theorem dlog_gmSectionsUnit_not_exact :
    DLog.dlog ℂ (DeRhamPresheaf.Sec gmBase ⊤) gmSectionsUnit ∉
      LinearMap.range (DeRham.d ℂ (DeRhamPresheaf.Sec gmBase ⊤) 0) := by
  rintro ⟨x, hx⟩
  apply dlog_tUnit_not_exact ℂ
  refine ⟨DeRham.map sectionsToLaurent 0 x, ?_⟩
  calc DeRham.d ℂ (ℂ[T;T⁻¹]) 0 (DeRham.map sectionsToLaurent 0 x)
      = DeRham.map sectionsToLaurent 1
          (DeRham.d ℂ (DeRhamPresheaf.Sec gmBase ⊤) 0 x) :=
        LinearMap.congr_fun (DeRham.d_comp_map sectionsToLaurent 0) x
    _ = DeRham.map sectionsToLaurent 1
          (DLog.dlog ℂ (DeRhamPresheaf.Sec gmBase ⊤) gmSectionsUnit) := by
        rw [hx]
    _ = DLog.dlog ℂ (ℂ[T;T⁻¹])
          (Units.map (sectionsToLaurent :
            DeRhamPresheaf.Sec gmBase ⊤ →* ℂ[T;T⁻¹]) gmSectionsUnit) :=
        DLog.map_dlog ℂ (DeRhamPresheaf.Sec gmBase ⊤) sectionsToLaurent
          gmSectionsUnit
    _ = DLog.dlog ℂ (ℂ[T;T⁻¹]) (tUnit ℂ) := by rw [unitsMap_gmSectionsUnit]

/-- **The anchor class on the tower's global-sections carrier**: the class
of `dlog z` in `H¹_dR` of `Γ(Spec 𝔾ₘ, ⊤)`. -/
def gmSectionsAnchorClass :
    deRhamCohomology ℂ (DeRhamPresheaf.Sec gmBase ⊤) 1 :=
  unitCohomologyClass ℂ (DeRhamPresheaf.Sec gmBase ⊤) gmSectionsUnit

theorem gmSectionsAnchorClass_ne_zero : gmSectionsAnchorClass ≠ 0 :=
  unitCohomologyClass_ne_zero ℂ (DeRhamPresheaf.Sec gmBase ⊤) gmSectionsUnit
    dlog_gmSectionsUnit_not_exact

/-- **`H¹` of the global sections of the tower's de Rham carrier on
`Spec 𝔾ₘ` is nontrivial.**  No hypercohomology statement is made or
implied. -/
theorem nontrivial_gmSectionsH1 :
    Nontrivial (deRhamCohomology ℂ (DeRhamPresheaf.Sec gmBase ⊤) 1) :=
  nontrivial_deRhamCohomology_one ℂ (DeRhamPresheaf.Sec gmBase ⊤)
    gmSectionsUnit dlog_gmSectionsUnit_not_exact

/-- Definitional receipt: the carrier whose `H¹` was just proven
nontrivial is, degreewise, literally the value at `⊤` of the tower's
de Rham presheaf on `Spec 𝔾ₘ` (the presheaf whose sheaf condition is
proved in `HodgePilot.DeRhamSheaf`). -/
theorem gmScheme_presheafOpens_top (p : ℕ) :
    (DeRhamPresheaf.presheafOpens gmBase p).obj (Opposite.op ⊤) =
      ModuleCat.of ℂ (DR ℂ (DeRhamPresheaf.Sec gmBase ⊤) p) := rfl

end SpecSections

end ContentAnchor

end HodgePilot
