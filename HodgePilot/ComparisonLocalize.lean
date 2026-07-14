import HodgePilot.HodgePredicateAn
import HodgePilot.PolydiscResolution
import HodgePilot.DeRhamSpaceAgree

/-! # The localized realization: the comparison morphism upgraded to the
# algebraic de Rham sheaf complex on affine `N`-space

Stage SA.S4 of the statement-assembly plan (the affine slice of the gaga
memo's GG.S3): the comparison morphism's source is upgraded from the
constant-sheaf-at-global-forms complex of `HodgePilot.JunctionForms` to the
**genuine algebraic de Rham sheaf complex** of
`HodgePilot.DeRhamSheaf`, by realizing *localized* algebraic forms as
holomorphic forms on the analytic non-vanishing loci.  Scope: affine
`N`-space over `ℂ` (`A = ℂ[x₁, …, x_N]`), on the model space `ℂᴺ`.

Every constructed map in this file is exactly that — a constructed
morphism.  **No claim is made anywhere that any of these maps is an
isomorphism or a quasi-isomorphism**; no comparison theorem is stated,
implied, or approached.

## Main definitions

* `localizedRealize f p` — **the localized realization** (D1, the joint):
  the `IsLocalizedModule` lift of the restriction of
  `ComparisonAffine.drRealize` through the localization
  `DeRham.locMap`: `Ω^p_{A_f/ℂ} →ₗ[A] Ω^p_an(U_f)` on the non-vanishing
  locus `U_f = {z | f(z) ≠ 0}`, with the characterizing identity
  `localizedRealize_locMap` (the canonicity witness) and **the
  d-intertwine** `dSection_localizedRealize`;
* `secRealize W p` — the realization of de Rham sections of the scheme
  `Spec ℂ[x₁, …, x_N]` over an arbitrary Zariski open `W`, as holomorphic
  forms on the preimage of `W` under `JunctionForms.modelToZariski`
  (assembled pointwise from `localizedRealize` over basic opens; the
  choice-independence is `secVal_spec`, by localization uniqueness);
* `locChainMapN` / `formsInputDR` — **the upgraded comparison chain map**:
  from the space-side algebraic de Rham sheaf complex
  `DeRhamSheaf.deRhamSheafComplexSpaceN` to the pushforward of the
  holomorphic de Rham complex along `modelToZariski N` — the exact
  `u`-slot shape of `Junction.deRhamJunction`;
* `junctionDR` — the junction template instantiated at `formsInputDR`:
  the transport `ℍ^n_dR-space(𝔸ᴺ) →+ ℍ^n(ℂᴺ, Ω^•_an)`, now from the
  genuine de Rham sheaf complex (D3);
* `junctionDRToBetti` / `junctionDRFromSite` — the junction leg continued
  to `H^n(ℂᴺ, ℂ)` through the model-scope resolution of
  `HodgePilot.PolydiscResolution` (`analyticResolutionInput`, the
  constructed e-input), from the space-side and the site-side de Rham
  hypercohomology respectively;
* `IsHodgeClassAnDR` — **the predicate upgrade** (D4): the Hodge-class
  predicate on affine `N`-space with the genuine de Rham sheaf source,
  retiring the source-complex mismatch documented by
  `HodgePilot.HodgePredicateAn` (see the calibration below);
* `hodgeShapeAnDROfInput` — the conjecture shape over a cycle-class
  input, at the upgraded predicate (same quantifier discipline as
  `HodgePilot.HodgePredicateAn.hodgeShapeAnOfInput`).

## The retired calibration (what this file upgrades)

`HodgePilot.HodgePredicateAn` shipped its predicate `IsHodgeClassAn` at
the *global-forms source*, documenting: *"The comparison chain map this
project possesses (`JunctionForms.formsInput`, on
`HodgePilot.ComparisonAffine`'s realization calculus) has a different,
smaller source: the constant-sheaf complex `JunctionForms.zarConstComplex
N` at the **global** algebraic de Rham complex.  Realizing *localized*
algebraic forms holomorphically on the analytic non-vanishing loci
(analytic `1/f`, a quotient-rule calculus, cover-dense naturality across
the affine site) is the priced localized-realization stage of the
statement-assembly memo, and is **not performed here**."*  This file
performs exactly that stage: `formsInputDR` has the space-side de Rham
sheaf complex as its source — the exact `u`-slot of
`Junction.deRhamJunction` — and `IsHodgeClassAnDR` is the predicate read
through it.  The wave-9 predicate `IsHodgeClassAn` remains in place as
the global-forms calibration; no identification between the two
predicates is claimed.

## Design (D1, the joint)

`HodgePilot.DeRhamLocalize` exhibits `Ω^p_{A_f/ℂ}` as THE localization of
`Ω^p_{A/ℂ}` at the powers of `f` (`locMap`,
`locMap_isLocalizedModule`).  The realization of localized forms is
therefore **a lift, not a formula**: holomorphic `p`-forms on `U_f` are a
module over `A` via evaluation, powers of `f` act invertibly on them
(analytic `1/f`: `AnalyticAt.inv`), and `IsLocalizedModule.lift` produces
the realization with `localizedRealize_locMap` as its characterizing
identity.  The d-intertwine is proved by clearing denominators: for
`f^k • y = locMap x`, both `d(realize y)` and `realize (d y)` are
computed against `drRealize x` by the analytic product rule
(`HasFDerivAt.smul`) on one side and the presented-level Leibniz rule
(`d_smul_wedgeP`) with the mixed-wedge realization
(`localizedRealize_wedgeP_val`) on the other, and the nonvanishing factor
`f(z)^k` cancels.  No derivative of `1/f` is ever computed.  Cover-dense
naturality (`basicSec_mul`, `secVal_spec`) is localization uniqueness
(`IsLocalizedModule.ext`): restriction squares commute because both
composites are lifts of the same map.

The realized-forms carrier is `StalkDetect.formSheafAb N p` sections
verbatim (`(omegaSheaf N (FormSpace N p)).presheaf.obj (op U)`, the
carrier of `formSheafAb N p` over `U`) — the same model sections in which
the chartwise-forms stage states its chart-restriction lemmas.

## Claim discipline

Every map below is a constructed morphism or a constructed additive map
between constructed (hyper)cohomology groups; **none is claimed to be an
isomorphism or a quasi-isomorphism**.  "Resolution" below refers only to
the model-scope statement proven in `HodgePilot.PolydiscResolution`
(`quasiIso_resolutionMap`, on `ℂⁿ` and nothing broader), cited as such.
The predicate `IsHodgeClassAnDR` is **not** the classical Hodge
condition as stated: its relation to the classical rational-`F^p`
condition (the *filtration form*; `HodgePilot.HodgePredicate`, module
docstring (i)) is exactly as strong as the named unproved `Prop`s P1–P4
of `HodgePilot.HodgePredicate` and no stronger; its further reading as
the `(p,p)`-decomposition condition is additionally exactly as strong
as P6 and P7.  Affine `N`-space has no
interesting Hodge classes classically; this rung is an engineering
receipt for the statement pipeline, not a mathematical flag.  *Betti* is,
as everywhere in this project, a gloss for sheaf cohomology of a constant
sheaf, never singular cohomology.  Nothing here makes the Hodge
conjecture statable.

## Credits

The presented de Rham complex and its localization theorem are
`HodgePilot.DeRham` / `HodgePilot.DeRhamLocalize`; the realization
calculus on global forms is `HodgePilot.ComparisonAffine` on the pin's
2025 differential-forms layer (Kudryashov–Lindauer); the de Rham sheaf
and its site machinery are `HodgePilot.DeRhamSheaf` on Andrew Yang's
small affine Zariski site; the junction template is `HodgePilot.Junction`
on Joël Riou's derived-category infrastructure; the analytic point-space
comparison maps are `HodgePilot.Analytic` / `HodgePilot.AnalyticGlue`;
the model-scope resolution consumed by the Betti continuation is
`HodgePilot.PolydiscResolution`; `IsLocalizedModule` is Mathlib's.
-/

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 1000000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry MvPolynomial

noncomputable section

namespace HodgePilot.ComparisonLocalize

open HodgePilot HodgePilot.Hyper HodgePilot.Betti HodgePilot.StalkDetect
open HodgePilot.ComparisonAffine HodgePilot.Junction HodgePilot.JunctionForms
open HodgePilot.HodgePredicate HodgePilot.DeRham HodgePilot.JacobianBridge
open HodgePilot.Analytic HodgePilot.DeRhamPresheaf HodgePilot.DeRhamSheaf

/-! ## 1. The non-vanishing locus and the evaluation module structure

Holomorphic `p`-form sections over an open `U ⊆ ℂᴺ` form a module over
the coordinate ring `ℂ[x₁, …, x_N]` via evaluation; on the non-vanishing
locus of `f` the powers of `f` act invertibly (analytic `1/f`).  This is
the module-over-function-ring pattern of `HodgePilot.ComparisonAffine`
(`instModulePolyFormFn`), transplanted from all form-valued functions to
the analytic sections of `StalkDetect.formSheafAb`. -/

section EvalModule

variable {N : ℕ}

/-- The non-vanishing locus `U_f = {z ∈ ℂᴺ | f(z) ≠ 0}` of a polynomial,
as an open of the model space. -/
def nvLocus (f : Poly N) : Opens (TopCat.of (Fin N → ℂ)) :=
  ⟨{z | eval z f ≠ 0}, by
    have hcont : Continuous fun z : Fin N → ℂ => eval z f :=
      continuous_iff_continuousAt.mpr fun z =>
        ((AnalyticOnNhd.eval_mvPolynomial f) z (Set.mem_univ z)).continuousAt
    exact isOpen_compl_singleton.preimage hcont⟩

theorem mem_nvLocus {f : Poly N} {z : Fin N → ℂ} :
    z ∈ nvLocus f ↔ eval z f ≠ 0 := Iff.rfl

theorem nvLocus_mul_le_left (f g : Poly N) : nvLocus (f * g) ≤ nvLocus f :=
  fun z hz => left_ne_zero_of_mul (by rwa [mem_nvLocus, map_mul] at hz)

/-- Evaluation of a polynomial does not vanish on the non-vanishing locus
of any of its powers' base. -/
theorem eval_pow_ne_zero {f : Poly N} {z : Fin N → ℂ} (hz : eval z f ≠ 0)
    (s : Submonoid.powers f) : eval z (s : Poly N) ≠ 0 := by
  obtain ⟨k, hk⟩ := s.2
  rw [← hk, map_pow]
  exact pow_ne_zero _ hz

/-- The scalar multiplication of a holomorphic `p`-form section by a
polynomial, via evaluation: `(s • ω)(z) = s(z) • ω(z)`. -/
def polySMulSection {p : ℕ} {U : Opens (TopCat.of (Fin N → ℂ))} (s : Poly N)
    (ω : (omegaSheaf N (FormSpace N p)).presheaf.obj (op U)) :
    (omegaSheaf N (FormSpace N p)).presheaf.obj (op U) :=
  sectionOfAnalyticOnNhdV (U := U)
    (g := fun z => eval z s • sectionExtendV ω z)
    (fun z hz => by
      have h1 : AnalyticAt ℂ (fun w => eval w s) z :=
        (AnalyticOnNhd.eval_mvPolynomial s) z (Set.mem_univ z)
      exact h1.smul (analyticOnNhd_sectionExtendV ω z hz))

instance instSMulPolySections (p : ℕ) (U : Opens (TopCat.of (Fin N → ℂ))) :
    SMul (Poly N) ((omegaSheaf N (FormSpace N p)).presheaf.obj (op U)) :=
  ⟨polySMulSection⟩

/-- **The evaluation module structure**: holomorphic `p`-form sections
over `U` are a module over the coordinate ring, via evaluation (the scalar
action is `polySMulSection`). -/
instance instModulePolySections (p : ℕ) (U : Opens (TopCat.of (Fin N → ℂ))) :
    Module (Poly N) ((omegaSheaf N (FormSpace N p)).presheaf.obj (op U)) :=
  Module.ofMinimalAxioms
    (fun s ω η => Subtype.ext (funext fun y => by
      show eval (↑y : Fin N → ℂ) s • sectionExtendV (ω + η) ↑y =
        eval (↑y : Fin N → ℂ) s • sectionExtendV ω ↑y +
          eval (↑y : Fin N → ℂ) s • sectionExtendV η ↑y
      rw [sectionExtendV_apply_of_mem (ω + η) y.2,
        sectionExtendV_apply_of_mem ω y.2, sectionExtendV_apply_of_mem η y.2]
      show eval (↑y : Fin N → ℂ) s • (ω.1 y + η.1 y) =
        eval (↑y : Fin N → ℂ) s • ω.1 y + eval (↑y : Fin N → ℂ) s • η.1 y
      exact smul_add _ _ _))
    (fun s t ω => Subtype.ext (funext fun y => by
      show eval (↑y : Fin N → ℂ) (s + t) • sectionExtendV ω ↑y =
        eval (↑y : Fin N → ℂ) s • sectionExtendV ω ↑y +
          eval (↑y : Fin N → ℂ) t • sectionExtendV ω ↑y
      rw [map_add]
      exact add_smul (eval (↑y : Fin N → ℂ) s) (eval (↑y : Fin N → ℂ) t)
        (sectionExtendV ω ↑y)))
    (fun s t ω => Subtype.ext (funext fun y => by
      show eval (↑y : Fin N → ℂ) (s * t) • sectionExtendV ω ↑y =
        eval (↑y : Fin N → ℂ) s • sectionExtendV (t • ω) ↑y
      rw [sectionExtendV_apply_of_mem (t • ω) y.2]
      show eval (↑y : Fin N → ℂ) (s * t) • sectionExtendV ω ↑y =
        eval (↑y : Fin N → ℂ) s •
          (eval (↑y : Fin N → ℂ) t • sectionExtendV ω ↑y)
      rw [map_mul]
      exact mul_smul (α := ℂ) (β := FormSpace N p)
        (eval (↑y : Fin N → ℂ) s) (eval (↑y : Fin N → ℂ) t)
        (sectionExtendV ω ↑y)))
    (fun ω => Subtype.ext (funext fun y => by
      show eval (↑y : Fin N → ℂ) (1 : Poly N) • sectionExtendV ω ↑y = ω.1 y
      rw [map_one, one_smul, sectionExtendV_apply_of_mem ω y.2]))

theorem polySmul_val {p : ℕ} {U : Opens (TopCat.of (Fin N → ℂ))} (s : Poly N)
    (ω : (omegaSheaf N (FormSpace N p)).presheaf.obj (op U)) (y : ↥U) :
    (s • ω).1 y = eval (y : Fin N → ℂ) s • ω.1 y := by
  show eval (↑y : Fin N → ℂ) s • sectionExtendV ω ↑y =
    eval (↑y : Fin N → ℂ) s • ω.1 y
  rw [sectionExtendV_apply_of_mem ω y.2]

/-- Sections add pointwise (definitional receipt). -/
theorem sections_add_val {p : ℕ} {U : Opens (TopCat.of (Fin N → ℂ))}
    (ω η : (omegaSheaf N (FormSpace N p)).presheaf.obj (op U)) (y : ↥U) :
    (ω + η).1 y = ω.1 y + η.1 y := rfl

/-- The inverse-evaluation scalar action `(1/g) • ω` on sections over an
open where `g` does not vanish (analytic `1/g`). -/
def invEvalSMulSection {p : ℕ} {U : Opens (TopCat.of (Fin N → ℂ))}
    (g : Poly N) (hg : ∀ z ∈ U, eval z g ≠ 0)
    (ω : (omegaSheaf N (FormSpace N p)).presheaf.obj (op U)) :
    (omegaSheaf N (FormSpace N p)).presheaf.obj (op U) :=
  sectionOfAnalyticOnNhdV (U := U)
    (g := fun z => (eval z g)⁻¹ • sectionExtendV ω z)
    (fun z hz => by
      have h1 : AnalyticAt ℂ (fun w => eval w g) z :=
        (AnalyticOnNhd.eval_mvPolynomial g) z (Set.mem_univ z)
      exact (h1.inv (hg z hz)).smul (analyticOnNhd_sectionExtendV ω z hz))

theorem invEvalSMulSection_val {p : ℕ} {U : Opens (TopCat.of (Fin N → ℂ))}
    (g : Poly N) (hg : ∀ z ∈ U, eval z g ≠ 0)
    (ω : (omegaSheaf N (FormSpace N p)).presheaf.obj (op U)) (y : ↥U) :
    (invEvalSMulSection g hg ω).1 y = (eval (y : Fin N → ℂ) g)⁻¹ • ω.1 y := by
  show (eval (↑y : Fin N → ℂ) g)⁻¹ • sectionExtendV ω ↑y =
    (eval (↑y : Fin N → ℂ) g)⁻¹ • ω.1 y
  rw [sectionExtendV_apply_of_mem ω y.2]

/-- The analytic `1/g`-multiplication is a left inverse of the
`g`-multiplication on sections. -/
theorem invEval_smul_cancel {p : ℕ} {U : Opens (TopCat.of (Fin N → ℂ))}
    (g : Poly N) (hg : ∀ z ∈ U, eval z g ≠ 0)
    (ω : (omegaSheaf N (FormSpace N p)).presheaf.obj (op U)) :
    invEvalSMulSection g hg (g • ω) = ω := by
  refine Subtype.ext (funext fun y => ?_)
  show (eval (↑y : Fin N → ℂ) g)⁻¹ • sectionExtendV (g • ω) ↑y = ω.1 y
  rw [sectionExtendV_apply_of_mem (g • ω) y.2]
  show (eval (↑y : Fin N → ℂ) g)⁻¹ •
    (eval (↑y : Fin N → ℂ) g • sectionExtendV ω ↑y) = ω.1 y
  rw [inv_smul_smul₀ (hg (↑y : Fin N → ℂ) y.2),
    sectionExtendV_apply_of_mem ω y.2]

/-- The analytic `1/g`-multiplication is a right inverse of the
`g`-multiplication on sections. -/
theorem smul_invEval_cancel {p : ℕ} {U : Opens (TopCat.of (Fin N → ℂ))}
    (g : Poly N) (hg : ∀ z ∈ U, eval z g ≠ 0)
    (η : (omegaSheaf N (FormSpace N p)).presheaf.obj (op U)) :
    g • invEvalSMulSection g hg η = η := by
  refine Subtype.ext (funext fun y => ?_)
  show eval (↑y : Fin N → ℂ) g •
    sectionExtendV (invEvalSMulSection g hg η) ↑y = η.1 y
  rw [sectionExtendV_apply_of_mem (invEvalSMulSection g hg η) y.2]
  show eval (↑y : Fin N → ℂ) g •
    ((eval (↑y : Fin N → ℂ) g)⁻¹ • sectionExtendV η ↑y) = η.1 y
  rw [smul_inv_smul₀ (hg (↑y : Fin N → ℂ) y.2),
    sectionExtendV_apply_of_mem η y.2]

/-- **Powers act invertibly**: multiplication by a polynomial with no
zeros on `U` is a unit of the endomorphism ring of the sections module
(the inverse is the analytic `1/g`-multiplication). -/
theorem isUnit_algebraMap_end {p : ℕ} {U : Opens (TopCat.of (Fin N → ℂ))}
    {g : Poly N} (hg : ∀ z ∈ U, eval z g ≠ 0) :
    IsUnit (algebraMap (Poly N)
      (Module.End (Poly N) ((omegaSheaf N (FormSpace N p)).presheaf.obj (op U))) g) := by
  rw [Module.End.isUnit_iff]
  constructor
  · intro ω η h
    have h3 : g • ω = g • η := h
    calc ω = invEvalSMulSection g hg (g • ω) :=
          (invEval_smul_cancel g hg ω).symm
      _ = invEvalSMulSection g hg (g • η) := by rw [h3]
      _ = η := invEval_smul_cancel g hg η
  · intro η
    exact ⟨invEvalSMulSection g hg η, smul_invEval_cancel g hg η⟩

/-- Scalar cancellation in a complex vector space. -/
theorem smul_cancel_of_ne_zero {M : Type*} [AddCommGroup M] [Module ℂ M]
    {c : ℂ} (hc : c ≠ 0) {v w : M} (h : c • v = c • w) : v = w := by
  have h1 := congrArg (fun u => c⁻¹ • u) h
  simpa only [inv_smul_smul₀ hc] using h1

end EvalModule

/-! ## 2. The localized realization (D1: the lift and its canonicity) -/

section LocalizedRealize

variable {N : ℕ}

/-- The restriction of the global realization `ComparisonAffine.drRealize`
to the non-vanishing locus, as an `A`-linear map into the holomorphic
`p`-form sections (the input of the localization lift). -/
def realizeToNv (f : Poly N) (p : ℕ) :
    DR ℂ (Poly N) p →ₗ[Poly N]
      (omegaSheaf N (FormSpace N p)).presheaf.obj (op (nvLocus f)) where
  toFun x := realizeSection (op (nvLocus f)) x
  map_add' x x' := realizeSection_add _ x x'
  map_smul' s x := by
    refine Subtype.ext (funext fun y => ?_)
    show drRealize N p (s • x) (↑y : Fin N → ℂ) =
      eval (↑y : Fin N → ℂ) ((RingHom.id (Poly N)) s) •
        sectionExtendV (realizeSection (op (nvLocus f)) x) ↑y
    rw [RingHom.id_apply,
      sectionExtendV_apply_of_mem (realizeSection (op (nvLocus f)) x) y.2,
      LinearMap.map_smul (drRealize N p) s x]
    rfl

theorem realizeToNv_val (f : Poly N) (p : ℕ) (x : DR ℂ (Poly N) p)
    (y : ↥(nvLocus f)) :
    (realizeToNv f p x).1 y = drRealize N p x (y : Fin N → ℂ) := rfl

/-- **The localized realization** (the joint of stage SA.S4): the
realization of localized algebraic `p`-forms `Ω^p_{A_f/ℂ}` as holomorphic
`p`-forms on the non-vanishing locus `U_f`, obtained as the
`IsLocalizedModule` lift of the restricted global realization through the
de Rham localization `DeRham.locMap` — a lift, not a formula.  Its
characterizing identity is `localizedRealize_locMap` (the canonicity
witness); its d-compatibility is `dSection_localizedRealize`.  A
constructed linear map; **no claim is made that it is injective,
surjective, or an isomorphism**. -/
def localizedRealize (f : Poly N) (p : ℕ) :
    DR ℂ (Localization.Away f) p →ₗ[Poly N]
      (omegaSheaf N (FormSpace N p)).presheaf.obj (op (nvLocus f)) :=
  IsLocalizedModule.lift (Submonoid.powers f) (locMap ℂ (Poly N) f p)
    (realizeToNv f p)
    (fun s => isUnit_algebraMap_end (fun _ hz => eval_pow_ne_zero hz s))

/-- **The characterizing identity** (canonicity witness, gaga R6
discipline): on the image of the localization map, the localized
realization is the restriction of the global realization. -/
@[simp] theorem localizedRealize_locMap (f : Poly N) (p : ℕ)
    (x : DR ℂ (Poly N) p) :
    localizedRealize f p (locMap ℂ (Poly N) f p x) =
      realizeSection (op (nvLocus f)) x :=
  IsLocalizedModule.lift_apply (Submonoid.powers f) (locMap ℂ (Poly N) f p)
    (realizeToNv f p) _ x

/-- Value form of the cleared characterizing identity: if
`c • y = locMap x` then the value of the realization of `y` at `z`,
multiplied by `c(z)`, is the global realization of `x` at `z`. -/
theorem localizedRealize_val_smul_locMap (f : Poly N) (p : ℕ)
    {y : DR ℂ (Localization.Away f) p} {c : Poly N} {x : DR ℂ (Poly N) p}
    (h : c • y = locMap ℂ (Poly N) f p x) (z : Fin N → ℂ)
    (hz : eval z f ≠ 0) :
    eval z c • (localizedRealize f p y).1 ⟨z, hz⟩ = drRealize N p x z := by
  have h1 : c • localizedRealize f p y =
      realizeSection (op (nvLocus f)) x :=
    ((LinearMap.map_smul (localizedRealize f p) c y).symm.trans
      (congrArg (localizedRealize f p) h)).trans
      (localizedRealize_locMap f p x)
  calc eval z c • (localizedRealize f p y).1 ⟨z, hz⟩
      = (c • localizedRealize f p y).1 ⟨z, hz⟩ :=
        (polySmul_val c (localizedRealize f p y) ⟨z, hz⟩).symm
    _ = (realizeSection (op (nvLocus f)) x).1 ⟨z, hz⟩ := by rw [h1]
    _ = drRealize N p x z := realizeSection_val (op (nvLocus f)) x ⟨z, hz⟩

end LocalizedRealize

/-! ## 3. The Leibniz rule and the mixed wedge (inputs of the d-intertwine)

Three presented-level lemmas: the module Leibniz rule for the presented
differential (`d_smul_wedgeP`, at any base algebra), the compatibility of
the localization map with the wedge by a one-form generator
(`locMap_wedgeP_gen`), and the realization of the global wedge as the
analytic wedge `ComparisonAffine.wedge1` (`drRealize_wedgeP_gen`). -/

section WedgeInputs

variable {N : ℕ}

/-- **The module Leibniz rule for the presented differential**:
`d(c • w) = dc ∧ w + c • dw`, at any base algebra. -/
theorem d_smul_wedgeP {B' : Type} [CommRing B'] [Algebra ℂ B'] (m : ℕ)
    (c : B') (w : DR ℂ B' m) :
    DeRham.d ℂ B' m (c • w) =
      wedgeP ℂ B' m (gen ℂ B' (fun _ => c)) w + c • DeRham.d ℂ B' m w := by
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ w
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv =>
      rw [Submodule.Quotient.mk_add, smul_add, map_add, hu, hv, map_add,
        map_add, smul_add]
      abel
  | single t s =>
      have h1 : c • (Submodule.Quotient.mk (Finsupp.single t s) : DR ℂ B' m) =
          Submodule.Quotient.mk (Finsupp.single t (c * s)) := by
        rw [← Submodule.Quotient.mk_smul, Finsupp.smul_single']
      rw [h1, d_mk_single, d_mk_single, gen_cons_mul,
        mk_single_eq_smul_gen, map_smul, wedgeP_gen]
      abel

/-- The localization map intertwines the wedge by a one-form generator. -/
theorem locMap_wedgeP_gen (f : Poly N) (p : ℕ) (g : Poly N)
    (z : DR ℂ (Poly N) p) :
    wedgeP ℂ (Localization.Away f) p
        (gen ℂ (Localization.Away f)
          (fun _ => algebraMap (Poly N) (Localization.Away f) g))
        (locMap ℂ (Poly N) f p z) =
      locMap ℂ (Poly N) f (p + 1)
        (wedgeP ℂ (Poly N) p (gen ℂ (Poly N) (fun _ => g)) z) := by
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv =>
      rw [Submodule.Quotient.mk_add, map_add, map_add, hu, hv, map_add,
        map_add]
  | single t s =>
      rw [locMap_mk_single,
        show gen ℂ (Localization.Away f)
            (fun _ => algebraMap (Poly N) (Localization.Away f) g) =
          Submodule.Quotient.mk (Finsupp.single
            (fun _ : Fin 1 => algebraMap (Poly N) (Localization.Away f) g) 1)
          from rfl,
        show gen ℂ (Poly N) (fun _ => g) =
          Submodule.Quotient.mk (Finsupp.single (fun _ : Fin 1 => g) 1)
          from rfl,
        wedgeP_mk_single, wedgeP_mk_single, one_mul, one_mul, map_smul,
        locMap_gen, algebraMap_smul]
      refine congrArg (fun w => s • w)
        (congrArg (gen ℂ (Localization.Away f)) (funext fun j => ?_))
      induction j using Fin.cases with
      | zero => rw [Fin.cons_zero, Fin.cons_zero]
      | succ i => rw [Fin.cons_succ, Fin.cons_succ]

/-- **The global wedge realizes as the analytic wedge**: the realization
of `dg ∧ ω` is the pointwise `wedge1` of the polynomial differential of
`g` with the realization of `ω`. -/
theorem drRealize_wedgeP_gen (g : Poly N) (p : ℕ) (z : DR ℂ (Poly N) p)
    (w : Fin N → ℂ) :
    drRealize N (p + 1)
        (wedgeP ℂ (Poly N) p (gen ℂ (Poly N) (fun _ => g)) z) w =
      wedge1 (polyGrad g w) (drRealize N p z w) := by
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  induction y using Finsupp.induction_linear with
  | zero =>
      rw [Submodule.Quotient.mk_zero, map_zero, map_zero, map_zero]
      show (0 : FormFn N (p + 1)) w = wedge1 (polyGrad g w) ((0 : FormFn N p) w)
      rw [show (0 : FormFn N p) w = 0 from rfl,
        show (0 : FormFn N (p + 1)) w = 0 from rfl, wedge1_zero_right]
  | add u v hu hv =>
      rw [Submodule.Quotient.mk_add, map_add, map_add, map_add]
      show (drRealize N (p + 1) _ + drRealize N (p + 1) _) w = _
      rw [Pi.add_apply, hu, hv,
        show (drRealize N p (Submodule.Quotient.mk u) +
            drRealize N p (Submodule.Quotient.mk v)) w =
          drRealize N p (Submodule.Quotient.mk u) w +
            drRealize N p (Submodule.Quotient.mk v) w from rfl,
        wedge1_add_right]
  | single t s =>
      rw [show gen ℂ (Poly N) (fun _ => g) =
          Submodule.Quotient.mk (Finsupp.single (fun _ : Fin 1 => g) 1)
          from rfl, wedgeP_mk_single, one_mul, ← mk_single_eq_smul_gen,
        drRealize_mk_single, drRealize_mk_single, algForm_apply,
        algForm_apply]
      have hc : (fun j => polyGrad (Fin.cons (α := fun _ => Poly N) g t j) w) =
          Fin.cons (polyGrad g w) (fun j => polyGrad (t j) w) := by
        funext j
        induction j using Fin.cases with
        | zero => rw [Fin.cons_zero, Fin.cons_zero]
        | succ i => rw [Fin.cons_succ, Fin.cons_succ]
      rw [show formOfTuple
            (fun j => polyGrad (Fin.cons (α := fun _ => Poly N) g t j) w) =
          formOfTuple (Fin.cons (polyGrad g w) (fun j => polyGrad (t j) w))
          from congrArg formOfTuple hc,
        formOfTuple_cons, wedge1_smul_right]

/-- **The mixed-wedge realization** (value form): the localized
realization of `dg ∧ y` (`g` a global polynomial) is the pointwise
analytic wedge of `dg` with the realization of `y`.  Proved by clearing
denominators onto `drRealize_wedgeP_gen`. -/
theorem localizedRealize_wedgeP_val (f : Poly N) (p : ℕ) (g : Poly N)
    (y : DR ℂ (Localization.Away f) p) (z : Fin N → ℂ) (hz : eval z f ≠ 0) :
    (localizedRealize f (p + 1)
        (wedgeP ℂ (Localization.Away f) p
          (gen ℂ (Localization.Away f)
            (fun _ => algebraMap (Poly N) (Localization.Away f) g)) y)).1
        ⟨z, hz⟩ =
      wedge1 (polyGrad g z) ((localizedRealize f p y).1 ⟨z, hz⟩) := by
  obtain ⟨⟨x, s⟩, hs⟩ := locMap_surj ℂ (Poly N) f p y
  rw [Submonoid.smul_def] at hs
  have hsz : eval z (s : Poly N) ≠ 0 := eval_pow_ne_zero hz s
  have hclear : (s : Poly N) • (wedgeP ℂ (Localization.Away f) p
      (gen ℂ (Localization.Away f)
        (fun _ => algebraMap (Poly N) (Localization.Away f) g)) y) =
      locMap ℂ (Poly N) f (p + 1)
        (wedgeP ℂ (Poly N) p (gen ℂ (Poly N) (fun _ => g)) x) := by
    calc (s : Poly N) • (wedgeP ℂ (Localization.Away f) p
        (gen ℂ (Localization.Away f)
          (fun _ => algebraMap (Poly N) (Localization.Away f) g)) y)
        = wedgeP ℂ (Localization.Away f) p
            (gen ℂ (Localization.Away f)
              (fun _ => algebraMap (Poly N) (Localization.Away f) g))
            ((s : Poly N) • y) := by
          rw [← algebraMap_smul (Localization.Away f) (s : Poly N)
              (wedgeP ℂ (Localization.Away f) p
                (gen ℂ (Localization.Away f)
                  (fun _ => algebraMap (Poly N) (Localization.Away f) g)) y),
            ← algebraMap_smul (Localization.Away f) (s : Poly N) y, map_smul]
      _ = wedgeP ℂ (Localization.Away f) p
            (gen ℂ (Localization.Away f)
              (fun _ => algebraMap (Poly N) (Localization.Away f) g))
            (locMap ℂ (Poly N) f p x) := by rw [hs]
      _ = locMap ℂ (Poly N) f (p + 1)
            (wedgeP ℂ (Poly N) p (gen ℂ (Poly N) (fun _ => g)) x) :=
          locMap_wedgeP_gen f p g x
  have h1 := localizedRealize_val_smul_locMap f (p + 1) hclear z hz
  rw [drRealize_wedgeP_gen] at h1
  have h2 := localizedRealize_val_smul_locMap f p hs z hz
  rw [← h2, wedge1_smul_right] at h1
  exact smul_cancel_of_ne_zero hsz h1

end WedgeInputs

/-! ## 4. The d-intertwine (D1 complete) -/

section DIntertwine

variable {N : ℕ}

/-- **The differentials intertwine through the localization** (the
localized-realization joint): the exterior derivative of the realization
of a localized form is the realization of its presented differential.
Proof: clear denominators (`f^k • y = locMap x`), compute
`d(f^k(z) • realize y)` by the analytic product rule against
`drRealize x` (`extDeriv_drRealize`), compute `realize(d(f^k • y))` by
the presented Leibniz rule and the mixed-wedge realization, and cancel
the nonvanishing factor `f(z)^k`.  No derivative of `1/f` is computed. -/
theorem dSection_localizedRealize (f : Poly N) (p : ℕ)
    (y : DR ℂ (Localization.Away f) p) :
    dSection (localizedRealize f p y) =
      localizedRealize f (p + 1) (DeRham.d ℂ (Localization.Away f) p y) := by
  obtain ⟨⟨x, s⟩, hs⟩ := locMap_surj ℂ (Poly N) f p y
  rw [Submonoid.smul_def] at hs
  refine Subtype.ext (funext fun ypt => ?_)
  obtain ⟨z, hz⟩ := ypt
  have hsz : eval z (s : Poly N) ≠ 0 := eval_pow_ne_zero hz s
  -- the eventually-equal cleared function
  have hev : ((fun w => eval w (s : Poly N)) •
      sectionExtendV (localizedRealize f p y))
      =ᶠ[nhds z] drRealize N p x := by
    refine Filter.eventuallyEq_of_mem ((nvLocus f).isOpen.mem_nhds hz)
      (fun w hw => ?_)
    show eval w (s : Poly N) • sectionExtendV (localizedRealize f p y) w = _
    rw [sectionExtendV_apply_of_mem _ hw]
    exact localizedRealize_val_smul_locMap f p hs w hw
  -- the analytic product rule
  have hder : HasFDerivAt (fun w => eval w (s : Poly N))
      (polyGrad (s : Poly N) z) z :=
    hasFDerivAt_eval (s : Poly N) z
  have hG : HasFDerivAt (sectionExtendV (localizedRealize f p y))
      (fderiv ℂ (sectionExtendV (localizedRealize f p y)) z) z :=
    ((analyticOnNhd_sectionExtendV (localizedRealize f p y))
      z hz).differentiableAt.hasFDerivAt
  have hprod := hder.smul hG
  have hLHS : extDeriv ((fun w => eval w (s : Poly N)) •
      sectionExtendV (localizedRealize f p y)) z =
      eval z (s : Poly N) •
        extDeriv (sectionExtendV (localizedRealize f p y)) z +
      wedge1 (polyGrad (s : Poly N) z)
        (sectionExtendV (localizedRealize f p y) z) := by
    show ContinuousAlternatingMap.alternatizeUncurryFin
      (fderiv ℂ ((fun w => eval w (s : Poly N)) •
        sectionExtendV (localizedRealize f p y)) z) = _
    rw [hprod.fderiv, ContinuousAlternatingMap.alternatizeUncurryFin_add,
      ContinuousAlternatingMap.alternatizeUncurryFin_smul]
    rfl
  -- both sides of the cleared identity
  have hext : extDeriv ((fun w => eval w (s : Poly N)) •
      sectionExtendV (localizedRealize f p y)) z =
      drRealize N (p + 1) (DeRham.d ℂ (Poly N) p x) z := by
    rw [hev.extDeriv_eq]
    exact congrFun (extDeriv_drRealize x) z
  -- the presented Leibniz rule under the realization
  have hd : locMap ℂ (Poly N) f (p + 1) (DeRham.d ℂ (Poly N) p x) =
      wedgeP ℂ (Localization.Away f) p
        (gen ℂ (Localization.Away f)
          (fun _ => algebraMap (Poly N) (Localization.Away f) (s : Poly N))) y +
      (s : Poly N) • DeRham.d ℂ (Localization.Away f) p y := by
    rw [← d_locMap, ← hs, ← algebraMap_smul (Localization.Away f) (s : Poly N) y,
      d_smul_wedgeP, algebraMap_smul]
  have hval : drRealize N (p + 1) (DeRham.d ℂ (Poly N) p x) z =
      wedge1 (polyGrad (s : Poly N) z)
        ((localizedRealize f p y).1 (⟨z, hz⟩ : ↥(nvLocus f))) +
      eval z (s : Poly N) •
        (localizedRealize f (p + 1)
          (DeRham.d ℂ (Localization.Away f) p y)).1
          (⟨z, hz⟩ : ↥(nvLocus f)) := by
    calc drRealize N (p + 1) (DeRham.d ℂ (Poly N) p x) z
        = (realizeSection (op (nvLocus f)) (DeRham.d ℂ (Poly N) p x)).1
            ⟨z, hz⟩ :=
          (realizeSection_val (op (nvLocus f)) _ ⟨z, hz⟩).symm
      _ = (localizedRealize f (p + 1)
            (wedgeP ℂ (Localization.Away f) p
              (gen ℂ (Localization.Away f)
                (fun _ => algebraMap (Poly N) (Localization.Away f)
                  (s : Poly N))) y) +
           localizedRealize f (p + 1)
            ((s : Poly N) • DeRham.d ℂ (Localization.Away f) p y)).1
            ⟨z, hz⟩ := by
          rw [← localizedRealize_locMap, hd, map_add]
      _ = (localizedRealize f (p + 1)
            (wedgeP ℂ (Localization.Away f) p
              (gen ℂ (Localization.Away f)
                (fun _ => algebraMap (Poly N) (Localization.Away f)
                  (s : Poly N))) y)).1 ⟨z, hz⟩ +
          (localizedRealize f (p + 1)
            ((s : Poly N) • DeRham.d ℂ (Localization.Away f) p y)).1
            ⟨z, hz⟩ :=
          sections_add_val _ _ _
      _ = wedge1 (polyGrad (s : Poly N) z)
            ((localizedRealize f p y).1 (⟨z, hz⟩ : ↥(nvLocus f))) +
          eval z (s : Poly N) •
            (localizedRealize f (p + 1)
              (DeRham.d ℂ (Localization.Away f) p y)).1
              (⟨z, hz⟩ : ↥(nvLocus f)) := by
          rw [localizedRealize_wedgeP_val,
            LinearMap.map_smul (localizedRealize f (p + 1)) (s : Poly N)
              (DeRham.d ℂ (Localization.Away f) p y)]
          exact congrArg
            (fun v => wedge1 (polyGrad (s : Poly N) z)
              ((localizedRealize f p y).1 (⟨z, hz⟩ : ↥(nvLocus f))) + v)
            (polySmul_val (s : Poly N)
              (localizedRealize f (p + 1)
                (DeRham.d ℂ (Localization.Away f) p y)) ⟨z, hz⟩)
  -- combine and cancel
  have hGval : sectionExtendV (localizedRealize f p y) z =
      (localizedRealize f p y).1 (⟨z, hz⟩ : ↥(nvLocus f)) :=
    sectionExtendV_apply_of_mem _ hz
  have h1 := (hLHS.symm.trans hext).trans hval
  rw [hGval] at h1
  have hkey := add_left_cancel ((add_comm _ _).trans h1)
  show extDeriv (sectionExtendV (localizedRealize f p y)) z = _
  exact smul_cancel_of_ne_zero hsz hkey

end DIntertwine

/-! ## 5. Restriction compatibility across non-vanishing loci
(cover-dense naturality, by localization uniqueness) -/

section RestrictCompat

variable {N : ℕ}

/-- Restriction of holomorphic form sections along `V ≤ U`, bundled
linearly over the coordinate ring. -/
def sectionsRes (p : ℕ) {V U : Opens (TopCat.of (Fin N → ℂ))} (h : V ≤ U) :
    ((omegaSheaf N (FormSpace N p)).presheaf.obj (op U)) →ₗ[Poly N]
      ((omegaSheaf N (FormSpace N p)).presheaf.obj (op V)) where
  toFun ω := (omegaSheaf N (FormSpace N p)).presheaf.map (homOfLE h).op ω
  map_add' ω η := Subtype.ext (funext fun _ => rfl)
  map_smul' s ω := by
    refine Subtype.ext (funext fun y => ?_)
    show eval (↑y : Fin N → ℂ) s • sectionExtendV ω ↑y =
      eval (↑y : Fin N → ℂ) ((RingHom.id (Poly N)) s) •
        sectionExtendV
          ((omegaSheaf N (FormSpace N p)).presheaf.map (homOfLE h).op ω) ↑y
    rw [RingHom.id_apply, sectionExtendV_map_eq h ω y.2]

theorem sectionsRes_val (p : ℕ) {V U : Opens (TopCat.of (Fin N → ℂ))}
    (h : V ≤ U) (ω : (omegaSheaf N (FormSpace N p)).presheaf.obj (op U))
    (y : ↥V) :
    (sectionsRes p h ω).1 y = ω.1 ⟨(y : Fin N → ℂ), h y.2⟩ := rfl

/-- `f` maps to a unit of the localization away from `f * g`. -/
theorem isUnit_algebraMap_away_mul_left (f g : Poly N) :
    IsUnit (algebraMap (Poly N) (Localization.Away (f * g)) f) := by
  have h := IsLocalization.Away.algebraMap_isUnit
    (S := Localization.Away (f * g)) (f * g)
  rw [map_mul] at h
  exact isUnit_of_mul_isUnit_left h

/-- The canonical `ℂ`-algebra map between localizations away from `f` and
away from `f * g`. -/
def awayToAwayMul (f g : Poly N) :
    Localization.Away f →ₐ[ℂ] Localization.Away (f * g) :=
  { Localization.awayLift (algebraMap (Poly N) (Localization.Away (f * g))) f
      (isUnit_algebraMap_away_mul_left f g) with
    commutes' := fun c => by
      show Localization.awayLift
        (algebraMap (Poly N) (Localization.Away (f * g))) f
        (isUnit_algebraMap_away_mul_left f g)
        (algebraMap ℂ (Localization.Away f) c) = _
      rw [IsScalarTower.algebraMap_apply ℂ (Poly N) (Localization.Away f) c,
        IsLocalization.Away.lift_eq,
        ← IsScalarTower.algebraMap_apply ℂ (Poly N)
          (Localization.Away (f * g)) c] }

theorem awayToAwayMul_algebraMap (f g t : Poly N) :
    awayToAwayMul f g (algebraMap (Poly N) (Localization.Away f) t) =
      algebraMap (Poly N) (Localization.Away (f * g)) t :=
  IsLocalization.Away.lift_eq f (isUnit_algebraMap_away_mul_left f g) t

/-- The de Rham functoriality of `awayToAwayMul`, bundled linearly over the
coordinate ring. -/
def crossMulDR (f g : Poly N) (p : ℕ) :
    DR ℂ (Localization.Away f) p →ₗ[Poly N]
      DR ℂ (Localization.Away (f * g)) p where
  toFun := DeRham.map (awayToAwayMul f g) p
  map_add' x x' := map_add _ x x'
  map_smul' c x := by
    rw [RingHom.id_apply, ← algebraMap_smul (Localization.Away f) c x,
      DeRhamSheaf.map_smul_alg ℂ (awayToAwayMul f g) p,
      awayToAwayMul_algebraMap, algebraMap_smul]

theorem crossMulDR_locMap (f g : Poly N) (p : ℕ) (x : DR ℂ (Poly N) p) :
    crossMulDR f g p (locMap ℂ (Poly N) f p x) =
      locMap ℂ (Poly N) (f * g) p x := by
  have hcomp : (awayToAwayMul f g).comp
      (IsScalarTower.toAlgHom ℂ (Poly N) (Localization.Away f)) =
      IsScalarTower.toAlgHom ℂ (Poly N) (Localization.Away (f * g)) :=
    AlgHom.ext fun t => awayToAwayMul_algebraMap f g t
  show DeRham.map (awayToAwayMul f g) p (locMap ℂ (Poly N) f p x) = _
  rw [locMap_eq_map, locMap_eq_map, ← LinearMap.comp_apply,
    ← DeRham.map_comp, hcomp]

/-- **Cover-dense naturality by localization uniqueness**: restricting the
localized realization from `U_f` to `U_{fg}` is the localized realization
away from `f * g` of the transported form — both sides are lifts of the
restricted global realization, and lifts out of a localization are
unique. -/
theorem localizedRealize_mul_compat (f g : Poly N) (p : ℕ) :
    (sectionsRes p (nvLocus_mul_le_left f g)).comp (localizedRealize f p) =
      (localizedRealize (f * g) p).comp (crossMulDR f g p) := by
  refine IsLocalizedModule.ext (Submonoid.powers f) (locMap ℂ (Poly N) f p)
    (fun s => isUnit_algebraMap_end (fun z hz =>
      eval_pow_ne_zero
        (left_ne_zero_of_mul (by rwa [mem_nvLocus, map_mul] at hz)) s)) ?_
  refine LinearMap.ext fun x => ?_
  show sectionsRes p (nvLocus_mul_le_left f g)
      (localizedRealize f p (locMap ℂ (Poly N) f p x)) =
    localizedRealize (f * g) p (crossMulDR f g p (locMap ℂ (Poly N) f p x))
  rw [localizedRealize_locMap, crossMulDR_locMap, localizedRealize_locMap]
  exact Subtype.ext (funext fun _ => rfl)

/-- Value form of the cover-dense naturality. -/
theorem localizedRealize_mul_val (f g : Poly N) (p : ℕ)
    (ξ : DR ℂ (Localization.Away f) p) (z : Fin N → ℂ)
    (hz : eval z (f * g) ≠ 0) :
    (localizedRealize f p ξ).1
        ⟨z, left_ne_zero_of_mul (by rwa [map_mul] at hz)⟩ =
      (localizedRealize (f * g) p (crossMulDR f g p ξ)).1 ⟨z, hz⟩ := by
  have h := LinearMap.congr_fun (localizedRealize_mul_compat f g p) ξ
  exact congrFun (congrArg Subtype.val h) (⟨z, hz⟩ : ↥(nvLocus (f * g)))

end RestrictCompat

/-! ## 6. The scheme boundary: basic opens of `Spec ℂ[x₁, …, x_N]` and
their section rings -/

section SchemeBoundary

variable (N : ℕ)

/-- The structure ring hom `ℂ →+* Γ(Spec ℂ[x₁, …, x_N], ⊤)` of affine
`N`-space (the `φ` of the de Rham sheaf machinery, at the spelling the
predicate stages consume). -/
noncomputable abbrev φPoly : ℂ →+* Γ(Spec (CommRingCat.of (Poly N)), ⊤) :=
  cRingHom (structMor (Poly N))

/-- The image of a polynomial in the global sections of the structure
sheaf (internal abbreviation). -/
noncomputable abbrev polyToSec (f : Poly N) : Sec (φPoly N) ⊤ :=
  (Scheme.ΓSpecIso (CommRingCat.of (Poly N))).inv f

/-- The basic open `D(f)` of `Spec ℂ[x₁, …, x_N]` attached to a
polynomial, through the global-sections identification. -/
def dfOpen (f : Poly N) : (Spec (CommRingCat.of (Poly N))).Opens :=
  (Spec (CommRingCat.of (Poly N))).basicOpen
    ((Scheme.ΓSpecIso (CommRingCat.of (Poly N))).inv f)

theorem dfOpen_eq_basicOpen (f : Poly N) :
    dfOpen N f = PrimeSpectrum.basicOpen f :=
  basicOpen_eq_of_affine (R := CommRingCat.of (Poly N)) f

/-- The model identification sends `z` to the kernel of evaluation at
`z` (the `toZariski` point of the evaluation character). -/
theorem modelToZariski_apply (z : Fin N → ℂ) :
    modelToZariski N z =
      toZariski (MvPolynomial.aeval z : CPoints (Poly N)) := by
  have h1 : modelToZariski N z =
      Spec.map (CommRingCat.ofHom
        (MvPolynomial.aeval z : CPoints (Poly N)).toRingHom)
        (IsLocalRing.closedPoint ℂ) := by
    show toSpace (structMor (Poly N))
      (affineSPointsHomeomorph (Poly N) (modelToAn N z)) = _
    have hmod : modelToAn N z = (MvPolynomial.aeval z : CPoints (Poly N)) := by
      show (mvPolynomialHomeomorph (Fin N)).symm z = _
      rfl
    rw [hmod]
    rfl
  rw [h1, Spec.map_apply, CommRingCat.hom_ofHom]
  refine PrimeSpectrum.ext ?_
  show Ideal.comap _ (IsLocalRing.closedPoint ℂ).asIdeal = RingHom.ker _
  rw [show (IsLocalRing.closedPoint ℂ).asIdeal = IsLocalRing.maximalIdeal ℂ
      from rfl,
    IsLocalRing.maximalIdeal_eq_bot]
  exact (RingHom.ker_eq_comap_bot _).symm

/-- Evaluation characters evaluate: `aeval z` applied to `f` is
`eval z f`. -/
theorem aeval_apply_eq_eval (z : Fin N → ℂ) (f : Poly N) :
    (MvPolynomial.aeval z : CPoints (Poly N)) f = eval z f := by
  rw [show (MvPolynomial.aeval z : CPoints (Poly N)) f =
      MvPolynomial.aeval z f from rfl,
    MvPolynomial.aeval_def, Algebra.algebraMap_self, MvPolynomial.eval₂_id]

/-- **The preimage bridge**: the model identification lands in the basic
open `D(f)` exactly on the non-vanishing locus of `f`. -/
theorem modelToZariski_mem_dfOpen (f : Poly N) (z : Fin N → ℂ) :
    modelToZariski N z ∈ dfOpen N f ↔ eval z f ≠ 0 := by
  have h5 : (toZariski (MvPolynomial.aeval z : CPoints (Poly N)) ∈
      PrimeSpectrum.basicOpen f) ↔ eval z f ≠ 0 := by
    rw [HodgePilot.Analytic.mem_basicOpen_toZariski, aeval_apply_eq_eval]
  rw [dfOpen_eq_basicOpen, modelToZariski_apply]
  exact h5

theorem dfOpen_mul_le_left (f g : Poly N) :
    dfOpen N (f * g) ≤ dfOpen N f := by
  have h2 : PrimeSpectrum.basicOpen (f * g) ≤ PrimeSpectrum.basicOpen f := by
    rw [PrimeSpectrum.basicOpen_mul]
    exact inf_le_left
  rw [dfOpen_eq_basicOpen, dfOpen_eq_basicOpen]
  exact h2

/-- Every Zariski-open neighbourhood contains a basic open `D(f)` through
the point (the basic opens are a basis). -/
theorem exists_dfOpen_le {W : (Spec (CommRingCat.of (Poly N))).Opens}
    {ξ : ↑(JunctionForms.zarTop N)} (hξ : ξ ∈ W) :
    ∃ f : Poly N, ξ ∈ dfOpen N f ∧ dfOpen N f ≤ W := by
  obtain ⟨s, hs, hxs, hsW⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open
      hξ W.isOpen
  obtain ⟨g, rfl⟩ := hs
  refine ⟨g, ?_, ?_⟩
  · rw [dfOpen_eq_basicOpen]
    exact hxs
  · intro ζ hζ
    rw [dfOpen_eq_basicOpen] at hζ
    exact hsW hζ

/-- The canonical ring map from the section ring of `D(f)` to the abstract
localization `ℂ[x₁, …, x_N]_f` (through the global-sections
identification; `IsLocalization`-lift). -/
noncomputable def secToLoc (f : Poly N) :
    Sec (φPoly N) (dfOpen N f) →+* Localization.Away f :=
  letI : Algebra (Sec (φPoly N) ⊤) (Sec (φPoly N) (dfOpen N f)) :=
    resAlgebra (φPoly N)
      ((Spec (CommRingCat.of (Poly N))).basicOpen_le
        ((Scheme.ΓSpecIso (CommRingCat.of (Poly N))).inv f))
  haveI : IsLocalization.Away (polyToSec N f)
      (Sec (φPoly N) (dfOpen N f)) :=
    isLocalization_away (φPoly N)
      (isAffineOpen_top (Spec (CommRingCat.of (Poly N))))
      ((Scheme.ΓSpecIso (CommRingCat.of (Poly N))).inv f)
  IsLocalization.Away.lift
    (S := Sec (φPoly N) (dfOpen N f))
    (g := (algebraMap (Poly N) (Localization.Away f)).comp
      (CommRingCat.Hom.hom (Scheme.ΓSpecIso (CommRingCat.of (Poly N))).hom))
    (polyToSec N f)
    (by
      show IsUnit (algebraMap (Poly N) (Localization.Away f)
        ((Scheme.ΓSpecIso (CommRingCat.of (Poly N))).hom
          ((Scheme.ΓSpecIso (CommRingCat.of (Poly N))).inv f)))
      rw [CategoryTheory.Iso.inv_hom_id_apply]
      exact IsLocalization.Away.algebraMap_isUnit f)

/-- **The characterizing identity of `secToLoc`**: on restrictions of
global sections it is the algebra map at the global-sections
identification. -/
theorem secToLoc_res (f : Poly N) (t : Sec (φPoly N) ⊤) :
    secToLoc N f (res (φPoly N)
      ((Spec (CommRingCat.of (Poly N))).basicOpen_le
        ((Scheme.ΓSpecIso (CommRingCat.of (Poly N))).inv f)) t) =
      algebraMap (Poly N) (Localization.Away f)
        ((Scheme.ΓSpecIso (CommRingCat.of (Poly N))).hom t) := by
  letI : Algebra (Sec (φPoly N) ⊤) (Sec (φPoly N) (dfOpen N f)) :=
    resAlgebra (φPoly N)
      ((Spec (CommRingCat.of (Poly N))).basicOpen_le
        ((Scheme.ΓSpecIso (CommRingCat.of (Poly N))).inv f))
  haveI : IsLocalization.Away (polyToSec N f)
      (Sec (φPoly N) (dfOpen N f)) :=
    isLocalization_away (φPoly N)
      (isAffineOpen_top (Spec (CommRingCat.of (Poly N))))
      ((Scheme.ΓSpecIso (CommRingCat.of (Poly N))).inv f)
  show secToLoc N f
      (algebraMap (Sec (φPoly N) ⊤) (Sec (φPoly N) (dfOpen N f)) t) = _
  exact IsLocalization.Away.lift_eq (polyToSec N f) _ t

/-- The structure ring hom factors through the global-sections
identification. -/
theorem φPoly_eq (c : ℂ) :
    φPoly N c = (Scheme.ΓSpecIso (CommRingCat.of (Poly N))).inv
      (algebraMap ℂ (Poly N) c) := by
  show ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫
    (Spec.map (CommRingCat.ofHom (algebraMap ℂ (Poly N)))).appTop).hom c = _
  rw [← Scheme.ΓSpecIso_inv_naturality]
  rfl

/-- `secToLoc` as a `ℂ`-algebra map (the shape `DeRham.map` consumes). -/
noncomputable def secToLocA (f : Poly N) :
    Sec (φPoly N) (dfOpen N f) →ₐ[ℂ] Localization.Away f :=
  { secToLoc N f with
    commutes' := fun c => by
      show secToLoc N f (algebraMap ℂ (Sec (φPoly N) (dfOpen N f)) c) = _
      have h1 : algebraMap ℂ (Sec (φPoly N) (dfOpen N f)) c =
          res (φPoly N) ((Spec (CommRingCat.of (Poly N))).basicOpen_le
            ((Scheme.ΓSpecIso (CommRingCat.of (Poly N))).inv f))
            (φPoly N c) := rfl
      rw [h1, secToLoc_res, φPoly_eq, CategoryTheory.Iso.inv_hom_id_apply,
        ← IsScalarTower.algebraMap_apply ℂ (Poly N) (Localization.Away f) c] }

/-- The compatibility of `secToLoc` across `D(fg) ≤ D(f)` (localization
uniqueness at the ring level). -/
theorem secToLoc_res_mul (f g : Poly N) :
    (secToLoc N (f * g)).comp
        (res (φPoly N) (dfOpen_mul_le_left N f g)).toRingHom =
      ((awayToAwayMul f g : Localization.Away f →ₐ[ℂ]
          Localization.Away (f * g)) :
        Localization.Away f →+* Localization.Away (f * g)).comp
        (secToLoc N f) := by
  letI : Algebra (Sec (φPoly N) ⊤) (Sec (φPoly N) (dfOpen N f)) :=
    resAlgebra (φPoly N)
      ((Spec (CommRingCat.of (Poly N))).basicOpen_le
        ((Scheme.ΓSpecIso (CommRingCat.of (Poly N))).inv f))
  haveI : IsLocalization.Away (polyToSec N f)
      (Sec (φPoly N) (dfOpen N f)) :=
    isLocalization_away (φPoly N)
      (isAffineOpen_top (Spec (CommRingCat.of (Poly N))))
      ((Scheme.ΓSpecIso (CommRingCat.of (Poly N))).inv f)
  refine IsLocalization.ringHom_ext (Submonoid.powers (polyToSec N f)) ?_
  refine RingHom.ext fun t => ?_
  show secToLoc N (f * g) (res (φPoly N) (dfOpen_mul_le_left N f g)
      (res (φPoly N) ((Spec (CommRingCat.of (Poly N))).basicOpen_le
        ((Scheme.ΓSpecIso (CommRingCat.of (Poly N))).inv f)) t)) =
    awayToAwayMul f g (secToLoc N f
      (res (φPoly N) ((Spec (CommRingCat.of (Poly N))).basicOpen_le
        ((Scheme.ΓSpecIso (CommRingCat.of (Poly N))).inv f)) t))
  calc secToLoc N (f * g) (res (φPoly N) (dfOpen_mul_le_left N f g)
      (res (φPoly N) ((Spec (CommRingCat.of (Poly N))).basicOpen_le
        ((Scheme.ΓSpecIso (CommRingCat.of (Poly N))).inv f)) t))
      = secToLoc N (f * g) (res (φPoly N)
          ((Spec (CommRingCat.of (Poly N))).basicOpen_le
            ((Scheme.ΓSpecIso (CommRingCat.of (Poly N))).inv (f * g))) t) :=
        congrArg (secToLoc N (f * g)) (res_res (φPoly N)
          (dfOpen_mul_le_left N f g)
          ((Spec (CommRingCat.of (Poly N))).basicOpen_le
            ((Scheme.ΓSpecIso (CommRingCat.of (Poly N))).inv f)) t)
    _ = algebraMap (Poly N) (Localization.Away (f * g))
          ((Scheme.ΓSpecIso (CommRingCat.of (Poly N))).hom t) :=
        secToLoc_res N (f * g) t
    _ = awayToAwayMul f g (algebraMap (Poly N) (Localization.Away f)
          ((Scheme.ΓSpecIso (CommRingCat.of (Poly N))).hom t)) :=
        (awayToAwayMul_algebraMap f g _).symm
    _ = awayToAwayMul f g (secToLoc N f
          (res (φPoly N) ((Spec (CommRingCat.of (Poly N))).basicOpen_le
            ((Scheme.ΓSpecIso (CommRingCat.of (Poly N))).inv f)) t)) :=
        congrArg (awayToAwayMul f g) (secToLoc_res N f t).symm

end SchemeBoundary

/-! ## 7. The section realization over arbitrary Zariski opens
(pointwise assembly; choice-independence by the cover-dense naturality) -/

section SectionRealize

variable (N : ℕ)

/-- The realization stack over a basic open inside `W`: restrict the de
Rham section to `D(f)`, cross to the abstract localization, realize on
the non-vanishing locus. -/
noncomputable def basicSec (f : Poly N) (p : ℕ)
    {W : (Spec (CommRingCat.of (Poly N))).Opens} (h : dfOpen N f ≤ W)
    (x : DR ℂ (Sec (φPoly N) W) p) :
    (omegaSheaf N (FormSpace N p)).presheaf.obj (op (nvLocus f)) :=
  localizedRealize f p (DeRham.map (secToLocA N f) p
    (DeRham.map (res (φPoly N) h) p x))

/-- The `secToLocA`-compatibility across `D(fg) ≤ D(f)`, algebra-hom
form. -/
theorem secToLocA_res_mul (f g : Poly N) :
    (awayToAwayMul f g).comp (secToLocA N f) =
      (secToLocA N (f * g)).comp
        (res (φPoly N) (dfOpen_mul_le_left N f g)) :=
  AlgHom.ext fun t => (RingHom.congr_fun (secToLoc_res_mul N f g) t).symm

/-- Transport of `basicSec` along an equality of the defining
polynomial. -/
theorem basicSec_congr_poly {f₁ f₂ : Poly N} (hf : f₁ = f₂) (p : ℕ)
    {W : (Spec (CommRingCat.of (Poly N))).Opens}
    (h₁ : dfOpen N f₁ ≤ W) (h₂ : dfOpen N f₂ ≤ W)
    (x : DR ℂ (Sec (φPoly N) W) p) (z : Fin N → ℂ)
    (hz₁ : eval z f₁ ≠ 0) (hz₂ : eval z f₂ ≠ 0) :
    (basicSec N f₁ p h₁ x).1 ⟨z, hz₁⟩ = (basicSec N f₂ p h₂ x).1 ⟨z, hz₂⟩ := by
  cases hf
  rfl

/-- **The overlap identity**: the `D(f)`-realization and the
`D(fg)`-realization of the same de Rham section agree at points of the
smaller non-vanishing locus (cover-dense naturality + the section-ring
compatibility). -/
theorem basicSec_mul (f g : Poly N) (p : ℕ)
    {W : (Spec (CommRingCat.of (Poly N))).Opens} (hf : dfOpen N f ≤ W)
    (hfg : dfOpen N (f * g) ≤ W) (x : DR ℂ (Sec (φPoly N) W) p)
    (z : Fin N → ℂ) (hz : eval z (f * g) ≠ 0) :
    (basicSec N f p hf x).1
        ⟨z, left_ne_zero_of_mul (by rwa [map_mul] at hz)⟩ =
      (basicSec N (f * g) p hfg x).1 ⟨z, hz⟩ := by
  have h2 : crossMulDR f g p (DeRham.map (secToLocA N f) p
      (DeRham.map (res (φPoly N) hf) p x)) =
      DeRham.map (secToLocA N (f * g)) p
        (DeRham.map (res (φPoly N) hfg) p x) := by
    calc crossMulDR f g p (DeRham.map (secToLocA N f) p
        (DeRham.map (res (φPoly N) hf) p x))
        = DeRham.map ((awayToAwayMul f g).comp (secToLocA N f)) p
            (DeRham.map (res (φPoly N) hf) p x) :=
          (LinearMap.congr_fun
            (DeRham.map_comp (secToLocA N f) (awayToAwayMul f g) p) _).symm
      _ = DeRham.map ((secToLocA N (f * g)).comp
            (res (φPoly N) (dfOpen_mul_le_left N f g))) p
            (DeRham.map (res (φPoly N) hf) p x) := by
          rw [secToLocA_res_mul]
      _ = DeRham.map (secToLocA N (f * g)) p
            (DeRham.map (res (φPoly N) (dfOpen_mul_le_left N f g)) p
              (DeRham.map (res (φPoly N) hf) p x)) :=
          LinearMap.congr_fun (DeRham.map_comp
            (res (φPoly N) (dfOpen_mul_le_left N f g))
            (secToLocA N (f * g)) p) _
      _ = DeRham.map (secToLocA N (f * g)) p
            (DeRham.map (res (φPoly N) hfg) p x) :=
          congrArg (DeRham.map (secToLocA N (f * g)) p)
            (map_res_map_res (φPoly N) (dfOpen_mul_le_left N f g) hf p x)
  have h1 := localizedRealize_mul_val f g p
    (DeRham.map (secToLocA N f) p (DeRham.map (res (φPoly N) hf) p x)) z hz
  rw [h2] at h1
  exact h1

/-- The pointwise value of the realization of a de Rham section over an
arbitrary Zariski open, through a chosen basic open at the point. -/
noncomputable def secVal (p : ℕ) {W : (Spec (CommRingCat.of (Poly N))).Opens}
    (x : DR ℂ (Sec (φPoly N) W) p) (z : Fin N → ℂ)
    (hz : modelToZariski N z ∈ W) : FormSpace N p :=
  (basicSec N (Classical.choose (exists_dfOpen_le N hz)) p
      (Classical.choose_spec (exists_dfOpen_le N hz)).2 x).1
    ⟨z, (modelToZariski_mem_dfOpen N _ z).mp
      (Classical.choose_spec (exists_dfOpen_le N hz)).1⟩

/-- **Choice-independence of the pointwise value**: `secVal` agrees with
the `D(f)`-realization for every basic open `D(f) ≤ W` through the point
(localization uniqueness, through the overlap identity at the product). -/
theorem secVal_spec (p : ℕ) {W : (Spec (CommRingCat.of (Poly N))).Opens}
    (x : DR ℂ (Sec (φPoly N) W) p) {z : Fin N → ℂ}
    (hz : modelToZariski N z ∈ W) (f : Poly N)
    (h1 : modelToZariski N z ∈ dfOpen N f) (h2 : dfOpen N f ≤ W) :
    secVal N p x z hz = (basicSec N f p h2 x).1
      ⟨z, (modelToZariski_mem_dfOpen N f z).mp h1⟩ := by
  have hgs := Classical.choose_spec (exists_dfOpen_le N hz)
  have hzg : eval z (Classical.choose (exists_dfOpen_le N hz)) ≠ 0 :=
    (modelToZariski_mem_dfOpen N _ z).mp hgs.1
  have hzf : eval z f ≠ 0 := (modelToZariski_mem_dfOpen N f z).mp h1
  have hzgf : eval z (Classical.choose (exists_dfOpen_le N hz) * f) ≠ 0 := by
    rw [map_mul]; exact mul_ne_zero hzg hzf
  have hzfg : eval z (f * Classical.choose (exists_dfOpen_le N hz)) ≠ 0 := by
    rw [map_mul]; exact mul_ne_zero hzf hzg
  have hgf_le : dfOpen N (Classical.choose (exists_dfOpen_le N hz) * f) ≤ W :=
    (dfOpen_mul_le_left N _ f).trans hgs.2
  have hfg_le : dfOpen N (f * Classical.choose (exists_dfOpen_le N hz)) ≤ W :=
    (dfOpen_mul_le_left N f _).trans h2
  have e1 := basicSec_mul N (Classical.choose (exists_dfOpen_le N hz)) f p
    hgs.2 hgf_le x z hzgf
  have e2 := basicSec_mul N f (Classical.choose (exists_dfOpen_le N hz)) p
    h2 hfg_le x z hzfg
  exact e1.trans ((basicSec_congr_poly N
    (mul_comm (Classical.choose (exists_dfOpen_le N hz)) f) p
    hgf_le hfg_le x z hzgf hzfg).trans e2.symm)

/-- Module-level decidability of Zariski membership for the
extension-by-zero (one uniform classical instance, so that the dite
spelling is stable across every statement of this file). -/
noncomputable instance instDecidableMemZariski
    (W : (Spec (CommRingCat.of (Poly N))).Opens) (z : Fin N → ℂ) :
    Decidable (modelToZariski N z ∈ W) :=
  Classical.dec _

/-- The extension-by-zero of the pointwise realization values. -/
noncomputable def secValExt (p : ℕ)
    {W : (Spec (CommRingCat.of (Poly N))).Opens}
    (x : DR ℂ (Sec (φPoly N) W) p) : (Fin N → ℂ) → FormSpace N p :=
  fun z => if hz : modelToZariski N z ∈ W then secVal N p x z hz else 0

/-- On the non-vanishing locus of a basic open inside `W`, the extended
value function is the extended `D(f)`-realization. -/
theorem secValExt_eq_on (p : ℕ) {W : (Spec (CommRingCat.of (Poly N))).Opens}
    (x : DR ℂ (Sec (φPoly N) W) p) {f : Poly N} (h2 : dfOpen N f ≤ W) :
    ∀ w ∈ nvLocus f, secValExt N p x w =
      sectionExtendV (basicSec N f p h2 x) w := by
  intro w hw
  have hπw : modelToZariski N w ∈ dfOpen N f :=
    (modelToZariski_mem_dfOpen N f w).mpr hw
  have hWw : modelToZariski N w ∈ W := h2 hπw
  show (if hz : modelToZariski N w ∈ W then secVal N p x w hz else 0) = _
  rw [dif_pos hWw, secVal_spec N p x hWw f hπw h2,
    sectionExtendV_apply_of_mem (basicSec N f p h2 x) hw]

/-- The extended value function is analytic on the preimage of `W`. -/
theorem analyticOnNhd_secValExt (p : ℕ)
    {W : (Spec (CommRingCat.of (Poly N))).Opens}
    (x : DR ℂ (Sec (φPoly N) W) p) :
    AnalyticOnNhd ℂ (secValExt N p x)
      (((Opens.map (modelToZariski N)).obj W : Opens (TopCat.of (Fin N → ℂ))) :
        Set (Fin N → ℂ)) := by
  intro z₀ hz₀
  obtain ⟨f, h1, h2⟩ := exists_dfOpen_le N (show modelToZariski N z₀ ∈ W from hz₀)
  have hz₀f : z₀ ∈ nvLocus f := (modelToZariski_mem_dfOpen N f z₀).mp h1
  refine (analyticOnNhd_sectionExtendV (basicSec N f p h2 x) z₀ hz₀f).congr ?_
  refine Filter.eventuallyEq_of_mem ((nvLocus f).isOpen.mem_nhds hz₀f)
    (fun w hw => ?_)
  exact (secValExt_eq_on N p x h2 w hw).symm

/-- **The section realization**: the de Rham section of the scheme over an
arbitrary Zariski open `W`, realized as a holomorphic `p`-form section
over the preimage of `W` under the model identification. -/
noncomputable def secRealize (p : ℕ)
    (W : (Spec (CommRingCat.of (Poly N))).Opens)
    (x : DR ℂ (Sec (φPoly N) W) p) :
    (omegaSheaf N (FormSpace N p)).presheaf.obj
      (op ((Opens.map (modelToZariski N)).obj W)) :=
  sectionOfAnalyticOnNhdV (analyticOnNhd_secValExt N p x)

theorem secRealize_val (p : ℕ) (W : (Spec (CommRingCat.of (Poly N))).Opens)
    (x : DR ℂ (Sec (φPoly N) W) p)
    (y : ↥((Opens.map (modelToZariski N)).obj W)) :
    (secRealize N p W x).1 y =
      secVal N p x (y : Fin N → ℂ) y.2 := by
  show (if hz : modelToZariski N ↑y ∈ W then secVal N p x ↑y hz else 0) = _
  rw [dif_pos]

/-- Additivity of the pointwise values. -/
theorem secVal_add (p : ℕ) {W : (Spec (CommRingCat.of (Poly N))).Opens}
    (x x' : DR ℂ (Sec (φPoly N) W) p) (z : Fin N → ℂ)
    (hz : modelToZariski N z ∈ W) :
    secVal N p (x + x') z hz = secVal N p x z hz + secVal N p x' z hz := by
  obtain ⟨f, h1, h2⟩ := exists_dfOpen_le N hz
  rw [secVal_spec N p (x + x') hz f h1 h2, secVal_spec N p x hz f h1 h2,
    secVal_spec N p x' hz f h1 h2]
  rw [show basicSec N f p h2 (x + x') =
      basicSec N f p h2 x + basicSec N f p h2 x' from by
    show localizedRealize f p (DeRham.map (secToLocA N f) p
        (DeRham.map (res (φPoly N) h2) p (x + x'))) = _
    rw [map_add, map_add, map_add]
    rfl]
  exact sections_add_val _ _ _

/-- Naturality of the pointwise values in the open. -/
theorem secVal_res (p : ℕ) {V W : (Spec (CommRingCat.of (Poly N))).Opens}
    (hVW : V ≤ W) (x : DR ℂ (Sec (φPoly N) W) p) (z : Fin N → ℂ)
    (hzV : modelToZariski N z ∈ V) :
    secVal N p (DeRham.map (res (φPoly N) hVW) p x) z hzV =
      secVal N p x z (hVW hzV) := by
  obtain ⟨f, h1, h2⟩ := exists_dfOpen_le N hzV
  rw [secVal_spec N p (DeRham.map (res (φPoly N) hVW) p x) hzV f h1 h2,
    secVal_spec N p x (hVW hzV) f h1 (h2.trans hVW)]
  show (localizedRealize f p (DeRham.map (secToLocA N f) p
      (DeRham.map (res (φPoly N) h2) p
        (DeRham.map (res (φPoly N) hVW) p x)))).1 _ =
    (localizedRealize f p (DeRham.map (secToLocA N f) p
      (DeRham.map (res (φPoly N) (h2.trans hVW)) p x))).1 _
  rw [map_res_map_res]

/-- **The d-square of the section realization**: realizing then
differentiating is differentiating then realizing (from the localized
d-intertwine, chosen-basic-open-locally). -/
theorem secRealize_d (p : ℕ) (W : (Spec (CommRingCat.of (Poly N))).Opens)
    (x : DR ℂ (Sec (φPoly N) W) p) :
    dSection (secRealize N p W x) =
      secRealize N (p + 1) W (DeRham.d ℂ (Sec (φPoly N) W) p x) := by
  refine Subtype.ext (funext fun ypt => ?_)
  obtain ⟨z, hz⟩ := ypt
  obtain ⟨f, h1, h2⟩ := exists_dfOpen_le N (show modelToZariski N z ∈ W from hz)
  have hzf : z ∈ nvLocus f := (modelToZariski_mem_dfOpen N f z).mp h1
  have hsub : ∀ w ∈ nvLocus f, w ∈ (Opens.map (modelToZariski N)).obj W :=
    fun w hw => h2 ((modelToZariski_mem_dfOpen N f w).mpr hw)
  -- the two junk-extensions agree near `z`
  have hev : sectionExtendV (secRealize N p W x) =ᶠ[nhds z]
      sectionExtendV (basicSec N f p h2 x) := by
    refine Filter.eventuallyEq_of_mem ((nvLocus f).isOpen.mem_nhds hzf)
      (fun w hw => ?_)
    rw [sectionExtendV_apply_of_mem (secRealize N p W x) (hsub w hw),
      sectionExtendV_apply_of_mem (basicSec N f p h2 x) hw, secRealize_val]
    have hπw : modelToZariski N w ∈ dfOpen N f :=
      (modelToZariski_mem_dfOpen N f w).mpr hw
    exact secVal_spec N p x (hsub w hw) f hπw h2
  -- the d-intertwine at the chosen basic open
  have hds : dSection (basicSec N f p h2 x) =
      basicSec N f (p + 1) h2 (DeRham.d ℂ (Sec (φPoly N) W) p x) := by
    show dSection (localizedRealize f p (DeRham.map (secToLocA N f) p
      (DeRham.map (res (φPoly N) h2) p x))) = _
    rw [dSection_localizedRealize]
    have e1 : DeRham.d ℂ (Localization.Away f) p
        (DeRham.map (secToLocA N f) p (DeRham.map (res (φPoly N) h2) p x)) =
        DeRham.map (secToLocA N f) (p + 1)
          (DeRham.d ℂ (Sec (φPoly N) (dfOpen N f)) p
            (DeRham.map (res (φPoly N) h2) p x)) :=
      LinearMap.congr_fun (d_comp_map (secToLocA N f) p) _
    have e2 : DeRham.d ℂ (Sec (φPoly N) (dfOpen N f)) p
        (DeRham.map (res (φPoly N) h2) p x) =
        DeRham.map (res (φPoly N) h2) (p + 1)
          (DeRham.d ℂ (Sec (φPoly N) W) p x) :=
      LinearMap.congr_fun (d_comp_map (res (φPoly N) h2) p) x
    rw [e1, e2]
    rfl
  -- assemble the two value computations
  show extDeriv (sectionExtendV (secRealize N p W x)) z = _
  rw [hev.extDeriv_eq]
  have hL : extDeriv (sectionExtendV (basicSec N f p h2 x)) z =
      (basicSec N f (p + 1) h2 (DeRham.d ℂ (Sec (φPoly N) W) p x)).1
        ⟨z, hzf⟩ := by
    calc extDeriv (sectionExtendV (basicSec N f p h2 x)) z
        = (dSection (basicSec N f p h2 x)).1 ⟨z, hzf⟩ := rfl
      _ = (basicSec N f (p + 1) h2
            (DeRham.d ℂ (Sec (φPoly N) W) p x)).1 ⟨z, hzf⟩ := by rw [hds]
  rw [hL, secRealize_val]
  have hπz : modelToZariski N z ∈ dfOpen N f :=
    (modelToZariski_mem_dfOpen N f z).mpr hzf
  exact (secVal_spec N (p + 1) (DeRham.d ℂ (Sec (φPoly N) W) p x) hz f
    hπz h2).symm

end SectionRealize

/-! ## 8. The comparison chain map on the de Rham sheaf complex (D2) -/

section ChainMap

variable (N : ℕ)

/-- **The presheaf-level comparison on all Zariski opens**: from the de
Rham presheaf of the scheme (as abelian groups) to the inverse image of
the holomorphic `p`-forms presheaf — over each open `W`, the section
realization `secRealize`.  A constructed morphism of presheaves; no claim
is made that it is an isomorphism. -/
noncomputable def locComparisonPresheaf (p : ℕ) :
    (presheafOpens (φPoly N) p ⋙
        forget₂ (ModuleCat.{0} ℂ) AddCommGrpCat.{0}) ⟶
      (Opens.map (modelToZariski N)).op ⋙
        omegaPresheafAb N (FormSpace N p) where
  app U := AddCommGrpCat.ofHom (AddMonoidHom.mk'
    (fun x => secRealize N p (unop U) x)
    (fun x x' => by
      show secRealize N p (unop U) (x + x') =
        secRealize N p (unop U) x + secRealize N p (unop U) x'
      refine Subtype.ext (funext fun y => ?_)
      rw [sections_add_val, secRealize_val, secRealize_val, secRealize_val]
      exact secVal_add N p x x' (y : Fin N → ℂ) y.2))
  naturality U V i := by
    ext x
    refine Subtype.ext (funext fun y => ?_)
    have hmem : (y : Fin N → ℂ) ∈ (Opens.map (modelToZariski N)).obj (unop U) :=
      leOfHom ((Opens.map (modelToZariski N)).map i.unop) y.2
    show (secRealize N p (unop V)
        (DeRham.map (res (φPoly N) i.unop.le) p x)).1 y =
      (secRealize N p (unop U) x).1 ⟨(y : Fin N → ℂ), hmem⟩
    rw [secRealize_val, secRealize_val, secVal_res]

/-- The site-level comparison: the de Rham sheaf on the small affine
Zariski site into the site restriction of the pushforward of `Ω^p_an`. -/
noncomputable def locComparisonSite (p : ℕ) :
    deRhamSheafAb (φPoly N) p ⟶
      (Scheme.AffineZariskiSite.sheafEquiv
          (X := Spec (CommRingCat.of (Poly N)))
          (A := AddCommGrpCat.{0})).inverse.obj
        ((pushforwardAb (modelToZariski N)).obj (formSheafAb N p)) :=
  ⟨Functor.whiskerLeft
    (Scheme.AffineZariskiSite.toOpensFunctor
      (Spec (CommRingCat.of (Poly N)))).op
    (locComparisonPresheaf N p)⟩

/-- The d-square of the presheaf-level comparison (from `secRealize_d`). -/
theorem locComparisonPresheaf_square (p : ℕ) :
    Functor.whiskerRight (dOpens (φPoly N) p)
        (forget₂ (ModuleCat.{0} ℂ) AddCommGrpCat.{0}) ≫
        locComparisonPresheaf N (p + 1) =
      locComparisonPresheaf N p ≫
        Functor.whiskerLeft (Opens.map (modelToZariski N)).op
          (dPresheafAb N p) := by
  ext U x
  refine Subtype.ext (funext fun y => ?_)
  show (secRealize N (p + 1) (unop U)
      (DeRham.d ℂ (Sec (φPoly N) (unop U)) p x)).1 y =
    (dSection (secRealize N p (unop U) x)).1 y
  exact congrFun (congrArg Subtype.val
    (secRealize_d N p (unop U) x).symm) y

/-- The d-square of the site-level comparison. -/
theorem locComparisonSite_square (p : ℕ) :
    dSheafAb (φPoly N) p ≫ locComparisonSite N (p + 1) =
      locComparisonSite N p ≫
        (Scheme.AffineZariskiSite.sheafEquiv
            (X := Spec (CommRingCat.of (Poly N)))
            (A := AddCommGrpCat.{0})).inverse.map
          ((pushforwardAb (modelToZariski N)).map (dSheafForms N p)) := by
  apply Sheaf.hom_ext
  have h := congrArg
    (Functor.whiskerLeft (Scheme.AffineZariskiSite.toOpensFunctor
      (Spec (CommRingCat.of (Poly N)))).op)
    (locComparisonPresheaf_square N p)
  rw [Functor.whiskerLeft_comp, Functor.whiskerLeft_comp] at h
  exact h

/-- The sheaf-level comparison on the space side, by the dense-subsite
adjunction: from the transported de Rham sheaf to the pushforward of
`Ω^p_an`.  A constructed morphism of sheaves; no claim is made that it is
an isomorphism. -/
noncomputable def locComparisonSheaf (p : ℕ) :
    (Scheme.AffineZariskiSite.sheafEquiv
        (X := Spec (CommRingCat.of (Poly N)))
        (A := AddCommGrpCat.{0})).functor.obj (deRhamSheafAb (φPoly N) p) ⟶
      (pushforwardAb (modelToZariski N)).obj (formSheafAb N p) :=
  ((Scheme.AffineZariskiSite.sheafEquiv
      (X := Spec (CommRingCat.of (Poly N)))
      (A := AddCommGrpCat.{0})).toAdjunction.homEquiv _ _).symm
    (locComparisonSite N p)

/-- **The comparison chain map on the algebraic de Rham sheaf complex**
(ℕ-indexed): from the space-side de Rham sheaf complex of
`Spec ℂ[x₁, …, x_N]` to the pushforward of the holomorphic de Rham
complex along the model identification.  This is the upgrade of
`JunctionForms.zarComparisonChainMapN` from the constant-sheaf-at-global-
forms source to the genuine de Rham sheaf source.  A constructed morphism
of complexes; **no claim is made that it is (or induces) an isomorphism
or a quasi-isomorphism.** -/
noncomputable def locChainMapN :
    deRhamSheafComplexSpaceN (φPoly N) ⟶
      ((pushforwardAb (modelToZariski N)).mapHomologicalComplex
        (ComplexShape.up ℕ)).obj (holomorphicDeRhamComplexN N) where
  f p := locComparisonSheaf N p
  comm' p q hpq := by
    obtain rfl : p + 1 = q := hpq
    have hsrc : (deRhamSheafComplexSpaceN (φPoly N)).d p (p + 1) =
        (Scheme.AffineZariskiSite.sheafEquiv
          (X := Spec (CommRingCat.of (Poly N)))
          (A := AddCommGrpCat.{0})).functor.map (dSheafAb (φPoly N) p) := by
      show (Scheme.AffineZariskiSite.sheafEquiv
          (X := Spec (CommRingCat.of (Poly N)))
          (A := AddCommGrpCat.{0})).functor.map
          ((deRhamSheafComplexN (φPoly N)).d p (p + 1)) = _
      rw [deRhamSheafComplexN_d]
      rfl
    have htgt : ((((pushforwardAb (modelToZariski N)).mapHomologicalComplex
          (ComplexShape.up ℕ)).obj (holomorphicDeRhamComplexN N)).d p (p + 1)) =
        (pushforwardAb (modelToZariski N)).map (dSheafForms N p) := by
      show (pushforwardAb (modelToZariski N)).map
          ((holomorphicDeRhamComplexN N).d p (p + 1)) = _
      rw [holomorphicDeRhamComplexN_d]
      rfl
    have h1 := (Adjunction.homEquiv_naturality_left_symm
      (adj := (Scheme.AffineZariskiSite.sheafEquiv
        (X := Spec (CommRingCat.of (Poly N)))
        (A := AddCommGrpCat.{0})).toAdjunction)
      (dSheafAb (φPoly N) p) (locComparisonSite N (p + 1))).symm
    have h2 := congrArg
      ((Scheme.AffineZariskiSite.sheafEquiv
        (X := Spec (CommRingCat.of (Poly N)))
        (A := AddCommGrpCat.{0})).toAdjunction.homEquiv _ _).symm
      (locComparisonSite_square N p)
    have h3 := Adjunction.homEquiv_naturality_right_symm
      (adj := (Scheme.AffineZariskiSite.sheafEquiv
        (X := Spec (CommRingCat.of (Poly N)))
        (A := AddCommGrpCat.{0})).toAdjunction)
      (locComparisonSite N p)
      ((pushforwardAb (modelToZariski N)).map (dSheafForms N p))
    rw [hsrc, htgt]
    exact (h1.trans (h2.trans h3)).symm

/-- **The upgraded forms input** (the exact `u`-slot of
`Junction.deRhamJunction`): the ℤ-reindexed comparison chain map on the
de Rham sheaf complex, in the pushforward form the junction template
consumes.  This retires the source-complex mismatch documented by
`HodgePilot.HodgePredicateAn` (module docstring): the source is the
space-side algebraic de Rham sheaf complex itself, not the
constant-sheaf complex at global forms.  A constructed morphism of
complexes; no claim is made that it is an isomorphism or a
quasi-isomorphism. -/
noncomputable def formsInputDR :
    Hyper.reindexZ (deRhamSheafComplexSpaceN (φPoly N)) ⟶
      ((pushforwardAb (modelToZariski N)).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj (holomorphicDeRhamComplexZ N) :=
  Hyper.reindexZMap (locChainMapN N) ≫
    reindexZCompatHom (pushforwardAb (modelToZariski N))
      (holomorphicDeRhamComplexN N)

end ChainMap

/-! ## 9. The junction on the genuine de Rham source (D3) -/

section JunctionDR

variable (N : ℕ)

/-- **The de Rham junction on affine `N`-space, at the genuine sheaf
source**: `Junction.deRhamJunction` instantiated at the upgraded forms
input `formsInputDR` — the transport
`ℍ^n_dR-space(Spec ℂ[x₁, …, x_N]) →+ ℍ^n(ℂᴺ, Ω^•_an)`
from the space-side algebraic de Rham hypercohomology (the *genuine*
de Rham sheaf complex, whose sections over a basic open are the de Rham
terms of the localized ring) to the hypercohomology of the holomorphic de
Rham complex on the model space.  The forms input that
`HodgePilot.Junction.deRhamJunction` carries as a hypothesis is here
**constructed**, at affine-`N`-space scope.  A constructed additive map;
**no claim is made that it is an isomorphism**, and no comparison theorem
is stated or implied. -/
noncomputable def junctionDR (n : ℤ) :
    DeRhamSheaf.hyperHdRSpace (φPoly N) n →+
      spaceHyperH (TopCat.of (Fin N → ℂ)) (zConstSheaf _)
        (holomorphicDeRhamComplexZ N) n :=
  deRhamJunction (φPoly N) (modelToZariski N) (holomorphicDeRhamComplexZ N)
    (formsInputDR N) n

/-- **The junction continued to the constant sheaf, on the genuine de Rham
source**: the composite
`ℍ^m_dR-space(Spec ℂ[x₁, …, x_N]) →+ H^m(ℂᴺ, ℂ)`
through the model-scope resolution of `HodgePilot.PolydiscResolution`
(`analyticResolutionInput`, the constructed e-input, a quasi-isomorphism
**on the model space `ℂᴺ` and nothing broader**).  "Betti" names sheaf
cohomology of the constant abelian sheaf of `HodgePilot.Betti` — *not*
singular cohomology.  A constructed additive map; **no claim is made that
it is an isomorphism**, and no comparison theorem is stated or
implied. -/
noncomputable def junctionDRToBetti (m : ℕ) :
    DeRhamSheaf.hyperHdRSpace (φPoly N) (m : ℤ) →+
      bettiC (TopCat.of (Fin N → ℂ)) m :=
  (((sheafHyperHSingleEquiv
        (Opens.grothendieckTopology (TopCat.of (Fin N → ℂ)))
        (bettiSheafC (TopCat.of (Fin N → ℂ))) m).symm.toAddMonoidHom).comp
      ((StalkDetect.sheafHyperHEquivOfQuasiIso
        (Opens.grothendieckTopology (TopCat.of (Fin N → ℂ)))
        (zConstSheaf _) (PolydiscResolution.analyticResolutionInput N)
        (m : ℤ)).symm.toAddMonoidHom)).comp
    (junctionDR N (m : ℤ))

/-- The junction continued to the constant sheaf, from **the site-level de
Rham hypercohomology** (THE de Rham cohomology of this development,
`DeRhamSheaf.hyperHdR`): the composite of `junctionDRToBetti` with the
site-to-space agreement equivalence of `HodgePilot.DeRhamSpaceAgree`
(P3, retired there).  A constructed additive map
`ℍ^m_dR(Spec ℂ[x₁, …, x_N]) →+ H^m(ℂᴺ, ℂ)`; **no claim is made that it
is an isomorphism**, and no comparison theorem is stated or implied. -/
noncomputable def junctionDRFromSite (m : ℕ) :
    DeRhamSheaf.hyperHdR (φPoly N) (m : ℤ) →+
      bettiC (TopCat.of (Fin N → ℂ)) m :=
  (junctionDRToBetti N m).comp
    (DeRhamSpaceAgree.hyperHdRSpaceEquiv (φPoly N) (m : ℤ)).toAddMonoidHom

end JunctionDR

/-! ## 10. The predicate upgrade (D4) -/

section Predicate

variable (N : ℕ)

/-- **The Hodge-class predicate on affine `N`-space, at the genuine de
Rham sheaf source** — the predicate upgrade of the localized-realization
stage: a rational class `c : H^{2p}(ℂᴺ, ℚ)` (sheaf-Betti carrier on the
model space) satisfies `IsHodgeClassAnDR N p c` iff its image under the
fully-instantiated Betti-side leg `HodgePredicateAn.uLegAn` lies in the
image, under the de Rham junction on the genuine sheaf source
(`junctionDR`), of the space-side naive (brutal-truncation) filtration
`HodgePredicate.dRSpaceFiltration` cut at `(p : ℤ)`, in cohomological
degree `((2 * p : ℕ) : ℤ)`.

This is the shape of `HodgePredicate.IsHodgeClassOfInputs` with the
`u`-slot **constructed** (`formsInputDR`, the localized realization) and
the de Rham side read on the space-side presentation of the genuine de
Rham sheaf complex — retiring the source-complex mismatch that
`HodgePilot.HodgePredicateAn` documented for its global-forms predicate
`IsHodgeClassAn` (which remains in place as the global-forms
calibration; no identification between the two predicates is made).  The
analytic side is the model space `ℂᴺ`, as in `HodgePredicateAn` (space
calibration there); nothing is asserted about `anTop (Poly N)`, and this
file instantiates neither `IsHodgeClassOfInputs` nor
`hodgeShapeOfInputs` (their `π` is pinned to `analyticToZariskiHom`).

This definition is **not** the classical Hodge condition as stated: its
relation to the classical rational-`F^p` condition on weight-`2p`
classes (the *filtration form*; `HodgePilot.HodgePredicate`, module
docstring (i)) is exactly as strong as the named unproved `Prop`s P1–P4
of `HodgePilot.HodgePredicate` and no stronger; its further reading as
the `(p,p)`-decomposition condition is additionally exactly as strong
as P6 and P7.  No claim is made that any
of the maps involved is an isomorphism.  Affine `N`-space has no
interesting Hodge classes classically; this rung is an engineering
receipt for the statement pipeline, not a mathematical flag. -/
def IsHodgeClassAnDR (p : ℕ)
    (c : bettiQ (TopCat.of (Fin N → ℂ)) (2 * p)) : Prop :=
  HodgePredicateAn.uLegAn N (2 * p) c ∈
    (dRSpaceFiltration (Poly N) (p : ℤ) ((2 * p : ℕ) : ℤ)).map
      (junctionDR N ((2 * p : ℕ) : ℤ))

/-- Definitional receipt: `IsHodgeClassAnDR` is literally the stated
membership — the `uLegAn`-image of `c` lies in the image of the naive
filtration of the genuine de Rham hypercohomology under the junction on
the localized-realization forms input. -/
theorem isHodgeClassAnDR_def (p : ℕ)
    (c : bettiQ (TopCat.of (Fin N → ℂ)) (2 * p)) :
    IsHodgeClassAnDR N p c ↔
      HodgePredicateAn.uLegAn N (2 * p) c ∈
        (dRSpaceFiltration (Poly N) (p : ℤ) ((2 * p : ℕ) : ℤ)).map
          (junctionDR N ((2 * p : ℕ) : ℤ)) :=
  Iff.rfl

/-- **The conjecture shape on affine `N`-space over a cycle-class input,
at the genuine de Rham sheaf source** — *this definition is parameterized
over the cycle-class input `cyc` and is NOT the Hodge conjecture; no
instantiation of it is claimed to exist.*

Given a *cycle-class input*
`cyc : CH^p(Spec ℂ[x₁, …, x_N]) →+ H^{2p}(ℂᴺ, ℚ)` (a free parameter,
deliberately never an existence-`Prop`, and **not**
`HodgePilot.Scheme.cycleClass` — see `HodgePilot.HodgePredicate`), the
shape asserts that every class accepted by `IsHodgeClassAnDR` is, after
clearing denominators, in the image of `cyc`: the **denominator-cleared
ℚ-span** form `∃ m ≠ 0, ∃ z, m • c = cyc z`.  The span clause must never
be "simplified" to `∃ z, c = cyc z` — on these additive-only carriers
that would render the *integral* analogue of the classical statement,
which is classically false (Atiyah–Hirzebruch; see the quantifier
discipline of `HodgePilot.HodgePredicate`; the proven-equivalent ℚ-span
reading on the ℚ-module structure is `HodgePilot.BettiQModule`).  The
Noetherian hypothesis is discharged by
`HodgePredicateAn.instIsNoetherianRingPolyCarrier`.  Affine-space aside:
`𝔸ᴺ` has no interesting Hodge classes classically; this shape pins types
and is not a mathematical flag. -/
def hodgeShapeAnDROfInput (p : ℕ)
    (cyc : Scheme.ChowGroup (Spec (CommRingCat.of (Poly N))) (p : ℕ∞) →+
      bettiQ (TopCat.of (Fin N → ℂ)) (2 * p)) : Prop :=
  ∀ c : bettiQ (TopCat.of (Fin N → ℂ)) (2 * p), IsHodgeClassAnDR N p c →
    ∃ (m : ℤ) (z : Scheme.ChowGroup (Spec (CommRingCat.of (Poly N))) (p : ℕ∞)),
      m ≠ 0 ∧ m • c = cyc z

end Predicate



end HodgePilot.ComparisonLocalize

end
