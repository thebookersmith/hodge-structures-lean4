import HodgePilot.ProjectiveLine

/-! # The projectivity-witness predicate, and the projective line
# witnesses it

The outside reviews asked for the classical statement's *projectivity*
hypothesis as a named predicate (existence of a closed immersion into
some `ℙⁿ`), definable once a `ℙⁿ`-shaped object exists in the
development; golden-path wave 1 (`HodgePilot.ProjectiveLine`) supplied
that object.  This module defines the predicate and proves the one
witness this rung is entitled to: the projective line witnesses it via
the identity closed immersion.

## Main definitions

* `projModel n` — the standard projective model
  `ℙⁿ_ℂ = Proj ℂ[X₀, …, Xₙ]`: the pin's `Proj` at the total-degree
  grading of the `(n+1)`-variable polynomial ring over `ℂ` — exactly
  the `HodgePilot.ProjectiveLine.p1` pattern
  (`MvPolynomial.homogeneousSubmodule`) at `Fin (n+1)`;
  `ProjectiveLine.p1 = projModel 1` definitionally
  (`projectiveLine_eq_projModel`).
* `modelStructMor n : projModel n ⟶ Spec ℂ` — its structure morphism:
  the pin's `Proj.toSpecZero` composed with `Spec` of the grade-zero
  identification `modelGradeZeroEquiv n` (the `(n+1)`-variable
  generalization of `ProjectiveLine.gradeZeroEquiv`);
  `modelStructMor 1 = ProjectiveLine.structMor` definitionally
  (`modelStructMor_one`).
* `IsProjectiveWitnessed X` — **the projectivity-witness predicate**:
  there exist `n : ℕ` and a closed immersion `X ⟶ projModel n`, in the
  pin's sense `AlgebraicGeometry.IsClosedImmersion`.
* `IsProjectiveWitnessedOver g` — the over-`ℂ` refinement: the closed
  immersion is additionally required to be compatible with the
  structure morphisms (`f ≫ modelStructMor n = g`).
* Witnesses: every `projModel n` witnesses both predicates via the
  identity morphism (a closed immersion by the pin's iso instance);
  in particular the projective line does
  (`isProjectiveWitnessed_p1`, `isProjectiveWitnessedOver_structMor`).

## Claim discipline (the ceilings, in full)

`IsProjectiveWitnessed` is a **named predicate and nothing more**.
This Mathlib pin has no projectivity predicate for schemes (fresh grep
receipt at this pin: zero `IsProjective` declarations under
`Mathlib/AlgebraicGeometry/`; the pin's closed-immersion predicate
`AlgebraicGeometry.IsClosedImmersion` is consumed here, not
redefined).  **No equivalence of this predicate with any classical
notion of projectivity, or with any pin notion — in particular with
`AlgebraicGeometry.IsProper` — is claimed or proved.**  Nothing here
proves that a scheme satisfying the predicate is proper, separated,
smooth, of finite type, or anything else; and nothing here proves that
any proper scheme satisfies the predicate.  (Classically,
projective-over-`ℂ` implies proper; that implication is **not**
formalized here, and the per-`X` proper-vs-projective calibration of
the proper-scope flags — `HodgePilot.HodgePredicate`, "Proper vs
projective" — is unchanged by this module.)  The bare predicate does
not constrain the closed immersion to be compatible with any structure
morphism; the `Over` refinement does, and the only proved relation
between the two is the implication `isProjectiveWitnessed_of_over`.
The models `projModel n` are one exhibited choice of `ℙⁿ`-shaped
objects (the pin's `Proj` is the only such object at this pin); no
canonicity is claimed for the choice, and no scheme other than the
models themselves is proved to satisfy either predicate here.  Nothing
here makes the Hodge conjecture statable.

## Credits

`Proj`, `Proj.toSpecZero` and the closed-immersion predicate with its
iso instance are Andrew Yang's, Jujian Zhang's and the Mathlib
community's infrastructure; the grade-zero identification pattern and
the `p1` object are `HodgePilot.ProjectiveLine` (golden-path wave 1).
-/

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 1000000

noncomputable section

open CategoryTheory AlgebraicGeometry

attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgePilot

namespace ProjectivityWitness

/-! ## 1. The projective models and their structure morphisms -/

/-- **The standard projective model** `ℙⁿ_ℂ = Proj ℂ[X₀, …, Xₙ]`: the
pin's `Proj` at the total-degree grading
(`MvPolynomial.homogeneousSubmodule`) of the `(n+1)`-variable
polynomial ring over `ℂ`, at `Scheme.{0}` — the
`HodgePilot.ProjectiveLine.p1` pattern at `Fin (n+1)`.  One exhibited
choice of `ℙⁿ`-shaped object (the pin's only one); a definition, not a
claim. -/
abbrev projModel (n : ℕ) : Scheme.{0} :=
  Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ)

/-- Receipt: the projective line of `HodgePilot.ProjectiveLine` is the
first projective model, definitionally. -/
theorem projectiveLine_eq_projModel : ProjectiveLine.p1 = projModel 1 :=
  rfl

theorem modelGradeZero_algebraMap_bijective (n : ℕ) :
    Function.Bijective
      (algebraMap ℂ (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ 0)) := by
  constructor
  · intro a b hab
    exact MvPolynomial.C_injective (Fin (n + 1)) ℂ (congrArg Subtype.val hab)
  · intro x
    have hx : (x : MvPolynomial (Fin (n + 1)) ℂ) ∈
        (1 : Submodule ℂ (MvPolynomial (Fin (n + 1)) ℂ)) := by
      rw [← MvPolynomial.homogeneousSubmodule_zero]
      exact x.2
    obtain ⟨c, hc⟩ := Submodule.mem_one.mp hx
    exact ⟨c, Subtype.ext hc⟩

/-- Degree-zero homogeneous polynomials in `n + 1` variables are the
constants: `ℂ ≃+* (𝒜 0)` via the algebra map — the `(n+1)`-variable
generalization of `HodgePilot.ProjectiveLine.gradeZeroEquiv`. -/
def modelGradeZeroEquiv (n : ℕ) :
    ℂ ≃+* (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ 0) :=
  RingEquiv.ofBijective
    (algebraMap ℂ (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ 0))
    (modelGradeZero_algebraMap_bijective n)

/-- **The structure morphism of the `n`-th projective model**: the
pin's `Proj.toSpecZero` followed by `Spec` of the grade-zero
identification — the `HodgePilot.ProjectiveLine.structMor` pattern at
`Fin (n+1)`.  One exhibited choice of presentation; no canonicity is
claimed. -/
def modelStructMor (n : ℕ) : projModel n ⟶ Spec (CommRingCat.of ℂ) :=
  Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ) ≫
    Spec.map ((modelGradeZeroEquiv n).toCommRingCatIso.hom)

/-- Receipt: the structure morphism of the first projective model is
the structure morphism of the projective line, definitionally. -/
theorem modelStructMor_one : modelStructMor 1 = ProjectiveLine.structMor :=
  rfl

/-! ## 2. The predicate and its over-`ℂ` refinement -/

/-- **The projectivity-witness predicate**: a scheme `X` is
*projectivity-witnessed* if there exist `n : ℕ` and a closed immersion
`X ⟶ projModel n` — a closed immersion into `Proj` of the
`(n+1)`-variable homogeneous coordinate ring over `ℂ`, in the pin's
sense `AlgebraicGeometry.IsClosedImmersion`.

**A named predicate and nothing more** (module docstring ceilings in
full): no equivalence with any classical or pin notion of projectivity
or properness is claimed or proved; satisfying this predicate is not
proved to imply — or to be implied by — properness, separatedness,
smoothness, or anything else; and the closed immersion is not required
to be compatible with any structure morphism (for that, see
`IsProjectiveWitnessedOver`).  Nothing here makes the Hodge conjecture
statable. -/
def IsProjectiveWitnessed (X : Scheme.{0}) : Prop :=
  ∃ (n : ℕ) (f : X ⟶ projModel n), IsClosedImmersion f

/-- **The over-`ℂ` refinement of the projectivity-witness predicate**:
for a scheme `X` with structure morphism `g : X ⟶ Spec ℂ`, there exist
`n : ℕ` and a closed immersion `X ⟶ projModel n` compatible with the
structure morphisms.  Same ceilings as `IsProjectiveWitnessed`: a
named predicate; no equivalence with any classical or pin notion is
claimed or proved. -/
def IsProjectiveWitnessedOver {X : Scheme.{0}}
    (g : X ⟶ Spec (CommRingCat.of ℂ)) : Prop :=
  ∃ (n : ℕ) (f : X ⟶ projModel n),
    IsClosedImmersion f ∧ f ≫ modelStructMor n = g

/-- The over-`ℂ` refinement implies the bare predicate (forget the
compatibility clause) — the only relation between the two predicates
proved in this development. -/
theorem isProjectiveWitnessed_of_over {X : Scheme.{0}}
    {g : X ⟶ Spec (CommRingCat.of ℂ)} (h : IsProjectiveWitnessedOver g) :
    IsProjectiveWitnessed X := by
  obtain ⟨n, f, hf, -⟩ := h
  exact ⟨n, f, hf⟩

/-! ## 3. The witnesses -/

/-- Receipt: the identity of a scheme is a closed immersion (the pin's
instance for isomorphisms). -/
theorem isClosedImmersion_id (X : Scheme.{0}) : IsClosedImmersion (𝟙 X) :=
  inferInstance

/-- Every projective model witnesses the predicate, via the identity
closed immersion. -/
theorem isProjectiveWitnessed_projModel (n : ℕ) :
    IsProjectiveWitnessed (projModel n) :=
  ⟨n, 𝟙 (projModel n), inferInstance⟩

/-- Every projective model witnesses the over-`ℂ` refinement at its
structure morphism, via the identity closed immersion. -/
theorem isProjectiveWitnessedOver_modelStructMor (n : ℕ) :
    IsProjectiveWitnessedOver (modelStructMor n) :=
  ⟨n, 𝟙 (projModel n), inferInstance, Category.id_comp _⟩

/-- **The projective line is projectivity-witnessed**, via the identity
closed immersion `p1 ⟶ projModel 1` (`p1 = projModel 1`
definitionally; the identity is a closed immersion by the pin's iso
instance).  The one witness this rung is entitled to; no other scheme
is proved to satisfy the predicate here. -/
theorem isProjectiveWitnessed_p1 :
    IsProjectiveWitnessed ProjectiveLine.p1 :=
  ⟨1, 𝟙 ProjectiveLine.p1, inferInstance⟩

/-- **The projective line witnesses the over-`ℂ` refinement at its
structure morphism**, via the identity closed immersion
(compatibility is `Category.id_comp` plus the definitional receipt
`modelStructMor_one`). -/
theorem isProjectiveWitnessedOver_structMor :
    IsProjectiveWitnessedOver ProjectiveLine.structMor :=
  ⟨1, 𝟙 ProjectiveLine.p1, inferInstance,
    (Category.id_comp _).trans modelStructMor_one⟩

end ProjectivityWitness

end HodgePilot

end
