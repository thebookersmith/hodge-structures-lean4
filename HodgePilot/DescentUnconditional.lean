import HodgePilot.SingularResolutionZero
import HodgePilot.CochainAcyclic
import HodgePilot.LocallyContractible

/-!
# Unconditional descent: sheaf cohomology of the constant `ℚ`-sheaf from the global sections of the sheafified cochain complex

This module marries `HodgePilot.CochainAcyclic` to the conditional descent
assemblies: the acyclicity theorems of that file discharge the one binder left
open by `HodgePilot.SingularResolutionZero.conditionalSpaceDescentEquiv` — the
`Γ`-acyclicity of the sheafified cochain sheaves — producing the
**unconditional** space-level descent equivalences at exactly the scopes where
that acyclicity is proven:

* `spaceDescentEquivOfParacompactOpens` — on a paracompact Hausdorff,
  strongly locally contractible space all of whose opens carry paracompact
  subspace topology, the sheaf cohomology `Sheaf.H (constQSheaf X) (n + 1)`
  of the constant `ℚ`-sheaf is additively equivalent to the `(n + 1)`-st
  cohomology of the global-sections complex `Γ(⊤, 𝒮^•)` of the sheafified
  cochain complex — the statement of `conditionalSpaceDescentEquiv` with its
  acyclicity binder gone;
* `unconditionalSpaceDescentEquiv` — **the headline**: the same equivalence
  on a metrizable, strongly locally contractible space, with
  `[MetrizableSpace ↑X]` discharging Hausdorffness and both paracompactness
  hypotheses at once (via
  `CochainAcyclic.subsingleton_H_sheafifiedCochain_of_metrizable`);
* `spaceDescentEquivCPoints`, `spaceDescentEquivSPoints` — the consumer
  corollaries at the analytic point-spaces `CPoints A` and
  `SPoints (structMor A)` of a finite-type ℂ-algebra `A` whose structure
  morphism is smooth of relative dimension `d`: metrizability from
  `HodgePilot.CPointsMetrizable`, strong local contractibility from
  `HodgePilot.LocallyContractible` (the smoothness hypothesis is what buys
  the latter — the acyclicity alone needs only finite type);
* `sheafHEquivOfSectionsCohomologyEquiv` — the assembly receipt: any
  additive group identified with the `(n + 1)`-st cohomology of the
  global-sections complex is identified with
  `Sheaf.H (constQSheaf X) (n + 1)`, by composition with the headline.  The
  input identification is a hypothesis, consumed and not proven here;
* `spaceDescentZeroEquivSlc` — degree zero: on a strongly locally
  contractible space (no metrizability, no paracompactness — degree zero
  needs no acyclicity), the degree-`0` cocycles of the global-sections
  complex are additively equivalent to `Sheaf.H (constQSheaf X) 0`.

## Claim discipline

The equivalences of this module identify the sheaf cohomology of the constant
`ℚ`-sheaf with the cohomology of the **global sections of the sheafified
cochain complex**, at exactly the stated hypotheses, and with nothing else.
The sheaf-level carriers throughout are the sheafified cochain sheaves of
`HodgePilot.SingularResolution` — the word "singular" is not used in this
file for any sheaf-level carrier.  **No identification with singular
cohomology is stated or implied — the sheafified complex's global sections
are not singular cochains**: no singular-cochain object appears on either
side of any equivalence here, and the identification of sheaf cohomology with
singular cohomology remains the named, future, unproven and undeclared Prop
(`SingularSheafComparison`, the P4-Prop of the commentary in
`HodgePilot.HodgePredicate`), untouched by this module.  Nothing here makes
the Hodge conjecture statable.
-/

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
  AlgebraicGeometry HodgePilot.Analytic HodgePilot.SingularResolution
  HodgePilot.AcyclicDescent

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 1000000

noncomputable section

namespace HodgePilot.DescentUnconditional

/-! ## The unconditional space-level descent equivalences -/

set_option backward.isDefEq.respectTransparency false in
/-- **Unconditional descent at paracompact-opens scope**: on a paracompact
Hausdorff, strongly locally contractible space all of whose opens carry
paracompact subspace topology, the sheaf cohomology
`Sheaf.H (constQSheaf X) (n + 1)` of the constant `ℚ`-sheaf is additively
equivalent to the `(n + 1)`-st cohomology of the global-sections complex
`Γ(⊤, 𝒮^•)` of the sheafified cochain complex — the statement of
`HodgePilot.SingularResolutionZero.conditionalSpaceDescentEquiv` with its
acyclicity binder discharged by
`HodgePilot.CochainAcyclic.subsingleton_H_sheafifiedCochain`.

**No identification with singular cohomology is stated or implied — the
sheafified complex's global sections are not singular cochains.** -/
def spaceDescentEquivOfParacompactOpens (X : TopCat.{0})
    [StronglyLocallyContractibleSpace ↑X] [ParacompactSpace ↑X] [T2Space ↑X]
    (hpar : ∀ W : Opens X, ParacompactSpace ↥W) (n : ℕ) :
    (↥(sectionsCocycles (⊤ : Opens X) (sheafifiedCochainComplex X) (n + 1)) ⧸
      ((sectionsCoboundaries (⊤ : Opens X) (sheafifiedCochainComplex X) n).addSubgroupOf
        (sectionsCocycles (⊤ : Opens X) (sheafifiedCochainComplex X) (n + 1)))) ≃+
      Sheaf.H (constQSheaf X) (n + 1) :=
  HodgePilot.SingularResolutionZero.conditionalSpaceDescentEquiv X
    (fun i m => HodgePilot.CochainAcyclic.subsingleton_H_sheafifiedCochain hpar i m) n

set_option backward.isDefEq.respectTransparency false in
/-- **The headline: unconditional descent at metrizable scope.**  On a
metrizable, strongly locally contractible space, the sheaf cohomology
`Sheaf.H (constQSheaf X) (n + 1)` of the constant `ℚ`-sheaf is additively
equivalent to the `(n + 1)`-st cohomology of the global-sections complex
`Γ(⊤, 𝒮^•)` of the sheafified cochain complex, with no acyclicity or
exactness hypothesis left: metrizability discharges Hausdorffness and both
paracompactness hypotheses
(`HodgePilot.CochainAcyclic.subsingleton_H_sheafifiedCochain_of_metrizable`),
and strong local contractibility supplies the stalkwise exactness inputs
(`HodgePilot.SingularResolutionZero`).

**No identification with singular cohomology is stated or implied — the
sheafified complex's global sections are not singular cochains**: that
identification remains the named, future, unproven and undeclared Prop
(`SingularSheafComparison`), untouched here. -/
def unconditionalSpaceDescentEquiv (X : TopCat.{0})
    [StronglyLocallyContractibleSpace ↑X] [MetrizableSpace ↑X] (n : ℕ) :
    (↥(sectionsCocycles (⊤ : Opens X) (sheafifiedCochainComplex X) (n + 1)) ⧸
      ((sectionsCoboundaries (⊤ : Opens X) (sheafifiedCochainComplex X) n).addSubgroupOf
        (sectionsCocycles (⊤ : Opens X) (sheafifiedCochainComplex X) (n + 1)))) ≃+
      Sheaf.H (constQSheaf X) (n + 1) :=
  HodgePilot.SingularResolutionZero.conditionalSpaceDescentEquiv X
    (fun i m =>
      HodgePilot.CochainAcyclic.subsingleton_H_sheafifiedCochain_of_metrizable X i m) n

/-! ## Consumer corollaries at the analytic point-spaces -/

set_option backward.isDefEq.respectTransparency false in
/-- **Instantiation at the affine analytic point-space**: for a finite-type
ℂ-algebra `A` whose structure morphism is smooth of relative dimension `d`,
the sheaf cohomology of the constant `ℚ`-sheaf on the analytic point-space
`CPoints A` is additively equivalent to the `(n + 1)`-st cohomology of the
global-sections complex of the sheafified cochain complex — metrizability by
`HodgePilot.Analytic.instMetrizableSpaceCPoints`, strong local
contractibility by
`HodgePilot.LocallyContractible.stronglyLocallyContractibleSpace_cPoints`. -/
def spaceDescentEquivCPoints (A : Type) [CommRing A] [Algebra ℂ A]
    [Algebra.FiniteType ℂ A] (d : ℕ) [SmoothOfRelativeDimension d (structMor A)]
    (n : ℕ) :
    (↥(sectionsCocycles (⊤ : Opens (TopCat.of (CPoints A)))
        (sheafifiedCochainComplex (TopCat.of (CPoints A))) (n + 1)) ⧸
      ((sectionsCoboundaries (⊤ : Opens (TopCat.of (CPoints A)))
          (sheafifiedCochainComplex (TopCat.of (CPoints A))) n).addSubgroupOf
        (sectionsCocycles (⊤ : Opens (TopCat.of (CPoints A)))
          (sheafifiedCochainComplex (TopCat.of (CPoints A))) (n + 1)))) ≃+
      Sheaf.H (constQSheaf (TopCat.of (CPoints A))) (n + 1) := by
  haveI : StronglyLocallyContractibleSpace (CPoints A) :=
    HodgePilot.LocallyContractible.stronglyLocallyContractibleSpace_cPoints A d
  haveI : StronglyLocallyContractibleSpace ↑(TopCat.of (CPoints A)) :=
    inferInstanceAs (StronglyLocallyContractibleSpace (CPoints A))
  haveI : MetrizableSpace ↑(TopCat.of (CPoints A)) :=
    inferInstanceAs (MetrizableSpace (CPoints A))
  exact unconditionalSpaceDescentEquiv (TopCat.of (CPoints A)) n

set_option backward.isDefEq.respectTransparency false in
/-- **Instantiation at the scheme-level analytic point-space of an affine
ℂ-scheme**: for a finite-type ℂ-algebra `A` whose structure morphism is
smooth of relative dimension `d`, the sheaf cohomology of the constant
`ℚ`-sheaf on `SPoints (structMor A)` is additively equivalent to the
`(n + 1)`-st cohomology of the global-sections complex of the sheafified
cochain complex — metrizability by
`HodgePilot.Analytic.instMetrizableSpaceSPointsAffine`, strong local
contractibility by
`HodgePilot.LocallyContractible.stronglyLocallyContractibleSpace_sPoints_affine`. -/
def spaceDescentEquivSPoints (A : Type) [CommRing A] [Algebra ℂ A]
    [Algebra.FiniteType ℂ A] (d : ℕ) [SmoothOfRelativeDimension d (structMor A)]
    (n : ℕ) :
    (↥(sectionsCocycles (⊤ : Opens (TopCat.of (SPoints (structMor A))))
        (sheafifiedCochainComplex (TopCat.of (SPoints (structMor A)))) (n + 1)) ⧸
      ((sectionsCoboundaries (⊤ : Opens (TopCat.of (SPoints (structMor A))))
          (sheafifiedCochainComplex (TopCat.of (SPoints (structMor A)))) n).addSubgroupOf
        (sectionsCocycles (⊤ : Opens (TopCat.of (SPoints (structMor A))))
          (sheafifiedCochainComplex (TopCat.of (SPoints (structMor A)))) (n + 1)))) ≃+
      Sheaf.H (constQSheaf (TopCat.of (SPoints (structMor A)))) (n + 1) := by
  haveI : StronglyLocallyContractibleSpace (SPoints (structMor A)) :=
    HodgePilot.LocallyContractible.stronglyLocallyContractibleSpace_sPoints_affine A d
  haveI : StronglyLocallyContractibleSpace ↑(TopCat.of (SPoints (structMor A))) :=
    inferInstanceAs (StronglyLocallyContractibleSpace (SPoints (structMor A)))
  haveI : MetrizableSpace ↑(TopCat.of (SPoints (structMor A))) :=
    inferInstanceAs (MetrizableSpace (SPoints (structMor A)))
  exact unconditionalSpaceDescentEquiv (TopCat.of (SPoints (structMor A))) n

/-! ## The assembly receipt and the degree-zero equivalence -/

set_option backward.isDefEq.respectTransparency false in
/-- **The assembly receipt**: on a metrizable, strongly locally contractible
space, any additive group `G` identified with the `(n + 1)`-st cohomology of
the global-sections complex of the sheafified cochain complex is identified
with `Sheaf.H (constQSheaf X) (n + 1)`, by composing with the headline
descent equivalence.  The identification `e` is a **hypothesis, consumed and
not proven here** — in particular, nothing in this module supplies such an
identification for any singular-cochain carrier: whether the cohomology of
the global-sections complex agrees with singular cohomology is exactly the
future presheaf-vs-sheaf global-sections stage, not any part of this file. -/
def sheafHEquivOfSectionsCohomologyEquiv (X : TopCat.{0})
    [StronglyLocallyContractibleSpace ↑X] [MetrizableSpace ↑X]
    {G : Type*} [AddCommGroup G] (n : ℕ)
    (e : G ≃+
      (↥(sectionsCocycles (⊤ : Opens X) (sheafifiedCochainComplex X) (n + 1)) ⧸
        ((sectionsCoboundaries (⊤ : Opens X) (sheafifiedCochainComplex X) n).addSubgroupOf
          (sectionsCocycles (⊤ : Opens X) (sheafifiedCochainComplex X) (n + 1))))) :
    G ≃+ Sheaf.H (constQSheaf X) (n + 1) :=
  e.trans (unconditionalSpaceDescentEquiv X n)

set_option backward.isDefEq.respectTransparency false in
/-- **Degree zero, unconditionally at strongly locally contractible scope**:
the degree-`0` cocycles of the global-sections complex of the sheafified
cochain complex are additively equivalent to `Sheaf.H (constQSheaf X) 0`.
Degree zero needs no acyclicity, so neither metrizability nor paracompactness
is assumed — `AcyclicDescent.spaceDescentZeroEquiv` instantiated at the mono
augmentation and both stalkwise-exactness inputs of
`HodgePilot.SingularResolutionZero`. -/
def spaceDescentZeroEquivSlc (X : TopCat.{0})
    [StronglyLocallyContractibleSpace ↑X] :
    ↥(sectionsCocycles (⊤ : Opens X) (sheafifiedCochainComplex X) 0) ≃+
      Sheaf.H (constQSheaf X) 0 :=
  spaceDescentZeroEquiv (augmentationSheaf_comp_d X)
    (HodgePilot.SingularResolutionZero.mono_augmentationSheaf X)
    (fun x =>
      HodgePilot.SingularResolutionZero.stalkFunctor_map_exact_augmentedShortComplex X x)
    (fun i x =>
      HodgePilot.SingularResolutionZero.stalkFunctor_map_exact_sheafifiedCochainComplex X i x)

end HodgePilot.DescentUnconditional
