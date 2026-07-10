import Mathlib
import HodgePilot

/-! # Solution extension: the headline flags, witnessed

States the *identical* theorems as `ChallengeExt.lean` (same names, same
statements, same `open`s) and witnesses each one by a **direct reference to
the shipped declaration** it certifies.  Building this file — or running the
comparator with `comparator_ext.json` — certifies that the project's shipped
declarations inhabit the stated types.

See `ChallengeExt.lean`'s header for the device-faithfulness note: these
flags reference constructed project carriers, so the certification shape is
"the shipped declaration inhabits this type", the witness being the shipped
declaration itself.  Each witness below is a one-liner naming the source.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry
open HodgePilot HodgePilot.Analytic HodgePilot.Betti HodgePilot.DeRhamPresheaf
  HodgePilot.DeRhamSheaf HodgePilot.Hyper HodgePilot.StalkDetect HodgePilot.Junction
  HodgePilot.DLog HodgePilot.CycleClassOne HodgePilot.ChartsSmoothAffine
  HodgePilot.ChartsGlue HodgePilot.DiscResolution
open scoped Manifold ContDiff

namespace ChallengeExt

/-! ## Flag A — `HodgePilot.CycleClassOne.chernOneF`. -/

/-- **Challenge A**, witnessed by `HodgePilot.CycleClassOne.chernOneF`. -/
theorem chernOneF_exists
    {R : Type*} [CommRing R] {X : Scheme} (φ : R →+* Γ(X, ⊤)) :
    Nonempty (unitsAffineH X 1 →+ hodgeFiltrationDR φ 1 2) :=
  ⟨chernOneF φ⟩

/-! ## Flag B — `HodgePilot.ChartsSmoothAffine.isManifold_smoothAffineScheme`. -/

/-- **Challenge B**, witnessed by
`HodgePilot.ChartsSmoothAffine.isManifold_smoothAffineScheme`. -/
theorem manifold_smoothAffineScheme
    (S : Type) [CommRing S] [Algebra ℂ S] (d : ℕ)
    [SmoothOfRelativeDimension d (structMor S)] :
    @IsManifold ℂ _ (Fin d → ℂ) _ _ (Fin d → ℂ) _ 𝓘(ℂ, Fin d → ℂ) ω (CPoints S) _
      (chartedSpaceSmoothAffineScheme S d) :=
  isManifold_smoothAffineScheme S d

/-- **Challenge B2**, witnessed by
`HodgePilot.ChartsGlue.isManifold_sPointsSmooth`. -/
theorem manifold_sPointsSmooth
    {X : Scheme} (sX : X ⟶ Spec (CommRingCat.of ℂ)) (d : ℕ)
    [SmoothOfRelativeDimension d sX] :
    @IsManifold ℂ _ (Fin d → ℂ) _ _ (Fin d → ℂ) _ 𝓘(ℂ, Fin d → ℂ) ω
      (SPoints sX) _ (chartedSpaceSPointsSmooth sX d) :=
  isManifold_sPointsSmooth sX d

/-! ## Flag C — `HodgePilot.DiscResolution.analyticDeRhamEquiv`. -/

/-- **Challenge C**, witnessed by
`HodgePilot.DiscResolution.analyticDeRhamEquiv`. -/
theorem analyticDeRhamEquiv_exists (m : ℕ) :
    Nonempty (bettiC (TopCat.of (Fin 1 → ℂ)) m ≃+
      spaceHyperH (TopCat.of (Fin 1 → ℂ))
        (zConstSheaf (Opens.grothendieckTopology (TopCat.of (Fin 1 → ℂ))))
        (holomorphicDeRhamComplexZ 1) (m : ℤ)) :=
  ⟨analyticDeRhamEquiv m⟩

/-! ## Flag D — `HodgePilot.Junction.deRhamJunctionAn` /
`HodgePilot.Junction.junctionToBettiOfInputs`. -/

/-- **Challenge D1**, witnessed by `HodgePilot.Junction.deRhamJunctionAn`. -/
theorem deRhamJunctionAn_exists
    (A : Type) [CommRing A] [Algebra ℂ A]
    (K : CochainComplex (Sheaf (Opens.grothendieckTopology (anTop A))
      AddCommGrpCat.{0}) ℤ)
    (u : reindexZ (deRhamSheafComplexSpaceN (cRingHom (structMor A))) ⟶
      ((pushforwardAb (analyticToZariskiHom A)).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj K)
    (n : ℤ) :
    Nonempty (hyperHdRSpace (cRingHom (structMor A)) n →+
      spaceHyperH (anTop A) (zConstSheaf _) K n) :=
  ⟨deRhamJunctionAn A K u n⟩

/-- **Challenge D2**, witnessed by
`HodgePilot.Junction.junctionToBettiOfInputs`. -/
theorem junctionToBettiOfInputs_exists
    (A : Type) [CommRing A] [Algebra ℂ A]
    (K : CochainComplex (Sheaf (Opens.grothendieckTopology (anTop A))
      AddCommGrpCat.{0}) ℤ)
    (u : reindexZ (deRhamSheafComplexSpaceN (cRingHom (structMor A))) ⟶
      ((pushforwardAb (analyticToZariskiHom A)).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj K)
    (e : (CochainComplex.singleFunctor
        (Sheaf (Opens.grothendieckTopology (anTop A)) AddCommGrpCat.{0}) 0).obj
          (bettiSheafC (anTop A)) ⟶ K)
    [QuasiIso e] (n : ℕ) :
    Nonempty (hyperHdRSpace (cRingHom (structMor A)) (n : ℤ) →+ bettiC (anTop A) n) :=
  ⟨junctionToBettiOfInputs A K u e n⟩

end ChallengeExt
