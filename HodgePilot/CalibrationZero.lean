import HodgePilot.HodgeFlagProper

/-! # Calibration receipt: the zero class is accepted

The first nonvacuity calibration receipt for the Hodge-class predicate at
smooth-proper scope (outside-review guard N5): for every ℂ-scheme with
smooth-proper structure morphism, every relative dimension `d` and every
`p`, the zero Betti class satisfies
`HodgeFlagProper.IsHodgeClassProper g d p 0`.

**Deliberately trivial.**  The images of `0` under the predicate's maps
are `0`, and `0` lies in every subgroup image.  This file entitles
exactly the sentence "the zero class is accepted" and no more: it says
nothing about any nonzero class, it does not calibrate the predicate's
extension beyond nonemptiness of the accepted set, and it proves no
nonvanishing of any class in any carrier.  Nothing here makes the Hodge
conjecture statable.

Ported from the ℙ¹ golden-path recon receipt file (`p1gp_receipts.lean`,
2026-07-14), where it was proved and kernel-audited.
-/

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 1000000

noncomputable section

open CategoryTheory TopologicalSpace AlgebraicGeometry

namespace HodgePilot

namespace CalibrationZero

open HodgePilot.Betti HodgePilot.Analytic HodgePilot.ChartsResolution
open HodgePilot.HodgeFlagCertified HodgePilot.HodgeFlagProper

/-- **The zero class is accepted by the Hodge-class predicate**
(nonvacuity guard, outside-review N5): for any ℂ-scheme with
smooth-proper structure morphism, `IsHodgeClassProper g d p 0` holds —
the images of `0` are `0`, and `0` lies in every subgroup image.
Deliberately trivial: this is the first nonvacuity calibration receipt,
entitled as "the zero class is accepted" and no more.

**Legacy v1 (untwisted)** — per the 2026-07-15 Tate-twist rebase (outside
review #8), the official-convention twin is
`HodgePilot.TwistedPredicate.isHodgeClassProperTwisted_zero`; this
untwisted nonvacuity guard is kept verbatim as the historical variant. -/
theorem isHodgeClassProper_zero {X : Scheme.{0}} (g : X ⟶ Spec (CommRingCat.of ℂ))
    (d : ℕ) [SmoothOfRelativeDimension d g] [AlgebraicGeometry.IsProper g] (p : ℕ) :
    IsHodgeClassProper g d p 0 := by
  show analyticDeRhamChartsEquiv g d (2 * p)
      (toComplexCoeffs (TopCat.of (SPoints g)) (2 * p) 0) ∈ _
  rw [map_zero, map_zero]
  exact AddSubgroup.zero_mem _

end CalibrationZero

end HodgePilot

end
