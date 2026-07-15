import HodgePilot.ExclusionEngine
import HodgePilot.FullNonvanishing

/-! # The exclusion staircase: the first certified carrier-depth VELLICH

This module welds the development's three constructed **exclusion rungs for one
class** — the projective line's point-divisor class — into a single certified
artifact, and adds the missing top rung.

**The one class, three carriers of strictly increasing constructive power.**
The point-divisor class of `ℙ¹` is certified *excluded from the principal
(rationally-trivial-data) family* at each of three constructed carriers:

* **R1** — the units carrier `H¹(ℙ¹, 𝒪^*) = unitsH1 p1`, witness `dinfClass`,
  nonvanishing `ProjectiveLineUnits.dinfClass_ne_zero`;
* **R2** — the `σ≥1`-truncated degree-2 de Rham hypercohomology carrier of
  `ProjectiveLineDetection`, witness `dinfCycleClassTrunc`, nonvanishing
  `GradedEdgeProof.dinfCycleClassTrunc_ne_zero`;
* **R3** — the FULL degree-2 de Rham hypercohomology carrier
  `F¹ ℍ²_dR(ℙ¹)`, witness `dinfCycleClass`, nonvanishing
  `FullNonvanishing.dinfCycleClass_ne_zero` (**this module's headline rung**:
  the engine's §5 note declined the full-carrier exclusion because "no
  nonvanishing on the full degree-2 carrier is on the books at this pin" — a
  reason that went stale when `FullNonvanishing` landed).

R1 and R2 already ship as exclusion certificates in
`HodgePilot.ExclusionEngine` (`dinfClass_excludedFrom_principal`,
`dinfCycleClassTrunc_excludedFrom_principal`).  This module ships **R3** and
then bundles all three, with their proven transports, into the `VellichRung`
staircase object.

**The transports (this is one ascending class, not three coincidences).**
`T₂₃` is the truncation inclusion `ιBrutalTruncGE`, and it is **injective by
the interference wall** (`FullNonvanishing.trunc_ι_injective`, from
`H¹(𝒪) = 0`); it carries rung 2's witness onto rung 3's
(`ProjectiveLineDetection.dinfCycleClassTrunc_ι`).  Because that injectivity
is a *theorem* (not a construction), the top rung R3 implies the rung below by
descent: R3's nonvanishing descends along the injective transport to
re-certify R2 (`rung2_ne_zero_of_rung3`), giving R2 a second, independent
proof that must agree with the direct `GradedEdgeProof` route — the
monotone-hardness coherence spine.  (`T₁₂`, the first-Chern/`dlog` link
R1 → R2, is the shipped receipt
`ProjectiveLineDetection.truncationBridge_dinfCycleClassTrunc` together with
the negative control `chernOneTrunc_principal`; the staircase cites it, since
each rung's witness corresponds under the bridge.)

## Claim discipline (the ceilings; each clause is load-bearing)

The entitlement of this module, in full: **a certified relative constructive
inaccessibility of one constructed class from named principal-data families,
on three constructed carriers, plus the transports that make the three about
one class.**  In particular:

* Every carrier here is an **explicitly constructed** hypercohomology / units
  carrier of this development, with its **naive (brutal-truncation)**
  filtration.  No identification of any of them with `H^i` of any other
  cohomology theory — classical, analytic, singular, Čech, or
  derived-functor-on-modules — is constructed, stated, implied, or approached;
  no comparison theorem, no comparison map, no cup product, no intersection
  product, no degeneration statement appears anywhere except inside these
  negations.
* An exclusion certificate here says: this class of the constructed carrier is
  not in the additive closure of the image of this constructed principal-data
  family.  **It is NOT the classical bounded-degree exclusion** ("no algebraic
  cycle of degree ≤ d represents `c`"), which would require Chow-variety
  machinery that exists in no proof assistant; that statement enters this
  development only as the never-proved, never-consumed bridge `Prop`s of
  `ExclusionEngine` §4.
* `H¹(𝒪^*)` is *classically* the Picard group and `dinfClass` its point class;
  **no Picard group, no degree homomorphism, and no cycle class map on a Chow
  group is constructed or identified here** — these words occur only in
  negations.  The sheaf carriers are sheafified cochain-sheaf objects; the
  word "singular" is never used for them.
* The nonvanishing facts consumed here are consumed at exactly their shipped
  entitlements (units / `σ≥1`-truncated / full de Rham degree-2 carrier);
  nothing stronger is derived from them.
* Nothing here makes the Hodge conjecture statable.

## Credits

The generic subgroup machinery is Mathlib's (`AddSubgroup.closure`,
`AddSubgroup.map`, `AddMonoidHom.range`).  The image-subgroup / exclusion
engine and the rung-1/rung-2 specimens are `HodgePilot.ExclusionEngine`; the
full-carrier nonvanishing, the interference-wall injectivity and the
truncation short exact sequence are `HodgePilot.FullNonvanishing`; the
representative receipt and the `T₁₂` bridge are
`HodgePilot.ProjectiveLineDetection`; the truncated nonvanishing is
`HodgePilot.GradedEdgeProof`; the units nonvanishing is
`HodgePilot.ProjectiveLineUnits`; the constructed objects and divisor data are
`HodgePilot.ProjectiveLine` / `HodgePilot.CartierClass`.  `Ext`, `Sheaf.H`,
the derived category and hypercohomology infrastructure are Joël Riou's (and
collaborators') Mathlib work; the small affine Zariski site is Andrew Yang's.
-/

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 1000000

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace MonoidalCategory Abelian
  AlgebraicGeometry

attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgePilot

namespace ExclusionStaircase

open HodgePilot.CycCarrier HodgePilot.CartierClass HodgePilot.DLog
  HodgePilot.DeRhamPresheaf HodgePilot.DeRhamSheaf HodgePilot.Hyper
  HodgePilot.CyclePairing HodgePilot.CycSpliceIterate HodgePilot.CycleClassOne
  HodgePilot.ProjectiveLine HodgePilot.ProjectiveLineUnits
  HodgePilot.ProjectiveLineGraded HodgePilot.ProjectiveLineDetection
  HodgePilot.ExclusionEngine HodgePilot.FullNonvanishing

/-! ## A. RUNG 3 — the full-carrier exclusion certificate (THE HEADLINE)

The exclusion the engine's §5 note explicitly declined, now reachable because
`FullNonvanishing.dinfCycleClass_ne_zero` landed: the point-divisor cycle
class `dinfCycleClass` is excluded from the principal-data image subgroup at
the FULL degree-2 de Rham carrier `F¹ ℍ²_dR(ℙ¹)`, giving the strict separation
`principalCycleImage < divisorCycleImage` at that carrier. -/

section RungThree

/-- ⭐ **The subgroup-membership form of the full-carrier exclusion**: the
point-divisor cycle class is not in the principal-data image subgroup at
`F¹ ℍ²_dR(ℙ¹)`.  Consumes `principalCycleImage_eq_bot` (principal data die,
generic engine fact) and the unconditional `FullNonvanishing.dinfCycleClass_ne_zero`
at exactly its shipped full-carrier entitlement.  A statement about the
constructed carrier only; NOT a classical bounded-degree exclusion; nothing
here makes the Hodge conjecture statable. -/
theorem dinfCycleClass_notMem_principalCycleImage :
    dinfCycleClass ∉ principalCycleImage p1 (cRingHom structMor) := by
  intro h
  rw [principalCycleImage_eq_bot, AddSubgroup.mem_bot] at h
  exact FullNonvanishing.dinfCycleClass_ne_zero h

/-- ⭐ **The full-carrier exclusion certificate**: the point-divisor cycle
class `dinfCycleClass` is excluded from the image subgroup of the
principal-data assignment at `F¹ ℍ²_dR(ℙ¹)`.  The `ExcludedFrom`-predicate
form of the exclusion, consuming the shipped `cdivCycleClass_principal`
(principal classes die) and the full-carrier nonvanishing. -/
theorem dinfCycleClass_excludedFrom_principal :
    ExcludedFrom (fun y : Sheaf.H (KUnitsAffine p1) 0 =>
      cdivCycleClass p1 (cRingHom structMor)
        (Sheaf.H.map (divisorsπAffine p1) 0 y)) dinfCycleClass :=
  excludedFrom_of_forall_eq_zero
    (fun y => cdivCycleClass_principal p1 (cRingHom structMor) y)
    FullNonvanishing.dinfCycleClass_ne_zero

/-- ⭐⭐ **The headline strict separation (full de Rham carrier)**: on `ℙ¹`
the principal-data image subgroup is strictly contained in the divisor-data
image subgroup at the FULL degree-2 carrier `F¹ ℍ²_dR(ℙ¹)`, witnessed by the
(unconditionally nonzero) point-divisor cycle class.  This is the third and
strongest rung of the exclusion ladder — the units rung
(`principalClassImage_lt_divisorClassImage_p1`) and the `σ≥1`-truncated rung
(`principalTruncImage_lt_divisorTruncImage`) already ship in the engine; this
completes the ladder to the full de Rham carrier. -/
theorem principalCycleImage_lt_divisorCycleImage_p1 :
    principalCycleImage p1 (cRingHom structMor)
      < divisorCycleImage p1 (cRingHom structMor) :=
  lt_of_eq_bot_of_mem_of_ne_zero (principalCycleImage_eq_bot p1 (cRingHom structMor))
    dinfCycleClass_mem_divisorCycleImage FullNonvanishing.dinfCycleClass_ne_zero

/-- The point-divisor cycle class lies in the full first-Chern image subgroup
at `F¹ ℍ²_dR(ℙ¹)` — a spanning receipt one level up from
`dinfCycleClass_mem_divisorCycleImage`, through the engine inclusion
`divisorCycleImage_le_chernOneImage`. -/
theorem dinfCycleClass_mem_chernOneImage :
    dinfCycleClass ∈ chernOneImage p1 (cRingHom structMor) :=
  divisorCycleImage_le_chernOneImage p1 (cRingHom structMor)
    dinfCycleClass_mem_divisorCycleImage

/-- **The full first-Chern image subgroup at `F¹ ℍ²_dR(ℙ¹)` is nonzero** —
the companion nontriviality receipt (mining candidate C1's companion): the
image of the first Chern class map on the full degree-2 carrier contains the
nonzero class `dinfCycleClass`, so it is not the zero subgroup.  (No claim
that it is proper, or improper, in its carrier.) -/
theorem chernOneImage_ne_bot :
    chernOneImage p1 (cRingHom structMor) ≠ ⊥ := by
  intro h
  apply FullNonvanishing.dinfCycleClass_ne_zero
  have hmem := dinfCycleClass_mem_chernOneImage
  rw [h, AddSubgroup.mem_bot] at hmem
  exact hmem

end RungThree

/-! ## B. THE `VellichRung` OBJECT + coherence (THE M3 SPINE)

A first-class record bundling, at one carrier, the data of an exclusion rung:
the divisor image, the principal image (`= ⊥`), a nonzero witness of the
divisor image.  Its two derived facts are the strict separation and the
exclusion.  The three point-divisor rungs assemble as one-line record
literals, and the coherence theorems (the transports and the descent) make the
three rungs demonstrably about ONE ascending class. -/

section Vellich

/-- **A staircase rung**: at a carrier `M`, a divisor-data image subgroup, a
principal-data image subgroup that is the zero subgroup, and a witness of the
divisor image that is nonzero — the minimal data certifying `witness` excluded
from the principal family and `principalImage < divisorImage`.  A packaging
record: its content is entirely the three facts stored in its fields (a
`principal = ⊥` receipt, a witness membership, a witness nonvanishing), none
true by definition. -/
structure VellichRung (M : Type*) [AddCommGroup M] where
  /-- The divisor-data image subgroup (the class is hit here). -/
  divisorImage : AddSubgroup M
  /-- The principal-data image subgroup (the class is excluded from here). -/
  principalImage : AddSubgroup M
  /-- The excluded/witnessing class. -/
  witness : M
  /-- The principal-data image is the zero subgroup. -/
  principal_eq_bot : principalImage = ⊥
  /-- The witness lies in the divisor-data image. -/
  witness_mem : witness ∈ divisorImage
  /-- The witness is nonzero. -/
  witness_ne_zero : witness ≠ 0

/-- **Derived: the strict separation** `principalImage < divisorImage`, the
engine's `lt_of_eq_bot_of_mem_of_ne_zero` applied to the rung's fields. -/
theorem VellichRung.separation {M : Type*} [AddCommGroup M] (r : VellichRung M) :
    r.principalImage < r.divisorImage :=
  lt_of_eq_bot_of_mem_of_ne_zero r.principal_eq_bot r.witness_mem r.witness_ne_zero

/-- **Derived: the exclusion** `witness ∉ principalImage`. -/
theorem VellichRung.excluded {M : Type*} [AddCommGroup M] (r : VellichRung M) :
    r.witness ∉ r.principalImage := by
  rw [r.principal_eq_bot, AddSubgroup.mem_bot]
  exact r.witness_ne_zero

/-- **Rung 1 — the units carrier `H¹(ℙ¹, 𝒪^*)`.**  Witness `dinfClass`;
principal image `⊥` by `principalClassImage_eq_bot`; nonvanishing
`ProjectiveLineUnits.dinfClass_ne_zero`. -/
def dinfRung1 : VellichRung (unitsH1 p1) where
  divisorImage := divisorClassImage p1
  principalImage := principalClassImage p1
  witness := dinfClass
  principal_eq_bot := principalClassImage_eq_bot p1
  witness_mem := dinfClass_mem_divisorClassImage
  witness_ne_zero := dinfClass_ne_zero

set_option backward.isDefEq.respectTransparency false in
/-- **Rung 2 — the `σ≥1`-truncated degree-2 de Rham carrier.**  Witness
`dinfCycleClassTrunc`; principal image `⊥` by `principalTruncImage_eq_bot`;
nonvanishing `GradedEdgeProof.dinfCycleClassTrunc_ne_zero`. -/
def dinfRung2 :
    VellichRung (sheafHyperH (Scheme.AffineZariskiSite.grothendieckTopology p1)
      (zConstSheaf (Scheme.AffineZariskiSite.grothendieckTopology p1))
      (brutalTruncGE (deRhamSheafComplex φC) 1) 2) where
  divisorImage := divisorTruncImage
  principalImage := principalTruncImage
  witness := dinfCycleClassTrunc
  principal_eq_bot := principalTruncImage_eq_bot
  witness_mem := dinfCycleClassTrunc_mem_divisorTruncImage
  witness_ne_zero := GradedEdgeProof.dinfCycleClassTrunc_ne_zero

set_option backward.isDefEq.respectTransparency false in
/-- **Rung 3 — the FULL degree-2 de Rham carrier `F¹ ℍ²_dR(ℙ¹)`.**  Witness
`dinfCycleClass`; principal image `⊥` by `principalCycleImage_eq_bot`;
nonvanishing `FullNonvanishing.dinfCycleClass_ne_zero`.  The rung this module
harvested. -/
def dinfRung3 : VellichRung ↥(hodgeFiltrationDR (cRingHom structMor) 1 2) where
  divisorImage := divisorCycleImage p1 (cRingHom structMor)
  principalImage := principalCycleImage p1 (cRingHom structMor)
  witness := dinfCycleClass
  principal_eq_bot := principalCycleImage_eq_bot p1 (cRingHom structMor)
  witness_mem := dinfCycleClass_mem_divisorCycleImage
  witness_ne_zero := FullNonvanishing.dinfCycleClass_ne_zero

/-- Drift-guard (`rfl`): rung 1's witness is the units point-divisor class. -/
theorem dinfRung1_witness : dinfRung1.witness = dinfClass := rfl

/-- Drift-guard (`rfl`): rung 2's witness is the truncated cycle class. -/
theorem dinfRung2_witness : dinfRung2.witness = dinfCycleClassTrunc := rfl

/-- Drift-guard (`rfl`): rung 3's witness is wave 1's literal `dinfCycleClass`. -/
theorem dinfRung3_witness : dinfRung3.witness = dinfCycleClass := rfl

/-- Drift-guard (`rfl`): rung 3's divisor image is the full-carrier
divisor-data image subgroup. -/
theorem dinfRung3_divisorImage :
    dinfRung3.divisorImage = divisorCycleImage p1 (cRingHom structMor) := rfl

/-- Drift-guard (`rfl`): rung 3's principal image is the full-carrier
principal-data image subgroup. -/
theorem dinfRung3_principalImage :
    dinfRung3.principalImage = principalCycleImage p1 (cRingHom structMor) := rfl

set_option backward.isDefEq.respectTransparency false in
/-- **Transport `T₂₃` is injective (the interference wall).**  The truncation
inclusion `σ≥1 ℍ² → ℍ²` in degree 2 has zero kernel, because the preceding
term of the long exact sequence is controlled by `H¹(𝒪) = 0` — this is
precisely why rung 3 is a genuine step up from rung 2, and the hardest rung.
Re-export of `FullNonvanishing.trunc_ι_injective`, named as the staircase's
`T₂₃` transport. -/
theorem transport₂₃_injective :
    Function.Injective
      ⇑(sheafHyperHMap (Scheme.AffineZariskiSite.grothendieckTopology p1)
        (zConstSheaf (Scheme.AffineZariskiSite.grothendieckTopology p1))
        (ιBrutalTruncGE (deRhamSheafComplex φC) 1) 2) :=
  FullNonvanishing.trunc_ι_injective

set_option backward.isDefEq.respectTransparency false in
/-- **Transport `T₂₃` carries rung 2's witness onto rung 3's.**  The image of
`dinfRung2.witness` (`= dinfCycleClassTrunc`) under the truncation inclusion in
degree 2 is the underlying `ℍ²`-class of `dinfRung3.witness` (`= dinfCycleClass`)
— the shipped receipt `ProjectiveLineDetection.dinfCycleClassTrunc_ι`, restated
against the record's fields (the two witnesses are the SAME ascending class,
one carrier apart). -/
theorem transport₂₃_witness :
    sheafHyperHMap (Scheme.AffineZariskiSite.grothendieckTopology p1)
        (zConstSheaf (Scheme.AffineZariskiSite.grothendieckTopology p1))
        (ιBrutalTruncGE (deRhamSheafComplex φC) 1) 2 dinfRung2.witness =
      (dinfRung3.witness : hyperHdR (cRingHom structMor) 2) :=
  dinfCycleClassTrunc_ι

end Vellich

/-! ## C. The monotone-hardness descent (the coherence cross-check)

The top rung implies the rung below: R3's nonvanishing DESCENDS along the
injective transport `T₂₃` to re-certify R2.  Because both principal images are
`⊥`, exclusion at each rung reduces to "the witness is nonzero", so the descent
is exactly "`ι x ≠ 0 → x ≠ 0`" — a genuine logical implication (`T₂₃` is
injective and carries the rung-2 witness to the rung-3 witness).  This gives R2
a second, independent proof; it necessarily agrees with the direct
`GradedEdgeProof.dinfCycleClassTrunc_ne_zero` route (both are proofs of the
same proposition), a drift-guard on the two nonvanishing routes. -/

section Descent

/-- **The descent of nonvanishing (the monotone-hardness spine).**  If the
full-carrier class `dinfCycleClass` is nonzero, then its `σ≥1`-level
representative `dinfCycleClassTrunc` is nonzero — because the injective
transport `T₂₃` carries the latter onto the former.  A hypothesis-form
implication: R3-nonvanishing ⟹ R2-nonvanishing. -/
theorem rung2_ne_zero_of_rung3
    (h : (dinfCycleClass : hyperHdR (cRingHom structMor) 2) ≠ 0) :
    dinfCycleClassTrunc ≠ 0 := by
  intro h0
  apply h
  rw [← dinfCycleClassTrunc_ι, h0]
  exact map_zero _

/-- **Cross-check receipt**: discharging the descent with the shipped
full-carrier nonvanishing re-derives `dinfCycleClassTrunc ≠ 0` through the
interference wall.  This is an INDEPENDENT re-derivation routed through R3, and
it necessarily agrees with the direct route
`GradedEdgeProof.dinfCycleClassTrunc_ne_zero` (both prove the same
proposition) — a coherence cross-check, not new information. -/
theorem dinfCycleClassTrunc_ne_zero_via_descent : dinfCycleClassTrunc ≠ 0 :=
  rung2_ne_zero_of_rung3 FullNonvanishing.dinfCycleClass_coe_ne_zero

/-- **R2's exclusion, re-derived through the descent.**  The engine ships the
truncated-carrier exclusion `dinfCycleClassTrunc_excludedFrom_principal`
directly (nonvanishing from `GradedEdgeProof`); here the SAME exclusion is
obtained with the nonvanishing sourced instead from the full carrier via the
injective wall.  The two proofs of the same exclusion must and do agree — the
descent falsifier. -/
theorem dinfCycleClassTrunc_excludedFrom_principal_via_descent :
    ExcludedFrom (fun y : Sheaf.H (KUnitsAffine p1) 0 =>
      chernOneTrunc φC (cdivClassAffine p1
        (Sheaf.H.map (divisorsπAffine p1) 0 y)))
      dinfCycleClassTrunc :=
  excludedFrom_of_forall_eq_zero (fun y => chernOneTrunc_principal y)
    dinfCycleClassTrunc_ne_zero_via_descent

end Descent

/-! ## D. The untyped-`ℍ²` presentation of R3 (a receipt, NOT a fourth rung)

`F¹ ℍ²_dR(ℙ¹)` is *definitionally an `AddSubgroup` of* the untyped
`ℍ²_dR(ℙ¹) = hyperHdR (cRingHom structMor) 2` (`hodgeFiltrationDR` is an
`AddSubgroup (hyperHdR φ n)`).  Presenting R3 at the untyped carrier is
therefore the SAME rung in a second presentation — shipped here only as a
receipt, **never** as a separate staircase level.  Honesty flag preserved in
every docstring below. -/

section UntypedReceipt

set_option backward.isDefEq.respectTransparency false in
/-- The divisor-data image subgroup pushed forward to the untyped carrier
`ℍ²_dR(ℙ¹)` along the subgroup inclusion `F¹ ↪ ℍ²`.  (Same rung as R3, second
presentation.) -/
def divisorCycleImageUntyped : AddSubgroup (hyperHdR (cRingHom structMor) 2) :=
  AddSubgroup.map (hodgeFiltrationDR (cRingHom structMor) 1 2).subtype
    (divisorCycleImage p1 (cRingHom structMor))

set_option backward.isDefEq.respectTransparency false in
/-- Receipt: the underlying `ℍ²`-class of the point-divisor cycle class lies in
the untyped divisor image subgroup. -/
theorem dinfCycleClass_coe_mem_divisorCycleImageUntyped :
    (dinfCycleClass : hyperHdR (cRingHom structMor) 2) ∈ divisorCycleImageUntyped :=
  ⟨dinfCycleClass, dinfCycleClass_mem_divisorCycleImage, rfl⟩

/-- Receipt: the point-divisor class is nonzero AS AN ELEMENT OF the untyped
carrier `ℍ²_dR(ℙ¹)` — `FullNonvanishing.dinfCycleClass_coe_ne_zero`, named as
the untyped-presentation nonvanishing.  (Same rung as R3.) -/
theorem dinfCycleClass_coe_ne_zero_receipt :
    (dinfCycleClass : hyperHdR (cRingHom structMor) 2) ≠ 0 :=
  FullNonvanishing.dinfCycleClass_coe_ne_zero

/-- Receipt: principal-divisor classes stay zero in the untyped carrier
`ℍ²_dR(ℙ¹)` — the negative control at the untyped presentation
(`FullNonvanishing.principal_cycleClass_coe_eq_zero`). -/
theorem principal_coe_eq_zero_receipt (y : Sheaf.H (KUnitsAffine p1) 0) :
    ((cdivCycleClassC structMor (Sheaf.H.map (divisorsπAffine p1) 0 y) :
      hodgeFiltrationDRC structMor 1 2) : hyperHdR (cRingHom structMor) 2) = 0 :=
  FullNonvanishing.principal_cycleClass_coe_eq_zero y

end UntypedReceipt

/-! ## KILL FINDINGS — documented non-theorems (never faked)

Two candidates the design killed; recorded here as documentation.  KILL-3
carries a TRUE negation (the horizontal axis provably collapses); KILL-1 is a
docstring only, because its content is a meta-observation about the corpus, not
a theorem this pin can state.

### KILL-1 — a tall chain inside ONE carrier (documentation only, no theorem)

There is **no** honest `⊥ < A < B` chain of principal-type image subgroups
inside a single `ℙ¹` carrier at this pin.  A genuine three-level chain in one
group needs **two independent certified nonzero classes**; every `ℙ¹` carrier
calibrated here (`H¹(𝒪^*)`, `σ≥1`-truncated `ℍ²`, full `ℍ²`) carries exactly
ONE nonvanishing witness on the books — `dinfClass` and its images.  A
restricted / degree-bounded sub-family's image is therefore either `⊥` or the
witness line, jumping with no intermediate step, capping any same-carrier chain
at two levels.  (Classically each is rank one — `Pic ℙ¹ = ℤ`, `H² = ℂ` — but
NO such rank identification is held or claimed either way; these words appear
only in this negation.)  A tall same-group chain would require a
Picard-rank-≥2 / `h² ≥ 2` variety, parked.  The honest staircase for a rank-1
curve is therefore the VERTICAL (carrier-depth) vellich above, not a vertical
chain inside one group.  No theorem is stated for this finding. -/

section KillThree

set_option backward.isDefEq.respectTransparency false in
/-- **KILL-3, the documented degeneracy (a true negation).**  The DUAL of the
vertical vellich — the horizontal (higher-codimension / splice-level) axis —
provably COLLAPSES on the curve at the first step: no class is excluded at
splice level 1 on `ℙ¹`, because the constructed degree-4 carrier is trivial
(`H⁴(curve) = 0`, transposed).  Re-export of
`ExclusionEngine.not_excludedAtLevel_one_p1`, placed here as the honest
contrast to the ascending vertical staircase — the horizontal axis descends to
triviality, it does not ascend. -/
theorem horizontalAxis_collapses_at_level_one
    (y : ↥(affineZHodgeFiltration p1 (pairAnchorAffine p1)
      (reindexZ (deRhamSheafZComplexN (cRingHom structMor)))
      ((1 + 1 : ℕ) : ℤ) (2 * ((1 + 1 : ℕ) : ℤ)))) :
    ¬ ExcludedAtLevel (cRingHom structMor) 1 y :=
  not_excludedAtLevel_one_p1 y

end KillThree

end ExclusionStaircase

end HodgePilot

end
