import HodgePilot.ExclusionStaircase

/-! # `exclusionDegree` — the certified lower staircase as an abstract invariant

This module lifts `HodgePilot.ExclusionEngine`'s per-carrier exclusion
certificates into a single graded **invariant**: for a class `y` and a
**monotone family of construction-image subgroups** `F : ℕ → AddSubgroup M`
inside one ambient group `M`, it assigns a hardness value in `ℕ∞` measuring how
far up the family `y` is certifiably excluded — a one-sided, kernel-checked
approximation to constructive hardness, relative to the **named** family `F`.

`cyclesearch_recon_2026-07-14 §B.3` records that the classical minimal-degree
invariant `mindeg(c)` is not computable (its well-definedness is HC for `c`),
so only its **bounded-degree lower approximations** are workable objects, and
that *"study the computable lower staircase, not the conjectural invariant"* is
searched-and-not-found in the literature. This module is that lower staircase,
made a certified object over the development's constructed carriers.

## The two dual invariants

* `exclusionDegree F y` — the supremum in `ℕ∞` of the levels at which `y` is
  certifiably excluded (`y ∉ F d`). The **certified lower** object: a witness
  at level `d` forces `exclusionDegree F y ≥ d`.
* `constructionDegree F y` — the infimum in `ℕ∞` of the levels at which `y` is
  built (`y ∈ F d`); `⊤` if never. The constructed-family analogue of the
  classical minimal degree, which `exclusionDegree` lower-bounds
  (`exclusionDegree_le_constructionDegree`). Its finite values are the honest
  staircase heights (`exclusionDegree`'s sup-form collapses `0` and "never
  excluded" to the same `⊥`; `constructionDegree`'s inf-form does not).

Monotonicity of exclusion is a **theorem** here, not a definitional choice:
from the family's monotonicity, exclusion at level `d` descends to every lower
level (`ExcludedUpTo.of_le`), exactly mirroring the engine's
`ExclusionEngine.excludedFrom_anti`.

## The honest census (this pin, `ℙ¹` — the invariant SAYS its ceiling)

Four certified instances, no fudge; the pin's rank-one carriers permit no
taller staircase and the module records exactly that:

* **one nonvacuous rung at 1** — `dinfClass_constructionDegree_eq_one`: on the
  units carrier the point-divisor class first enters at the divisor level, so
  `constructionDegree = 1` (the `1`, not `0`, rests on genuine nonvanishing).
* **one flat top** — `dinfClass_exclusionDegree_principal_eq_top`: against the
  constant principal family the same class is excluded at every level, so
  `exclusionDegree = ⊤` — nonvacuous (`⊤`, not `⊥`) but a flat value, not a
  climbed staircase (the carrier-depth axis moves its carriers; it does not
  recast as a fixed-`M` climbing family).
* **one capped-at-1** — `dinfCycleClass_constructionDegree_eq_one`: on the full
  de Rham carrier, with a third `chernOne` rung available, the cycle class
  STILL has `constructionDegree = 1` — the invariant-level reading of
  `ExclusionStaircase` KILL-1 (rank-one carriers jump `⊥ → line` in one step;
  no certified class reaches level `≥ 2`).
* **one certified collapse** — `spliceP1_exclusionDegree_collapses`: on the
  trivial level-1 splice carrier of `ℙ¹` EVERY class has `exclusionDegree = ⊥`
  (the constructed degree-4 container is trivial), the honest dual of the
  ascending vertical staircase.

So a genuine multi-rung staircase (values `2, 3, …`) needs a Picard-rank-`≥ 2`
or higher-codimension carrier that exists nowhere in this pin. The deliverable
is the invariant + calculus + this honest census, NOT a tall staircase the pin
cannot furnish — and the module SAYS so.

## Claim discipline (the ceilings; each clause load-bearing)

* The invariant is **relative to a NAMED family `F`** of image subgroups of
  explicitly constructed assignment maps, inside one **constructed** carrier
  `M`. It is **NOT** "the" minimal degree of an algebraic cycle: no Chow
  variety, no Hilbert scheme, no enumeration of algebraic cycles, and no cycle
  class map on a Chow group is constructed, consumed, or approximated. The
  classical bounded-degree invariant enters only as the never-consumed bridge
  `Prop`s of `ExclusionEngine` §4 (Simpson TCS 2008 / Voisin survey / PTvL).
* `constructionDegree F y = d` reads: `y` first enters the image of the named
  family `F` at level `d` — a statement about **this construction**, never
  about all cycles, never the classical minimal degree.
* Every carrier here is a constructed hypercohomology / units carrier with its
  naive (brutal-truncation) filtration; no comparison theorem, comparison map,
  cup product, or intersection product appears except inside these negations.
* Nonvanishing facts are consumed at exactly their shipped entitlements.
* Nothing here makes the Hodge conjecture statable.

## Credits

The generic subgroup machinery is Mathlib's (`AddSubgroup`, `iSup`, `iInf`,
`ℕ∞ = ENat`). The image-subgroup / exclusion vocabulary is
`HodgePilot.ExclusionEngine`; the consumed exclusion specimens and nonvanishing
receipts are `HodgePilot.ExclusionEngine`,
`HodgePilot.ExclusionStaircase`, `HodgePilot.ProjectiveLineUnits`, and
`HodgePilot.FullNonvanishing`.
-/

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 1000000

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace MonoidalCategory Abelian
  AlgebraicGeometry

attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgePilot
namespace ExclusionDegree

/-! ## A. THE ABSTRACT LAYER  (verified standalone over Mathlib — probe
`exd_probe_abstract.lean`, all decls `[propext, Classical.choice, Quot.sound]`
or fewer) -/

universe u
variable {M : Type u} [AddCommGroup M]

/-- `y` is certifiably excluded from the level-`d` construction image. The
family-indexed form of `ExclusionEngine.ExcludedFrom`. -/
def ExcludedUpTo (F : ℕ → AddSubgroup M) (d : ℕ) (y : M) : Prop := y ∉ F d

/-- **Antitone descent** (mirrors `ExclusionEngine.excludedFrom_anti`): for a
monotone family, exclusion at level `d` gives exclusion at every lower level
`e ≤ d`. Monotonicity of the staircase is thus a theorem, not a definition. -/
theorem ExcludedUpTo.of_le {F : ℕ → AddSubgroup M} (hF : Monotone F) {d e : ℕ}
    (hde : e ≤ d) {y : M} (h : ExcludedUpTo F d y) : ExcludedUpTo F e y :=
  fun hy => h (hF hde hy)

/-- Bridge to the engine's vocabulary: at a level whose subgroup is the image
subgroup of a constructed map `f`, `ExcludedUpTo` is exactly
`ExclusionEngine.ExcludedFrom`. -/
theorem excludedUpTo_iff_excludedFrom {α : Type*} {f : α → M}
    {F : ℕ → AddSubgroup M} {d : ℕ} {y : M}
    (h : F d = ExclusionEngine.imageSubgroup f) :
    ExcludedUpTo F d y ↔ ExclusionEngine.ExcludedFrom f y := by
  show y ∉ F d ↔ ExclusionEngine.ExcludedFrom f y
  rw [h]; exact ExclusionEngine.excludedFrom_iff.symm

/-- **The exclusion degree**: the supremum in `ℕ∞` of the certified-excluded
levels of `y`. -/
def exclusionDegree (F : ℕ → AddSubgroup M) (y : M) : ℕ∞ :=
  ⨆ (d : ℕ) (_ : y ∉ F d), (d : ℕ∞)

/-- **Certified witness**: exclusion at level `d` forces `exclusionDegree ≥ d`
(a certified lower bound on the staircase height). -/
theorem le_exclusionDegree {F : ℕ → AddSubgroup M} {d : ℕ} {y : M}
    (h : y ∉ F d) : (d : ℕ∞) ≤ exclusionDegree F y :=
  le_iSup₂ (f := fun d (_ : y ∉ F d) => (d : ℕ∞)) d h

/-- **Zero has bottom degree** — `0` is in every subgroup, hence excluded at no
level. -/
theorem exclusionDegree_zero (F : ℕ → AddSubgroup M) : exclusionDegree F 0 = ⊥ :=
  le_bot_iff.mp (iSup₂_le fun d h => absurd (F d).zero_mem h)

/-- **Antitone under family refinement**: enlarging every level lowers the
degree (a class is harder to exclude from a bigger family). -/
theorem exclusionDegree_mono_family {F G : ℕ → AddSubgroup M}
    (h : ∀ d, F d ≤ G d) (y : M) : exclusionDegree G y ≤ exclusionDegree F y :=
  iSup₂_le fun d (hy : y ∉ G d) => le_exclusionDegree (fun hyF => hy (h d hyF))

/-- **The unbounded (⊤) case, honestly**: a class excluded at every level of
the family has top degree — the maximally-hard value, `⊤ ∈ ℕ∞`. -/
theorem exclusionDegree_eq_top_of_forall_notMem {F : ℕ → AddSubgroup M} {y : M}
    (h : ∀ d, y ∉ F d) : exclusionDegree F y = ⊤ :=
  ENat.eq_top_iff_forall_ge.mpr fun m => le_exclusionDegree (h m)

/-- **The construction degree companion**: the least level at which `y` is
built by the named family (`⊤` if never). The constructed-family analogue of
the classical minimal degree; NOT the classical minimal degree of an algebraic
cycle (see the module claim discipline). -/
def constructionDegree (F : ℕ → AddSubgroup M) (y : M) : ℕ∞ :=
  ⨅ (d : ℕ) (_ : y ∈ F d), (d : ℕ∞)

/-- Membership certificate: `y ∈ F d` forces `constructionDegree ≤ d`. -/
theorem constructionDegree_le {F : ℕ → AddSubgroup M} {d : ℕ} {y : M}
    (h : y ∈ F d) : constructionDegree F y ≤ (d : ℕ∞) :=
  iInf₂_le (f := fun d (_ : y ∈ F d) => (d : ℕ∞)) d h

/-- Zero is built at level `0`. -/
theorem constructionDegree_zero (F : ℕ → AddSubgroup M) :
    constructionDegree F 0 = 0 :=
  le_bot_iff.mp (by simpa using constructionDegree_le (F := F) (d := 0) (F 0).zero_mem)

/-- ⭐ **The certified lower bound on the minimal construction degree** (the
inverted-loss made rigorous): a certified exclusion at level `d` forces the
construction degree to be at least `d + 1`. This is the load-bearing calculus
lemma — the exclusion certificate *is* a certified lower bound. -/
theorem succ_le_constructionDegree_of_notMem {F : ℕ → AddSubgroup M}
    (hF : Monotone F) {d : ℕ} {y : M} (h : y ∉ F d) :
    ((d : ℕ∞) + 1) ≤ constructionDegree F y := by
  refine le_iInf₂ fun e (he : y ∈ F e) => ?_
  have hlt : d < e := by
    by_contra hle
    exact h (hF (not_lt.mp hle) he)
  exact_mod_cast Nat.succ_le_of_lt hlt

/-- **Bridge** (monotone family): every certified-excluded level lies strictly
below every construction level, so the sup-form degree is ≤ the inf-form. -/
theorem exclusionDegree_le_constructionDegree {F : ℕ → AddSubgroup M}
    (hF : Monotone F) (y : M) : exclusionDegree F y ≤ constructionDegree F y := by
  refine iSup₂_le fun d (hd : y ∉ F d) => le_iInf₂ fun e (he : y ∈ F e) => ?_
  have hlt : d < e := by by_contra hle; exact hd (hF (not_lt.mp hle) he)
  exact_mod_cast hlt.le

/-- **The canonical finite value**: a class excluded at level `0` but built at
level `1` has construction degree exactly `1` (the minimal nontrivial rung).
Its lower bound (`≥ 1`) is the exclusion content; its upper bound (`≤ 1`) is the
exhibited construction. -/
theorem constructionDegree_eq_one {F : ℕ → AddSubgroup M} (hF : Monotone F) {y : M}
    (h0 : y ∉ F 0) (h1 : y ∈ F 1) : constructionDegree F y = 1 := by
  refine le_antisymm ?_ ?_
  · simpa using constructionDegree_le h1
  · have := succ_le_constructionDegree_of_notMem hF h0
    simpa using this

/-! ## B. INSTANCES ON `ℙ¹`  (FINISHER: builds in-repo against HEAD
`2e8bbc1`; the abstract layer above was probe-compiled standalone over
Mathlib).

Verdicts, honest:

* **(c) the 2-step `principal ⊂ divisor` family — NONVACUOUS.**
  `constructionDegree = 1` for the point-divisor class, certified on both the
  units carrier and (with a third `chernOne` rung that does not raise it) the
  full de Rham carrier. The `1` (not `0`) rests on the genuine nonvanishing
  `ProjectiveLineUnits.dinfClass_ne_zero` / `FullNonvanishing.dinfCycleClass_ne_zero`
  through the shipped `∉ principal` lemmas — the certified lower bound is the
  content. This is the one genuine finite staircase value at this pin.

* **(a) the constant `principal` family — NONVACUOUS but FLAT.**
  `exclusionDegree = ⊤` for the point-divisor class: excluded from principal
  data at *every* level. `⊤` (not `⊥`) rests on the same nonvanishing, but the
  family is constant, so this is a flat value, not a climbed staircase.
  The vellich's *carrier-depth* axis (units → σ≥1-truncated → full) does NOT
  recast as a fixed-`M` climbing family — its carriers move, and its "3 rungs"
  count *carriers* certifying the SAME exclusion, not exclusion levels; so it
  yields no `exclusionDegree ≥ 2`.

* **(b) the splice-LEVEL family — DEGENERATE (the certified dual).**
  `spliceImage n` lives in a carrier of degree `2(n+1)` that MOVES with `n`, so
  it is not a fixed-`M` family at all; and on `ℙ¹` its level-1 carrier is
  trivial (`H⁴(curve)=0`, transposed), so the invariant collapses to `⊥`
  everywhere. The honest dual of the ascending vertical staircase. -/

open HodgePilot.CycCarrier HodgePilot.CartierClass HodgePilot.DLog
  HodgePilot.DeRhamPresheaf HodgePilot.DeRhamSheaf HodgePilot.Hyper
  HodgePilot.CyclePairing HodgePilot.CycSpliceIterate HodgePilot.CycleClassOne
  HodgePilot.ProjectiveLine HodgePilot.ProjectiveLineUnits
  HodgePilot.ProjectiveLineGraded HodgePilot.ProjectiveLineDetection
  HodgePilot.ExclusionEngine HodgePilot.FullNonvanishing

/-! ### B.1 — instance (c): the 2-step family on the units carrier `H¹(ℙ¹,𝒪^*)` -/

/-- The 2-step construction family on the units carrier: principal data at
level 0 (`= ⊥`), full divisor data from level 1 on. -/
def unitsExclFamily : ℕ → AddSubgroup (unitsH1 p1)
  | 0 => principalClassImage p1
  | _ + 1 => divisorClassImage p1

theorem unitsExclFamily_mono : Monotone unitsExclFamily := by
  refine monotone_nat_of_le_succ fun n => ?_
  cases n with
  | zero => exact principalClassImage_le_divisorClassImage p1
  | succ _ => exact le_refl _

/-- ⭐ **NONVACUOUS**: the point-divisor class has construction degree exactly
`1` on the units carrier — excluded from principal (rational-function) data,
built by divisor data. Consumes `dinfClass_notMem_principalClassImage` (which
rests on `dinfClass_ne_zero`) and `dinfClass_mem_divisorClassImage`. NOT a
statement about algebraic cycles; nothing here makes the Hodge conjecture
statable. -/
theorem dinfClass_constructionDegree_eq_one :
    constructionDegree unitsExclFamily dinfClass = 1 :=
  constructionDegree_eq_one unitsExclFamily_mono
    (show dinfClass ∉ unitsExclFamily 0 from dinfClass_notMem_principalClassImage)
    (show dinfClass ∈ unitsExclFamily 1 from dinfClass_mem_divisorClassImage)

/-! ### B.2 — instance (a): the constant principal family (⊤, flat) -/

/-- The constant principal-data family on the units carrier (`= ⊥` at every
level). -/
def unitsPrincipalFamily : ℕ → AddSubgroup (unitsH1 p1) :=
  fun _ => principalClassImage p1

/-- **NONVACUOUS but FLAT**: the point-divisor class is excluded from principal
data at every level, so its exclusion degree is `⊤`. Rests on nonvanishing
(`dinfClass_notMem_principalClassImage`); the family is constant, so this is a
flat value, not a climbed staircase. -/
theorem dinfClass_exclusionDegree_principal_eq_top :
    exclusionDegree unitsPrincipalFamily dinfClass = ⊤ :=
  exclusionDegree_eq_top_of_forall_notMem fun _ => dinfClass_notMem_principalClassImage

/-! ### B.3 — instance (c') on the FULL de Rham carrier: a 3rd (chernOne) rung
does not raise the degree past 1 (the KILL-1 rank-1 collapse, at the invariant
level). -/

/-- The 3-step construction family on the full degree-2 carrier
`F¹ ℍ²_dR(ℙ¹)`: principal (`⊥`), then divisor data, then the full first-Chern
image. -/
def fullExclFamily :
    ℕ → AddSubgroup ↥(hodgeFiltrationDR (cRingHom structMor) 1 2)
  | 0 => principalCycleImage p1 (cRingHom structMor)
  | 1 => divisorCycleImage p1 (cRingHom structMor)
  | _ + 2 => chernOneImage p1 (cRingHom structMor)

theorem fullExclFamily_mono : Monotone fullExclFamily := by
  refine monotone_nat_of_le_succ fun n => ?_
  match n with
  | 0 => exact principalCycleImage_le_divisorCycleImage p1 (cRingHom structMor)
  | 1 => exact divisorCycleImage_le_chernOneImage p1 (cRingHom structMor)
  | _ + 2 => exact le_refl _

/-- **NONVACUOUS, and CAPPED AT 1**: on the strongest carrier, with an extra
first-Chern rung available, the point-divisor cycle class STILL has construction
degree exactly `1` — it enters at the divisor level and the chernOne rung adds
nothing above it. This is the invariant-level reading of `ExclusionStaircase`
KILL-1: the pin's carriers are rank-one, so the family jumps `⊥ → line` in one
step and no certified class reaches level `≥ 2`. -/
theorem dinfCycleClass_constructionDegree_eq_one :
    constructionDegree fullExclFamily dinfCycleClass = 1 :=
  constructionDegree_eq_one fullExclFamily_mono
    (show dinfCycleClass ∉ fullExclFamily 0 from
      ExclusionStaircase.dinfCycleClass_notMem_principalCycleImage)
    (show dinfCycleClass ∈ fullExclFamily 1 from dinfCycleClass_mem_divisorCycleImage)

/-! ### B.4 — instance (b): the splice-level degeneracy on `ℙ¹` (certified dual) -/

/-- The constant family at the trivial level-1 splice carrier on `ℙ¹`
(the degree-4 container, trivial by `H⁴(curve)=0` transposed). -/
def spliceP1LevelOneFamily :
    ℕ → AddSubgroup ↥(affineZHodgeFiltration p1 (pairAnchorAffine p1)
      (reindexZ (deRhamSheafZComplexN (cRingHom structMor)))
      ((1 + 1 : ℕ) : ℤ) (2 * ((1 + 1 : ℕ) : ℤ))) :=
  fun _ => spliceImage (cRingHom structMor) 1

/-- **DEGENERATE (certified dual)**: on the trivial level-1 splice carrier of
`ℙ¹`, EVERY class has exclusion degree `⊥` — the invariant collapses, because
the constructed degree-4 container is trivial and so every class lies in the
image at every level. The honest dual of the ascending vertical staircase,
consuming `spliceImage_p1_one_eq_top`. -/
theorem spliceP1_exclusionDegree_collapses
    (y : ↥(affineZHodgeFiltration p1 (pairAnchorAffine p1)
      (reindexZ (deRhamSheafZComplexN (cRingHom structMor)))
      ((1 + 1 : ℕ) : ℤ) (2 * ((1 + 1 : ℕ) : ℤ)))) :
    exclusionDegree spliceP1LevelOneFamily y = ⊥ := by
  have hy : ∀ d, y ∈ spliceP1LevelOneFamily d := fun d => by
    show y ∈ spliceImage (cRingHom structMor) 1
    rw [spliceImage_p1_one_eq_top]; exact AddSubgroup.mem_top y
  exact le_bot_iff.mp (iSup₂_le fun d hd => absurd (hy d) hd)

end ExclusionDegree
end HodgePilot

/- FINISHER GOTCHA LEDGER (module tail).
   ZERO gotchas: the module compiled kernel-clean on the FIRST `lake env lean`
   round, no fixes. The design note's three preemptive medicines all held
   untouched — the `dinfCycleClass` full-carrier defeq (`hodgeFiltrationDRC`
   vs `hodgeFiltrationDR ∘ cRingHom`, known-safe via `dinfRung3`), the
   splice-1 carrier-type spelling (`show … from` fired with no def-wrapper
   retype needed), and the retired match-family literal reduction.
   Numbering note: the brief's reserved range CYC-G57..G67 was already STALE
   at ship time — HEAD had moved and those numbers were consumed by concurrent
   work (wall G57..G64, line-homology G65, THP G66, P2 wave-1 G67). With no
   gotchas hit, this finisher's reservation LAPSES unclaimed (as gp-junction's
   CYC-G57+ did); no CYC-G entry is invented for a clean compile. -/

end
