import HodgePilot.ProjectivePlane
import HodgePilot.ProjectiveLineUnits

/-! # Plane line homology: the two coordinate-line classes agree
# (`HodgePilot.PlaneLineHomology`)

**DRAFT — scratch only (Opus-draft leg of the Opus/Fable pipeline).**  Not
compiled, not integrated.  Consumes `HodgePilot.ProjectivePlane`
(`lineOne`, `lineTwo`, and their classes) and the shipped Cartier /
cycle-class machinery.

## What this module certifies

The two line-divisor data of the projective plane
(`ProjectivePlane.lineOne`, `ProjectivePlane.lineTwo`) have **equal**
classes at two carriers:

* `lineClass_eq : lineOneClass = lineTwoClass` in `H¹(p2, O^*)`
  (`unitsH1 p2`, classically the Picard group — *no such identification
  is claimed*); and
* `lineCycleClass_eq : lineOneCycleClass = lineTwoCycleClass` in
  `F¹ ℍ²_dR(p2)` (`hodgeFiltrationDRC structMor 1 2`) — the module's
  headline.

The agreement is **not** definitional and **not** a triviality: it is
witnessed by an explicit *principal* divisor.  The single global rational
function

    lineRatio  :=  −(zElt 1 2)     -- multiplicatively "X₁ / X₂"

(the ratio of the two linear forms `X₁`, `X₂` cutting out the two lines)
satisfies, at the level of Cartier divisor data,

    lineOne  =  lineTwo  +  divOf p2 lineRatio          (`lineOne_eq`)

i.e. `lineOne − lineTwo = div(X₁/X₂)` is principal.  Principal classes die
under the connecting map (`CartierClass.cdivClass_divOf`) and under the
divisor-level cycle class (`CartierClass.cdivCycleClass_principal`), which
is exactly why the two classes coincide.  This is the first certified
**rational-equivalence-style collapse** of cycle-class data in the
development: two coordinate lines, built as genuinely different glue data,
whose classes agree because their difference is the divisor of a rational
function.

## Claim discipline

`H¹(p2, O^*)` is *classically* the Picard group and any two lines are
classically linearly equivalent; **no Picard group is constructed and no
linear-equivalence / `Pic ℙ² = ℤ` statement is made** — only the
constructed-carrier class equality is asserted.  The filtration is the
naive (brutal-truncation) filtration.  Nothing here is the cup product,
an intersection pairing, or a comparison map; **nothing here is claimed
nonzero**, and the two line classes are **not** claimed distinct at any
class carrier (that direction is classically FALSE — see the guard
`LineDataDistinct` below, which concerns only the *divisor data*
`lineOne ≠ lineTwo`, not the classes).  Nothing here makes the Hodge
conjecture statable.
-/

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 1000000

noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry

namespace HodgePilot

namespace PlaneLineHomology

open HodgePilot.CartierClass HodgePilot.CycCarrier HodgePilot.CycleClassOne
open HodgePilot.ProjectivePlane

/-! ## Part 0. The principal witness: the ratio of the two linear forms -/

/-- **The ratio of the two linear forms**, as a unit of the function field
of `p2` (additively written): `lineRatio := −(zElt 1 2)`, i.e.
multiplicatively `X₁ / X₂`.  Classically its divisor is
`{X₁ = 0} − {X₂ = 0} = lineOne − lineTwo`; that classical reading is a
referent only.  This is the "principal-difference witness" of the module. -/
def lineRatio : functionFieldUnitsAb p2 := -(zElt 1 2)

/-- Drift-guard receipt (definitional). -/
theorem lineRatio_def : lineRatio = -(zElt 1 2) := rfl

/-! ## Part 1. Additivity of `divSection`, and the per-chart datum identity -/

/-- **`divSection` is additive in its value argument.**  Mirrors the
`map_add` computation already used inside
`ProjectivePlane.divSection_eq_of_unit` (the `hz` step): `divSection` is
`(divisorsπ p2).app` post-composed with the (additive) skyscraper
identification `zSection`.

FLAG(compile): the coercion spelling `(divisorsπ p2).hom.app …` vs the
bare application, and the `.hom` on `zSection`'s `eqToHom`, may need
`map_add … |>.hom`-shape adjustment — this is exactly the plumbing the
source module does at ProjectivePlane.lean:628-631. -/
theorem divSection_add {W : p2.Opens} (h : genericPoint p2 ∈ W)
    (v v' : functionFieldUnitsAb p2) :
    divSection h (v + v') = divSection h v + divSection h v' := by
  have hz : zSection h (v + v') = zSection h v + zSection h v' :=
    map_add (eqToHom (KUnitsAb_obj_of_mem p2 h).symm).hom v v'
  show (divisorsπ p2).hom.app (op W) (zSection h (v + v')) =
    (divisorsπ p2).hom.app (op W) (zSection h v) +
      (divisorsπ p2).hom.app (op W) (zSection h v')
  rw [hz, map_add]

/-- **The per-chart datum identity** (the mathematical heart, from the
cocycle `ProjectivePlane.zElt_cocycle`):
`lineOneDatum i = lineTwoDatum i + lineRatio` on every chart.  On each of
the three charts the difference of transition germs collapses to the
single global element `lineRatio = −(zElt 1 2)`:

* `i = 0`: `zElt 0 1 = zElt 0 2 − zElt 1 2`   (the cocycle);
* `i = 1`: `0        = zElt 1 2 − zElt 1 2`;
* `i = 2`: `−zElt 1 2 = 0     − zElt 1 2`. -/
theorem lineOneDatum_eq (i : Fin 3) :
    lineOneDatum i = lineTwoDatum i + lineRatio := by
  rw [lineRatio_def]
  match i with
  | 0 =>
    show zElt 0 1 = zElt 0 2 + -(zElt 1 2)
    rw [← zElt_cocycle]; abel
  | 1 =>
    show (0 : functionFieldUnitsAb p2) = zElt 1 2 + -(zElt 1 2)
    rw [add_neg_cancel]
  | 2 =>
    show -(zElt 1 2) = (0 : functionFieldUnitsAb p2) + -(zElt 1 2)
    rw [zero_add]

/-! ## Part 2. The section-level and global witnesses -/

/-- **Section-level witness**: on each chart the first line's local datum
is the second's plus the (restricted) principal witness. -/
theorem lineOneSection_eq (i : Fin 3) :
    lineOneSection i =
      lineTwoSection i + divSection (genericPoint_mem_chart i) lineRatio := by
  show divSection (genericPoint_mem_chart i) (lineOneDatum i) =
    divSection (genericPoint_mem_chart i) (lineTwoDatum i) +
      divSection (genericPoint_mem_chart i) lineRatio
  rw [← divSection_add, ← lineOneDatum_eq]

/-- **Global witness at the level of `Γ(p2, K^*/O^*)`**:
`lineOneTop = lineTwoTop + divSection (⊤) lineRatio`.  Proved by the
gluing uniqueness `ProjectivePlane.lineOneTop_unique`: the right-hand side
restricts to `lineOneSection i` on each chart.

FLAG(compile): the restriction map `(divisorsAb p2).obj.map (homOfLE
le_top).op` is applied here in the bare-coercion spelling that
`lineOneTop_unique`/`lineOneTop_restrict` use (ProjectivePlane.lean:832,
846), while `divSection_res` is stated with `.hom`; a `show`/`map_add`
reconciliation like the one below is expected but may want tuning. -/
theorem lineOneTop_eq :
    lineOneTop =
      lineTwoTop +
        divSection (Opens.mem_top (genericPoint p2)) lineRatio := by
  refine (lineOneTop_unique _ ?_).symm
  intro i
  have hres :
      (divisorsAb p2).obj.map (homOfLE le_top).op
          (divSection (Opens.mem_top (genericPoint p2)) lineRatio) =
        divSection (genericPoint_mem_chart i) lineRatio :=
    divSection_res (homOfLE (le_top : chart i ≤ ⊤)).op
      (Opens.mem_top (genericPoint p2)) (genericPoint_mem_chart i) lineRatio
  rw [map_add, lineTwoTop_restrict i, hres, ← lineOneSection_eq i]

/-! ## Part 3. The `divOf`/`divSection` bridge and the principal witness

`divOf` (`CartierClass.divOf`) lands in `CDiv p2 = H⁰(K^*/O^*)`; its image
under the concreteness identification `cdivSectionsEquiv` is exactly the
`divSection` of the same rational function.  (This bridge is the generic
`ProjectiveLineUnits.cdivSectionsEquiv_divOf`; it is reproved inline here
to keep the draft's import surface to `ProjectivePlane` alone.) -/

/-- The concrete image of `divOf` is `divSection`.  This consumes the generic
`ProjectiveLineUnits.cdivSectionsEquiv_divOf` (the pin's
`Sheaf.H.equiv₀_naturality`); its right-hand side
`(divisorsπ p2).hom.app (op ⊤) ((kSectionsTopEquiv p2).symm lineRatio)` is
definitionally `divSection (⊤) lineRatio`, since `(kSectionsTopEquiv p2).symm v`
is definitionally `zSection (⊤) v` (both are
`eqToHom (KUnitsAb_obj_of_mem p2 _).symm v`), so the `rw` closes by `rfl`.

Design note: the finisher took the blessed `import HodgePilot.ProjectiveLineUnits`
fallback (§6.3) rather than reproving inline — the inline `rw`-based reproof
cannot perform the `kUnitsH0Equiv = equiv₀.trans kSectionsTopEquiv` defeq
unification that the audited generic proof does in term mode.  The generic lemma
is scheme-generic (`[IsIntegral X]`); no `p1` specialization leaks. -/
theorem cdivSectionsEquiv_divOf_lineRatio :
    cdivSectionsEquiv p2 (divOf p2 lineRatio) =
      divSection (Opens.mem_top (genericPoint p2)) lineRatio := by
  rw [ProjectiveLineUnits.cdivSectionsEquiv_divOf p2 lineRatio]
  rfl

/-- **THE PRINCIPAL-DIFFERENCE WITNESS** (the module's single real lemma):
`lineOne = lineTwo + divOf p2 lineRatio` in `CDiv p2 = H⁰(K^*/O^*)`.

Equivalently `lineOne − lineTwo = divOf p2 lineRatio` is principal — the
divisor of the rational function `X₁/X₂`.  Proved by injectivity of the
concreteness equivalence `cdivSectionsEquiv`, reducing to the global
witness `lineOneTop_eq` through the bridge
`cdivSectionsEquiv_divOf_lineRatio`. -/
theorem lineOne_eq : lineOne = lineTwo + divOf p2 lineRatio := by
  apply (cdivSectionsEquiv p2).injective
  -- `cdivSectionsEquiv p2 lineOne = lineOneTop` and `… lineTwo = lineTwoTop`
  -- hold by `apply_symm_apply`, since `lineOne = (cdivSectionsEquiv p2).symm
  -- lineOneTop` definitionally (ProjectivePlane.lean:869, 879).
  rw [map_add, cdivSectionsEquiv_divOf_lineRatio,
      show cdivSectionsEquiv p2 lineOne = lineOneTop from
        (cdivSectionsEquiv p2).apply_symm_apply lineOneTop,
      show cdivSectionsEquiv p2 lineTwo = lineTwoTop from
        (cdivSectionsEquiv p2).apply_symm_apply lineTwoTop]
  exact lineOneTop_eq

/-! ## Part 4. The class equalities -/

/-- **The two line classes agree in `H¹(p2, O^*)`** (the `cdivClass`
carrier).  The difference is the class of a principal divisor, killed by
`CartierClass.cdivClass_divOf`.

`H¹(p2, O^*)` is classically the Picard group; **no Picard identification
and no linear-equivalence statement is made** — only this constructed-
carrier equality. -/
theorem lineClass_eq : lineOneClass = lineTwoClass := by
  have hprinc : cdivClass p2 (divOf p2 lineRatio) = 0 :=
    cdivClass_divOf p2 lineRatio
  show cdivClass p2 lineOne = cdivClass p2 lineTwo
  rw [lineOne_eq, map_add, hprinc, add_zero]

/-- Unfolded restatement (the spelling the `siteMove` rewrite consumes):
`cdivClass p2 lineOne = cdivClass p2 lineTwo`. -/
theorem lineCdivClass_eq : cdivClass p2 lineOne = cdivClass p2 lineTwo :=
  lineClass_eq

/-- **THE HEADLINE — the two line cycle classes agree in `F¹ ℍ²_dR(p2)`**
(`hodgeFiltrationDRC structMor 1 2`).  The divisor-level cycle class
factors, along `CycCarrier.cdivCycleClass_siteMove`, through the
`cdivClass` carrier of `lineClass_eq`; the first Chern class map
`chernOneF` then transports the equality.

The first certified linear-equivalence-style identification of cycle-class
data in the development.  Constructed carrier; naive filtration; **not**
claimed nonzero, **not** the cup product, **not** any classical
intersection pairing; no comparison and no canonicity claimed. -/
theorem lineCycleClass_eq : lineOneCycleClass = lineTwoCycleClass := by
  show cdivCycleClass p2 (DeRhamPresheaf.cRingHom structMor) (cdivSiteEquiv p2 lineOne) =
    cdivCycleClass p2 (DeRhamPresheaf.cRingHom structMor) (cdivSiteEquiv p2 lineTwo)
  rw [cdivCycleClass_siteMove, cdivCycleClass_siteMove, lineCdivClass_eq]

/-! ## Part 5. Guards and receipts

The classes are equal; the *divisor data* are (classically) distinct.  We
record the distinctness as a named `Prop` in the house discipline
(**stated, unproved, never consumed**): fully proving it is a separately-
priced sub-project (see the design memo — it needs the two-variable chart
isomorphism `Away 𝒜₃ X₀ ≅ ℂ[s,t]`, the ℙ² analogue of the golden path's
`awayXZeroPolyEquiv`, to show `X₁/X₂` is not a unit of `O^*(D₊(X₀))`; the
naive miner's tempting *class*-distinctness is classically FALSE and is
never stated). -/

/-- **Named guard `Prop` (unproved, never consumed).**  The two
line-divisor *data* are distinct as elements of `CDiv p2`.  This is the
honest contrast partner of `lineCycleClass_eq`: distinct cycles, equal
classes.  It reduces (through `lineOne_eq`) to `divOf p2 lineRatio ≠ 0`,
i.e. to `X₁/X₂` not being a global unit of `O^*` — a nonvanishing-flavored
statement requiring the ℙ² chart-ring unit analysis, deferred here. -/
def LineDataDistinct : Prop := lineOne ≠ lineTwo

/-- Reduction receipt for `LineDataDistinct` (proved): the data are
distinct **iff** the principal witness is a nonzero divisor.  This isolates
the one deferred nonvanishing input without asserting it. -/
theorem lineDataDistinct_iff : LineDataDistinct ↔ divOf p2 lineRatio ≠ 0 := by
  unfold LineDataDistinct
  constructor
  · intro h hz
    exact h (by rw [lineOne_eq, hz, add_zero])
  · intro h heq
    apply h
    have hcancel : lineTwo + divOf p2 lineRatio = lineTwo + 0 := by
      rw [add_zero, ← lineOne_eq]; exact heq
    exact add_left_cancel hcancel

/-- Drift-guard receipt: the headline's subjects are the module's literal
`ProjectivePlane` cycle-class definitions. -/
theorem lineCycleClass_eq_subjects :
    lineOneCycleClass = cdivCycleClassC structMor lineOneAffine ∧
      lineTwoCycleClass = cdivCycleClassC structMor lineTwoAffine :=
  ⟨rfl, rfl⟩

/-- Drift-guard receipt: the `H¹(O^*)` equality's subjects are the module's
literal `lineOneClass`/`lineTwoClass`. -/
theorem lineClass_eq_subjects :
    lineOneClass = cdivClass p2 lineOne ∧ lineTwoClass = cdivClass p2 lineTwo :=
  ⟨rfl, rfl⟩

end PlaneLineHomology

end HodgePilot

end
