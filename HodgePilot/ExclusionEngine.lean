import HodgePilot.CalibrationDegreeFour
import HodgePilot.CycSpliceIterate
import HodgePilot.ProjectivePlane
import HodgePilot.GradedEdgeProof

/-! # The exclusion engine: image subgroups of, and exclusion certificates
# against, the development's landed divisor-data assignment maps

For each landed assignment map this development ships — the divisor-class
maps `CartierClass.cdivClass`/`cdivClassAffine`, the first-Chern composites
through `CycleClassOne.chernOneF`/`chernOneTrunc`, the second-slot pairing
landing `CyclePairing.pairedClassInto`, and the `n`-fold landed splice
`CycSpliceIterate.spliceNInto` at fixed `n` — this module makes **the image
subgroup of the map inside its constructed carrier** a first-class object,
together with membership certificates (which classes ARE hit) and exclusion
certificates (which classes are PROVABLY NOT in the additive closure of the
image).  Where the map ships as an `AddMonoidHom`, the image subgroup is its
range; where only partial additivity is on the books (the tuple-input
`spliceNInto` — additive in the final slot only, first-slot additivity being
the named unproved gap `CyclePairing.PairingLeftAdditive` at `n = 1`), the
image subgroup is honestly the **additive closure of the range**, and this
module says so at the definition.

**The specimens shipped here (the honest inventory):**

* On `ℙ¹`, at the units carrier `H¹(O^*)`: the image subgroup of the
  principal-data assignment (`cdivClass ∘ divOf`) is the zero subgroup, the
  point-divisor class `dinfClass` is **excluded** from it
  (`dinfClass_excludedFrom_principal`) while being hit by the full
  divisor-data assignment — hence the strict separation
  `principalClassImage p1 < divisorClassImage p1`
  (`principalClassImage_lt_divisorClassImage_p1`).
* On `ℙ¹`, at the truncated de Rham carrier (the `σ≥1`-level degree-2
  hypercohomology of `ProjectiveLineDetection`): the principal-data image
  subgroup is zero and the truncated cycle class `dinfCycleClassTrunc` —
  unconditionally nonzero by `GradedEdgeProof.dinfCycleClassTrunc_ne_zero` —
  is **excluded** from it (`dinfCycleClassTrunc_excludedFrom_principal`),
  giving the strict separation `principalTruncImage < divisorTruncImage`.
* On `ℙ¹`, at the constructed degree-4 carrier: the engine-native recast of
  the degree-4 negative calibration (`CalibrationDegreeFour`): the level-1
  splice image subgroup is the zero subgroup **because the constructed
  carrier is trivial** (`spliceImage_p1_one_eq_bot`, `= ⊤` as well —
  `spliceImage_p1_one_eq_top`), so no level-1 exclusion certificate can
  exist on `ℙ¹` (`not_excludedAtLevel_one_p1`) — exactly the classical
  `H⁴(curve) = 0` expectation transposed to the constructed carrier, and
  proved by consuming `CalibrationDegreeFour.subsingleton_F2H4`.
* On `ℙ²`, at the constructed degree-4 carrier: **spanning receipts** — the
  two-line paired class `ProjectivePlane.linesPairedInto` IS the level-1
  landed splice of the tuple `(lineOne, lineTwo)` (`spliceNInto_linesTuple`)
  and hence lies in the level-1 splice image subgroup, together with the
  transposed pair, both self-pairs, and all their `ℤ`-combinations.  **No
  exclusion on the `ℙ²` degree-4 carrier is proved or claimed here**: no
  nonvanishing on that carrier is on the books at this pin, and without a
  named class known outside the image (or a separating quotient invariant)
  an honest exclusion certificate is not reachable — this gap is stated, not
  papered over.
* The level-1 normalization of the landing **as second-slot additive maps**
  (`spliceLand_one_pairedClass`): the generic landed splice at `n = 1` IS
  the shipped pairing landing `pairedClassInto`, for every first-slot datum
  and every second-slot class — generalizing the pointwise drift-guard
  `CycSpliceIterate.spliceNInto_one_dinf`, which is re-derived here through
  the engine as an independent cross-check
  (`spliceNInto_one_dinf_engine`).

**The classical bridge (named `Prop`s only; stated, never proved, never
consumed):** `BoundedDegreeExclusionBridge` / `BoundedDegreeSpanBridge` /
`BridgeAdequacy` name — relative to a *hypothesized* additive transport `j`
into a *hypothesized* carrier `B` and a *hypothesized* subgroup `S` — what
it would take for an engine exclusion to yield a classical bounded-degree
non-representability statement.  See their docstrings for the exact
missing ingredients and the citations (Simpson, TCS 392 (2008);
Voisin's Hodge-conjecture survey; Poonen–Testa–van Luijk, Compositio 151
(2015)).  The two conditional theorems proved about them are abstract
group-theoretic implications between the hypothesized data; they consume
nothing classical.

## Claim discipline (the ceilings; each clause is load-bearing)

The entitlement of this module, in full: **certified image-subgroup
characterizations of, and exclusion certificates against, the development's
landed assignment maps, on the constructed carriers.**  In particular:

* Every image subgroup here is the image (or the additive closure of the
  image, where only partial additivity is shipped — this is said at each
  definition) of an **explicitly constructed** assignment map of this
  development.  **This is NOT a Chow-variety enumeration**: no Chow variety,
  no Hilbert scheme, no parameter space of algebraic cycles is constructed,
  consumed, or approximated anywhere, and no proof assistant currently has
  such objects.
* An exclusion certificate here says: this class of the constructed carrier
  is not in the additive closure of the image of this constructed family.
  **It is NOT the classical bounded-degree exclusion** ("no algebraic cycle
  of degree ≤ d represents c") — that statement would require the
  Chow-variety machinery above, and it enters this module only as the
  subject of the named bridge `Prop`s, which are never proved and never
  consumed.
* The words "cycle class map" occur in this module only inside negations:
  none of the maps whose images are characterized here is a cycle class map
  on a Chow group, and no identification with any classical assignment is
  stated or implied (the domain and codomain gaps are the named `Prop`s
  `DivisorPresentationCellular` and `CycBettiTransport` of
  `HodgePilot.CycSpliceIterate`; neither is consumed here).
* No cup product, no intersection product, no comparison map, isomorphism
  or comparison theorem with any other cohomology theory is constructed,
  stated, implied, or approached.  The filtrations are the naive
  (brutal-truncation) filtrations throughout.  No canonicity is claimed for
  any exhibited choice.
* Nonvanishing facts consumed here (`dinfClass_ne_zero`,
  `dinfCycleClassTrunc_ne_zero`) are consumed at exactly their shipped
  entitlements: the units-carrier and `σ≥1`-truncated-carrier statements of
  waves W2/gp-trunc/gp-edgeid; nothing stronger is derived from them.
* Nothing here makes the Hodge conjecture statable.

## Credits

The generic subgroup machinery is Mathlib's (`AddSubgroup.closure`,
`AddMonoidHom.range`).  The landed maps whose images are characterized are
`HodgePilot.CartierClass` / `CycleClassOne` / `CyclePairing` /
`CycSpliceIterate`; the consumed nonvanishing receipts are
`HodgePilot.ProjectiveLineUnits.dinfClass_ne_zero` (wave W2) and
`HodgePilot.GradedEdgeProof.dinfCycleClassTrunc_ne_zero` (gp-edgeid); the
consumed triviality receipt is
`HodgePilot.CalibrationDegreeFour.subsingleton_F2H4` (the d4 probe); the
`ℙ²` objects are `HodgePilot.ProjectivePlane` (p2surface-w1).  `Ext`,
`Sheaf.H` and the sheaf-cohomology infrastructure are Joël Riou's (and
collaborators') Mathlib work; the small affine Zariski site is Andrew
Yang's.  The classical decidability/closedness/termination context named in
the bridge `Prop`s is Simpson (TCS 392 (2008) 128–140), Voisin (the Hodge
conjecture survey; relative Chow/Hilbert families `M_ij`), Kollár and
Soulé–Voisin (no uniform degree bounds), and Poonen–Testa–van Luijk
(Compositio 151 (2015)); these are citations, not consumed mathematics.
-/

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 1000000

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace MonoidalCategory Abelian
  AlgebraicGeometry

attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgePilot

namespace ExclusionEngine

open HodgePilot.CycCarrier HodgePilot.CartierClass HodgePilot.DLog
  HodgePilot.DeRhamPresheaf HodgePilot.DeRhamSheaf HodgePilot.Hyper
  HodgePilot.CyclePairing HodgePilot.CycSpliceIterate HodgePilot.CycleClassOne

universe w v u

/-! ## 1. The generic engine

Image subgroups of arbitrary assignment maps into an additive group, with
membership and exclusion certificates.  For an arbitrary (not necessarily
additive) map the honest object is the **additive closure of the range**;
for a shipped `AddMonoidHom` this collapses to the range
(`imageSubgroup_eq_range`).  Pure Mathlib-level bookkeeping; no geometric
content and no claim about any classical notion. -/

section Engine

variable {M : Type w} [AddCommGroup M] {α : Type v} {β : Type u}

/-- **The image subgroup of an assignment map**: the additive closure of the
range of `f` inside its carrier.  For a map shipped with additivity this is
the range (`imageSubgroup_eq_range`); for a map with only partial shipped
additivity (e.g. the tuple-input `spliceNInto`, additive in the final slot
only) the additive closure is the honest first-class object. -/
def imageSubgroup (f : α → M) : AddSubgroup M :=
  AddSubgroup.closure (Set.range f)

theorem imageSubgroup_def (f : α → M) :
    imageSubgroup f = AddSubgroup.closure (Set.range f) := rfl

/-- **Membership certificate**: every value of the assignment map lies in
its image subgroup. -/
theorem mem_imageSubgroup (f : α → M) (a : α) : f a ∈ imageSubgroup f :=
  AddSubgroup.subset_closure ⟨a, rfl⟩

/-- Membership certificate through an evaluation receipt. -/
theorem mem_imageSubgroup_of_eq {f : α → M} {a : α} {y : M} (h : f a = y) :
    y ∈ imageSubgroup f :=
  h ▸ mem_imageSubgroup f a

/-- **The zero-class trivial membership**: `0` lies in every image
subgroup. -/
theorem zero_mem_imageSubgroup (f : α → M) : (0 : M) ∈ imageSubgroup f :=
  (imageSubgroup f).zero_mem

/-- Monotonicity in the family: a subfamily's image subgroup is contained in
the full family's. -/
theorem imageSubgroup_mono {f : α → M} {g : β → M}
    (h : Set.range f ⊆ Set.range g) :
    imageSubgroup f ≤ imageSubgroup g :=
  (AddSubgroup.closure_le _).mpr (h.trans AddSubgroup.subset_closure)

/-- For a map shipped as an `AddMonoidHom`, the image subgroup is the
range. -/
theorem imageSubgroup_eq_range {A : Type u} [AddCommGroup A] (f : A →+ M) :
    imageSubgroup ⇑f = f.range := by
  rw [imageSubgroup_def, ← AddMonoidHom.coe_range, AddSubgroup.closure_eq]

/-- **The exclusion certificate predicate**: the class `y` of the carrier is
excluded from (the additive closure of the image of) the constructed family
`f`.  This is a statement about the exhibited construction on its
constructed carrier — NOT the classical bounded-degree exclusion, which
would require Chow-variety machinery that exists in no proof assistant, and
which enters this development only as the never-consumed bridge `Prop`s
below. -/
def ExcludedFrom (f : α → M) (y : M) : Prop :=
  y ∉ imageSubgroup f

theorem excludedFrom_iff {f : α → M} {y : M} :
    ExcludedFrom f y ↔ y ∉ imageSubgroup f := Iff.rfl

/-- **Positive control**: a hit class is never excluded. -/
theorem not_excludedFrom_apply (f : α → M) (a : α) :
    ¬ ExcludedFrom f (f a) :=
  fun h => h (mem_imageSubgroup f a)

/-- **Positive control**: the zero class is never excluded. -/
theorem not_excludedFrom_zero (f : α → M) : ¬ ExcludedFrom f 0 :=
  fun h => h (zero_mem_imageSubgroup f)

/-- An excluded class is nonzero. -/
theorem ExcludedFrom.ne_zero {f : α → M} {y : M} (h : ExcludedFrom f y) :
    y ≠ 0 :=
  fun h0 => not_excludedFrom_zero f (h0 ▸ h)

/-- An excluded class differs from every value of the family. -/
theorem ExcludedFrom.ne_apply {f : α → M} {y : M} (h : ExcludedFrom f y)
    (a : α) : y ≠ f a :=
  fun he => h (mem_imageSubgroup_of_eq he.symm)

/-- **The zero-image engine**: a family all of whose values are zero has the
zero subgroup as image subgroup. -/
theorem imageSubgroup_eq_bot_of_forall_eq_zero {f : α → M}
    (h : ∀ a, f a = 0) : imageSubgroup f = ⊥ := by
  refine le_bot_iff.mp ((AddSubgroup.closure_le _).mpr ?_)
  rintro x ⟨a, rfl⟩
  simpa using h a

/-- **The exclusion-certificate engine**: a nonzero class is excluded from
any family all of whose values are zero. -/
theorem excludedFrom_of_forall_eq_zero {f : α → M} (h : ∀ a, f a = 0)
    {y : M} (hy : y ≠ 0) : ExcludedFrom f y := by
  intro hmem
  rw [imageSubgroup_eq_bot_of_forall_eq_zero h, AddSubgroup.mem_bot] at hmem
  exact hy hmem

/-- Exclusion from a larger family implies exclusion from any subfamily. -/
theorem excludedFrom_anti {f : α → M} {g : β → M}
    (h : Set.range f ⊆ Set.range g) {y : M} (hg : ExcludedFrom g y) :
    ExcludedFrom f y :=
  fun hmem => hg (imageSubgroup_mono h hmem)

/-- On a trivial carrier every image subgroup is the zero subgroup. -/
theorem imageSubgroup_eq_bot_of_subsingleton [Subsingleton M] (f : α → M) :
    imageSubgroup f = ⊥ :=
  imageSubgroup_eq_bot_of_forall_eq_zero fun _ => Subsingleton.elim _ _

/-- On a trivial carrier every image subgroup is also the full subgroup
(`⊥ = ⊤` there): the degenerate regime in which exclusion certificates
cannot exist. -/
theorem imageSubgroup_eq_top_of_subsingleton [Subsingleton M] (f : α → M) :
    imageSubgroup f = ⊤ :=
  (AddSubgroup.eq_top_iff' _).mpr fun x => by
    rw [Subsingleton.elim x 0]; exact zero_mem_imageSubgroup f

/-- On a trivial carrier no class is excluded from any family. -/
theorem not_excludedFrom_of_subsingleton [Subsingleton M] (f : α → M)
    (y : M) : ¬ ExcludedFrom f y := fun h =>
  h (by rw [Subsingleton.elim y 0]; exact zero_mem_imageSubgroup f)

/-- Hom-packaged form of the zero-image engine. -/
theorem range_eq_bot_of_forall_eq_zero {A : Type u} [AddCommGroup A]
    (f : A →+ M) (h : ∀ a, f a = 0) : f.range = ⊥ := by
  rw [← imageSubgroup_eq_range]
  exact imageSubgroup_eq_bot_of_forall_eq_zero h

/-- Hom-packaged form of the exclusion-certificate engine. -/
theorem notMem_range_of_forall_eq_zero {A : Type u} [AddCommGroup A]
    (f : A →+ M) (h : ∀ a, f a = 0) {y : M} (hy : y ≠ 0) :
    y ∉ f.range := by
  intro hmem
  rw [range_eq_bot_of_forall_eq_zero f h, AddSubgroup.mem_bot] at hmem
  exact hy hmem

/-- **The strict-separation engine**: a zero subgroup is strictly below any
subgroup containing a nonzero element. -/
theorem lt_of_eq_bot_of_mem_of_ne_zero {H K : AddSubgroup M} (hH : H = ⊥)
    {y : M} (hy : y ∈ K) (hy0 : y ≠ 0) : H < K := by
  rw [hH, bot_lt_iff_ne_bot]
  intro hK
  rw [hK, AddSubgroup.mem_bot] at hy
  exact hy0 hy

end Engine

/-! ## 2. Image subgroups of the divisor-class and first-Chern composites

The p = 1 pipeline's landed maps, generic in the scheme.  All of these ship
as `AddMonoidHom`s, so their image subgroups are ranges.  No nonvanishing of
anything is claimed at this generality — for all this section proves, any of
these subgroups could be the zero subgroup (and on `ℙ¹` the principal ones
provably are, §5). -/

section DivisorLevel

variable (X : Scheme.{u}) [IsIntegral X]

/-- **The image subgroup of the divisor-class assignment** `cdivClass` in
the constructed carrier `H¹(X, O^*)`.  (`H¹(O^*)` is *classically* the
Picard group; no Picard group is constructed and no such identification is
claimed.) -/
def divisorClassImage : AddSubgroup (unitsH1 X) :=
  (cdivClass X).range

/-- Drift-guard receipt: the hom-packaged image subgroup is the engine's
additive closure of the range. -/
theorem divisorClassImage_receipt :
    divisorClassImage X = imageSubgroup ⇑(cdivClass X) :=
  (imageSubgroup_eq_range _).symm

/-- **The image subgroup of the principal-data assignment**
`cdivClass ∘ divOf` — the classes of divisors of genuine rational
functions. -/
def principalClassImage : AddSubgroup (unitsH1 X) :=
  ((cdivClass X).comp (divOf X)).range

theorem principalClassImage_receipt :
    principalClassImage X =
      imageSubgroup (fun f => cdivClass X (divOf X f)) :=
  (imageSubgroup_eq_range _).symm

/-- **Negative control (generic)**: the principal-data image subgroup is the
zero subgroup — the shipped `cdivClass_divOf` (principal classes die),
engine-packaged. -/
theorem principalClassImage_eq_bot : principalClassImage X = ⊥ :=
  range_eq_bot_of_forall_eq_zero _ fun f => cdivClass_divOf X f

theorem principalClassImage_le_divisorClassImage :
    principalClassImage X ≤ divisorClassImage X := by
  rw [principalClassImage_eq_bot]
  exact bot_le

variable {R : Type v} [CommRing R] (φ : R →+* Γ(X, ⊤))

/-- **The image subgroup of the first Chern class map** `chernOneF` in the
constructed carrier `F¹ ℍ²_dR(X)` (naive filtration; membership of the
carrier's elements in `F¹` is by construction of the codomain). -/
def chernOneImage : AddSubgroup ↥(hodgeFiltrationDR φ 1 2) :=
  (chernOneF φ).range

/-- **The image subgroup of the divisor-level cycle class assignment**
`cdivCycleClass = chernOneF ∘ cdivClassAffine` in `F¹ ℍ²_dR(X)`.  This map
is a landed assignment on **Cartier divisor data** — NOT a cycle class map
on a Chow group (no `CH¹` source is constructed; see the docstring of
`CartierClass.cdivCycleClass`). -/
def divisorCycleImage : AddSubgroup ↥(hodgeFiltrationDR φ 1 2) :=
  (cdivCycleClass X φ).range

theorem divisorCycleImage_receipt :
    divisorCycleImage X φ = imageSubgroup ⇑(cdivCycleClass X φ) :=
  (imageSubgroup_eq_range _).symm

/-- The divisor-family image is contained in the full first-Chern image. -/
theorem divisorCycleImage_le_chernOneImage :
    divisorCycleImage X φ ≤ chernOneImage X φ := by
  rintro y hy
  obtain ⟨x, rfl⟩ := AddMonoidHom.mem_range.mp hy
  exact AddMonoidHom.mem_range.mpr ⟨cdivClassAffine X x, rfl⟩

/-- The image subgroup of the principal-data assignment at the
`F¹ ℍ²_dR(X)` carrier. -/
def principalCycleImage : AddSubgroup ↥(hodgeFiltrationDR φ 1 2) :=
  ((cdivCycleClass X φ).comp (Sheaf.H.map (divisorsπAffine X) 0)).range

/-- **Negative control (generic)**: principal data die in `F¹ ℍ²_dR(X)` —
the shipped `cdivCycleClass_principal`, engine-packaged. -/
theorem principalCycleImage_eq_bot : principalCycleImage X φ = ⊥ :=
  range_eq_bot_of_forall_eq_zero _ fun y => cdivCycleClass_principal X φ y

theorem principalCycleImage_le_divisorCycleImage :
    principalCycleImage X φ ≤ divisorCycleImage X φ := by
  rw [principalCycleImage_eq_bot]
  exact bot_le

end DivisorLevel

/-! ## 3. Image subgroups of the landed splice at fixed complexity level

The bounded-complexity image objects: for each `n`, the level-`n` landed
splice `spliceNInto φ n` assigns to each `(n+1)`-tuple of divisor data a
class in the constructed carrier `F^{n+1} ℍ^{2(n+1)}_dR`.  Its image
subgroup is the **additive closure of its range** — the honest object, since
`spliceNInto` ships additivity in the final slot only (first-slot additivity
at `n = 1` is the named unproved gap `CyclePairing.PairingLeftAdditive`).
The hom-packaged comparison object is the range of `spliceLand φ n` (the
landing as an additive map from the iterate's home `Ext` group), and the
tuple image is contained in it (`spliceImage_le_spliceLandImage`). -/

section SpliceLevel

variable {R : Type} [CommRing R] {X : Scheme.{0}} (φ : R →+* Γ(X, ⊤))
  [IsIntegral X]

/-- **The level-`n` splice image subgroup**: the additive closure of the
range of the landed `n`-fold splice on `(n+1)`-tuples of divisor data,
inside the constructed carrier `F^{n+1}` of degree-`2(n+1)` de Rham
hypercohomology (naive filtration).  The complexity-level reading — "the
classes reachable from at most `n+1` divisor data and their `ℤ`-linear
combinations" — is a statement about THIS constructed family only; it is
NOT a Chow-variety enumeration and NOT a bound over all algebraic cycles. -/
def spliceImage (n : ℕ) :
    AddSubgroup ↥(affineZHodgeFiltration X (pairAnchorAffine X)
      (reindexZ (deRhamSheafZComplexN φ)) ((n + 1 : ℕ) : ℤ)
      (2 * ((n + 1 : ℕ) : ℤ))) :=
  imageSubgroup (spliceNInto φ n)

/-- `rfl` drift-guard: the subject is the literal shipped landed splice. -/
theorem spliceImage_receipt (n : ℕ) :
    spliceImage φ n = imageSubgroup (spliceNInto φ n) := rfl

/-- **Membership certificate**: every landed splice value lies in the
level-`n` image subgroup. -/
theorem spliceNInto_mem_spliceImage (n : ℕ)
    (xs : Fin (n + 1) → (pairAnchor X ⟶ divisorsMod X)) :
    spliceNInto φ n xs ∈ spliceImage φ n :=
  mem_imageSubgroup _ _

/-- The zero-class trivial membership at every level. -/
theorem zero_mem_spliceImage (n : ℕ) : 0 ∈ spliceImage φ n :=
  zero_mem_imageSubgroup _

/-- The hom-packaged comparison object: the range of the level-`n` landing
`spliceLand φ n` (an `AddMonoidHom` from the iterate's home `Ext` group). -/
def spliceLandImage (n : ℕ) :
    AddSubgroup ↥(affineZHodgeFiltration X (pairAnchorAffine X)
      (reindexZ (deRhamSheafZComplexN φ)) ((n + 1 : ℕ) : ℤ)
      (2 * ((n + 1 : ℕ) : ℤ))) :=
  (spliceLand φ n).range

/-- The tuple-family image subgroup is contained in the landing's range. -/
theorem spliceImage_le_spliceLandImage (n : ℕ) :
    spliceImage φ n ≤ spliceLandImage φ n := by
  refine (AddSubgroup.closure_le _).mpr ?_
  rintro y ⟨xs, rfl⟩
  exact AddMonoidHom.mem_range.mpr ⟨spliceN X n xs, rfl⟩

/-- **The exclusion certificate at complexity level `n`**: the class `y` of
the constructed carrier is not in the level-`n` splice image subgroup — it
is not a `ℤ`-linear combination of landed splice values of `(n+1)`-tuples
of divisor data.  A statement about the exhibited construction on its
constructed carrier; NOT the classical bounded-degree exclusion (see the
bridge `Prop`s, §4). -/
def ExcludedAtLevel (n : ℕ)
    (y : ↥(affineZHodgeFiltration X (pairAnchorAffine X)
      (reindexZ (deRhamSheafZComplexN φ)) ((n + 1 : ℕ) : ℤ)
      (2 * ((n + 1 : ℕ) : ℤ)))) : Prop :=
  ExcludedFrom (spliceNInto φ n) y

theorem excludedAtLevel_iff (n : ℕ)
    (y : ↥(affineZHodgeFiltration X (pairAnchorAffine X)
      (reindexZ (deRhamSheafZComplexN φ)) ((n + 1 : ℕ) : ℤ)
      (2 * ((n + 1 : ℕ) : ℤ)))) :
    ExcludedAtLevel φ n y ↔ y ∉ spliceImage φ n := Iff.rfl

/-- Positive control: a landed splice value is never excluded at its own
level. -/
theorem not_excludedAtLevel_spliceNInto (n : ℕ)
    (xs : Fin (n + 1) → (pairAnchor X ⟶ divisorsMod X)) :
    ¬ ExcludedAtLevel φ n (spliceNInto φ n xs) :=
  not_excludedFrom_apply _ _

/-- ⭐ **The level-1 normalization of the landing, as second-slot additive
maps**: the generic level-1 landed splice of a paired class IS the shipped
pairing landing `CyclePairing.pairedClassInto`, for every first-slot datum
and every second-slot class.  This generalizes the pointwise drift-guard
`CycSpliceIterate.spliceNInto_one_dinf` from the golden-path instance to
the maps themselves.  An identification of two shipped constructions; it
does **not** assert that any class is nonzero. -/
theorem spliceLand_one_pairedClass (x : pairAnchor X ⟶ divisorsMod X)
    (e : Abelian.Ext (pairAnchor X) (unitsMod X) 1) :
    spliceLand φ 1 (pairedClass X x e) = pairedClassInto φ x e := by
  letI := HasDerivedCategory.standard
    (Sheaf (Scheme.AffineZariskiSite.grothendieckTopology X) (ModuleCat.{0} ℤ))
  apply Subtype.ext
  rw [spliceLand_coe]
  show affineZHyperHMap X (pairAnchorAffine X)
      (ιBrutalTruncGE (reindexZ (deRhamSheafZComplexN φ)) 2) 4
      (chernShapeN 2 (pairAnchorAffine X) (spliceCarrierAffine (X := X) 1)
        (brutalTruncGE (reindexZ (deRhamSheafZComplexN φ)) 2)
        (spliceSingle φ 1)
        ((toAffineSite X).mapExtAddHom (pairAnchor X) (spliceCarrier X 1) 2
          (pairedClass X x e))) =
    (pairedClassInto φ x e : affineZHyperH X (pairAnchorAffine X)
      (reindexZ (deRhamSheafZComplexN φ)) 4)
  rw [spliceSingle_one, chernShapeN_two_receipt]
  rfl

/-- The level-1 landed splice of a 2-tuple, through the shipped pairing
landing (the tuple-level corollary of `spliceLand_one_pairedClass`). -/
theorem spliceNInto_one_eq (xs : Fin 2 → (pairAnchor X ⟶ divisorsMod X)) :
    spliceNInto φ 1 xs = pairedClassInto φ (xs 0) (spliceOne X (xs 1)) := by
  have h := spliceLand_one_pairedClass φ (xs 0) (spliceOne X (xs 1))
  rw [← spliceTwo_eq_pairedClass X xs] at h
  exact h

/-- **The second-slot pairing image subgroup at a fixed first-slot datum**:
the range of the shipped `pairedClassInto φ x` (additivity in the second
slot is shipped). -/
def pairedImage (x : pairAnchor X ⟶ divisorsMod X) :
    AddSubgroup ↥(affineZHodgeFiltration X (pairAnchorAffine X)
      (reindexZ (deRhamSheafZComplexN φ)) 2 4) :=
  (pairedClassInto φ x).range

/-- Every second-slot pairing image is contained in the level-1 landing
range (via the level-1 normalization). -/
theorem pairedImage_le_spliceLandImage (x : pairAnchor X ⟶ divisorsMod X) :
    pairedImage φ x ≤ spliceLandImage φ 1 := by
  rintro y hy
  obtain ⟨e, rfl⟩ := AddMonoidHom.mem_range.mp hy
  exact AddMonoidHom.mem_range.mpr
    ⟨pairedClass X x e, spliceLand_one_pairedClass φ x e⟩

end SpliceLevel

/-! ## 4. The classical bridge (named `Prop`s only; stated, never proved,
never consumed)

What it would take for an engine exclusion to become a classical
bounded-degree non-representability statement.  Everything classical is
**hypothesized**: the carrier `B` (standing for a classical cohomology
group, whose construction for varieties exists at this pin for no theory
with a cycle class map), the transport `j` (standing for a comparison map;
no comparison theorem is stated or approached in this development), and the
subgroup `S` (standing for the set of classes of algebraic cycles of
bounded degree, whose enumeration is classically by Chow varieties /
relative Hilbert schemes — objects that exist in no proof assistant to our
knowledge).

**Citations for the intended classical reading (citation-only; nothing
below consumes them):**

* C. Simpson, "Algebraic cycles from a computational point of view",
  Theoretical Computer Science 392 (2008) 128–140: the Hodge conjecture
  implies decidability of representability of topological cycle classes by
  algebraic cycles over `Q̄` — the published ancestor of the
  exclusion-certificate program.
* C. Voisin, "The Hodge conjecture" (survey): bounded-degree
  representability is a closed algebraic condition in families, via the
  properness of the relative Chow/Hilbert-scheme correspondences
  `M_ij = M_i ×_B M_j`; and NO uniform degree bounds exist in general (the
  Kollár and Soulé–Voisin analyses of integral-Hodge counterexamples), so
  the bounded-degree EXCLUSION direction is the certifiable one.
* B. Poonen, D. Testa, R. van Luijk, "Computing Néron–Severi groups and
  cycle class groups", Compositio Math. 151 (2015): the
  algorithm-terminates-iff-conjecture shape for the arithmetic siblings.

To instantiate any of these `Prop`s classically one would need, at minimum:
(a) a formalized classical cohomology of varieties with a cycle class map
(absent from Mathlib and from this development — the `cyc` parameter of
`HodgePilot.HodgePredicate` is a hypothesis, never produced); (b) a
formalized enumeration of algebraic cycles of bounded degree (Chow
varieties; absent from every prover); (c) proofs that `j` transports the
constructed family onto the classical bounded-degree classes
(`BridgeAdequacy`) and reflects membership (injectivity).  None of these
exists here; nothing here makes the Hodge conjecture statable. -/

section ClassicalBridge

variable {R : Type} [CommRing R] {X : Scheme.{0}} (φ : R →+* Γ(X, ⊤))
  [IsIntegral X] {B : Type w} [AddCommGroup B]

/-- **Named documentation `Prop` (stated, never proved, never consumed)** —
the positive direction of the bridge: relative to the hypothesized
transport `j` and hypothesized subgroup `S` (intended classical reading:
the classes of bounded-degree algebraic cycles — see the section docstring
for citations and for exactly what is missing), every landed splice value
transports into `S`.  Nothing in this development proves, assumes, or
consumes this statement. -/
def BoundedDegreeSpanBridge (n : ℕ)
    (j : ↥(affineZHodgeFiltration X (pairAnchorAffine X)
      (reindexZ (deRhamSheafZComplexN φ)) ((n + 1 : ℕ) : ℤ)
      (2 * ((n + 1 : ℕ) : ℤ))) →+ B) (S : AddSubgroup B) : Prop :=
  ∀ xs : Fin (n + 1) → (pairAnchor X ⟶ divisorsMod X),
    j (spliceNInto φ n xs) ∈ S

/-- **Named documentation `Prop` (stated, never proved, never consumed)** —
the exclusion direction of the bridge: relative to the hypothesized `(j, S)`
(intended classical reading as in the section docstring), every class
excluded from the level-`n` splice image subgroup transports OUTSIDE `S` —
i.e. an engine exclusion certificate would become a classical bounded-degree
non-representability statement.  This `Prop` is exactly where the classical
content would live; it is NOT proved, NOT assumed, and NOT consumed
anywhere, and its hypotheses are not dischargeable at this pin (no
Chow-variety enumeration, no comparison map — see the section docstring).
Nothing here makes the Hodge conjecture statable. -/
def BoundedDegreeExclusionBridge (n : ℕ)
    (j : ↥(affineZHodgeFiltration X (pairAnchorAffine X)
      (reindexZ (deRhamSheafZComplexN φ)) ((n + 1 : ℕ) : ℤ)
      (2 * ((n + 1 : ℕ) : ℤ))) →+ B) (S : AddSubgroup B) : Prop :=
  ∀ y, y ∉ spliceImage φ n → j y ∉ S

/-- **Named documentation `Prop` (stated, never proved, never consumed)** —
adequacy of the hypothesized transport: `S` is exactly the `j`-image of the
level-`n` splice image subgroup.  Classically this is the conjunction of
(i) the constructed family reaching all bounded-degree classes (a
`DivisorPresentationCellular`-type statement, cellular scope) and (ii) `j`
being a comparison map — neither of which is available or claimed. -/
def BridgeAdequacy (n : ℕ)
    (j : ↥(affineZHodgeFiltration X (pairAnchorAffine X)
      (reindexZ (deRhamSheafZComplexN φ)) ((n + 1 : ℕ) : ℤ)
      (2 * ((n + 1 : ℕ) : ℤ))) →+ B) (S : AddSubgroup B) : Prop :=
  AddSubgroup.map j (spliceImage φ n) = S

/-- Abstract implication between the hypothesized data (pure group theory;
consumes nothing classical): adequacy yields the span bridge. -/
theorem boundedDegreeSpanBridge_of_adequacy {n : ℕ}
    {j : ↥(affineZHodgeFiltration X (pairAnchorAffine X)
      (reindexZ (deRhamSheafZComplexN φ)) ((n + 1 : ℕ) : ℤ)
      (2 * ((n + 1 : ℕ) : ℤ))) →+ B} {S : AddSubgroup B}
    (h : BridgeAdequacy φ n j S) : BoundedDegreeSpanBridge φ n j S :=
  fun xs => h ▸ AddSubgroup.mem_map_of_mem j
    (spliceNInto_mem_spliceImage φ n xs)

/-- Abstract implication between the hypothesized data (pure group theory;
consumes nothing classical): adequacy plus injectivity of the transport
yields the exclusion bridge.  This records EXACTLY the two hypotheses a
classical instantiation would have to discharge; neither is available at
this pin. -/
theorem boundedDegreeExclusionBridge_of_adequacy {n : ℕ}
    {j : ↥(affineZHodgeFiltration X (pairAnchorAffine X)
      (reindexZ (deRhamSheafZComplexN φ)) ((n + 1 : ℕ) : ℤ)
      (2 * ((n + 1 : ℕ) : ℤ))) →+ B} {S : AddSubgroup B}
    (hj : Function.Injective ⇑j) (h : BridgeAdequacy φ n j S) :
    BoundedDegreeExclusionBridge φ n j S := by
  intro y hy hyS
  rw [← h] at hyS
  obtain ⟨z, hz, hjz⟩ := AddSubgroup.mem_map.mp hyS
  exact hy (hj hjz ▸ hz)

end ClassicalBridge

/-! ## 5. First specimens on `ℙ¹`: genuine exclusion certificates

The two honest nonvacuous exclusions reachable at this pin, both on `ℙ¹`,
both consuming shipped nonvanishing receipts at exactly their shipped
entitlements.  Note the inverted-loss shape in both: the excluded class IS
hit by the full divisor-data family and is EXCLUDED from the principal-data
subfamily — a kernel-checked strict separation of image subgroups on the
constructed carriers. -/

section P1Exclusions

open HodgePilot.ProjectiveLine HodgePilot.ProjectiveLineUnits
  HodgePilot.ProjectiveLineGraded HodgePilot.ProjectiveLineDetection

/-- **Spanning receipt**: the point-divisor class is hit by the divisor-data
family — `dinfClass ∈ divisorClassImage p1`. -/
theorem dinfClass_mem_divisorClassImage :
    dinfClass ∈ divisorClassImage p1 :=
  AddMonoidHom.mem_range.mpr ⟨dinf, rfl⟩

/-- ⭐ **Exclusion certificate (units carrier)**: the point-divisor class
`dinfClass` is excluded from the image subgroup of the principal-data
assignment on `ℙ¹` — it is not a `ℤ`-linear combination of classes of
divisors of rational functions.  Consumes the shipped `cdivClass_divOf`
(principal classes die) and `dinfClass_ne_zero` (wave W2, units-carrier
entitlement).  A statement about the constructed carrier `H¹(ℙ¹, O^*)`
only; NOT a classical bounded-degree exclusion; nothing here makes the
Hodge conjecture statable. -/
theorem dinfClass_excludedFrom_principal :
    ExcludedFrom (fun f : Additive (p1.functionField)ˣ =>
      cdivClass p1 (divOf p1 f)) dinfClass :=
  excludedFrom_of_forall_eq_zero (fun f => cdivClass_divOf p1 f)
    dinfClass_ne_zero

/-- The subgroup-membership form of the exclusion. -/
theorem dinfClass_notMem_principalClassImage :
    dinfClass ∉ principalClassImage p1 := by
  intro h
  rw [principalClassImage_eq_bot, AddSubgroup.mem_bot] at h
  exact dinfClass_ne_zero h

/-- ⭐ **Strict separation of image subgroups (units carrier)**: on `ℙ¹` the
principal-data image subgroup is strictly contained in the divisor-data
image subgroup, witnessed by `dinfClass`. -/
theorem principalClassImage_lt_divisorClassImage_p1 :
    principalClassImage p1 < divisorClassImage p1 :=
  lt_of_eq_bot_of_mem_of_ne_zero (principalClassImage_eq_bot p1)
    dinfClass_mem_divisorClassImage dinfClass_ne_zero

/-- **Spanning receipt at the `F¹ ℍ²_dR` carrier**: the point-divisor cycle
class is hit by the divisor-data family.  (No exclusion is claimed at this
carrier: no nonvanishing on the full degree-2 carrier is on the books at
this pin — the honest exclusion ground is the truncated carrier below.) -/
theorem dinfCycleClass_mem_divisorCycleImage :
    dinfCycleClass ∈ divisorCycleImage p1 (cRingHom structMor) :=
  AddMonoidHom.mem_range.mpr ⟨dinfAffine, rfl⟩

/-- **The divisor-data image subgroup at the truncated de Rham carrier** of
`ProjectiveLineDetection` (the `σ≥1`-level degree-2 hypercohomology): the
range of `chernOneTrunc ∘ cdivClassAffine` on `ℙ¹`. -/
def divisorTruncImage :=
  ((chernOneTrunc φC).comp (cdivClassAffine p1)).range

/-- **The principal-data image subgroup at the truncated de Rham carrier**. -/
def principalTruncImage :=
  (((chernOneTrunc φC).comp (cdivClassAffine p1)).comp
    (Sheaf.H.map (divisorsπAffine p1) 0)).range

/-- **Spanning receipt**: the truncated cycle class of the point divisor is
hit by the divisor-data family (it is by definition
`chernOneTrunc φC (cdivClassAffine p1 dinfAffine)`). -/
theorem dinfCycleClassTrunc_mem_divisorTruncImage :
    dinfCycleClassTrunc ∈ divisorTruncImage :=
  AddMonoidHom.mem_range.mpr ⟨dinfAffine, rfl⟩

/-- **Negative control**: the principal-data image subgroup at the truncated
carrier is the zero subgroup — the shipped `chernOneTrunc_principal`,
engine-packaged. -/
theorem principalTruncImage_eq_bot : principalTruncImage = ⊥ :=
  range_eq_bot_of_forall_eq_zero _ fun y => chernOneTrunc_principal y

/-- ⭐⭐ **The headline exclusion certificate (truncated de Rham carrier)**:
the truncated cycle class of the point divisor on `ℙ¹` is excluded from the
image subgroup of the principal-data assignment — it is not a `ℤ`-linear
combination of truncated classes of principal data.  Consumes the shipped
`chernOneTrunc_principal` and the unconditional
`GradedEdgeProof.dinfCycleClassTrunc_ne_zero` at exactly its shipped
entitlement (the `σ≥1`-TRUNCATED level only).  A statement about the
constructed truncated carrier only: NOT a classical bounded-degree
exclusion, NOT a cycle-class-map statement, no comparison with any other
cohomology theory; nothing here makes the Hodge conjecture statable. -/
theorem dinfCycleClassTrunc_excludedFrom_principal :
    ExcludedFrom (fun y : Sheaf.H (KUnitsAffine p1) 0 =>
      chernOneTrunc φC (cdivClassAffine p1
        (Sheaf.H.map (divisorsπAffine p1) 0 y)))
      dinfCycleClassTrunc :=
  excludedFrom_of_forall_eq_zero (fun y => chernOneTrunc_principal y)
    GradedEdgeProof.dinfCycleClassTrunc_ne_zero

/-- The subgroup-membership form of the headline exclusion. -/
theorem dinfCycleClassTrunc_notMem_principalTruncImage :
    dinfCycleClassTrunc ∉ principalTruncImage :=
  notMem_range_of_forall_eq_zero _ (fun y => chernOneTrunc_principal y)
    GradedEdgeProof.dinfCycleClassTrunc_ne_zero

/-- ⭐⭐ **Strict separation of image subgroups (truncated de Rham
carrier)**: on `ℙ¹` the principal-data image subgroup is strictly contained
in the divisor-data image subgroup at the truncated carrier, witnessed by
the (unconditionally nonzero) truncated point-divisor cycle class. -/
theorem principalTruncImage_lt_divisorTruncImage :
    principalTruncImage < divisorTruncImage :=
  lt_of_eq_bot_of_mem_of_ne_zero principalTruncImage_eq_bot
    dinfCycleClassTrunc_mem_divisorTruncImage
    GradedEdgeProof.dinfCycleClassTrunc_ne_zero

end P1Exclusions

/-! ## 6. The degree-4 specimen on `ℙ¹`, engine-native (the d4 recast)

The prototype specimen of the calibration module
(`CalibrationDegreeFour.subsingleton_F2H4` / `dinfPairedInto_eq_zero`),
recast through the engine: on `ℙ¹` the level-1 splice image subgroup is the
zero subgroup — and simultaneously the full subgroup — because the
constructed degree-4 carrier is trivial.  Consequently NO exclusion
certificate can exist at level 1 on `ℙ¹`: the degenerate regime, exactly as
the classical `H⁴(curve) = 0` expectation demands of an honest degree-4
container on a curve.  (No claim about the full degree-4 carrier `ℍ⁴` is
made — only about the constructed `F²` step, exactly as in
`CalibrationDegreeFour`.) -/

section P1DegreeFour

open HodgePilot.ProjectiveLine

/-- The constructed level-1 splice codomain on `ℙ¹` is trivial — the d4
receipt `CalibrationDegreeFour.subsingleton_F2H4`, consumed at the splice
spelling of the indices (definitionally the same carrier). -/
theorem subsingleton_spliceLevelOne_p1 :
    Subsingleton ↥(affineZHodgeFiltration p1 (pairAnchorAffine p1)
      (reindexZ (deRhamSheafZComplexN (cRingHom structMor)))
      ((1 + 1 : ℕ) : ℤ) (2 * ((1 + 1 : ℕ) : ℤ))) :=
  CalibrationDegreeFour.subsingleton_F2H4

/-- ⭐ **The `ℙ¹` level-1 image subgroup is the zero subgroup** — the
engine-native form of the degree-4 negative calibration: every landed
level-1 splice value on `ℙ¹` is zero because the constructed carrier is
trivial. -/
theorem spliceImage_p1_one_eq_bot :
    spliceImage (cRingHom structMor) 1 = ⊥ :=
  haveI := subsingleton_spliceLevelOne_p1
  imageSubgroup_eq_bot_of_subsingleton _

/-- The degenerate companion: on the trivial `ℙ¹` carrier the same image
subgroup is also the full subgroup (`⊥ = ⊤` there). -/
theorem spliceImage_p1_one_eq_top :
    spliceImage (cRingHom structMor) 1 = ⊤ :=
  haveI := subsingleton_spliceLevelOne_p1
  imageSubgroup_eq_top_of_subsingleton _

/-- **No level-1 exclusion certificate exists on `ℙ¹`**: the constructed
degree-4 carrier is trivial, so the exclusion predicate is unsatisfiable —
the calibration reading of the d4 result, engine-native.  (This is a
statement of DEGENERACY of the `ℙ¹` degree-4 ground, not a positive
representability claim of any kind.) -/
theorem not_excludedAtLevel_one_p1
    (y : ↥(affineZHodgeFiltration p1 (pairAnchorAffine p1)
      (reindexZ (deRhamSheafZComplexN (cRingHom structMor)))
      ((1 + 1 : ℕ) : ℤ) (2 * ((1 + 1 : ℕ) : ℤ)))) :
    ¬ ExcludedAtLevel (cRingHom structMor) 1 y :=
  haveI := subsingleton_spliceLevelOne_p1
  not_excludedFrom_of_subsingleton _ y

/-- Membership receipt consuming the shipped golden-path drift-guard: the
(zero) class `dinfPairedInto` lies in the `ℙ¹` level-1 image subgroup. -/
theorem dinfPairedInto_mem_spliceImage :
    dinfPairedInto ∈ spliceImage (cRingHom structMor) 1 :=
  mem_imageSubgroup_of_eq spliceNInto_one_dinf

/-- Falsifier cross-check: the shipped golden-path drift-guard
`CycSpliceIterate.spliceNInto_one_dinf`, re-derived independently through
the engine's level-1 normalization `spliceLand_one_pairedClass` (the two
proofs must and do agree). -/
theorem spliceNInto_one_dinf_engine :
    spliceNInto (cRingHom structMor) 1 (fun _ => dinfPairData) =
      dinfPairedInto := by
  rw [spliceNInto_one_eq]
  rw [show spliceOne p1 dinfPairData = dinfSecondSlot from
    spliceOne_dinfPairData]
  rfl

/-- On `ℙ¹` every second-slot pairing image subgroup is the zero subgroup,
for EVERY first-slot datum (the carrier is trivial). -/
theorem pairedImage_p1_eq_bot (x : pairAnchor p1 ⟶ divisorsMod p1) :
    pairedImage (cRingHom structMor) x = ⊥ :=
  haveI := CalibrationDegreeFour.subsingleton_F2H4
  range_eq_bot_of_forall_eq_zero _ fun _ => Subsingleton.elim _ _

end P1DegreeFour

/-! ## 7. First specimens on `ℙ²`: spanning receipts at the degree-4 carrier

Which elements of the constructed `ℙ²` degree-4 carrier ARE hit: the
two-line paired class, its transpose, the two self-pairs, and all their
`ℤ`-linear combinations.  **The honest gap, stated plainly**: no exclusion
certificate on the `ℙ²` degree-4 carrier is provable at this pin — no
nonvanishing on that carrier is on the books (the positive-pairing
nonvanishing is a separately priced, probe-gated campaign), and without a
named class known to be outside the image, or a separating quotient
invariant, an exclusion cannot be honestly certified.  Nothing in this
section claims any class is nonzero, that any two of the receipts' classes
are distinct, or that the image subgroup is proper or improper in its
carrier. -/

section P2Spanning

open HodgePilot.ProjectivePlane

/-- The two-line divisor-data tuple `(lineOne, lineTwo)` — the pairing input
of `ProjectivePlane.linesPairedInto`, as a level-1 splice tuple. -/
def linesTuple : Fin 2 → (pairAnchor p2 ⟶ divisorsMod p2) :=
  ![pairData p2 lineOne, pairData p2 lineTwo]

theorem linesTuple_zero : linesTuple 0 = pairData p2 lineOne := rfl

theorem linesTuple_one : linesTuple 1 = pairData p2 lineTwo := rfl

/-- ⭐ **The `ℙ²` identification**: the level-1 landed splice of the
two-line tuple IS the shipped two-line paired class
`ProjectivePlane.linesPairedInto` — the `ℙ²` sibling of the golden-path
drift-guard, through the engine's level-1 normalization.  An identification
of two shipped constructions; it does **not** assert that the class is
nonzero (no nonvanishing on this carrier is on the books). -/
theorem spliceNInto_linesTuple :
    spliceNInto (cRingHom structMor) 1 linesTuple = linesPairedInto := by
  rw [spliceNInto_one_eq, linesTuple_zero, linesTuple_one,
    spliceOne_pairData]
  rfl

/-- ⭐ **Spanning receipt**: the two-line paired class lies in the `ℙ²`
level-1 splice image subgroup. -/
theorem linesPairedInto_mem_spliceImage :
    linesPairedInto ∈ spliceImage (cRingHom structMor) 1 :=
  mem_imageSubgroup_of_eq spliceNInto_linesTuple

/-- The transposed two-line tuple `(lineTwo, lineOne)`. -/
def linesTupleSwap : Fin 2 → (pairAnchor p2 ⟶ divisorsMod p2) :=
  ![pairData p2 lineTwo, pairData p2 lineOne]

/-- The landed level-1 splice of the transposed tuple.  Named for the
receipts below; NOT claimed to equal `linesPairedInto`, NOT claimed to be
nonzero, and no symmetry property of the pairing is claimed. -/
def linesTransposedInto :
    ↥(affineZHodgeFiltration p2 (pairAnchorAffine p2)
      (reindexZ (deRhamSheafZComplexN (cRingHom structMor)))
      ((1 + 1 : ℕ) : ℤ) (2 * ((1 + 1 : ℕ) : ℤ))) :=
  spliceNInto (cRingHom structMor) 1 linesTupleSwap

/-- Spanning receipt: the transposed pair value is hit. -/
theorem linesTransposedInto_mem_spliceImage :
    linesTransposedInto ∈ spliceImage (cRingHom structMor) 1 :=
  mem_imageSubgroup _ _

/-- Spanning receipt: every self-pair value `(d, d)` is hit — in particular
the two line self-pairs. -/
theorem selfPair_mem_spliceImage (d : CDiv p2) :
    spliceNInto (cRingHom structMor) 1 (fun _ => pairData p2 d) ∈
      spliceImage (cRingHom structMor) 1 :=
  mem_imageSubgroup _ _

/-- **The additive closure earning its keep**: every `ℤ`-linear combination
of the two-line pair value (= `linesPairedInto`, by
`spliceNInto_linesTuple`) and its transpose lies in the `ℙ²` level-1 image
subgroup (no additivity of the tuple assignment itself is used or claimed —
this is closure membership; both summands are spelled at the splice
carrier's own indices, the retype-once discipline). -/
theorem zsmul_combination_mem_spliceImage (a b : ℤ) :
    a • spliceNInto (cRingHom structMor) 1 linesTuple +
        b • spliceNInto (cRingHom structMor) 1 linesTupleSwap ∈
      spliceImage (cRingHom structMor) 1 :=
  add_mem (zsmul_mem (spliceNInto_mem_spliceImage _ 1 linesTuple) a)
    (zsmul_mem (spliceNInto_mem_spliceImage _ 1 linesTupleSwap) b)

/-- Difference receipt (the special case most likely to be consumed by a
future separation argument), at the splice carrier's own indices. -/
theorem linesPaired_sub_transposed_mem_spliceImage :
    spliceNInto (cRingHom structMor) 1 linesTuple -
        spliceNInto (cRingHom structMor) 1 linesTupleSwap ∈
      spliceImage (cRingHom structMor) 1 :=
  sub_mem (spliceNInto_mem_spliceImage _ 1 linesTuple)
    (spliceNInto_mem_spliceImage _ 1 linesTupleSwap)

/-- Spanning receipt at the shipped second-slot hom: the two-line paired
class lies in the second-slot pairing image at its own first-slot datum. -/
theorem linesPairedInto_mem_pairedImage :
    linesPairedInto ∈ pairedImage (cRingHom structMor) linesPairData :=
  AddMonoidHom.mem_range.mpr ⟨linesSecondSlot, rfl⟩

end P2Spanning

end ExclusionEngine

end HodgePilot

end
