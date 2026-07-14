import HodgePilot.ProjectiveLine
import HodgePilot.RatEquiv
import HodgePilot.Betti

/-! # The n-fold iterate of the Ext-splice on tuples of divisor data, landed
in `F^n` of degree-`2n` algebraic de Rham hypercohomology

For an integral scheme `X` (universe 0) this module iterates the shipped
Ext-splice mechanism of `HodgePilot.ExtSplice` / `HodgePilot.CyclePairing`:
for an `n`-tuple of divisor data (maps `pairAnchor X ⟶ divisorsMod X` into
the third object of the named Cartier sequence, exactly the first-slot input
type of `CyclePairing.pairedClass`), the `Nat.rec`-iterated Yoneda splice
produces a class `spliceN X (n-1) xs` of Ext-degree `n`, and the landing maps
`spliceLand`/`spliceNInto` push it — along the dense-subsite restriction to
the small affine Zariski site (the home of `CycleClassOne.chernOneF`) and the
`n`-fold dlog-wedge chain map through the brutal truncation `σ≥n` — into
**the `F^n` step of the naive (brutal-truncation) filtration of the
degree-`2n` hypercohomology of the de Rham complex of ℤ-module sheaves**,
with `F^n`-membership **by construction** (the `chernOneF` factoring pattern
at every degree).

Deliverables, in the order they appear:

* **generic degree-`n` splice devices** (`spliceClassN`, `spliceHomN`,
  splitting/factoring vanishing) with `rfl` drift-guards pinning the degree-1
  instance to `ExtSplice.spliceClass`;
* **generic degree-`m` single-to-truncation constructors and the
  `Ext → ℍ^{2m}` bridge** (`singleToBrutalTruncGEDeg`, `chernShapeN`) with
  `rfl` drift-guards pinning `m = 1` to the shipped `DLog` devices and
  `m = 2` to the shipped `CyclePairing` devices;
* **the iterate** `spliceN` by explicit `Nat.rec` (`spliceIter`), additive in
  the final slot (`spliceNLastHom`), with `rfl` drift-guards:
  `spliceN X 0 xs = spliceOne X (xs 0)` where `spliceOne` is *by definition*
  the composite of the divisor datum with the moved Cartier connecting class
  (the p = 1 composite of `CycCarrier.cdivClass_moveIn`, i.e. the `cdivClass`
  composite underlying the shipped normalization theorem
  `CycCarrier.cdivCycleClass_siteMove`), and
  `spliceN X 1 xs = pairedClass X (xs 0) (spliceOne X (xs 1))` — the iterate
  is pinned by `rfl` to the shipped p = 2 pairing;
* **principal-vanishing receipts in every slot** (`spliceN_eq_zero_of_slot_factors`,
  `spliceN_eq_zero_of_slot_divOf`): a tuple with any slot given by the class
  of a divisor of a genuine rational function (or, more generally, factoring
  through `K^*`) has vanishing iterated class — the `CyclePairing` pattern at
  every degree and every slot;
* **the landing** (`spliceWedge`, `spliceSingle`, `spliceLand`,
  `spliceNInto`): the recursively built dlog-wedge chain map on the iterated
  carriers, closed by the graded Leibniz identity and `d ∘ dlog = 0` at every
  level, factoring through `σ≥(n+1)` so that `F^{n+1}`-membership of the
  landed degree-`2(n+1)` class is definitional; drift-guard
  `spliceWedge_one`/`spliceNInto_one_dinf` pin the `n = 1` instance to the
  shipped `pairedTargetWedge` and, on the projective line, to the golden-path
  class `ProjectiveLine.dinfPairedInto`;
* **the two named documentation `Prop`s** (stated, never proved, never
  consumed): `DivisorPresentationCellular` (the divisor-generation
  presentation + descent statement, stated and named for the
  projective-space/cellular class where divisor generation is classically
  true; the earlier general-`X` reading, named `DivisorPresentation`, was
  deleted 2026-07-14 after outside review #5 — see the `Prop`'s docstring)
  and `CycBettiTransport` (the P2-shaped transport of the de Rham companion
  to a Betti-valued class relative to a hypothesized comparison input).

## Claim discipline (the ceilings; each clause is load-bearing)

The entitlement of this module, in full: **an iterated pairing-shaped
assignment on divisor data, landing in the naive filtration step by
construction — NOT the cup product, NOT any intersection product, NOT a
cycle map on the Chow group, canonicity not claimed.**

* The assignment is additive in the FINAL slot only; additivity in the other
  slots is not proved anywhere in this development (at `n = 2` it is exactly
  the named gap `CyclePairing.PairingLeftAdditive`, which remains stated,
  unproved and unconsumed).
* **This is NOT the cycle class map**: its domain is tuples of divisor data,
  not the Chow group `Scheme.ChowGroup X p` — descent of the assignment
  through rational equivalence on a presentation of the Chow group is the
  named `Prop` `DivisorPresentationCellular` (stated for the cellular scope
  only, never proved, never consumed; for general `X` a global divisor
  presentation is expected to FAIL — see its docstring for the four
  legitimate general routes, citation-only).
* **The 3.0 statement's parameter is NOT produced here**: the cycle-class
  parameter `cyc` of `HodgePilot.HodgePredicate` is Betti-valued
  (`Scheme.ChowGroup X p →+ bettiQ T (2 * p)`, on the sheaf-Betti carrier of
  the analytic total space), while every class this module lands is on the
  algebraic de Rham side.  The two named `Prop`s `DivisorPresentationCellular`
  (the domain gap, at cellular scope only) and `CycBettiTransport` (the
  codomain gap) name the two gaps between this module's assignment and that
  parameter; neither is proved, assumed, or consumed anywhere, and for
  general `X` the domain gap deliberately has NO named `Prop` here.
* **No cup product and no intersection product on any carrier is
  constructed, claimed, or implied**; the words "intersection" and
  "cup product" occur in this module only inside such negations.  No
  multiplicative structure on any cohomology is constructed.
* **No canonicity is claimed** for any exhibited choice (the named Cartier
  sequence, the unitor-built comparison `pairIn`, the recursively chosen
  dlog-wedge landing, the brutal-truncation filtration); nothing here states
  that these choices agree with any classically constructed assignment.
* The filtrations are the **naive** (brutal-truncation) filtrations of
  `HodgePilot.Hyper` throughout; no degeneration statement, no `H^{p,q}`
  decomposition, and no comparison theorem with any other cohomology theory
  is stated, implied, or approached.
* Route-selection note: the general-`p` route memo (Route A: iterated
  divisor classes) is a recommendation pending the project lead's decision;
  this module is the pairing track's next rung and is independent of that
  decision.
* Nothing here makes the Hodge conjecture statable.

## Credits

The splice devices are `HodgePilot.ExtSplice`; the stalkwise-split engine is
`HodgePilot.CycSplitEngine`; the carrier/site transports are
`HodgePilot.CycCarrier`; the p = 2 pairing, the anchor devices, and the
degree-2 landing pattern generalized here are `HodgePilot.CyclePairing`; the
p = 1 devices are `HodgePilot.DLog`/`HodgePilot.CycleClassOne`; the termwise
wedge is `HodgePilot.DeRhamWedgeChain`; hypercohomology and the brutal
truncation are `HodgePilot.Hyper`.  `Ext`, `Sheaf.H`, sheafification and the
dense-subsite machinery are Joël Riou's (and collaborators') Mathlib
infrastructure; the small affine Zariski site is Andrew Yang's.  The
dévissage-to-divisors reading is classical in spirit (Grothendieck,
"La théorie des classes de Chern", Bull. SMF 86 (1958); SGA 4½ [Cycle];
Fulton, *Intersection Theory*, 2nd ed., Ch. 19); **no identification with
any such classical construction is claimed**.
-/

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace MonoidalCategory Abelian
  AlgebraicGeometry

namespace HodgePilot

namespace CycSpliceIterate

open HodgePilot.CycCarrier HodgePilot.CycSplitEngine HodgePilot.CartierClass
  HodgePilot.DLog HodgePilot.DeRhamWedgeChain HodgePilot.DeRhamPresheaf
  HodgePilot.DeRhamSheaf HodgePilot.Hyper HodgePilot.CyclePairing
  HomologicalComplex

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 1000000

universe w' w v u

/-! ## 1. Generic: the degree-`n` Yoneda splice

The degree-general sibling of `ExtSplice.spliceClass`: a degree-`n` class
into `G`, moved along `u : G ⟶ T.X₃`, spliced with the extension class of a
short exact `T`.  Generic homological content only; no pairing on any
(hyper)cohomology carrier is constructed here. -/

section SpliceDeg

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
variable {Z G : C} {T : ShortComplex C} (hT : T.ShortExact) (u : G ⟶ T.X₃)

/-- The degree-`n` Yoneda splice: a degree-`n` class into `G`, moved into
`T.X₃` along `u`, composed with the extension class of `T`.  The degree-1
instance is *definitionally* `ExtSplice.spliceClass`
(`spliceClassN_one_receipt`). -/
def spliceClassN {n : ℕ} (e : Abelian.Ext Z G n) : Abelian.Ext Z T.X₁ (n + 1) :=
  (e.comp (Ext.mk₀ u) (add_zero n)).comp hT.extClass rfl

/-- `rfl` drift-guard: at degree 1 the degree-general splice is the shipped
`ExtSplice.spliceClass`, definitionally. -/
theorem spliceClassN_one_receipt (e : Abelian.Ext Z G 1) :
    spliceClassN hT u e = ExtSplice.spliceClass hT u e := rfl

/-- The degree-`n` splice is additive in the class slot. -/
theorem spliceClassN_add {n : ℕ} (e e' : Abelian.Ext Z G n) :
    spliceClassN hT u (e + e') = spliceClassN hT u e + spliceClassN hT u e' := by
  unfold spliceClassN
  rw [Ext.add_comp, Ext.add_comp]

/-- The degree-`n` splice vanishes at zero. -/
theorem spliceClassN_zero (n : ℕ) :
    spliceClassN hT u (0 : Abelian.Ext Z G n) = 0 := by
  unfold spliceClassN
  rw [Ext.zero_comp, Ext.zero_comp]

/-- The degree-`n` splice packaged as an additive map. -/
def spliceHomN (n : ℕ) : Abelian.Ext Z G n →+ Abelian.Ext Z T.X₁ (n + 1) :=
  AddMonoidHom.mk' (spliceClassN hT u) (spliceClassN_add hT u)

theorem spliceHomN_apply (n : ℕ) (e : Abelian.Ext Z G n) :
    spliceHomN hT u n e = spliceClassN hT u e := rfl

/-- If the spliced short exact sequence splits, the degree-`n` splice
vanishes (the principal-vanishing engine at every degree). -/
theorem spliceClassN_eq_zero_of_splitting (σ : T.Splitting) {n : ℕ}
    (e : Abelian.Ext Z G n) : spliceClassN hT u e = 0 := by
  unfold spliceClassN
  rw [ExtSplice.extClass_eq_zero_of_splitting hT σ, Ext.comp_zero]

end SpliceDeg

section PbFactorsDeg

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
variable {S : ShortComplex C} {Zc : C}

/-- **Generic principal vanishing at every degree**: if the divisor-type data
factors through `S.g`, the degree-`n` spliced class of the `Θ`-image of the
pulled-back sequence vanishes — the splitting of
`CyclePairing.pbSplittingOfFactors` maps along the additive functor `Θ`, and
split sequences kill the splice (`spliceClassN_eq_zero_of_splitting`). -/
theorem spliceClassN_pbSES_map_eq_zero_of_factors (hS : S.ShortExact)
    (Θ : C ⥤ C) [Θ.Additive] {G : C} (u : G ⟶ Θ.obj Zc) (y : Zc ⟶ S.X₂)
    (hT : ((ExtSplice.pbSES S (y ≫ S.g)).map Θ).ShortExact) {n : ℕ}
    (e : Abelian.Ext Zc G n) :
    spliceClassN hT u e = 0 :=
  spliceClassN_eq_zero_of_splitting hT u
    ((CyclePairing.pbSplittingOfFactors hS y).map Θ) e

end PbFactorsDeg

/-! ## 2. Generic: degree-`m` single-to-truncation constructors

The degree-general siblings of `DLog.singleToBrutalTruncGE` (m = 1) and
`CyclePairing.singleToBrutalTruncGETwo` (m = 2), with `rfl` drift-guards to
both. -/

section SingleToTruncDeg

variable {C : Type u} [Category.{v} C] [Limits.HasZeroMorphisms C]
  [Limits.HasZeroObject C]

variable {M : C} {K : CochainComplex C ℕ}

/-- The differential of `reindexZ K` out of degree `m` kills `f`. -/
theorem comp_reindexZ_d_of_comp_d_eq_zero_deg (m : ℕ) (f : M ⟶ K.X m)
    (hf : f ≫ K.d m (m + 1) = 0) :
    (f ≫ (reindexZXIso K m).inv) ≫ (reindexZ K).d (m : ℤ) ((m + 1 : ℕ) : ℤ) = 0 := by
  have hd : (reindexZ K).d (m : ℤ) ((m + 1 : ℕ) : ℤ) =
      (reindexZXIso K m).hom ≫ K.d m (m + 1) ≫ (reindexZXIso K (m + 1)).inv :=
    reindexZ_d_eq K m (m + 1)
  rw [Category.assoc, hd, Iso.inv_hom_id_assoc, ← Category.assoc, hf,
    Limits.zero_comp]

/-- A map `f : M ⟶ K.X m` with `f ≫ d = 0` as a chain map from the single
complex in degree `m` to the reindexed complex `reindexZ K`. -/
def singleToReindexZDeg (m : ℕ) (f : M ⟶ K.X m) (hf : f ≫ K.d m (m + 1) = 0) :
    (single C (ComplexShape.up ℤ) (m : ℤ)).obj M ⟶ reindexZ K :=
  mkHomFromSingle (f ≫ (reindexZXIso K m).inv) (fun k hk => by
    obtain rfl : k = ((m + 1 : ℕ) : ℤ) := by
      have h2 : (m : ℤ) + 1 = k := hk
      omega
    exact comp_reindexZ_d_of_comp_d_eq_zero_deg m f hf)

/-- A map `f : M ⟶ K.X m` with `f ≫ d = 0` as a chain map from the single
complex in degree `m` to the **brutal truncation** `σ≥m (reindexZ K)`. -/
def singleToBrutalTruncGEDeg (m : ℕ) (f : M ⟶ K.X m)
    (hf : f ≫ K.d m (m + 1) = 0) :
    (single C (ComplexShape.up ℤ) (m : ℤ)).obj M ⟶
      brutalTruncGE (reindexZ K) (m : ℤ) :=
  mkHomFromSingle
    (f ≫ (reindexZXIso K m).inv ≫
      (brutalTruncGEXIso (reindexZ K) (m : ℤ) (m : ℤ) le_rfl).inv)
    (fun k hk => by
      obtain rfl : k = ((m + 1 : ℕ) : ℤ) := by
        have h2 : (m : ℤ) + 1 = k := hk
        omega
      rw [DLog.brutalTruncGE_d_eq (reindexZ K) (m : ℤ) (m : ℤ) ((m + 1 : ℕ) : ℤ)
        le_rfl (by omega)]
      simp only [Category.assoc, Iso.inv_hom_id_assoc]
      rw [← Category.assoc, ← Category.assoc,
        comp_reindexZ_d_of_comp_d_eq_zero_deg m f hf, Limits.zero_comp])

@[simp] theorem singleToReindexZDeg_f (m : ℕ) (f : M ⟶ K.X m)
    (hf : f ≫ K.d m (m + 1) = 0) :
    (singleToReindexZDeg m f hf).f (m : ℤ) =
      (singleObjXSelf (ComplexShape.up ℤ) (m : ℤ) M).hom ≫ f ≫
        (reindexZXIso K m).inv :=
  mkHomFromSingle_f _ _

@[simp] theorem singleToBrutalTruncGEDeg_f (m : ℕ) (f : M ⟶ K.X m)
    (hf : f ≫ K.d m (m + 1) = 0) :
    (singleToBrutalTruncGEDeg m f hf).f (m : ℤ) =
      (singleObjXSelf (ComplexShape.up ℤ) (m : ℤ) M).hom ≫ f ≫
        (reindexZXIso K m).inv ≫
        (brutalTruncGEXIso (reindexZ K) (m : ℤ) (m : ℤ) le_rfl).inv :=
  mkHomFromSingle_f _ _

/-- The chain map into the truncation, followed by the inclusion of the
truncation, is the chain map into the full complex — the factoring through
`σ≥m` that makes `F^m`-membership definitional downstream. -/
theorem singleToBrutalTruncGEDeg_ι (m : ℕ) (f : M ⟶ K.X m)
    (hf : f ≫ K.d m (m + 1) = 0) :
    singleToBrutalTruncGEDeg m f hf ≫ ιBrutalTruncGE (reindexZ K) (m : ℤ) =
      singleToReindexZDeg m f hf := by
  apply from_single_hom_ext
  rw [HomologicalComplex.comp_f, singleToBrutalTruncGEDeg_f m f hf,
    singleToReindexZDeg_f m f hf,
    DLog.ιBrutalTruncGE_f (reindexZ K) (m : ℤ) (m : ℤ) le_rfl]
  simp

/-- Congruence of the truncation constructor in the closed map. -/
theorem singleToBrutalTruncGEDeg_congr (m : ℕ) {f g : M ⟶ K.X m} (h : f = g)
    (hf : f ≫ K.d m (m + 1) = 0) :
    singleToBrutalTruncGEDeg m f hf =
      singleToBrutalTruncGEDeg m g (h ▸ hf) := by
  cases h
  rfl

/-- `rfl` drift-guard: at degree 1 the generic constructor is the shipped
`DLog.singleToBrutalTruncGE`, definitionally. -/
theorem singleToBrutalTruncGEDeg_one_receipt (f : M ⟶ K.X 1)
    (hf : f ≫ K.d 1 2 = 0) :
    singleToBrutalTruncGEDeg 1 f hf = DLog.singleToBrutalTruncGE f hf := rfl

/-- `rfl` drift-guard: at degree 2 the generic constructor is the shipped
`CyclePairing.singleToBrutalTruncGETwo`, definitionally. -/
theorem singleToBrutalTruncGEDeg_two_receipt (f : M ⟶ K.X 2)
    (hf : f ≫ K.d 2 3 = 0) :
    singleToBrutalTruncGEDeg 2 f hf =
      CyclePairing.singleToBrutalTruncGETwo f hf := rfl

end SingleToTruncDeg

/-! ## 3. Generic: the degree-`m` `Ext`-to-`ℍ^{2m}` bridge

The degree-general sibling of `DLog.chernShape` (m = 1) and
`CyclePairing.chernShapeTwo` (m = 2), with `rfl` drift-guards to both.  For
`Z` a constant-sheaf-type anchor the source is definitionally an `Ext` group
of sheaves; no product of any kind on any carrier is constructed by this
bookkeeping. -/

section ChernShapeDeg

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]

/-- The canonical class in `ℍ^m(M, M[at degree m])`: the identity of `M`
seen through the identification of the single complex in degree `m` with the
`m`-fold shift of the single complex in degree 0. -/
def singleShiftedHomDeg (m : ℕ) (M : C) :
    hyperH M ((CochainComplex.singleFunctor C (m : ℤ)).obj M) (m : ℤ) :=
  ((DerivedCategory.singleFunctors C).shiftIso (m : ℤ) 0 (m : ℤ)
    (add_zero _)).symm.hom.app M

/-- `rfl` drift-guard: at degree 1, `singleShiftedHomDeg` is the shipped
`DLog.singleShiftedHom`. -/
theorem singleShiftedHomDeg_one_receipt (M : C) :
    singleShiftedHomDeg 1 M = DLog.singleShiftedHom M := rfl

/-- `rfl` drift-guard: at degree 2, `singleShiftedHomDeg` is the shipped
`CyclePairing.singleShiftedHomTwo`. -/
theorem singleShiftedHomDeg_two_receipt (M : C) :
    singleShiftedHomDeg 2 M = CyclePairing.singleShiftedHomTwo M := rfl

variable [HasExt.{w'} C]

/-- The degree-`m` bridge `Ext Z M m →+ ℍ^{2m}(Z, L)` induced by a chain map
`u` from the single complex of `M` in degree `m` into `L`. -/
def chernShapeN (m : ℕ) (Z M : C) (L : CochainComplex C ℤ)
    (u : (CochainComplex.singleFunctor C (m : ℤ)).obj M ⟶ L) :
    Abelian.Ext Z M m →+ hyperH Z L (2 * (m : ℤ)) :=
  AddMonoidHom.mk'
    (fun x => x.hom.comp (hyperHMap M u (m : ℤ) (singleShiftedHomDeg m M))
      (show (m : ℤ) + (m : ℤ) = 2 * (m : ℤ) by ring))
    (fun x y => by
      rw [Abelian.Ext.add_hom]
      exact ShiftedHom.add_comp _ _ _ _)

theorem chernShapeN_apply (m : ℕ) (Z M : C) (L : CochainComplex C ℤ)
    (u : (CochainComplex.singleFunctor C (m : ℤ)).obj M ⟶ L)
    (x : Abelian.Ext Z M m) :
    chernShapeN m Z M L u x =
      x.hom.comp (hyperHMap M u (m : ℤ) (singleShiftedHomDeg m M))
        (show (m : ℤ) + (m : ℤ) = 2 * (m : ℤ) by ring) :=
  rfl

/-- `rfl` drift-guard: at degree 1 the generic bridge is the shipped
`DLog.chernShape`. -/
theorem chernShapeN_one_receipt (Z M : C) (L : CochainComplex C ℤ)
    (u : (CochainComplex.singleFunctor C 1).obj M ⟶ L) :
    chernShapeN 1 Z M L u = DLog.chernShape Z M L u := rfl

/-- `rfl` drift-guard: at degree 2 the generic bridge is the shipped
`CyclePairing.chernShapeTwo`. -/
theorem chernShapeN_two_receipt (Z M : C) (L : CochainComplex C ℤ)
    (u : (CochainComplex.singleFunctor C 2).obj M ⟶ L) :
    chernShapeN 2 Z M L u = CyclePairing.chernShapeTwo Z M L u := rfl

end ChernShapeDeg

/-! ## 4. The iterate on tuples of divisor data (small Zariski site,
ℤ-module carrier)

Divisor data arrive exactly as in `CyclePairing.pairedClass`: maps
`pairAnchor X ⟶ divisorsMod X` into the third object of the named Cartier
sequence (the pullback along such a map is a canonical representative,
`ExtSplice.pbExtClass_eq`).  The iterate peels the FIRST datum as the
outermost pullback datum; the innermost (final) datum seeds the recursion
through `spliceOne`, which is why the assignment is additive in the final
slot. -/

section Iterate

variable (X : Scheme.{0}) [IsIntegral X]

/-- The iterated carrier: `spliceCarrier X n` is the codomain object of the
`(n+1)`-fold iterated splice — `unitsMod X` at `n = 0`, and at each step the
`tensorSheafify`-image of the units sheaf against the previous carrier.  An
object only; no product structure on it is constructed or claimed. -/
def spliceCarrier : ℕ → Sheaf (Opens.grothendieckTopology (X : TopCat)) (ModuleCat.{0} ℤ) :=
  Nat.rec
    (motive := fun _ => Sheaf (Opens.grothendieckTopology (X : TopCat)) (ModuleCat.{0} ℤ))
    (unitsMod X)
    (fun _ C => (tensorSheafify (X := (X : TopCat)) C.obj).obj (unitsMod X))

omit [IsIntegral X] in
@[simp] theorem spliceCarrier_zero : spliceCarrier X 0 = unitsMod X := rfl

omit [IsIntegral X] in
theorem spliceCarrier_succ (n : ℕ) :
    spliceCarrier X (n + 1) =
      (tensorSheafify (X := (X : TopCat)) (spliceCarrier X n).obj).obj (unitsMod X) := rfl

omit [IsIntegral X] in
/-- `rfl` drift-guard: the level-1 carrier is the shipped pairing codomain
`CyclePairing.pairedTarget`. -/
theorem spliceCarrier_one_receipt : spliceCarrier X 1 = pairedTarget X := rfl

/-- **The seed of the iterate**: the degree-1 class of a divisor datum — by
definition the Yoneda composite of the datum with the moved Cartier
connecting class `CycCarrier.cartierδMod`.  This is *definitionally* the
p = 1 composite through which `CycCarrier.cdivClass_moveIn` presents the
moved `cdivClass` — the `cdivClass` composite underlying the shipped
normalization theorem `CycCarrier.cdivCycleClass_siteMove` (see
`spliceOne_eq_moved_cdivClass`).  Not a cycle class map; no canonicity
claimed. -/
def spliceOne (x : pairAnchor X ⟶ divisorsMod X) :
    Abelian.Ext (pairAnchor X) (unitsMod X) 1 :=
  (Ext.mk₀ x).comp (cartierδMod X) (zero_add 1)

/-- `rfl` drift-guard: `spliceOne` is the p = 1 composite, definitionally. -/
theorem spliceOne_receipt (x : pairAnchor X ⟶ divisorsMod X) :
    spliceOne X x = (Ext.mk₀ x).comp (cartierδMod X) (zero_add 1) := rfl

/-- `spliceOne` is additive in the divisor datum. -/
theorem spliceOne_add (x x' : pairAnchor X ⟶ divisorsMod X) :
    spliceOne X (x + x') = spliceOne X x + spliceOne X x' := by
  unfold spliceOne
  rw [Ext.mk₀_add, Ext.add_comp]

/-- `spliceOne` packaged as an additive map. -/
def spliceOneHom : (pairAnchor X ⟶ divisorsMod X) →+
    Abelian.Ext (pairAnchor X) (unitsMod X) 1 :=
  AddMonoidHom.mk' (spliceOne X) (spliceOne_add X)

theorem spliceOneHom_apply (x : pairAnchor X ⟶ divisorsMod X) :
    spliceOneHom X x = spliceOne X x := rfl

/-- At Cartier-divisor inputs (through `CyclePairing.pairData`), `spliceOne`
is the moved-composite form of the divisor class. -/
theorem spliceOne_pairData (d : CDiv X) :
    spliceOne X (pairData X d) =
      (cdivMoveIn X d).comp (cartierδMod X) (zero_add 1) := by
  show (Ext.mk₀ (Ext.addEquiv₀ (cdivMoveIn X d))).comp (cartierδMod X) (zero_add 1) = _
  rw [Ext.mk₀_addEquiv₀_apply]

/-- **The p = 1 normalization pin**: at Cartier-divisor inputs, `spliceOne`
IS the moved divisor class map `CartierClass.cdivClass` — the map whose
site-moved landing is the shipped normalization theorem
`CycCarrier.cdivCycleClass_siteMove`.  The iterate is thereby pinned to the
shipped p = 1 pipeline. -/
theorem spliceOne_eq_moved_cdivClass (d : CDiv X) :
    spliceOne X (pairData X d) =
      (cdivClass X d).mapExactFunctor
        (zSheafCarrierEquiv.{0} (Opens.grothendieckTopology X)).inverse := by
  rw [spliceOne_pairData]
  exact (cdivClass_moveIn X d).symm

/-- The quotient map of the named Cartier sequence composed with the moved
connecting class dies (the SES identity, stated once at the `cartierδMod`
endpoints — retype-once discipline). -/
theorem cartierSCModg_comp_δ :
    (Ext.mk₀ ((cartierSCMod X).g)).comp (cartierδMod X) (zero_add 1) = 0 :=
  (cartierSCMod_shortExact X).comp_extClass

/-- **Principal vanishing of the seed**: a divisor datum factoring through
the quotient map of the named Cartier sequence (through `K^*`) has vanishing
degree-1 class — `g` composed with the connecting class dies. -/
theorem spliceOne_principal (y : pairAnchor X ⟶ (cartierSCMod X).X₂) :
    spliceOne X (y ≫ (cartierSCMod X).g) = 0 := by
  show (Ext.mk₀ (y ≫ (cartierSCMod X).g)).comp (cartierδMod X) (zero_add 1) = 0
  rw [← Ext.mk₀_comp_mk₀, Ext.comp_assoc_of_second_deg_zero,
    cartierSCModg_comp_δ, Ext.comp_zero]

/-- **Principal vanishing of the seed at genuine rational functions**: the
divisor datum of the divisor of a rational function has vanishing degree-1
class. -/
theorem spliceOne_divOf (f : Additive (X.functionField)ˣ) :
    spliceOne X (pairData X (divOf X f)) = 0 := by
  rw [pairData_divOf_factors]
  exact spliceOne_principal X _

/-- **The discharged short-exactness input at every level**: the
`tensorSheafify`-image (against the level-`n` carrier) of the pullback of
the named Cartier sequence along divisor data is short exact — the engine
`CycSplitEngine.pbSES_map_tensorSheafify_shortExact` at the unit-fibered
anchor. -/
theorem spliceStepSES_shortExact (x : pairAnchor X ⟶ divisorsMod X) (n : ℕ) :
    ((ExtSplice.pbSES (cartierSCMod X) x).map
      (tensorSheafify (X := (X : TopCat)) (spliceCarrier X n).obj)).ShortExact :=
  pbSES_map_tensorSheafify_shortExact (cartierSCMod_shortExact X) x _
    (projective_sheafFiber_pairAnchor X)

/-- **One step of the iterate**: splice a degree-`(n+1)` class on the
level-`n` carrier with the extension class of the tensored pulled-back
Cartier sequence of a further divisor datum.  At `n = 0` this is
*definitionally* the shipped p = 2 pairing `CyclePairing.pairedClass`
(`spliceStep_zero_eq_pairedClass`). -/
def spliceStep (x : pairAnchor X ⟶ divisorsMod X) {n : ℕ}
    (e : Abelian.Ext (pairAnchor X) (spliceCarrier X n) (n + 1)) :
    Abelian.Ext (pairAnchor X) (spliceCarrier X (n + 1)) (n + 2) :=
  spliceClassN (spliceStepSES_shortExact X x n) (pairIn X (spliceCarrier X n)) e

/-- `rfl` drift-guard: the first step of the iterate is the shipped p = 2
pairing, definitionally. -/
theorem spliceStep_zero_eq_pairedClass (x : pairAnchor X ⟶ divisorsMod X)
    (e : Abelian.Ext (pairAnchor X) (unitsMod X) 1) :
    spliceStep X x (n := 0) e = pairedClass X x e := rfl

/-- Each step is additive in the class slot. -/
theorem spliceStep_add (x : pairAnchor X ⟶ divisorsMod X) {n : ℕ}
    (e e' : Abelian.Ext (pairAnchor X) (spliceCarrier X n) (n + 1)) :
    spliceStep X x (e + e') = spliceStep X x e + spliceStep X x e' :=
  spliceClassN_add _ _ e e'

/-- Each step kills zero. -/
theorem spliceStep_map_zero (x : pairAnchor X ⟶ divisorsMod X) (n : ℕ) :
    spliceStep X x (0 : Abelian.Ext (pairAnchor X) (spliceCarrier X n) (n + 1)) = 0 :=
  spliceClassN_zero _ _ _

/-- **Principal vanishing of a step**: a step at a divisor datum factoring
through `K^*` vanishes on every class. -/
theorem spliceStep_principal (y : pairAnchor X ⟶ (cartierSCMod X).X₂) {n : ℕ}
    (e : Abelian.Ext (pairAnchor X) (spliceCarrier X n) (n + 1)) :
    spliceStep X (y ≫ (cartierSCMod X).g) e = 0 :=
  spliceClassN_pbSES_map_eq_zero_of_factors (cartierSCMod_shortExact X)
    (tensorSheafify (X := (X : TopCat)) (spliceCarrier X n).obj)
    (pairIn X (spliceCarrier X n)) y (spliceStepSES_shortExact X _ n) e

/-- **The step engine, by explicit `Nat.rec`** (P4-G37 discipline): apply the
splice steps for the data `xs 0, …, xs (n-1)` — first datum outermost — to a
given seed class. -/
def spliceIter : ∀ n : ℕ, (Fin n → (pairAnchor X ⟶ divisorsMod X)) →
    Abelian.Ext (pairAnchor X) (unitsMod X) 1 →
    Abelian.Ext (pairAnchor X) (spliceCarrier X n) (n + 1) :=
  Nat.rec
    (motive := fun n => (Fin n → (pairAnchor X ⟶ divisorsMod X)) →
      Abelian.Ext (pairAnchor X) (unitsMod X) 1 →
      Abelian.Ext (pairAnchor X) (spliceCarrier X n) (n + 1))
    (fun _ e => e)
    (fun _ ih xs e => spliceStep X (xs 0) (ih (Fin.tail xs) e))

@[simp] theorem spliceIter_zero_receipt (xs : Fin 0 → (pairAnchor X ⟶ divisorsMod X))
    (e : Abelian.Ext (pairAnchor X) (unitsMod X) 1) :
    spliceIter X 0 xs e = e := rfl

theorem spliceIter_succ_receipt (n : ℕ)
    (xs : Fin (n + 1) → (pairAnchor X ⟶ divisorsMod X))
    (e : Abelian.Ext (pairAnchor X) (unitsMod X) 1) :
    spliceIter X (n + 1) xs e = spliceStep X (xs 0) (spliceIter X n (Fin.tail xs) e) := rfl

/-- The step engine is additive in the seed class. -/
theorem spliceIter_add (n : ℕ) :
    ∀ (xs : Fin n → (pairAnchor X ⟶ divisorsMod X))
      (e e' : Abelian.Ext (pairAnchor X) (unitsMod X) 1),
      spliceIter X n xs (e + e') = spliceIter X n xs e + spliceIter X n xs e' := by
  induction n with
  | zero => intro xs e e'; rfl
  | succ n ih =>
      intro xs e e'
      rw [spliceIter_succ_receipt, spliceIter_succ_receipt, spliceIter_succ_receipt,
        ih, spliceStep_add]

/-- The step engine kills the zero seed. -/
theorem spliceIter_map_zero (n : ℕ) :
    ∀ xs : Fin n → (pairAnchor X ⟶ divisorsMod X),
      spliceIter X n xs (0 : Abelian.Ext (pairAnchor X) (unitsMod X) 1) = 0 := by
  induction n with
  | zero => intro xs; rfl
  | succ n ih =>
      intro xs
      rw [spliceIter_succ_receipt, ih, spliceStep_map_zero]

/-- The step engine packaged as an additive map in the seed class. -/
def spliceIterHom (n : ℕ) (xs : Fin n → (pairAnchor X ⟶ divisorsMod X)) :
    Abelian.Ext (pairAnchor X) (unitsMod X) 1 →+
      Abelian.Ext (pairAnchor X) (spliceCarrier X n) (n + 1) :=
  AddMonoidHom.mk' (spliceIter X n xs) (spliceIter_add X n xs)

theorem spliceIterHom_apply (n : ℕ) (xs : Fin n → (pairAnchor X ⟶ divisorsMod X))
    (e : Abelian.Ext (pairAnchor X) (unitsMod X) 1) :
    spliceIterHom X n xs e = spliceIter X n xs e := rfl

/-- **Principal vanishing of the step engine in every step slot**: if any of
the step data factors through `K^*`, the engine vanishes on every seed. -/
theorem spliceIter_eq_zero_of_slot_factors (n : ℕ) :
    ∀ (xs : Fin n → (pairAnchor X ⟶ divisorsMod X)) (k : Fin n)
      (y : pairAnchor X ⟶ (cartierSCMod X).X₂), xs k = y ≫ (cartierSCMod X).g →
      ∀ e : Abelian.Ext (pairAnchor X) (unitsMod X) 1,
        spliceIter X n xs e = 0 := by
  induction n with
  | zero => intro _ k; exact k.elim0
  | succ n ih =>
      intro xs k y hk e
      rw [spliceIter_succ_receipt]
      refine Fin.cases ?_ (fun i => ?_) k hk
      · intro h0
        rw [h0]
        exact spliceStep_principal X y _
      · intro hi
        rw [ih (Fin.tail xs) i y hi e, spliceStep_map_zero]

/-- **The n-fold iterated splice on tuples of divisor data** (rung
cycsplice-W1 core): for an `(n+1)`-tuple, seed with `spliceOne` at the FINAL
datum and apply the steps for the remaining data, first datum outermost.

This is AN iterated pairing-shaped assignment on divisor data (additive in
the final slot, `spliceN_snoc_add`; principal vanishing in every slot,
`spliceN_eq_zero_of_slot_factors` / `spliceN_eq_zero_of_slot_divOf`;
normalized to the shipped p = 1 composite at `n = 0` and to the shipped
p = 2 pairing at `n = 1`, both by `rfl`).  It is **not** claimed to be the
cup product; it is **not** identified with any classical intersection
pairing or product structure; it is **not** a cycle class map on the Chow
group (`DivisorPresentationCellular` names that gap, at cellular scope
only — see its docstring); **no canonicity is claimed**
for the exhibited choices.  Nothing here makes the Hodge conjecture
statable. -/
def spliceN (n : ℕ) (xs : Fin (n + 1) → (pairAnchor X ⟶ divisorsMod X)) :
    Abelian.Ext (pairAnchor X) (spliceCarrier X n) (n + 1) :=
  spliceIter X n (Fin.init xs) (spliceOne X (xs (Fin.last n)))

/-- `rfl` drift-guard: the 1-tuple case is the seed. -/
theorem spliceN_zero_receipt (xs : Fin 1 → (pairAnchor X ⟶ divisorsMod X)) :
    spliceN X 0 xs = spliceOne X (xs 0) := rfl

/-- `rfl` compute rule: the iterate peels the first datum. -/
theorem spliceN_succ_receipt (n : ℕ)
    (xs : Fin (n + 2) → (pairAnchor X ⟶ divisorsMod X)) :
    spliceN X (n + 1) xs = spliceStep X (xs 0) (spliceN X n (Fin.tail xs)) := rfl

/-- ⭐ **`rfl` drift-guard to the shipped pairing**: the 2-tuple case is
`CyclePairing.pairedClass` at the first datum against the seed of the
second, definitionally. -/
theorem spliceTwo_eq_pairedClass (xs : Fin 2 → (pairAnchor X ⟶ divisorsMod X)) :
    spliceN X 1 xs = pairedClass X (xs 0) (spliceOne X (xs 1)) := rfl

/-- The 2-tuple case at Cartier-divisor inputs is the shipped
`CyclePairing.pairedDivClass`. -/
theorem spliceTwo_pairData_eq_pairedDivClass (d d' : CDiv X) :
    spliceN X 1 ![pairData X d, pairData X d'] = pairedDivClass X d d' := by
  rw [spliceTwo_eq_pairedClass]
  show pairedClass X (pairData X d) (spliceOne X (pairData X d')) = _
  rw [spliceOne_pairData]
  rfl

/-- The iterate at a `snoc`-tuple: seed at the appended final datum. -/
theorem spliceN_snoc (n : ℕ) (xs : Fin n → (pairAnchor X ⟶ divisorsMod X))
    (x : pairAnchor X ⟶ divisorsMod X) :
    spliceN X n (Fin.snoc xs x) = spliceIter X n xs (spliceOne X x) := by
  unfold spliceN
  rw [Fin.init_snoc, Fin.snoc_last]

/-- **Additivity in the final slot.** -/
theorem spliceN_snoc_add (n : ℕ) (xs : Fin n → (pairAnchor X ⟶ divisorsMod X))
    (x x' : pairAnchor X ⟶ divisorsMod X) :
    spliceN X n (Fin.snoc xs (x + x')) =
      spliceN X n (Fin.snoc xs x) + spliceN X n (Fin.snoc xs x') := by
  rw [spliceN_snoc, spliceN_snoc, spliceN_snoc, spliceOne_add, spliceIter_add]

/-- The iterate packaged as an additive map in the final slot (the first `n`
data fixed). -/
def spliceNLastHom (n : ℕ) (xs : Fin n → (pairAnchor X ⟶ divisorsMod X)) :
    (pairAnchor X ⟶ divisorsMod X) →+
      Abelian.Ext (pairAnchor X) (spliceCarrier X n) (n + 1) :=
  (spliceIterHom X n xs).comp (spliceOneHom X)

theorem spliceNLastHom_apply (n : ℕ) (xs : Fin n → (pairAnchor X ⟶ divisorsMod X))
    (x : pairAnchor X ⟶ divisorsMod X) :
    spliceNLastHom X n xs x = spliceN X n (Fin.snoc xs x) :=
  (spliceN_snoc X n xs x).symm

/-- **Principal vanishing in EVERY slot**: a tuple any one of whose data
factors through the quotient map of the named Cartier sequence (through
`K^*`) has vanishing iterated class. -/
theorem spliceN_eq_zero_of_slot_factors (n : ℕ)
    (xs : Fin (n + 1) → (pairAnchor X ⟶ divisorsMod X)) (k : Fin (n + 1))
    (y : pairAnchor X ⟶ (cartierSCMod X).X₂)
    (hk : xs k = y ≫ (cartierSCMod X).g) :
    spliceN X n xs = 0 := by
  refine Fin.lastCases ?_ (fun i => ?_) k hk
  · intro hlast
    have h0 : spliceOne X (xs (Fin.last n)) = 0 := by
      rw [hlast]
      exact spliceOne_principal X y
    show spliceIter X n (Fin.init xs) (spliceOne X (xs (Fin.last n))) = 0
    rw [h0]
    exact spliceIter_map_zero X n (Fin.init xs)
  · intro hi
    exact spliceIter_eq_zero_of_slot_factors X n (Fin.init xs) i y hi _

/-- **Principal vanishing in every slot at genuine rational functions**
(rung D3): a tuple any one of whose data is the divisor datum of the divisor
of a rational function has vanishing iterated class — the R-1 receipt at the
presentation this module owns, in every slot and every degree. -/
theorem spliceN_eq_zero_of_slot_divOf (n : ℕ)
    (xs : Fin (n + 1) → (pairAnchor X ⟶ divisorsMod X)) (k : Fin (n + 1))
    (f : Additive (X.functionField)ˣ)
    (hk : xs k = pairData X (divOf X f)) :
    spliceN X n xs = 0 :=
  spliceN_eq_zero_of_slot_factors X n xs k
    (Ext.addEquiv₀ (((kUnitsH0Equiv X).symm f).mapExactFunctor
      (zSheafCarrierEquiv.{0} (Opens.grothendieckTopology X)).inverse))
    (by rw [hk]; exact pairData_divOf_factors X f)

end Iterate

/-! ## 5. The landing: `F^{n+1}` of degree-`2(n+1)` de Rham hypercohomology

The recursively built dlog-wedge chain map on the iterated carriers,
generalizing the `n = 1` landing of `CyclePairing.pairedClassInto`: at each
level, tensor the previous (closed) wedge map against `dlogMod`, compose
with the termwise wedge and the degree transport, sheafify through the
dense-subsite compatibility, and close by the graded Leibniz identity plus
`d ∘ dlog = 0`. -/

section Landing

variable {R : Type} [CommRing R] {X : Scheme.{0}} (φ : R →+* Γ(X, ⊤))

/-- The degree bookkeeping equation of one landing level (named once so
every consumer shares the same proof term). -/
theorem spliceDegreeEq (n : ℕ) : 1 + (n + 1) = n + 2 := by omega

/-- The degree transport `presheafZCongr` commutes with the exterior
differential. -/
theorem presheafZCongr_comp_d {m k : ℕ} (h : m = k) :
    (presheafZCongr φ h).hom ≫ dPresheafZ φ k =
      dPresheafZ φ m ≫ (presheafZCongr φ (congrArg (· + 1) h)).hom := by
  cases h
  rfl

/-- The level-`n` iterated carrier moved to the small affine Zariski site
(the home of `CycleClassOne.chernOneF`). -/
def spliceCarrierAffine (n : ℕ) :
    Sheaf (Scheme.AffineZariskiSite.grothendieckTopology X) (ModuleCat.{0} ℤ) :=
  (toAffineSite X).obj (spliceCarrier X n)

/-- The dense-subsite sheafification compatibility at each level of the
iterated carrier (the `CyclePairing.pairedTargetCompat` pattern at every
level). -/
def spliceCompat (n : ℕ) :
    (presheafToSheaf (Scheme.AffineZariskiSite.grothendieckTopology X)
        (ModuleCat.{0} ℤ)).obj
        ((Scheme.AffineZariskiSite.toOpensFunctor X).op ⋙
          ((unitsMod X).obj ⊗ (spliceCarrier X n).obj)) ≅
      spliceCarrierAffine (X := X) (n + 1) :=
  (Functor.IsDenseSubsite.sheafEquivSheafificationCompatibility
    (Scheme.AffineZariskiSite.grothendieckTopology X)
    (Opens.grothendieckTopology (X : TopCat))
    (Scheme.AffineZariskiSite.toOpensFunctor X) (ModuleCat.{0} ℤ)).app
    ((unitsMod X).obj ⊗ (spliceCarrier X n).obj)

/-- One presheaf-level landing step: the previous wedge map tensored against
`dlogMod`, composed with the termwise wedge in bidegree `(1, n+1)` and the
degree transport.  (Retyped once at the restricted-tensor spelling; the
restriction of the pointwise tensor is definitionally the tensor of the
restrictions.) -/
def spliceWedgePayload (n : ℕ)
    (q : ((Scheme.AffineZariskiSite.toOpensFunctor X).op ⋙ (spliceCarrier X n).obj) ⟶
      presheafZ φ (n + 1)) :
    ((Scheme.AffineZariskiSite.toOpensFunctor X).op ⋙
        ((unitsMod X).obj ⊗ (spliceCarrier X n).obj)) ⟶ presheafZ φ (n + 2) :=
  (dlogMod φ ⊗ₘ q) ≫ wedgePresheafZ φ 1 (n + 1) ≫
    (presheafZCongr φ (spliceDegreeEq n)).hom

/-- **Closedness of one landing step**: the graded Leibniz identity of
`wedgePresheafZ_d` plus `dlogMod_comp_d` (first summand) and the closedness
of the previous level (second summand) kill both terms. -/
theorem spliceWedgePayload_comp_d (n : ℕ)
    (q : ((Scheme.AffineZariskiSite.toOpensFunctor X).op ⋙ (spliceCarrier X n).obj) ⟶
      presheafZ φ (n + 1))
    (hq : q ≫ dPresheafZ φ (n + 1) = 0) :
    spliceWedgePayload φ n q ≫ dPresheafZ φ (n + 2) = 0 := by
  have hA : ((dlogMod φ ⊗ₘ q) ≫ wedgePresheafZ φ 1 (n + 1)) ≫
      dPresheafZ φ (1 + (n + 1)) = 0 := by
    rw [Category.assoc, wedgePresheafZ_d φ 1 (n + 1), Preadditive.comp_add,
      Preadditive.comp_zsmul]
    have h1 : (dlogMod φ ⊗ₘ q) ≫
        ((dPresheafZ φ 1 ⊗ₘ 𝟙 (presheafZ φ (n + 1))) ≫ wedgePresheafZ φ (1 + 1) (n + 1) ≫
          (presheafZCongr φ (Nat.add_right_comm 1 1 (n + 1))).hom) = 0 := by
      rw [← Category.assoc, tensorHom_comp_tensorHom, dlogMod_comp_d,
        Category.comp_id, MonoidalPreadditive.zero_tensor, Limits.zero_comp]
    have h2 : (dlogMod φ ⊗ₘ q) ≫
        ((𝟙 (presheafZ φ 1) ⊗ₘ dPresheafZ φ (n + 1)) ≫
          wedgePresheafZ φ 1 ((n + 1) + 1)) = 0 := by
      rw [← Category.assoc, tensorHom_comp_tensorHom, hq, Category.comp_id,
        MonoidalPreadditive.tensor_zero, Limits.zero_comp]
    rw [h1, h2, smul_zero, add_zero]
  show ((dlogMod φ ⊗ₘ q) ≫ wedgePresheafZ φ 1 (n + 1) ≫
      (presheafZCongr φ (spliceDegreeEq n)).hom) ≫ dPresheafZ φ (n + 2) = 0
  rw [Category.assoc, Category.assoc, presheafZCongr_comp_d φ (spliceDegreeEq n),
    ← Category.assoc, ← Category.assoc, hA, Limits.zero_comp]

/-- The recursively built landing tower: at each level, a closed sheaf
morphism from the moved iterated carrier into the de Rham sheaf of matching
degree.  Level 0 is `dlogMod`; level `n+1` sheafifies the payload of the
level-`n` map through the dense-subsite compatibility and the counit. -/
def spliceWedgeAux : ∀ n : ℕ,
    {w : spliceCarrierAffine (X := X) n ⟶ deRhamSheafZ φ (n + 1) //
      w ≫ dSheafZ φ (n + 1) = 0} :=
  Nat.rec
    (motive := fun n => {w : spliceCarrierAffine (X := X) n ⟶ deRhamSheafZ φ (n + 1) //
      w ≫ dSheafZ φ (n + 1) = 0})
    ⟨⟨dlogMod φ⟩, by
      apply Sheaf.hom_ext
      exact dlogMod_comp_d φ⟩
    (fun n w => ⟨(spliceCompat (X := X) n).inv ≫
        (presheafToSheaf _ _).map (spliceWedgePayload φ n w.1.hom) ≫
        counitAt X (deRhamSheafZ φ (n + 2)), by
      have hq : w.1.hom ≫ dPresheafZ φ (n + 1) = 0 :=
        congrArg (fun t : spliceCarrierAffine (X := X) n ⟶ deRhamSheafZ φ (n + 1 + 1) =>
          t.hom) w.2
      have hw : spliceWedgePayload φ n w.1.hom ≫ (dSheafZ φ (n + 2)).hom = 0 :=
        spliceWedgePayload_comp_d φ n w.1.hom hq
      rw [Category.assoc, Category.assoc,
        ← Category.assoc ((presheafToSheaf _ _).map (spliceWedgePayload φ n w.1.hom)),
        map_comp_counit, hw, Functor.map_zero, Limits.zero_comp, Limits.comp_zero]⟩)

/-- **The landing chain-map datum at level `n`** — a closed sheaf morphism
from the moved level-`n` carrier into the degree-`(n+1)` de Rham sheaf of
ℤ-modules; the `n`-fold dlog-wedge.  One exhibited recursive choice; no
canonicity claimed. -/
def spliceWedge (n : ℕ) : spliceCarrierAffine (X := X) n ⟶ deRhamSheafZ φ (n + 1) :=
  (spliceWedgeAux φ n).1

/-- `rfl` receipt: level 0 of the landing tower is `dlogMod`. -/
theorem spliceWedge_zero_receipt : spliceWedge φ 0 = ⟨dlogMod φ⟩ := rfl

/-- `rfl` receipt: the recursive step of the landing tower. -/
theorem spliceWedge_succ_receipt (n : ℕ) :
    spliceWedge φ (n + 1) = (spliceCompat (X := X) n).inv ≫
      (presheafToSheaf _ _).map (spliceWedgePayload φ n (spliceWedge φ n).hom) ≫
      counitAt X (deRhamSheafZ φ (n + 2)) := rfl

/-- Closedness of the landing tower at the sheaf level. -/
theorem spliceWedge_comp_d (n : ℕ) : spliceWedge φ n ≫ dSheafZ φ (n + 1) = 0 :=
  (spliceWedgeAux φ n).2

/-- Closedness against the differential of the de Rham complex of ℤ-module
sheaves. -/
theorem spliceWedge_comp_complex_d (n : ℕ) :
    spliceWedge φ n ≫ (deRhamSheafZComplexN φ).d (n + 1) (n + 1 + 1) = 0 := by
  have hd : (deRhamSheafZComplexN φ).d (n + 1) (n + 1 + 1) = dSheafZ φ (n + 1) :=
    deRhamSheafZComplexN_d φ (n + 1)
  rw [hd]
  exact spliceWedge_comp_d φ n

/-- ⭐ Drift-guard: level 1 of the landing tower is the shipped
`CyclePairing.pairedTargetWedge`. -/
theorem spliceWedge_one : spliceWedge φ 1 = pairedTargetWedge φ := rfl

/-- **The landing chain map at level `n`**: the single complex of the moved
level-`n` carrier in degree `n+1`, into the brutal truncation `σ≥(n+1)` of
the de Rham complex of ℤ-module sheaves — the `chernOneF` factoring pattern
at every degree (`F^{n+1}`-membership by construction downstream). -/
def spliceSingle (n : ℕ) :
    (single (Sheaf (Scheme.AffineZariskiSite.grothendieckTopology X)
        (ModuleCat.{0} ℤ)) (ComplexShape.up ℤ) ((n + 1 : ℕ) : ℤ)).obj
        (spliceCarrierAffine (X := X) n) ⟶
      brutalTruncGE (reindexZ (deRhamSheafZComplexN φ)) ((n + 1 : ℕ) : ℤ) :=
  singleToBrutalTruncGEDeg (K := deRhamSheafZComplexN φ) (n + 1)
    (spliceWedge φ n) (spliceWedge_comp_complex_d φ n)

/-- Drift-guard: level 1 of the landing chain map is the shipped
`CyclePairing.pairedSingleTwo`. -/
theorem spliceSingle_one : spliceSingle φ 1 = pairedSingleTwo φ := by
  show singleToBrutalTruncGEDeg (K := deRhamSheafZComplexN φ) 2
      (spliceWedge φ 1) (spliceWedge_comp_complex_d φ 1) = pairedSingleTwo φ
  rw [singleToBrutalTruncGEDeg_congr 2 (spliceWedge_one φ)
    (spliceWedge_comp_complex_d φ 1)]
  exact singleToBrutalTruncGEDeg_two_receipt _ _

/-- The truncated landing at level `n`, as one additive map from the
iterate's home `Ext` group: move to the affine site
(`Functor.mapExtAddHom` along the dense-subsite restriction), then push by
the degree-`(n+1)` bridge into the hypercohomology of the truncation
`σ≥(n+1)`. -/
def spliceLandTrunc (n : ℕ) :
    Abelian.Ext (pairAnchor X) (spliceCarrier X n) (n + 1) →+
      affineZHyperH X (pairAnchorAffine X)
        (brutalTruncGE (reindexZ (deRhamSheafZComplexN φ)) ((n + 1 : ℕ) : ℤ))
        (2 * ((n + 1 : ℕ) : ℤ)) :=
  letI := HasDerivedCategory.standard
    (Sheaf (Scheme.AffineZariskiSite.grothendieckTopology X) (ModuleCat.{0} ℤ))
  AddMonoidHom.comp
    (chernShapeN (n + 1) (pairAnchorAffine X) (spliceCarrierAffine (X := X) n)
      (brutalTruncGE (reindexZ (deRhamSheafZComplexN φ)) ((n + 1 : ℕ) : ℤ))
      (spliceSingle φ n))
    ((toAffineSite X).mapExtAddHom (pairAnchor X) (spliceCarrier X n) (n + 1))

/-- The landed class in the full degree-`2(n+1)` hypercohomology (the
truncated landing followed by the inclusion of the truncation). -/
def spliceLandFull (n : ℕ) :
    Abelian.Ext (pairAnchor X) (spliceCarrier X n) (n + 1) →+
      affineZHyperH X (pairAnchorAffine X) (reindexZ (deRhamSheafZComplexN φ))
        (2 * ((n + 1 : ℕ) : ℤ)) :=
  letI := HasDerivedCategory.standard
    (Sheaf (Scheme.AffineZariskiSite.grothendieckTopology X) (ModuleCat.{0} ℤ))
  AddMonoidHom.comp
    (affineZHyperHMap X (pairAnchorAffine X)
      (ιBrutalTruncGE (reindexZ (deRhamSheafZComplexN φ)) ((n + 1 : ℕ) : ℤ))
      (2 * ((n + 1 : ℕ) : ℤ)))
    (spliceLandTrunc φ n)

theorem spliceLandFull_apply (n : ℕ)
    (e : Abelian.Ext (pairAnchor X) (spliceCarrier X n) (n + 1)) :
    spliceLandFull φ n e =
      affineZHyperHMap X (pairAnchorAffine X)
        (ιBrutalTruncGE (reindexZ (deRhamSheafZComplexN φ)) ((n + 1 : ℕ) : ℤ))
        (2 * ((n + 1 : ℕ) : ℤ)) (spliceLandTrunc φ n e) :=
  rfl

/-- **`F^{n+1}`-membership by construction**: every landed class lies in the
`(n+1)`-st step of the naive (brutal-truncation) filtration of the
degree-`2(n+1)` hypercohomology — the witness is the truncated landing
itself, exactly the `chernOneF` factoring pattern at every degree. -/
theorem spliceLandFull_mem (n : ℕ)
    (e : Abelian.Ext (pairAnchor X) (spliceCarrier X n) (n + 1)) :
    spliceLandFull φ n e ∈
      affineZHodgeFiltration X (pairAnchorAffine X)
        (reindexZ (deRhamSheafZComplexN φ)) ((n + 1 : ℕ) : ℤ)
        (2 * ((n + 1 : ℕ) : ℤ)) :=
  AddMonoidHom.mem_range.mpr ⟨spliceLandTrunc φ n e, rfl⟩

/-- **The landing, with the filtration step as codomain**: one additive map
from the iterate's home `Ext` group into `F^{n+1}` of the degree-`2(n+1)`
hypercohomology of the de Rham complex of ℤ-module sheaves.

Calibrations: the filtration is the *naive* (brutal-truncation) filtration;
the landing is one exhibited recursive choice with **no canonicity
claimed**; this is **not** the cup product, **not** any classical
intersection pairing, and **not** a cycle class map on the Chow group; no
comparison with any other cohomology theory is stated or implied.  Nothing
here makes the Hodge conjecture statable. -/
def spliceLand (n : ℕ) :
    Abelian.Ext (pairAnchor X) (spliceCarrier X n) (n + 1) →+
      ↥(affineZHodgeFiltration X (pairAnchorAffine X)
        (reindexZ (deRhamSheafZComplexN φ)) ((n + 1 : ℕ) : ℤ)
        (2 * ((n + 1 : ℕ) : ℤ))) :=
  AddMonoidHom.codRestrict (spliceLandFull φ n) _ (spliceLandFull_mem φ n)

theorem spliceLand_coe (n : ℕ)
    (e : Abelian.Ext (pairAnchor X) (spliceCarrier X n) (n + 1)) :
    (spliceLand φ n e : affineZHyperH X (pairAnchorAffine X)
        (reindexZ (deRhamSheafZComplexN φ)) (2 * ((n + 1 : ℕ) : ℤ))) =
      spliceLandFull φ n e :=
  rfl

variable [IsIntegral X]

/-- **The landed n-fold iterated splice** (rungs D1 + D2 assembled): the
iterated class of an `(n+1)`-tuple of divisor data, landed in `F^{n+1}` of
the degree-`2(n+1)` de Rham hypercohomology.  Every ceiling of the module
docstring applies verbatim; nothing here makes the Hodge conjecture
statable. -/
def spliceNInto (n : ℕ) (xs : Fin (n + 1) → (pairAnchor X ⟶ divisorsMod X)) :
    ↥(affineZHodgeFiltration X (pairAnchorAffine X)
        (reindexZ (deRhamSheafZComplexN φ)) ((n + 1 : ℕ) : ℤ)
        (2 * ((n + 1 : ℕ) : ℤ))) :=
  spliceLand φ n (spliceN X n xs)

theorem spliceNInto_coe (n : ℕ)
    (xs : Fin (n + 1) → (pairAnchor X ⟶ divisorsMod X)) :
    (spliceNInto φ n xs : affineZHyperH X (pairAnchorAffine X)
        (reindexZ (deRhamSheafZComplexN φ)) (2 * ((n + 1 : ℕ) : ℤ))) =
      spliceLandFull φ n (spliceN X n xs) :=
  rfl

/-- **`F^{n+1}`-membership of the landed iterate, by construction** — a
definitional receipt (the witness is the truncated landing); it does **not**
assert that any landed class is nonzero. -/
theorem spliceNInto_mem (n : ℕ)
    (xs : Fin (n + 1) → (pairAnchor X ⟶ divisorsMod X)) :
    (spliceNInto φ n xs : affineZHyperH X (pairAnchorAffine X)
        (reindexZ (deRhamSheafZComplexN φ)) (2 * ((n + 1 : ℕ) : ℤ))) ∈
      affineZHodgeFiltration X (pairAnchorAffine X)
        (reindexZ (deRhamSheafZComplexN φ)) ((n + 1 : ℕ) : ℤ)
        (2 * ((n + 1 : ℕ) : ℤ)) :=
  (spliceNInto φ n xs).2

/-- Additivity of the landed iterate in the final slot. -/
theorem spliceNInto_snoc_add (n : ℕ)
    (xs : Fin (n + 1) → (pairAnchor X ⟶ divisorsMod X))
    (x x' : pairAnchor X ⟶ divisorsMod X) :
    spliceNInto φ (n + 1) (Fin.snoc xs (x + x')) =
      spliceNInto φ (n + 1) (Fin.snoc xs x) +
        spliceNInto φ (n + 1) (Fin.snoc xs x') := by
  unfold spliceNInto
  rw [spliceN_snoc_add, map_add]

/-- **Principal vanishing of the landing in every slot** (factoring form). -/
theorem spliceNInto_eq_zero_of_slot_factors (n : ℕ)
    (xs : Fin (n + 1) → (pairAnchor X ⟶ divisorsMod X)) (k : Fin (n + 1))
    (y : pairAnchor X ⟶ (cartierSCMod X).X₂)
    (hk : xs k = y ≫ (cartierSCMod X).g) :
    spliceNInto φ n xs = 0 := by
  unfold spliceNInto
  rw [spliceN_eq_zero_of_slot_factors X n xs k y hk, map_zero]

/-- **Principal vanishing of the landing in every slot at genuine rational
functions**: a tuple any one of whose data is the divisor datum of the
divisor of a rational function lands at zero. -/
theorem spliceNInto_eq_zero_of_slot_divOf (n : ℕ)
    (xs : Fin (n + 1) → (pairAnchor X ⟶ divisorsMod X)) (k : Fin (n + 1))
    (f : Additive (X.functionField)ˣ)
    (hk : xs k = pairData X (divOf X f)) :
    spliceNInto φ n xs = 0 := by
  unfold spliceNInto
  rw [spliceN_eq_zero_of_slot_divOf X n xs k f hk, map_zero]

end Landing

/-! ## 6. Golden-path drift-guards on the projective line (rung D5)

The `n = 1` instance of the landed iterate, evaluated at the point-divisor
datum of `HodgePilot.ProjectiveLine` in both slots, recovers the shipped
golden-path class `dinfPairedInto`.  No nonvanishing of any class is claimed
(for all this section proves, every class here could be zero). -/

section GoldenPath

open HodgePilot.ProjectiveLine

/-- The seed at the golden-path divisor datum is the shipped second-slot
input of `dinfPairedInto`. -/
theorem spliceOne_dinfPairData : spliceOne p1 dinfPairData = dinfSecondSlot := by
  show spliceOne p1 (pairData p1 dinf) = dinfSecondSlot
  rw [spliceOne_pairData]
  rfl

/-- The 2-fold iterate at `(dinf, dinf)` is the shipped
`pairedDivClass p1 dinf dinf` (two copies of the same point-divisor datum —
the two-point self-pairing plan of the golden path). -/
theorem spliceTwo_dinf_eq_dinfPairedDivClass :
    spliceN p1 1 (fun _ => dinfPairData) = dinfPairedDivClass := by
  rw [spliceTwo_eq_pairedClass]
  show pairedClass p1 dinfPairData (spliceOne p1 dinfPairData) = _
  rw [spliceOne_dinfPairData]
  rfl

/-- ⭐ **Golden-path drift-guard** (rung D5): the landed 2-fold iterate at
`(dinf, dinf)` IS the shipped golden-path class
`ProjectiveLine.dinfPairedInto`.  A drift-guard identification of two
shipped constructions; it does **not** assert that the class is nonzero. -/
theorem spliceNInto_one_dinf :
    spliceNInto (cRingHom structMor) 1 (fun _ => dinfPairData) = dinfPairedInto := by
  letI := HasDerivedCategory.standard
    (Sheaf (Scheme.AffineZariskiSite.grothendieckTopology p1) (ModuleCat.{0} ℤ))
  apply Subtype.ext
  rw [spliceNInto_coe]
  have hE : spliceN p1 1 (fun _ => dinfPairData) =
      pairedClass p1 dinfPairData dinfSecondSlot :=
    spliceTwo_dinf_eq_dinfPairedDivClass
  rw [hE]
  show affineZHyperHMap p1 (pairAnchorAffine p1)
      (ιBrutalTruncGE (reindexZ (deRhamSheafZComplexN (cRingHom structMor))) 2) 4
      (chernShapeN 2 (pairAnchorAffine p1) (spliceCarrierAffine (X := p1) 1)
        (brutalTruncGE (reindexZ (deRhamSheafZComplexN (cRingHom structMor))) 2)
        (spliceSingle (cRingHom structMor) 1)
        ((toAffineSite p1).mapExtAddHom (pairAnchor p1) (spliceCarrier p1 1) 2
          (pairedClass p1 dinfPairData dinfSecondSlot))) =
    (dinfPairedInto : affineZHyperH p1 (pairAnchorAffine p1)
      (reindexZ (deRhamSheafZComplexN (cRingHom structMor))) 4)
  rw [spliceSingle_one, chernShapeN_two_receipt]
  rfl

end GoldenPath

/-! ## 7. The two named documentation `Prop`s (rung D4; stated, never proved,
never consumed; re-scoped 2026-07-14, outside review #5)

These name the two gaps between this module's assignment and the 3.0
statement's cycle-class parameter `cyc : Scheme.ChowGroup X p →+ bettiQ T (2p)`
(`HodgePilot.HodgePredicate`): the domain gap (tuples of divisor data vs the
Chow group — named at cellular scope ONLY, where divisor generation is
classically true; the earlier general-`X` reading was deleted) and the
codomain gap (algebraic de Rham vs sheaf-Betti).  Neither is proved, assumed,
or consumed anywhere in this development. -/

section NamedProps

variable (X : Scheme.{0}) [IsIntegral X]

/-- **Named documentation `Prop` — cellular-scope divisor presentation +
descent (stated, never proved, never consumed; renamed and re-scoped
2026-07-14, outside review #5)**: the codimension-`(n+1)` Chow group admits
a surjective additive presentation by (the free abelian group on)
`(n+1)`-tuples of Cartier divisor data, through which this module's landed
assignment factors.

**Scope — the name is load-bearing.**  This `Prop` is stated and named for
the class of varieties where divisor generation is classically TRUE:
projective spaces and, more generally, varieties with a cellular
decomposition, where the Chow groups are generated by the closures of the
cells and the cycle map is classically an isomorphism (Fulton,
*Intersection Theory*, 2nd ed., Ex. 1.9.1 and Ex. 19.1.11; Grothendieck,
"La théorie des classes de Chern", Bull. SMF 86 (1958)).  For a GENERAL
`X` the corresponding statement is expected to be FALSE as stated — the
classical construction of cycle classes proceeds by dévissage, NOT by
global divisor presentations — and the earlier general-`X` reading of this
`Prop` (named `DivisorPresentation`) has been DELETED rather than kept: a
suspected-false-in-general statement must not sit on the books under a
scope-neutral name.  The Lean statement still takes its scheme as a
per-`X` parameter (house discipline: no quantification over all `X` is
asserted; no cellularity predicate exists at this pin) — the cellular
scope is carried by the name and this docstring, and instantiating this
`Prop` outside the cellular class is out of scope and unsupported.

**The four legitimate routes to a general-`X` cycle-class domain
(citation-only; none is formalized here, none is claimed):**
(1) the *cellular-restricted theorem* — prove the presentation exactly on
the cellular class, where it is classical (Fulton Ex. 1.9.1, Ex. 19.1.11);
(2) *dévissage / K-theory* — present cycles through `K₀` and the
coniveau/dévissage filtration (SGA 6; Fulton, Ch. 15 and Ch. 18);
(3) *Gysin/purity* — per-subvariety classes via cohomology with supports
and purity, with no global divisor-tuple presentation (SGA 4½ [Cycle];
Fulton, Ch. 19, §19.1);
(4) the *arbitrary-subvariety presentation* — present the Chow group by
the free abelian group on all codimension-`p` subvarieties (Fulton, §1.3)
and assign classes subvariety-by-subvariety (fundamental classes; Fulton,
Ch. 19), rather than by divisor tuples.

The surjectivity clause is the divisor-generation content; the factoring
clause is descent of the assignment through rational equivalence
(requirement R-1 at the Chow domain; Fulton §11.4 and Roberts, "Chow's
moving lemma", remain the citations for the moving-lemma-shaped
refinements on the cellular class).  Classical calibration, stated with
care: on ℙⁿ-like objects the even cohomology and the Chow groups are
classically generated by intersections of divisor classes — the word
"intersections" is used here only inside this classical citation, and
**no intersection product is constructed or claimed in this
development**.  Nothing in this development proves, assumes, or consumes
this statement; nothing here makes the Hodge conjecture statable. -/
def DivisorPresentationCellular [AlgebraicGeometry.IsNoetherian X] {R : Type} [CommRing R]
    (φ : R →+* Γ(X, ⊤)) (n : ℕ) : Prop :=
  ∃ (P : FreeAbelianGroup (Fin (n + 1) → CDiv X) →+
      Scheme.ChowGroup X ((n + 1 : ℕ) : ℕ∞))
    (L : Scheme.ChowGroup X ((n + 1 : ℕ) : ℕ∞) →+
      affineZHyperH X (pairAnchorAffine X) (reindexZ (deRhamSheafZComplexN φ))
        (2 * ((n + 1 : ℕ) : ℤ))),
    Function.Surjective P ∧
    ∀ ds : Fin (n + 1) → CDiv X,
      L (P (FreeAbelianGroup.of ds)) =
        spliceLandFull φ n (spliceN X n (fun i => pairData X (ds i)))

/-- **Named documentation `Prop` — Betti transport of the de Rham companion
(stated, never proved, never consumed)**: relative to a *hypothesized*
comparison input `j` from the degree-`2(n+1)` de Rham hypercohomology to
complex-coefficient sheaf-Betti cohomology (an input in the sense of
`HodgePilot.HodgePredicate` — its existence is nowhere asserted, and `j` is
a plain additive map with no isomorphism or comparison-theorem hypothesis),
every landed class of this module has a rational Betti companion.  This is
the P2-shaped codomain gap between this module's de Rham-side assignment and
the Betti-valued cycle-class parameter of the 3.0 statement; classically its
content is the rationality of the (2πi-normalized) periods of cycle classes
(Deligne, *Théorie de Hodge II*, Publ. Math. IHÉS 40 (1971); Voisin, *Hodge
Theory and Complex Algebraic Geometry I*, §11.1).  Nothing in this
development proves, assumes, or consumes this statement; nothing here makes
the Hodge conjecture statable. -/
def CycBettiTransport {R : Type} [CommRing R] (φ : R →+* Γ(X, ⊤))
    (T : TopCat.{0}) (n : ℕ)
    (j : affineZHyperH X (pairAnchorAffine X) (reindexZ (deRhamSheafZComplexN φ))
        (2 * ((n + 1 : ℕ) : ℤ)) →+ Betti.bettiC T (2 * (n + 1))) : Prop :=
  ∀ xs : Fin (n + 1) → (pairAnchor X ⟶ divisorsMod X),
    ∃ b : Betti.bettiQ T (2 * (n + 1)),
      Betti.toComplexCoeffs T (2 * (n + 1)) b =
        j (spliceLandFull φ n (spliceN X n xs))

end NamedProps

end CycSpliceIterate

end HodgePilot

end
