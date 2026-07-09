import HodgePilot.DLog
import HodgePilot.DeRhamSheaf

/-! # A first Chern class map: `c₁ : H^1(X, O_X^*) →+ ℍ^2_dR(X)`, landing in `F^1`

This module is the assembly stage (stage 2) of the p = 1 first-Chern-class
campaign.  It composes the presheaf-level dlog chain map of `HodgePilot.DLog`
with the de Rham sheaves and hypercohomology of `HodgePilot.DeRhamSheaf`, for a
scheme `X` with a base ring hom `φ : R →+* Γ(X, ⊤)`:

* `dlogSheaf φ : unitsAffine X ⟶ deRhamSheafAb φ 1` — dlog as a morphism of
  **abelian sheaves** on the small affine Zariski site (source: the units sheaf
  `O_X^*` of `HodgePilot.DLog`; target: the degree-1 de Rham sheaf of
  `HodgePilot.DeRhamSheaf` — a genuine sheaf, no sheafification), with
  underlying presheaf morphism `DLog.dlogSite` and componentwise value
  `DLog.dlogHom` (`dlogSheaf_app`);
* `dlogSheaf_comp_d` — sheaf-level closedness `dlog ≫ d = 0`;
* `chernOneSingle φ` — the dlog **chain map of sheaves**, from the single
  complex of the units sheaf in degree 1 into the brutal truncation
  `σ≥1 Ω^•` of the de Rham complex of sheaves; `chernOneSingleFull φ` is the
  composite into the untruncated complex and `chernOneSingle_ι` the factoring
  through `σ≥1` (this factoring is what makes `F^1`-membership definitional);
* `chernOne φ : unitsAffineH X 1 →+ hyperHdR φ 2` — **a first Chern class
  map** `c₁ : H^1(X, O_X^*) →+ ℍ^2_dR(X)` via dlog: the instantiation of the
  generic degree-1 bridge `DLog.chernShape` at the constant sheaf, followed by
  the inclusion of the truncation; `chernOneFull φ` is the direct instantiation
  along the chain map into the *untruncated* complex, and `chernOne_eq_full`
  proves the two agree (via `chernShape_comp_hyperHMap`, the generic
  compatibility of `chernShape` with postcomposition by a chain map);
* `chernOne_mem_hodgeFiltrationDR` / `range_chernOne_le` — the image lies in
  `F^1 ℍ^2_dR(X)` **by construction**: `c₁` factors through the brutal
  truncation, whose image *is* the naive filtration step `hodgeFiltrationDR`;
* `chernOneF φ : unitsAffineH X 1 →+ hodgeFiltrationDR φ 1 2` — the same map
  packaged with the filtration step as codomain,
  `c₁ : H^1(X, O_X^*) →+ F^1 ℍ^2_dR(X)`;
* `chernOneC` / `chernOneCF` — the specialization to a scheme over `Spec ℂ`.

## Claim discipline

The constructed object entitles exactly: "a first Chern class map
`c₁ : H^1(X, O_X^*) →+ ℍ^2_dR(X)` via dlog, landing in `F^1` of the naive
(brutal-truncation) filtration by construction".  Calibrations, each of them
load-bearing:

* the source is the sheaf cohomology `H^1` of the units sheaf **on the small
  affine Zariski site** (`DLog.unitsAffineH`); its identification with the
  `H^1` on the small Zariski site along the dense-subsite equivalence is *not*
  provided (compare `DeRhamSheaf.HyperHdRSpaceAgreement`);
* `H^1(X, O_X^*)` is *classically* the Picard group; **no Picard group is
  constructed and no such identification is claimed** (the pinned Mathlib has
  no scheme-level `Pic`, no tensor product of sheaves of modules, no
  Čech–derived comparison); no line bundles appear anywhere;
* the target filtration is the **naive** (brutal-truncation) filtration of
  `HodgePilot.Hyper`/`HodgePilot.DeRhamSheaf`; no degeneration, no Hodge
  decomposition, and no comparison theorem with any other cohomology theory is
  formalized, claimed, or implied;
* this is **not** a cycle class map on a Chow group: no `CH^1`, no divisors,
  no rational equivalence appear in this module (a Cartier-divisor source is a
  separate, later stage of the campaign and is not constructed here); nothing
  here makes the Hodge conjecture statable.

## Credits

The ring-level dlog, the units sheaf, the generic single-to-truncation
constructors and the generic `chernShape` bridge are `HodgePilot/DLog.lean`;
the de Rham sheaf (sheaf condition, no sheafification), the hypercohomology
`ℍ^n_dR` and its naive filtration are `HodgePilot/DeRhamSheaf.lean` on
`HodgePilot/Hyper.lean`; the site is Andrew Yang's small affine Zariski site;
`Ext`, derived categories, and `Sheaf.H` are Joël Riou's Mathlib
infrastructure.  The dlog construction of `c₁` is classical.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace HodgePilot

namespace CycleClassOne

open DLog DeRhamSheaf DeRhamPresheaf Hyper HomologicalComplex

set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 1000000

universe w' w v u

/-! ## Generic: `chernShape` is compatible with postcomposition

A supplement to the generic degree-1 bridge of `HodgePilot.DLog`: composing the
chain map with a further chain map `v` corresponds to `hyperHMap v` on the
values.  Applied below with `v` the inclusion of the brutal truncation, it
identifies the truncated and untruncated instantiations of `c₁`. -/

section ChernShapeComp

variable {A : Type u} [Category.{v} A] [Abelian A] [HasDerivedCategory.{w} A]
  [HasExt.{w'} A]

/-- Compatibility of the degree-1 bridge `DLog.chernShape` with postcomposition
by a chain map. -/
theorem chernShape_comp_hyperHMap (Z M : A) {L L' : CochainComplex A ℤ}
    (u : (CochainComplex.singleFunctor A 1).obj M ⟶ L) (v : L ⟶ L')
    (x : Abelian.Ext Z M 1) :
    chernShape Z M L' (u ≫ v) x = hyperHMap Z v 2 (chernShape Z M L u x) := by
  rw [chernShape_apply, chernShape_apply, hyperHMap_comp,
    hyperHMap_apply M v 1, hyperHMap_apply Z v 2]
  rw [← ShiftedHom.comp_mk₀ (hyperHMap M u 1 (singleShiftedHom M)) 0 rfl
    (DerivedCategory.Q.map v)]
  rw [← ShiftedHom.comp_mk₀
    (x.hom.comp (hyperHMap M u 1 (singleShiftedHom M)) (by lia)) 0 rfl
    (DerivedCategory.Q.map v)]
  exact (ShiftedHom.comp_assoc x.hom (hyperHMap M u 1 (singleShiftedHom M))
    (ShiftedHom.mk₀ 0 rfl (DerivedCategory.Q.map v)) (by lia) (by lia) (by lia)).symm

end ChernShapeComp

variable {R : Type v} [CommRing R] {X : Scheme.{u}} (φ : R →+* Γ(X, ⊤))

/-! ## The dlog morphism of sheaves -/

/-- **The dlog morphism of abelian sheaves** on the small affine Zariski site:
from the units sheaf `O_X^*` (`DLog.unitsAffine`) to the degree-1 de Rham sheaf
(`DeRhamSheaf.deRhamSheafAb`).  The underlying presheaf morphism is
`DLog.dlogSite`; the sheaf condition of the target is
`DeRhamSheaf.isSheaf_presheafSiteAb`. -/
def dlogSheaf : unitsAffine X ⟶ deRhamSheafAb φ 1 :=
  ⟨dlogSite φ⟩

@[simp] theorem dlogSheaf_hom : (dlogSheaf φ).hom = dlogSite φ := rfl

/-- Componentwise, the sheaf-level dlog is the ring-level `dlogHom` of
`HodgePilot.DLog` at the sections over each affine open. -/
theorem dlogSheaf_app (U : (X.AffineZariskiSite)ᵒᵖ) :
    (dlogSheaf φ).hom.app U =
      AddCommGrpCat.ofHom (dlogHom R (Sec φ U.unop.toOpens)) :=
  rfl

/-- **Sheaf-level closedness of dlog**: composing with the differential of the
de Rham complex of sheaves gives zero. -/
theorem dlogSheaf_comp_d : dlogSheaf φ ≫ (deRhamSheafComplexN φ).d 1 2 = 0 := by
  have hd : (deRhamSheafComplexN φ).d 1 2 = dSheafAb φ 1 := deRhamSheafComplexN_d φ 1
  rw [hd]
  apply Sheaf.hom_ext
  show dlogSite φ ≫
      Functor.whiskerRight (dSite φ 1) (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u}) =
    (0 : (unitsAffine X).obj ⟶
      presheafSite φ 2 ⋙ forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u})
  have h2 : (drComplexAbSite φ).d 1 2 =
      Functor.whiskerLeft (Scheme.AffineZariskiSite.toOpensFunctor X).op (dAbOpens φ 1) :=
    drComplexAbSite_d φ 1
  have h3 : Functor.whiskerRight (dSite φ 1) (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u}) =
      (drComplexAbSite φ).d 1 2 := by
    rw [h2]
    rfl
  rw [h3]
  exact dlogSite_comp_d φ

/-! ## The dlog chain map of sheaves, into the brutal truncation -/

/-- **The dlog chain map of sheaves** into the brutally truncated (σ≥1)
de Rham complex of abelian sheaves on the small affine Zariski site.  This is
the sheaf-level instantiation of the generic constructor
`DLog.singleToBrutalTruncGE`. -/
def chernOneSingle :
    (single (Sheaf (Scheme.AffineZariskiSite.grothendieckTopology X) AddCommGrpCat.{u})
        (ComplexShape.up ℤ) 1).obj (unitsAffine X) ⟶
      brutalTruncGE (deRhamSheafComplex φ) 1 :=
  singleToBrutalTruncGE (K := deRhamSheafComplexN φ) (dlogSheaf φ) (dlogSheaf_comp_d φ)

/-- The dlog chain map of sheaves into the full (untruncated) de Rham complex
of sheaves. -/
def chernOneSingleFull :
    (single (Sheaf (Scheme.AffineZariskiSite.grothendieckTopology X) AddCommGrpCat.{u})
        (ComplexShape.up ℤ) 1).obj (unitsAffine X) ⟶
      deRhamSheafComplex φ :=
  singleToReindexZ (K := deRhamSheafComplexN φ) (dlogSheaf φ) (dlogSheaf_comp_d φ)

/-- The factoring of the sheaf-level dlog chain map through the brutal
truncation `σ≥1` — the source of the definitional `F^1`-membership of `c₁`. -/
theorem chernOneSingle_ι :
    chernOneSingle φ ≫ ιBrutalTruncGE (deRhamSheafComplex φ) 1 =
      chernOneSingleFull φ :=
  singleToBrutalTruncGE_ι _ _

/-! ## The first Chern class map -/

/-- The `c₁`-map into the hypercohomology of the truncation `σ≥1 Ω^•`: the
instantiation of the generic degree-1 bridge `DLog.chernShape` at the constant
sheaf (so the source *is* Mathlib's sheaf cohomology `Sheaf.H`, definitionally)
along the sheaf-level dlog chain map. -/
def chernOneTrunc :
    unitsAffineH X 1 →+
      sheafHyperH (Scheme.AffineZariskiSite.grothendieckTopology X)
        (zConstSheaf _) (brutalTruncGE (deRhamSheafComplex φ) 1) 2 :=
  letI := HasDerivedCategory.standard
    (Sheaf (Scheme.AffineZariskiSite.grothendieckTopology X) AddCommGrpCat.{u})
  chernShape (zConstSheaf _) (unitsAffine X)
    (brutalTruncGE (deRhamSheafComplex φ) 1) (chernOneSingle φ)

/-- **A first Chern class map** `c₁ : H^1(X, O_X^*) →+ ℍ^2_dR(X)` via dlog:
from the sheaf cohomology of the units sheaf on the small affine Zariski site
to the algebraic de Rham hypercohomology of the scheme, factoring through the
brutal truncation `σ≥1 Ω^•` by construction.

`H^1(X, O_X^*)` is *classically* the Picard group; no Picard group is
constructed and no such identification is claimed.  This is not a cycle class
map on a Chow group; no comparison theorem is claimed. -/
def chernOne : unitsAffineH X 1 →+ hyperHdR φ 2 :=
  (sheafHyperHMap (Scheme.AffineZariskiSite.grothendieckTopology X) (zConstSheaf _)
    (ιBrutalTruncGE (deRhamSheafComplex φ) 1) 2).comp (chernOneTrunc φ)

theorem chernOne_apply (x : unitsAffineH X 1) :
    chernOne φ x =
      sheafHyperHMap (Scheme.AffineZariskiSite.grothendieckTopology X) (zConstSheaf _)
        (ιBrutalTruncGE (deRhamSheafComplex φ) 1) 2 (chernOneTrunc φ x) :=
  rfl

/-- The direct instantiation of the degree-1 bridge along the dlog chain map
into the full (untruncated) de Rham complex of sheaves. -/
def chernOneFull : unitsAffineH X 1 →+ hyperHdR φ 2 :=
  letI := HasDerivedCategory.standard
    (Sheaf (Scheme.AffineZariskiSite.grothendieckTopology X) AddCommGrpCat.{u})
  chernShape (zConstSheaf _) (unitsAffine X) (deRhamSheafComplex φ)
    (chernOneSingleFull φ)

/-- The first Chern class map through the truncation agrees with the direct
dlog map into the full de Rham complex: the truncation route (which is what
makes `F^1`-membership definitional) does not change the map. -/
theorem chernOne_eq_full (x : unitsAffineH X 1) :
    chernOne φ x = chernOneFull φ x := by
  letI := HasDerivedCategory.standard
    (Sheaf (Scheme.AffineZariskiSite.grothendieckTopology X) AddCommGrpCat.{u})
  rw [chernOne_apply]
  show hyperHMap (zConstSheaf _) (ιBrutalTruncGE (deRhamSheafComplex φ) 1) 2
      (chernOneTrunc φ x) = chernOneFull φ x
  rw [show chernOneFull φ x = chernShape (zConstSheaf _) (unitsAffine X)
      (deRhamSheafComplex φ) (chernOneSingleFull φ) x from rfl,
    ← chernOneSingle_ι φ]
  exact (chernShape_comp_hyperHMap _ _ _ _ x).symm

/-- **`c₁` lands in `F^1` by construction**: every value of the first Chern
class map lies in the first step of the naive (brutal-truncation) filtration
of `ℍ^2_dR(X)`. -/
theorem chernOne_mem_hodgeFiltrationDR (x : unitsAffineH X 1) :
    chernOne φ x ∈ hodgeFiltrationDR φ 1 2 :=
  (mem_hodgeFiltrationDR_iff φ 1 2 (chernOne φ x)).mpr ⟨chernOneTrunc φ x, rfl⟩

/-- The range form of the `F^1`-membership: `range c₁ ≤ F^1 ℍ^2_dR(X)`. -/
theorem range_chernOne_le : (chernOne φ).range ≤ hodgeFiltrationDR φ 1 2 := by
  rintro x hx
  obtain ⟨y, rfl⟩ := AddMonoidHom.mem_range.mp hx
  exact chernOne_mem_hodgeFiltrationDR φ y

/-- **The first Chern class map with values in the filtration step**:
`c₁ : H^1(X, O_X^*) →+ F^1 ℍ^2_dR(X)` (the codomain restriction of `chernOne`
along `chernOne_mem_hodgeFiltrationDR`). -/
def chernOneF : unitsAffineH X 1 →+ hodgeFiltrationDR φ 1 2 :=
  (chernOne φ).codRestrict (hodgeFiltrationDR φ 1 2) (chernOne_mem_hodgeFiltrationDR φ)

@[simp] theorem chernOneF_coe (x : unitsAffineH X 1) :
    (chernOneF φ x : hyperHdR φ 2) = chernOne φ x :=
  rfl

/-! ## Complex coefficients -/

section ComplexCoeffs

/-- The first Chern class map of a scheme over `Spec ℂ`:
`c₁ : H^1(Y, O_Y^*) →+ ℍ^2_dR(Y)` with the `ℂ`-algebra structure on sections
induced by the structure morphism. -/
noncomputable abbrev chernOneC {Y : Scheme.{0}} (g : Y ⟶ Spec (CommRingCat.of ℂ)) :
    unitsAffineH Y 1 →+ hyperHdRC g 2 :=
  chernOne (cRingHom g)

theorem chernOneC_mem_hodgeFiltrationDRC {Y : Scheme.{0}}
    (g : Y ⟶ Spec (CommRingCat.of ℂ)) (x : unitsAffineH Y 1) :
    chernOneC g x ∈ hodgeFiltrationDRC g 1 2 :=
  chernOne_mem_hodgeFiltrationDR (cRingHom g) x

/-- The first Chern class map of a scheme over `Spec ℂ`, with values in the
first step of the naive filtration: `c₁ : H^1(Y, O_Y^*) →+ F^1 ℍ^2_dR(Y)`. -/
noncomputable abbrev chernOneCF {Y : Scheme.{0}} (g : Y ⟶ Spec (CommRingCat.of ℂ)) :
    unitsAffineH Y 1 →+ hodgeFiltrationDRC g 1 2 :=
  chernOneF (cRingHom g)

end ComplexCoeffs

end CycleClassOne

end HodgePilot
