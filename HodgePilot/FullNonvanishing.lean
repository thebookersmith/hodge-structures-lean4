import HodgePilot.InterferenceProof

/-! # The projective line: `dinfCycleClass` is nonzero in the FULL degree-2
# de Rham hypercohomology carrier

Golden-path lift module (the Leg 4 that `HodgePilot.InterferenceProof`'s
docstring promised and its build did not reach).  Everything upstream is now
unconditional: the canonical `σ≥1`-level representative of wave 1's
`dinfCycleClass` is nonzero (`GradedEdgeProof.dinfCycleClassTrunc_ne_zero`),
its image under the inclusion of the truncation IS the underlying full-`ℍ²`
class (`ProjectiveLineDetection.dinfCycleClassTrunc_ι`, a receipt), and
`H¹(ℙ¹, 𝒪-carrier)` is trivial (`InterferenceProof.subsingleton_H_one_structO`).
This module closes the remaining gap — the truncated-to-full lift:

* **Part 0 (generic, any abelian category with a derived category).**  The
  first-node companion of `Hyper.hyperH_exact₂`: for a termwise short exact
  sequence `S` of cochain complexes, if `ℍ^{n-1}(Z, S.X₃)` is a subsingleton,
  the map `ℍ^n(Z, S.X₁) → ℍ^n(Z, S.X₂)` is injective
  (`hyperH_exact₁_zero` / `hyperHMap_injective_of_subsingleton`) — from the
  inverse rotation of the shifted distinguished triangle of Riou's
  `DerivedCategory.triangleOfSES` and pretriangulated coyoneda exactness.
* **Part 1 (the two-term truncation SES on `ℙ¹`).**  The minimal instance at
  this one complex (not a general theory): the brutal-truncation inclusion
  `σ≥1 Ω• ⟶ Ω•` has cokernel the single complex of the structure-sheaf
  carrier concentrated in degree 0, packaged as a termwise short exact
  sequence `truncSES` on the small affine Zariski site (degreewise: zero
  objects below degree 0, an isomorphism onto `𝒪` in degree 0, isomorphisms
  from the truncation in degrees `≥ 1`).
* **Part 2 (the wall, moved to the affine site).**  `H¹` of the affine-site
  structure-sheaf carrier is a subsingleton
  (`subsingleton_H_one_structO_affine`): `InterferenceProof`'s space-side
  triviality transported back across the dense-subsite equivalence
  (`CycCarrier.extTransportEquiv`, the `omegaSiteToSpace` pattern one degree
  down), then read as degree-1 hypercohomology of the quotient complex
  (`subsingleton_hyperH_structOSingle_one`).
* **Part 3 (THE THEOREM).**  The inclusion of the truncation is injective in
  degree 2 (`trunc_ι_injective`, kernel form `trunc_kernel_eq_zero`), so the
  unconditional truncated nonvanishing lifts along the representative
  receipt: **`dinfCycleClass` is nonzero in the full degree-2 de Rham
  hypercohomology carrier of the projective line**
  (`dinfCycleClass_coe_ne_zero`; subtype form `dinfCycleClass_ne_zero`;
  carrier nontriviality `nontrivial_hyperHdR_two`).  The negative control
  rides along: principal-divisor classes stay zero in the full carrier
  (`principal_cycleClass_coe_eq_zero`).

## Claim discipline (each clause load-bearing)

* The nonvanishing is exactly: the underlying class of wave 1's literal
  `ProjectiveLine.dinfCycleClass` (receipt `dinfCycleClass_receipt`) is
  nonzero in `DeRhamSheaf.hyperHdR (cRingHom structMor) 2` — **the degree-2
  hypercohomology carrier constructed by this development** (shifted homs
  out of the constant sheaf in the standard derived category of abelian
  sheaves on the small affine Zariski site of `p1`), with its naive
  (brutal-truncation) filtration.  **No identification of this carrier with
  `H²` of any other cohomology theory — classical, analytic, singular,
  Čech, or derived-functor-on-modules — is constructed, stated, implied, or
  approached.**  No comparison theorem is claimed anywhere.
* No degeneration statement, no `H^{p,q}`, no Hodge-theoretic content; the
  filtration remains the naive one.  No Serre vanishing in any generality:
  the vanishing input is exactly `InterferenceProof`'s statement on this one
  scheme and this one carrier.
* The generic Part 0 is exactness bookkeeping for the shipped
  hypercohomology of `HodgePilot.Hyper`; it computes nothing and identifies
  nothing beyond the stated injectivity.
* Nothing here makes the Hodge conjecture statable.

## Credits

`Ext`, `Sheaf.H`, the derived category, `triangleOfSES`, the triangle shift
and rotation calculus and the coyoneda exactness lemmas are Joël Riou's (and
the 2021 triangulated-categories cluster's) Mathlib work; the dense-subsite
equivalence is Andrew Yang's; the hypercohomology carrier, truncation and
reindexing devices are `HodgePilot.Hyper`/`HodgePilot.DeRhamSheaf`; the
`H¹(𝒪)`-triviality is `HodgePilot.InterferenceProof` (stage 2) on
`HodgePilot.AffineVanishing` (stage 1, after Brian Nugent's mathlib4
affine-vanishing architecture); the truncated nonvanishing is
`HodgePilot.GradedEdgeProof`; the representative receipt and the site-move
devices are `HodgePilot.ProjectiveLineDetection` and `HodgePilot.CycCarrier`;
the object and its divisor datum are `HodgePilot.ProjectiveLine`. -/

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 1000000

noncomputable section

namespace HodgePilot

namespace FullNonvanishing

open CategoryTheory CategoryTheory.Limits Opposite

/-! ## Part 0.  Generic: the first-node exactness of hypercohomology

For a termwise short exact sequence of cochain complexes, injectivity of
`ℍ^n` at the first node from the vanishing of `ℍ^{n-1}` at the third — the
companion, one node over, of `Hyper.hyperH_exact₂`. -/

section Generic

open HodgePilot.Hyper Pretriangulated

universe w v u

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]

omit [Abelian C] [HasDerivedCategory.{w} C] in
private theorem mono_of_isZero_src {X Y : C} (h : IsZero X) (f : X ⟶ Y) : Mono f :=
  ⟨fun a b _ => h.eq_of_tgt a b⟩

omit [Abelian C] [HasDerivedCategory.{w} C] in
private theorem epi_of_isZero_tgt {X Y : C} (h : IsZero Y) (f : X ⟶ Y) : Epi f :=
  ⟨fun a b _ => h.eq_of_src a b⟩

set_option backward.isDefEq.respectTransparency false in
/-- **Exactness of hypercohomology at the first node, vanishing form**: for a
termwise short exact sequence `S` of cochain complexes, a degree-`n` class of
`S.X₁` that dies in `S.X₂` is zero as soon as `ℍ^{n-1}(Z, S.X₃)` is a
subsingleton.  (Inverse rotation of the `n`-shifted distinguished triangle of
`DerivedCategory.triangleOfSES`, coyoneda exactness at the middle node, and
the shift-composition identification `⟦n⟧⟦-1⟧ ≅ ⟦n-1⟧`.) -/
theorem hyperH_exact₁_zero (Z : C) {S : ShortComplex (CochainComplex C ℤ)}
    (hS : S.ShortExact) {m n : ℤ} (hmn : m + 1 = n)
    (hsub : Subsingleton (hyperH Z S.X₃ m))
    (x : hyperH Z S.X₁ n) (hx : hyperHMap Z S.f n x = 0) : x = 0 := by
  haveI := hsub
  have hT := Triangle.shift_distinguished _
    (DerivedCategory.triangleOfSES_distinguished hS) n
  have hT' := inv_rot_of_distTriang _ hT
  obtain ⟨g, hg⟩ := Triangle.coyoneda_exact₂ _ hT' x (by
    show x ≫ (n.negOnePow •
      ((shiftFunctor (DerivedCategory C) n).map (DerivedCategory.Q.map S.f))) = 0
    have hx' : x ≫ (shiftFunctor (DerivedCategory C) n).map
        (DerivedCategory.Q.map S.f) = 0 := hx
    rw [Units.smul_def, Preadditive.comp_zsmul, hx', smul_zero])
  have e : (((DerivedCategory.singleFunctor C 0).obj Z) ⟶
      ((shiftFunctor (DerivedCategory C) n ⋙ shiftFunctor (DerivedCategory C) (-1)).obj
        (DerivedCategory.Q.obj S.X₃))) ≃ hyperH Z S.X₃ m :=
    Iso.homCongr (Iso.refl _)
      ((shiftFunctorAdd' (DerivedCategory C) n (-1) m (by omega)).symm.app
        (DerivedCategory.Q.obj S.X₃))
  have hgz : g = 0 := e.injective (Subsingleton.elim (e g) (e 0))
  rw [hg, hgz, Limits.zero_comp]

/-- **Injectivity of hypercohomology at the first node** — the map form of
`hyperH_exact₁_zero`: the induced map `ℍ^n(Z, S.X₁) →+ ℍ^n(Z, S.X₂)` is
injective when `ℍ^{n-1}(Z, S.X₃)` is a subsingleton. -/
theorem hyperHMap_injective_of_subsingleton (Z : C)
    {S : ShortComplex (CochainComplex C ℤ)} (hS : S.ShortExact) {m n : ℤ}
    (hmn : m + 1 = n) (hsub : Subsingleton (hyperH Z S.X₃ m)) :
    Function.Injective ⇑(hyperHMap Z S.f n) :=
  (injective_iff_map_eq_zero _).mpr fun x hx => hyperH_exact₁_zero Z hS hmn hsub x hx

end Generic

/-! ## Part 1.  The two-term truncation short exact sequence on `ℙ¹` -/

section P1

open AlgebraicGeometry TopologicalSpace
open HodgePilot.Hyper HodgePilot.DeRhamSheaf HodgePilot.DeRhamPresheaf
open HodgePilot.CycleClassOne HodgePilot.CartierClass
open HodgePilot.ProjectiveLine HodgePilot.ProjectiveLineUnits
open HodgePilot.ProjectiveLineGraded HodgePilot.ProjectiveLineDetection

attribute [local instance] MvPolynomial.gradedAlgebra

set_option backward.isDefEq.respectTransparency false in
/-- The degree-0 term of the (reindexed) de Rham complex of `ℙ¹` is the
structure-sheaf carrier — the reindexing identification, retyped once at the
integer index `0` (the eqToHom-free transport). -/
def projZeroIso :
    (deRhamSheafComplex φC).X (0 : ℤ) ≅
      (deRhamSheafAb φC 0 :
        Sheaf (Scheme.AffineZariskiSite.grothendieckTopology p1) AddCommGrpCat.{0}) :=
  Hyper.reindexZXIso (deRhamSheafComplexN φC) 0

/-- The quotient of the truncation SES: the single complex of the affine-site
structure-sheaf carrier, concentrated in degree 0. -/
def structOSingle :
    CochainComplex (Sheaf (Scheme.AffineZariskiSite.grothendieckTopology p1)
      AddCommGrpCat.{0}) ℤ :=
  (CochainComplex.singleFunctor
    (Sheaf (Scheme.AffineZariskiSite.grothendieckTopology p1) AddCommGrpCat.{0}) 0).obj
    (deRhamSheafAb φC 0)

set_option backward.isDefEq.respectTransparency false in
/-- The chain condition of the degree-0 projection: every differential into
degree 0 dies (its source is the zero object below degree 0). -/
private theorem projZero_d_comp (j : ℤ) (hj : (ComplexShape.up ℤ).Rel j 0) :
    (deRhamSheafComplex φC).d j 0 ≫ projZeroIso.hom = 0 := by
  have hj0 : j + 1 = 0 := hj
  have hj' : j = -1 := by omega
  subst hj'
  rw [(Hyper.isZero_reindexZ_X (deRhamSheafComplexN φC) (-1)
      (by norm_num)).eq_of_src ((deRhamSheafComplex φC).d (-1) 0) 0,
    Limits.zero_comp]

set_option backward.isDefEq.respectTransparency false in
/-- The degree-0 projection of the full de Rham complex onto the
structure-sheaf carrier (the cokernel leg of the truncation SES): the
canonical map to the single complex, `projZeroIso.hom` in degree 0. -/
def fullToStructO : deRhamSheafComplex φC ⟶ structOSingle :=
  HomologicalComplex.mkHomToSingle projZeroIso.hom projZero_d_comp

set_option backward.isDefEq.respectTransparency false in
/-- **The two-term truncation short exact sequence** of the de Rham complex
of `ℙ¹` on the small affine Zariski site:
`0 ⟶ σ≥1 Ω• ⟶ Ω• ⟶ 𝒪[0] ⟶ 0` — the minimal connecting-sequence device at
this one complex, not a general theory. -/
def truncSES :
    ShortComplex (CochainComplex (Sheaf (Scheme.AffineZariskiSite.grothendieckTopology p1)
      AddCommGrpCat.{0}) ℤ) :=
  ShortComplex.mk (Hyper.ιBrutalTruncGE (deRhamSheafComplex φC) 1) fullToStructO (by
    apply HomologicalComplex.to_single_hom_ext
    rw [HomologicalComplex.comp_f]
    rw [show (Hyper.ιBrutalTruncGE (deRhamSheafComplex φC) 1).f 0 = 0 from
      Hyper.ιStupidTrunc_f_eq_zero _ _ 0 (fun j => by
        rw [Hyper.embeddingUpIntGE_f]; omega)]
    rw [Limits.zero_comp]
    rfl)

/-- Statement-drift guard (definitional receipt): the monomorphism leg of the
SES is the literal inclusion of the brutal truncation — the map whose
degree-2 hypercohomology image of `dinfCycleClassTrunc` is pinned by
`ProjectiveLineDetection.dinfCycleClassTrunc_ι`. -/
theorem truncSES_f_receipt :
    truncSES.f = Hyper.ιBrutalTruncGE (deRhamSheafComplex φC) 1 := rfl

/-- Statement-drift guard (definitional receipt): the epimorphism leg is the
degree-0 projection. -/
theorem truncSES_g_receipt : truncSES.g = fullToStructO := rfl

set_option backward.isDefEq.respectTransparency false in
/-- The truncation sequence is termwise short exact: zero objects below
degree 0, an isomorphism onto the structure-sheaf carrier in degree 0,
isomorphisms from the truncation in degrees `≥ 1`. -/
theorem truncSES_shortExact : truncSES.ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro i
  rcases lt_trichotomy i 0 with hneg | hzero | hpos
  · -- `i < 0`: every term is a zero object.
    have hz1 : IsZero ((Hyper.brutalTruncGE (deRhamSheafComplex φC) 1).X i) :=
      Hyper.isZero_brutalTruncGE_X _ 1 i (by omega)
    have hz2 : IsZero ((deRhamSheafComplex φC).X i) :=
      Hyper.isZero_reindexZ_X (deRhamSheafComplexN φC) i hneg
    have hz3 : IsZero (structOSingle.X i) :=
      HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0
        (deRhamSheafAb φC 0) i (by omega)
    exact
      { exact := ShortComplex.exact_of_isZero_X₂ _ hz2
        mono_f := mono_of_isZero_src hz1 _
        epi_g := epi_of_isZero_tgt hz3 _ }
  · -- `i = 0`: the truncation term is zero and the projection is an
    -- isomorphism.
    subst hzero
    have hz1 : IsZero ((Hyper.brutalTruncGE (deRhamSheafComplex φC) 1).X 0) :=
      Hyper.isZero_brutalTruncGE_X _ 1 0 (by omega)
    have hf0 : (truncSES.map (HomologicalComplex.eval _ _ (0 : ℤ))).f = 0 :=
      hz1.eq_of_src _ _
    haveI hgi : IsIso ((truncSES.map (HomologicalComplex.eval _ _ (0 : ℤ))).g) := by
      rw [show (truncSES.map (HomologicalComplex.eval _ _ (0 : ℤ))).g =
          projZeroIso.hom ≫ (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0
            (deRhamSheafAb φC 0)).inv from
        HomologicalComplex.mkHomToSingle_f projZeroIso.hom projZero_d_comp]
      infer_instance
    exact
      { exact := (ShortComplex.exact_iff_mono _ hf0).mpr inferInstance
        mono_f := mono_of_isZero_src hz1 _
        epi_g := inferInstance }
  · -- `i ≥ 1`: the quotient term is zero and the inclusion is an
    -- isomorphism.
    have hz3 : IsZero (structOSingle.X i) :=
      HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0
        (deRhamSheafAb φC 0) i (by omega)
    have hg0 : (truncSES.map (HomologicalComplex.eval _ _ i)).g = 0 :=
      hz3.eq_of_tgt _ _
    have hie : (ComplexShape.embeddingUpIntGE (1 : ℤ)).f (i - 1).toNat = i := by
      rw [Hyper.embeddingUpIntGE_f]; omega
    haveI hfi : IsIso ((truncSES.map (HomologicalComplex.eval _ _ i)).f) := by
      rw [show (truncSES.map (HomologicalComplex.eval _ _ i)).f =
          ((deRhamSheafComplex φC).stupidTruncXIso
            (ComplexShape.embeddingUpIntGE 1) hie).hom from
        Hyper.ιStupidTrunc_f (deRhamSheafComplex φC)
          (ComplexShape.embeddingUpIntGE 1) hie]
      infer_instance
    exact
      { exact := (ShortComplex.exact_iff_epi _ hg0).mpr inferInstance
        mono_f := inferInstance
        epi_g := epi_of_isZero_tgt hz3 _ }

end P1

/-! ## Part 2.  The wall, moved to the affine site -/

section Wall

open AlgebraicGeometry TopologicalSpace
open HodgePilot.Hyper HodgePilot.DeRhamSheaf HodgePilot.DeRhamPresheaf
open HodgePilot.ProjectiveLine HodgePilot.ProjectiveLineGraded

attribute [local instance] MvPolynomial.gradedAlgebra

set_option backward.isDefEq.respectTransparency false in
/-- **`H¹` of the affine-site structure-sheaf carrier of `ℙ¹` vanishes**:
`InterferenceProof.subsingleton_H_one_structO` (the space side), transported
back across the dense-subsite equivalence — `Ext`-transport at the constant
sheaf, the `omegaSiteToSpace` pattern one degree down.  Nothing is claimed
for any other scheme, sheaf, or cohomology theory. -/
theorem subsingleton_H_one_structO_affine :
    Subsingleton (Sheaf.H (deRhamSheafAb φC 0) 1) := by
  haveI h2 : Subsingleton (Abelian.Ext
      (Hyper.zConstSheaf (Opens.grothendieckTopology (p1 : TopCat)))
      ((DeRhamSpaceAgree.siteToSpaceEquiv p1).functor.obj (deRhamSheafAb φC 0)) 1) :=
    InterferenceProof.subsingleton_H_one_structO
  exact ((CycCarrier.extTransportEquiv (DeRhamSpaceAgree.siteToSpaceEquiv p1)
    (DeRhamSpaceAgree.zConstSheafSpaceIso p1) (deRhamSheafAb φC 0) 1).toEquiv).subsingleton

set_option backward.isDefEq.respectTransparency false in
/-- The wall in hypercohomology terms: degree-1 hypercohomology of the
quotient complex `𝒪[0]` is a subsingleton (the single-complex bridge
`Hyper.sheafHyperHSingleEquiv` at `n = 1`). -/
theorem subsingleton_hyperH_structOSingle_one :
    Subsingleton (Hyper.sheafHyperH (Scheme.AffineZariskiSite.grothendieckTopology p1)
      (Hyper.zConstSheaf (Scheme.AffineZariskiSite.grothendieckTopology p1))
      structOSingle (1 : ℤ)) := by
  haveI := subsingleton_H_one_structO_affine
  exact ((Hyper.sheafHyperHSingleEquiv (Scheme.AffineZariskiSite.grothendieckTopology p1)
    (deRhamSheafAb φC 0) 1).symm.toEquiv).subsingleton

end Wall

/-! ## Part 3.  The theorem: the inclusion of the truncation is injective in
degree 2, and `dinfCycleClass` is nonzero in the full carrier -/

section Theorem

open AlgebraicGeometry TopologicalSpace
open HodgePilot.Hyper HodgePilot.DeRhamSheaf HodgePilot.DeRhamPresheaf
open HodgePilot.CycleClassOne HodgePilot.CartierClass
open HodgePilot.ProjectiveLine HodgePilot.ProjectiveLineUnits
open HodgePilot.ProjectiveLineGraded HodgePilot.ProjectiveLineDetection

attribute [local instance] MvPolynomial.gradedAlgebra

set_option backward.isDefEq.respectTransparency false in
/-- **The inclusion of the truncation is injective in degree 2**: the map
from the `σ≥1`-truncated degree-2 hypercohomology of `ℙ¹` to the full
`ℍ²_dR` has zero kernel — the preceding term of the long exact sequence is
controlled by `H¹(𝒪)`, which is trivial. -/
theorem trunc_ι_injective :
    Function.Injective
      ⇑(Hyper.sheafHyperHMap (Scheme.AffineZariskiSite.grothendieckTopology p1)
        (Hyper.zConstSheaf (Scheme.AffineZariskiSite.grothendieckTopology p1))
        (Hyper.ιBrutalTruncGE (deRhamSheafComplex φC) 1) 2) := by
  letI := HasDerivedCategory.standard
    (Sheaf (Scheme.AffineZariskiSite.grothendieckTopology p1) AddCommGrpCat.{0})
  exact hyperHMap_injective_of_subsingleton
    (Hyper.zConstSheaf (Scheme.AffineZariskiSite.grothendieckTopology p1))
    truncSES_shortExact (by omega : (1 : ℤ) + 1 = 2)
    subsingleton_hyperH_structOSingle_one

set_option backward.isDefEq.respectTransparency false in
/-- The kernel form (the spelling promised by `InterferenceProof`'s module
docstring): a truncated degree-2 class whose full-`ℍ²` image vanishes is
zero. -/
theorem trunc_kernel_eq_zero
    (x : Hyper.sheafHyperH (Scheme.AffineZariskiSite.grothendieckTopology p1)
      (Hyper.zConstSheaf (Scheme.AffineZariskiSite.grothendieckTopology p1))
      (Hyper.brutalTruncGE (deRhamSheafComplex φC) 1) 2)
    (hx : Hyper.sheafHyperHMap (Scheme.AffineZariskiSite.grothendieckTopology p1)
      (Hyper.zConstSheaf (Scheme.AffineZariskiSite.grothendieckTopology p1))
      (Hyper.ιBrutalTruncGE (deRhamSheafComplex φC) 1) 2 x = 0) : x = 0 :=
  trunc_ι_injective (hx.trans (map_zero _).symm)

/-- Statement-drift guard (definitional receipt, the pin to the literal W1
construction): `dinfCycleClass` is wave 1's `cdivCycleClassC` at the
point-divisor datum. -/
theorem dinfCycleClass_receipt :
    dinfCycleClass = cdivCycleClassC structMor dinfAffine := rfl

set_option backward.isDefEq.respectTransparency false in
/-- **THE THEOREM — `dinfCycleClass` is nonzero in the full degree-2 de Rham
hypercohomology carrier of the projective line**: the underlying class of
wave 1's `F¹`-landed cycle class of the point divisor is nonzero in
`hyperHdR (cRingHom structMor) 2` — the degree-2 hypercohomology of the FULL
(untruncated) de Rham complex of this development.  Route: the
representative receipt `dinfCycleClassTrunc_ι` writes this class as the
image of the canonical `σ≥1`-representative under the inclusion of the
truncation; that inclusion is injective in degree 2 (`trunc_ι_injective`,
from `H¹(𝒪) = 0`); and the representative is nonzero unconditionally
(`GradedEdgeProof.dinfCycleClassTrunc_ne_zero`).

This is a statement about the named constructed carrier only; no
identification with any classical `H²` is made or claimed.  Nothing here
makes the Hodge conjecture statable. -/
theorem dinfCycleClass_coe_ne_zero :
    (dinfCycleClass : hyperHdR (cRingHom structMor) 2) ≠ 0 := by
  intro h0
  apply GradedEdgeProof.dinfCycleClassTrunc_ne_zero
  apply trunc_ι_injective
  rw [map_zero, ProjectiveLineDetection.dinfCycleClassTrunc_ι]
  exact h0

set_option backward.isDefEq.respectTransparency false in
/-- The subtype form: `dinfCycleClass` is nonzero as an element of
`F¹ℍ²_dR(ℙ¹)` (the naive-filtration step it lands in by construction). -/
theorem dinfCycleClass_ne_zero : dinfCycleClass ≠ 0 := fun h =>
  dinfCycleClass_coe_ne_zero (by rw [h]; rfl)

set_option backward.isDefEq.respectTransparency false in
/-- **The full degree-2 de Rham hypercohomology carrier of `ℙ¹` is
nontrivial** — witnessed by the cycle class of the point divisor.  (The
degree-2 counterpart of the `σ≥1`-level
`ProjectiveLineDetection.nontrivial_hyperHTruncTwo`.) -/
theorem nontrivial_hyperHdR_two :
    Nontrivial (hyperHdR (cRingHom structMor) 2) :=
  ⟨⟨(dinfCycleClass : hyperHdR (cRingHom structMor) 2), 0,
    dinfCycleClass_coe_ne_zero⟩⟩

set_option backward.isDefEq.respectTransparency false in
/-- **Negative control — principal-divisor classes stay zero in the FULL
carrier**: the underlying `ℍ²_dR`-class of the divisor-level cycle class of
any principal divisor vanishes (`cdivCycleClassC_principal`, coerced).  A
lift that secretly sent every divisor class to a nonzero full class would
collide with this receipt; rational equivalence at `p = 1` survives the
truncated-to-full passage. -/
theorem principal_cycleClass_coe_eq_zero (y : Sheaf.H (KUnitsAffine p1) 0) :
    ((cdivCycleClassC structMor (Sheaf.H.map (divisorsπAffine p1) 0 y) :
      hodgeFiltrationDRC structMor 1 2) : hyperHdR (cRingHom structMor) 2) = 0 := by
  rw [cdivCycleClassC_principal]
  rfl

end Theorem

end FullNonvanishing

end HodgePilot

end
