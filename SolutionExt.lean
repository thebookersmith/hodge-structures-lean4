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

open CategoryTheory MonoidalCategory Limits AlgebraicGeometry TopologicalSpace
  Opposite HomogeneousLocalization
open HodgePilot HodgePilot.Analytic HodgePilot.Betti HodgePilot.DeRhamPresheaf
  HodgePilot.DeRhamSheaf HodgePilot.Hyper HodgePilot.StalkDetect HodgePilot.Junction
  HodgePilot.DLog HodgePilot.CycleClassOne HodgePilot.ChartsSmoothAffine
  HodgePilot.ChartsGlue HodgePilot.DiscResolution
  HodgePilot.HodgeFlagCertified HodgePilot.HodgeFlagAffine
  HodgePilot.HodgeFlagProper HodgePilot.HodgePredicate
  HodgePilot.AnalyticFormsCharts
  HodgePilot.SingularResolution HodgePilot.CochainAcyclic HodgePilot.CochainGlobal
  HodgePilot.AcyclicDescent HodgePilot.DescentUnconditional
  HodgePilot.CartierClass HodgePilot.CycCarrier HodgePilot.CyclePairing
  HodgePilot.ProjectiveLine HodgePilot.ProjectiveLineUnits
  HodgePilot.CalibrationZero HodgePilot.TwoChartResidue
  HodgePilot.ProjectiveLineGraded HodgePilot.ProjectiveLineDetection
  HodgePilot.AffineVanishing HodgePilot.InterferenceProof
  HodgePilot.GradedEdgeProof HodgePilot.FullNonvanishing
  HodgePilot.ExclusionEngine HodgePilot.ProjectivityWitness
  HodgePilot.StatementScope HodgePilot.PredicateAcceptance
  HodgePilot.JunctionEvaluation
open scoped Manifold ContDiff

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 1000000

attribute [local instance] MvPolynomial.gradedAlgebra

universe u v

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

/-! ## Flag E — `HodgePilot.HodgeStructCat.abelian`. -/

/-- **Challenge E**, witnessed by `HodgePilot.HodgeStructCat.abelian`. -/
theorem hodgeStructCat_abelian_exists (n : ℤ) :
    Nonempty (Abelian (HodgeStructCat.{u} n)) :=
  ⟨HodgeStructCat.abelian⟩

/-! ## Flag F — `HodgePilot.HodgeStructCat.neutralTannakian`, unbundled. -/

/-- **Challenge F**, witnessed by the bundled instances behind
`HodgePilot.HodgeStructCat.neutralTannakian`: the `Abelian`/`Linear`/
`SymmetricCategory`/`MonoidalPreadditive`/`MonoidalLinear`/`RigidCategory`
instances, `HodgeStructCat.bijective_algebraMap_end_unit`, and
`HodgeStructCat.fiberFunctor` with the instances of
`HodgeStructCat.instFiberFunctor`. -/
theorem tannakian_ingredients_weight_zero :
    Nonempty (Abelian (HodgeStructCat.{0} 0)) ∧
    Nonempty (CategoryTheory.Linear ℚ (HodgeStructCat.{0} 0)) ∧
    Nonempty (SymmetricCategory (HodgeStructCat.{0} 0)) ∧
    Nonempty (MonoidalPreadditive (HodgeStructCat.{0} 0)) ∧
    Nonempty (MonoidalLinear ℚ (HodgeStructCat.{0} 0)) ∧
    Nonempty (RigidCategory (HodgeStructCat.{0} 0)) ∧
    Function.Bijective (algebraMap ℚ (End (𝟙_ (HodgeStructCat.{0} 0)))) ∧
    ∃ F : HodgeStructCat.{0} 0 ⥤ ModuleCat.{0} ℚ,
      Nonempty F.Braided ∧ Nonempty F.Faithful ∧ Nonempty F.Additive ∧
        Nonempty (F.Linear ℚ) ∧ Nonempty (PreservesFiniteLimits F) ∧
        Nonempty (PreservesFiniteColimits F) :=
  ⟨⟨inferInstance⟩, ⟨inferInstance⟩, ⟨inferInstance⟩, ⟨inferInstance⟩,
    ⟨inferInstance⟩, ⟨inferInstance⟩,
    HodgeStructCat.bijective_algebraMap_end_unit,
    HodgeStructCat.fiberFunctor, ⟨inferInstance⟩, ⟨inferInstance⟩,
    ⟨inferInstance⟩, ⟨inferInstance⟩, ⟨inferInstance⟩, ⟨inferInstance⟩⟩

/-! ## Flag G — `HodgePilot.Polarization.splitIso`. -/

/-- **Challenge G**, witnessed by `HodgePilot.Polarization.splitIso`. -/
theorem polarization_splitIso_exists {n : ℤ} {V : Type u}
    [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V]
    {h : QHodgeStructure n V} (P : Polarization h) (N : SubHodge h) :
    Nonempty (HodgeStructCat.of
        (↥N.toSubmodule × ↥(P.orthoComplement N).toSubmodule)
        ((h.sub N).prod (h.sub (P.orthoComplement N)))
      ≅ HodgeStructCat.of V h) :=
  ⟨P.splitIso N⟩

/-! ## Flag H — `HodgePilot.Scheme.cycleClass_divCycle`. -/

/-- **Challenge H**, witnessed by `HodgePilot.Scheme.cycleClass_divCycle`. -/
theorem chow_cycleClass_divCycle {X : Scheme.{u}}
    [AlgebraicGeometry.IsNoetherian X] {p : ℕ∞}
    {w : X} {f : X.residueField w} (hf : f ≠ 0)
    (hw : Scheme.codim w + 1 = p)
    (hmem : Scheme.divCycle w f hf ∈ Scheme.cyclesOfCodim X p) :
    Scheme.cycleClass X p ⟨Scheme.divCycle w f hf, hmem⟩ = 0 :=
  Scheme.cycleClass_divCycle hf hw hmem

/-! ## Flag I — `HodgePilot.deRhamH0Iso` / `HodgePilot.deRhamH0PolynomialIso`. -/

/-- **Challenge I1**, witnessed by `HodgePilot.deRhamH0Iso`. -/
theorem deRhamH0_kerD_exists (A : Type u) (B : Type v) [CommRing A]
    [CommRing B] [Algebra A B] :
    Nonempty (deRhamCohomology A B 0
      ≅ ModuleCat.of A (LinearMap.ker (KaehlerDifferential.D A B).toLinearMap)) :=
  ⟨deRhamH0Iso A B⟩

/-- **Challenge I2**, witnessed by `HodgePilot.deRhamH0PolynomialIso`. -/
theorem deRhamH0_polynomial_exists (A : Type u) [CommRing A]
    [IsAddTorsionFree A] :
    Nonempty (deRhamCohomology A (Polynomial A) 0 ≅ ModuleCat.of A A) :=
  ⟨deRhamH0PolynomialIso A⟩

/-! ## Flag J — `HodgePilot.toComod_full_of_polarizable`. -/

/-- **Challenge J**, witnessed by `HodgePilot.toComod_full_of_polarizable`. -/
theorem comod_full_at_polarizable (V : HodgeStructCat.{0} 0)
    (hV : V.Polarizable) (X Y : GeneratedSub V)
    (φ : (toComod V).obj X ⟶ (toComod V).obj Y) :
    ∃ f : X ⟶ Y, (toComod V).map f = φ :=
  HodgePilot.toComod_full_of_polarizable V hV X Y φ

/-! ## Flag K —
`HodgePilot.HodgeFlagCertified.isHodgeClassAffineCertified_iff_isHodgeClassAffine`. -/

/-- **Challenge K**, witnessed by
`HodgePilot.HodgeFlagCertified.isHodgeClassAffineCertified_iff_isHodgeClassAffine`. -/
theorem certified_flag_marriage {X : Scheme}
    (sX : X ⟶ Spec (CommRingCat.of ℂ)) (d : ℕ) [IsAffine X]
    [SmoothOfRelativeDimension d sX] (p : ℕ)
    (c : bettiQ (TopCat.of (SPoints sX)) (2 * p)) :
    IsHodgeClassAffineCertified sX d p c ↔ IsHodgeClassAffine sX d p c :=
  isHodgeClassAffineCertified_iff_isHodgeClassAffine sX d p c

/-! ## Flag L —
`HodgePilot.HodgeFlagProper.isHodgeClassProper_iff_isHodgeClassOfInputsProper`. -/

/-- **Challenge L**, witnessed by
`HodgePilot.HodgeFlagProper.isHodgeClassProper_iff_isHodgeClassOfInputsProper`. -/
theorem proper_flag_marriage {X : Scheme.{0}}
    (g : X ⟶ Spec (CommRingCat.of ℂ)) (d : ℕ)
    [SmoothOfRelativeDimension d g] [AlgebraicGeometry.Smooth g]
    [AlgebraicGeometry.IsProper g] (p : ℕ)
    (c : bettiQ (TopCat.of (SPoints g)) (2 * p)) :
    IsHodgeClassProper g d p c ↔
      IsHodgeClassOfInputsProper g (sPointsToZariski g)
        (analyticDeRhamComplexChartsZ g d) (formsInputProper g d)
        (augmentSingleCharts g d) p c :=
  isHodgeClassProper_iff_isHodgeClassOfInputsProper g d p c

/-! ## Flag M — `HodgePilot.toComod_isEquivalence_of_polarizable`. -/

/-- **Challenge M**, witnessed by
`HodgePilot.toComod_isEquivalence_of_polarizable`. -/
theorem comod_equivalence_at_polarizable (V : HodgeStructCat.{0} 0)
    (hV : V.Polarizable) :
    Nonempty (GeneratedSub V ≌ FComodCat.{0} ℚ (mtCoalgebra V)) :=
  toComod_isEquivalence_of_polarizable V hV

/-! ## Flag N —
`HodgePilot.CochainAcyclic.subsingleton_H_sheafifiedCochain_of_metrizable`. -/

/-- **Challenge N**, witnessed by
`HodgePilot.CochainAcyclic.subsingleton_H_sheafifiedCochain_of_metrizable`. -/
theorem sheafifiedCochain_acyclic_of_metrizable (X : TopCat.{0})
    [MetrizableSpace ↑X] (k m : ℕ) :
    Subsingleton (Sheaf.H ((sheafifiedCochainComplex X).X k) (m + 1)) :=
  subsingleton_H_sheafifiedCochain_of_metrizable X k m

/-! ## Flag O — `HodgePilot.CochainGlobal.gammaQuotientEquiv`. -/

/-- **Challenge O**, witnessed by
`HodgePilot.CochainGlobal.gammaQuotientEquiv`. -/
theorem gammaQuotientEquiv_exists (X : TopCat.{0})
    [ParacompactSpace ↑X] [T2Space ↑X] (n : ℕ) :
    Nonempty ((↑(((singularPresheafComplex X).X n).obj (op (⊤ : Opens X)))
        ⧸ locallyZeroSubgroup X n)
      ≃+ ↑(((sheafifiedCochainComplex X).X n).1.obj (op (⊤ : Opens X)))) :=
  ⟨gammaQuotientEquiv X n⟩

/-! ## Flag P —
`HodgePilot.DescentUnconditional.unconditionalSpaceDescentEquiv`. -/

/-- **Challenge P**, witnessed by
`HodgePilot.DescentUnconditional.unconditionalSpaceDescentEquiv`. -/
theorem unconditionalSpaceDescentEquiv_exists (X : TopCat.{0})
    [StronglyLocallyContractibleSpace ↑X] [MetrizableSpace ↑X] (n : ℕ) :
    Nonempty
      ((↥(sectionsCocycles (⊤ : Opens X) (sheafifiedCochainComplex X) (n + 1)) ⧸
        ((sectionsCoboundaries (⊤ : Opens X) (sheafifiedCochainComplex X) n).addSubgroupOf
          (sectionsCocycles (⊤ : Opens X) (sheafifiedCochainComplex X) (n + 1)))) ≃+
        Sheaf.H (constQSheaf X) (n + 1)) :=
  ⟨unconditionalSpaceDescentEquiv X n⟩

/-! ## Flag Q — `HodgePilot.CycCarrier.cdivSiteAgreement`. -/

/-- **Challenge Q**, witnessed by `HodgePilot.CycCarrier.cdivSiteAgreement`. -/
theorem cdiv_site_agreement (X : Scheme.{u}) [IsIntegral X] :
    CDivSiteAgreement X :=
  cdivSiteAgreement X

/-! ## Flag R — `HodgePilot.CycCarrier.cdivCycleClass_siteMove`. -/

/-- **Challenge R**, witnessed by
`HodgePilot.CycCarrier.cdivCycleClass_siteMove`. -/
theorem cdivCycleClass_site_move (X : Scheme.{u}) [IsIntegral X]
    {R : Type v} [CommRing R] (φ : R →+* Γ(X, ⊤)) (x : CDiv X) :
    cdivCycleClass X φ (cdivSiteEquiv X x) =
      chernOneF φ (unitsHSiteEquiv X 1 (cdivClass X x)) :=
  cdivCycleClass_siteMove X φ x

/-! ## Flag S — `HodgePilot.CyclePairing.pairedClassHom` with
`HodgePilot.CyclePairing.pairedClass_divOf_left` and
`HodgePilot.CyclePairing.pairedDivClass_divOf_right`. -/

/-- **Challenge S**, witnessed by `HodgePilot.CyclePairing.pairedClassHom`
(the pairing, additive in the second slot) with the two principal-vanishing
receipts `HodgePilot.CyclePairing.pairedClass_divOf_left` and
`HodgePilot.CyclePairing.pairedDivClass_divOf_right`. -/
theorem pairedClass_exists_with_principal_vanishing (X : Scheme.{0})
    [IsIntegral X] :
    ∃ P : (pairAnchor X ⟶ divisorsMod X) →
        (Abelian.Ext (pairAnchor X) (unitsMod X) 1 →+
          Abelian.Ext (pairAnchor X) (pairedTarget X) 2),
      (∀ (f : Additive (X.functionField)ˣ)
        (e₂ : Abelian.Ext (pairAnchor X) (unitsMod X) 1),
        P (pairData X (divOf X f)) e₂ = 0) ∧
      (∀ (d : CDiv X) (f : Additive (X.functionField)ˣ),
        P (pairData X d)
          ((cdivMoveIn X (divOf X f)).comp (cartierδMod X) (zero_add 1)) = 0) :=
  ⟨pairedClassHom X,
    fun f e₂ => (pairedClassHom_apply X (pairData X (divOf X f)) e₂).trans
      (pairedClass_divOf_left X f e₂),
    fun d f => (pairedClassHom_apply X (pairData X d)
        ((cdivMoveIn X (divOf X f)).comp (cartierδMod X) (zero_add 1))).trans
      (pairedDivClass_divOf_right X d f)⟩

/-! ## Flag T — `HodgePilot.toComod_full`. -/

/-- **Challenge T**, witnessed by `HodgePilot.toComod_full`. -/
theorem comod_full_unconditional (V : HodgeStructCat.{0} 0)
    (X Y : GeneratedSub V) (φ : (toComod V).obj X ⟶ (toComod V).obj Y) :
    ∃ f : X ⟶ Y, (toComod V).map f = φ :=
  HodgePilot.toComod_full V X Y φ

/-! ## Flag U — `HodgePilot.toComod_isEquivalence`. -/

/-- **Challenge U**, witnessed by `HodgePilot.toComod_isEquivalence`. -/
theorem comod_isEquivalence_at_polarizable (V : HodgeStructCat.{0} 0)
    (hV : V.Polarizable) : (toComod V).IsEquivalence :=
  toComod_isEquivalence V hV

/-! ## Flag V — `HodgePilot.ProjectiveLine.dinfCycleClass_mem`. -/

/-- **Challenge V**, witnessed by
`HodgePilot.ProjectiveLine.dinfCycleClass_mem`. -/
theorem dinfCycleClass_mem_F1 :
    (dinfCycleClass : hyperHdR (cRingHom ProjectiveLine.structMor) 2) ∈
      hodgeFiltrationDR (cRingHom ProjectiveLine.structMor) 1 2 :=
  dinfCycleClass_mem

/-! ## Flag W — `HodgePilot.ProjectiveLine.dinfPairedInto_mem`. -/

/-- **Challenge W**, witnessed by
`HodgePilot.ProjectiveLine.dinfPairedInto_mem`. -/
theorem dinfPairedInto_mem_F2 :
    (dinfPairedInto : affineZHyperH p1 (pairAnchorAffine p1)
        (reindexZ (deRhamSheafZComplexN (cRingHom ProjectiveLine.structMor))) 4) ∈
      affineZHodgeFiltration p1 (pairAnchorAffine p1)
        (reindexZ (deRhamSheafZComplexN (cRingHom ProjectiveLine.structMor))) 2 4 :=
  dinfPairedInto_mem

/-! ## Flag X — `HodgePilot.CalibrationZero.isHodgeClassProper_zero`. -/

/-- **Challenge X**, witnessed by
`HodgePilot.CalibrationZero.isHodgeClassProper_zero`. -/
theorem isHodgeClassProper_zero_accepted {X : Scheme.{0}}
    (g : X ⟶ Spec (CommRingCat.of ℂ)) (d : ℕ) [SmoothOfRelativeDimension d g]
    [AlgebraicGeometry.IsProper g] (p : ℕ) :
    IsHodgeClassProper g d p 0 :=
  isHodgeClassProper_zero g d p

/-! ## Flag Y — `HodgePilot.TwoChartResidue.edgeClass_ne_zero`. -/

/-- **Challenge Y**, witnessed by
`HodgePilot.TwoChartResidue.edgeClass_ne_zero`. -/
theorem two_chart_edgeClass_ne_zero (A : Type u) [CommRing A] [Nontrivial A] :
    edgeClass A ≠ 0 :=
  edgeClass_ne_zero A

/-! ## Flag Z1 — `HodgePilot.ProjectiveLineUnits.awayXZeroPolyEquiv`. -/

/-- **Challenge Z1**, witnessed by
`HodgePilot.ProjectiveLineUnits.awayXZeroPolyEquiv`. -/
theorem awayXZeroPolyEquiv_exists :
    Nonempty (Away (MvPolynomial.homogeneousSubmodule (Fin 2) ℂ) (MvPolynomial.X 0)
      ≃ₐ[ℂ] MvPolynomial (Fin 1) ℂ) :=
  ⟨awayXZeroPolyEquiv⟩

/-! ## Flag Z2 — `HodgePilot.ProjectiveLineUnits.dinfClass_ne_zero` with
`HodgePilot.ProjectiveLineUnits.cdivClass_divOf_zElt`,
`HodgePilot.ProjectiveLineUnits.dinf_receipt` and
`HodgePilot.ProjectiveLineUnits.dinfClass_receipt`. -/

set_option backward.isDefEq.respectTransparency false in
/-- **Challenge Z2**, witnessed by
`HodgePilot.ProjectiveLineUnits.dinfClass_ne_zero` (the nonvanishing) with
the negative control `HodgePilot.ProjectiveLineUnits.cdivClass_divOf_zElt`
and the statement-drift guards
`HodgePilot.ProjectiveLineUnits.dinf_receipt` /
`HodgePilot.ProjectiveLineUnits.dinfClass_receipt`. -/
theorem dinfClass_ne_zero_with_falsifiers :
    dinfClass ≠ 0 ∧
    cdivClass p1 (divOf p1 zeltK) = 0 ∧
    dinf = (cdivSectionsEquiv p1).symm
      ((divisorsAb p1).obj.map (homOfLE U0_sup_U1.ge).op
        (dinfGlued : (divisorsAb p1).obj.obj (op (U0 ⊔ U1)))) ∧
    dinfClass = cdivClass p1 dinf :=
  ⟨dinfClass_ne_zero, cdivClass_divOf_zElt, dinf_receipt, dinfClass_receipt⟩

/-! ## Flag AA — `HodgePilot.AffineVanishing.subsingleton_hPrimeOne_affine`. -/

/-- **Challenge AA**, witnessed by
`HodgePilot.AffineVanishing.subsingleton_hPrimeOne_affine`. -/
theorem subsingleton_hPrimeOne_affine {V : Scheme.Opens p1}
    (hV : IsAffineOpen V) :
    Subsingleton (Abelian.Ext (freeYonedaSheaf JP1 V) structO 1) :=
  AffineVanishing.subsingleton_hPrimeOne_affine hV

/-! ## Flag AB — `HodgePilot.InterferenceProof.subsingleton_H_one_structO`
with `HodgePilot.InterferenceProof.interferenceExclusion`. -/

set_option backward.isDefEq.respectTransparency false in
/-- **Challenge AB**, witnessed by
`HodgePilot.InterferenceProof.subsingleton_H_one_structO` (the
`H¹`-vanishing) and `HodgePilot.InterferenceProof.interferenceExclusion`
(the retirement of the named `Prop`). -/
theorem interferenceExclusion_with_H1_vanishing :
    Subsingleton (Sheaf.H (deRhamSheafSpace φC 0) 1) ∧
    InterferenceExclusion :=
  ⟨InterferenceProof.subsingleton_H_one_structO,
    InterferenceProof.interferenceExclusion⟩

/-! ## Flag AC — `HodgePilot.ProjectiveLineDetection.gradedTruncationDetection`. -/

/-- **Challenge AC**, witnessed by
`HodgePilot.ProjectiveLineDetection.gradedTruncationDetection`. -/
theorem graded_truncation_detection : GradedTruncationDetection :=
  ProjectiveLineDetection.gradedTruncationDetection

/-! ## Flag AD —
`HodgePilot.ProjectiveLineDetection.truncationBridgeAff_chernOneTrunc`. -/

set_option backward.isDefEq.respectTransparency false in
/-- **Challenge AD**, witnessed by
`HodgePilot.ProjectiveLineDetection.truncationBridgeAff_chernOneTrunc`. -/
theorem truncationBridgeAff_chernOneTrunc (x : unitsAffineH p1 1) :
    truncationBridgeAff (chernOneTrunc φC x) =
      Sheaf.H.map (dlogSheaf φC) 1 x :=
  ProjectiveLineDetection.truncationBridgeAff_chernOneTrunc x

/-! ## Flag AE —
`HodgePilot.GradedEdgeProof.truncationBridge_dinfCycleClassTrunc_eq_edgeClassH`
with `HodgePilot.GradedEdgeProof.dinfCycleClassTrunc_ne_zero`. -/

set_option backward.isDefEq.respectTransparency false in
/-- **Challenge AE**, witnessed by
`HodgePilot.GradedEdgeProof.truncationBridge_dinfCycleClassTrunc_eq_edgeClassH`
(the identification, `ε = 1`) and
`HodgePilot.GradedEdgeProof.dinfCycleClassTrunc_ne_zero` (the unconditional
truncated-level nonvanishing). -/
theorem dinfCycleClassTrunc_ne_zero_with_identification :
    truncationBridge dinfCycleClassTrunc = edgeClassH ∧
    dinfCycleClassTrunc ≠ 0 :=
  ⟨GradedEdgeProof.truncationBridge_dinfCycleClassTrunc_eq_edgeClassH,
    GradedEdgeProof.dinfCycleClassTrunc_ne_zero⟩

/-! ## Flag AF — `HodgePilot.FullNonvanishing.dinfCycleClass_coe_ne_zero`
with `HodgePilot.FullNonvanishing.principal_cycleClass_coe_eq_zero` and
`HodgePilot.FullNonvanishing.dinfCycleClass_receipt`. -/

set_option backward.isDefEq.respectTransparency false in
/-- **Challenge AF**, witnessed by
`HodgePilot.FullNonvanishing.dinfCycleClass_coe_ne_zero` (THE THEOREM) with
the negative control
`HodgePilot.FullNonvanishing.principal_cycleClass_coe_eq_zero` and the
statement-drift guard `HodgePilot.FullNonvanishing.dinfCycleClass_receipt`. -/
theorem dinfCycleClass_coe_ne_zero_with_falsifiers :
    (dinfCycleClass : hyperHdR (cRingHom ProjectiveLine.structMor) 2) ≠ 0 ∧
    (∀ y : Sheaf.H (KUnitsAffine p1) 0,
      ((cdivCycleClassC ProjectiveLine.structMor
          (Sheaf.H.map (divisorsπAffine p1) 0 y) :
        hodgeFiltrationDRC ProjectiveLine.structMor 1 2) :
          hyperHdR (cRingHom ProjectiveLine.structMor) 2) = 0) ∧
    dinfCycleClass = cdivCycleClassC ProjectiveLine.structMor dinfAffine :=
  ⟨FullNonvanishing.dinfCycleClass_coe_ne_zero,
    fun y => FullNonvanishing.principal_cycleClass_coe_eq_zero y,
    FullNonvanishing.dinfCycleClass_receipt⟩

/-! ## Flag AG —
`HodgePilot.ExclusionEngine.principalClassImage_lt_divisorClassImage_p1`
with `HodgePilot.ExclusionEngine.principalTruncImage_lt_divisorTruncImage`. -/

/-- **Challenge AG**, witnessed by
`HodgePilot.ExclusionEngine.principalClassImage_lt_divisorClassImage_p1`
(units carrier) and
`HodgePilot.ExclusionEngine.principalTruncImage_lt_divisorTruncImage`
(`σ≥1`-truncated de Rham carrier). -/
theorem exclusion_strict_separations_p1 :
    principalClassImage p1 < divisorClassImage p1 ∧
    principalTruncImage < divisorTruncImage :=
  ⟨ExclusionEngine.principalClassImage_lt_divisorClassImage_p1,
    ExclusionEngine.principalTruncImage_lt_divisorTruncImage⟩

/-! ## Flag AH —
`HodgePilot.StatementScope.isHodgeClassOfInputsProjective_iff_proper` with
`HodgePilot.StatementScope.projectiveScope_p1` and
`HodgePilot.StatementScope.properBinders_p1`. -/

/-- **Challenge AH**, witnessed by
`HodgePilot.StatementScope.isHodgeClassOfInputsProjective_iff_proper` (the
definitional drift-guard) with `HodgePilot.StatementScope.projectiveScope_p1`
and `HodgePilot.StatementScope.properBinders_p1` (the `ℙ¹` receipts). -/
theorem projective_scope_variant_with_p1_receipts :
    (∀ {X : Scheme.{0}} (g : X ⟶ Spec (CommRingCat.of ℂ)) (d : ℕ)
      [SmoothOfRelativeDimension d g] [AlgebraicGeometry.Smooth g]
      [AlgebraicGeometry.IsProper g] (hproj : IsProjectiveWitnessedOver g)
      {T : TopCat.{0}} (π : T ⟶ (X : TopCat))
      (K : CochainComplex (Sheaf (Opens.grothendieckTopology T)
        AddCommGrpCat.{0}) ℤ)
      (u : reindexZ (deRhamSheafComplexSpaceN (cRingHom g)) ⟶
        ((pushforwardAb π).mapHomologicalComplex (ComplexShape.up ℤ)).obj K)
      (e : (CochainComplex.singleFunctor
          (Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{0}) 0).obj
            (bettiSheafC T) ⟶ K)
      (p : ℕ) (c : bettiQ T (2 * p)),
      IsHodgeClassOfInputsProjective g d hproj π K u e p c ↔
        IsHodgeClassOfInputsProper g π K u e p c) ∧
    (SmoothOfRelativeDimension 1 ProjectiveLine.structMor ∧
      IsProjectiveWitnessedOver ProjectiveLine.structMor) ∧
    (AlgebraicGeometry.Smooth ProjectiveLine.structMor ∧
      AlgebraicGeometry.IsProper ProjectiveLine.structMor) :=
  ⟨by
      intro X g d i1 i2 i3 hproj T π K u e p c
      exact @StatementScope.isHodgeClassOfInputsProjective_iff_proper
        X g d i1 i2 i3 hproj T π K u e p c,
    StatementScope.projectiveScope_p1, StatementScope.properBinders_p1⟩

/-! ## Flag AI —
`HodgePilot.JunctionEvaluation.dinfJunctionEvaluation_iff_trunc`. -/

set_option backward.isDefEq.respectTransparency false in
/-- **Challenge AI**, witnessed by
`HodgePilot.JunctionEvaluation.dinfJunctionEvaluation_iff_trunc`. -/
theorem dinfJunctionEvaluation_iff_trunc :
    DinfJunctionEvaluation ↔ DinfJunctionEvaluationTrunc :=
  JunctionEvaluation.dinfJunctionEvaluation_iff_trunc

/-! ## Flag AJ — `HodgePilot.AnalyticWallB.subsingleton_hPrimeOne_chartOpen`. -/

/-- **Challenge AJ**, witnessed by
`HodgePilot.AnalyticWallB.subsingleton_hPrimeOne_chartOpen`. -/
theorem subsingleton_hPrimeOne_chartOpen {V : Opens ↑anP1}
    (e : ℂ → ↑anP1) (he : Topology.IsOpenEmbedding e)
    (hrange : Set.range e = (V : Set ↑anP1)) :
    Subsingleton (Abelian.Ext (freeYonedaSheaf JAn V) FqAn 1) :=
  AnalyticWallB.subsingleton_hPrimeOne_chartOpen e he hrange

/-! ## Flag AK — `HodgePilot.AnalyticWallB.bettiEdgeClass_ne_zero`. -/

/-- **Challenge AK**, witnessed by
`HodgePilot.AnalyticWallB.bettiEdgeClass_ne_zero`. -/
theorem bettiEdgeClass_ne_zero :
    PredicateAcceptance.bettiEdgeClass ≠ 0 :=
  AnalyticWallB.bettiEdgeClass_ne_zero

/-! ## Flag AL —
`HodgePilot.OfficialEvaluation.officialJunctionEvaluation_iff_edge`. -/

set_option backward.isDefEq.respectTransparency false in
/-- **Challenge AL**, witnessed by
`HodgePilot.OfficialEvaluation.officialJunctionEvaluation_iff_edge`. -/
theorem officialJunctionEvaluation_iff_edge :
    TateTwistLayer.OfficialJunctionEvaluation ↔
      OfficialEvaluation.OfficialEdgeEvaluation :=
  OfficialEvaluation.officialJunctionEvaluation_iff_edge

end ChallengeExt
