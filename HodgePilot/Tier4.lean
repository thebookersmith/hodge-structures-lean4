import HodgePilot.Tier8
import HodgePilot.Morphisms
import HodgePilot.Filtration
import HodgePilot.ZHodge
import HodgePilot.CategoryInstance
import HodgePilot.Opposed
import HodgePilot.Forget
import HodgePilot.Polarization
import HodgePilot.Tensor
import HodgePilot.Dual
import HodgePilot.Rigidity
import HodgePilot.Monoidal
import HodgePilot.Braiding
import HodgePilot.Coherence
import HodgePilot.Additive
import HodgePilot.Abelian
import HodgePilot.AbelianInstance
import HodgePilot.Symmetric
import HodgePilot.Graded
import HodgePilot.InternalPi
import HodgePilot.GradedFin
import HodgePilot.GradedFinTensor
import HodgePilot.Semisimple
import HodgePilot.Tannakian
import HodgePilot.Cycle
import HodgePilot.Comodule
import HodgePilot.Div
import HodgePilot.RatEquiv
import HodgePilot.ComodCat
import HodgePilot.GradedFinRigid
import HodgePilot.SemisimplePack
import HodgePilot.GradedFinExact
import HodgePilot.Analytic
import HodgePilot.CoeffCoalgebra
import HodgePilot.DeRham
import HodgePilot.SingularCohomology
import HodgePilot.Betti
import HodgePilot.Hyper
import HodgePilot.CoeffHopf
import HodgePilot.DeRhamPresheaf
import HodgePilot.DeRhamLocalize
import HodgePilot.AnalyticGlue
import HodgePilot.CoeffAntipode
import HodgePilot.JacobianBridge
import HodgePilot.HolomorphicSheaf
import HodgePilot.DLog
import HodgePilot.DeRhamSheaf
import HodgePilot.CoeffGroupScheme
import HodgePilot.ChartsStandardSmooth
import HodgePilot.PolydiscCauchy2
import HodgePilot.CoeffAnchors
import HodgePilot.ComparisonAffine
import HodgePilot.ChartsSmoothAffine
import HodgePilot.Junction
import HodgePilot.StalkDetect
import HodgePilot.DiscResolution
import HodgePilot.PullbackExact
import HodgePilot.HyperPullback
import HodgePilot.PullbackCohomology
import HodgePilot.SliceChart
import HodgePilot.CycleClassOne
import HodgePilot.PolydiscCauchy
import HodgePilot.JunctionForms
import HodgePilot.ChartsGlue
import HodgePilot.MumfordTate
import HodgePilot.CartierClass
import HodgePilot.HodgePredicate
import HodgePilot.PolydiscPoincare
import HodgePilot.HodgePredicateAn
import HodgePilot.PolydiscResolution
import HodgePilot.DeRhamSpaceAgree
import HodgePilot.BettiQModule
import HodgePilot.LocallyContractible
import HodgePilot.DeRhamExterior
import HodgePilot.ComparisonLocalize
import HodgePilot.AnalyticFormsCharts
import HodgePilot.GeneratedSub

/-! Tier 4 (verification): confirm the pilot's central theorems and BOTH
constructed Hodge structures depend on no axioms beyond Lean/Mathlib's
standard three (propext, Classical.choice, Quot.sound) — no `sorryAx`. -/

#print axioms HodgePilot.sigmaR_tmul
#print axioms HodgePilot.sigmaR_involutive
#print axioms HodgePilot.sigmaR_smul
#print axioms HodgePilot.sigma_sigma
#print axioms HodgePilot.sigmaQ_sigmaQ
#print axioms HodgePilot.sigmaQEquiv
#print axioms HodgePilot.isInternal_of_eq_bot
#print axioms HodgePilot.isInternal_of_isCompl_of_eq_bot
#print axioms HodgePilot.tate
#print axioms HodgePilot.weightOne
#print axioms HodgePilot.HodgeHom.comp_assoc
#print axioms HodgePilot.QHodgeStructure.filtration_antitone
#print axioms HodgePilot.QHodgeStructure.H_le_filtration_inf_conj
#print axioms HodgePilot.biSup_inf_biSup_le_of_iSupIndep
#print axioms HodgePilot.biSup_inf_biSup_of_iSupIndep
#print axioms HodgePilot.QHodgeStructure.map_filtration_sigmaQ
#print axioms HodgePilot.QHodgeStructure.filtration_inf_conj_le
#print axioms HodgePilot.QHodgeStructure.H_eq_filtration_inf_conj
#print axioms HodgePilot.QHodgeStructure.filtration_inf_conj_eq_bot
#print axioms HodgePilot.QHodgeStructure.filtration_sup_conj_eq_top
#print axioms HodgePilot.QHodgeStructure.isCompl_filtration_conj
#print axioms HodgePilot.sigmaZ_sigmaZ
#print axioms HodgePilot.sigmaZEquiv
#print axioms HodgePilot.zTate
#print axioms HodgePilot.HodgeStructCat.category
#print axioms HodgePilot.HodgeStructCat.hom_ext
#print axioms HodgePilot.HodgeHom.maps_filtration
#print axioms HodgePilot.OpposedFiltration.inf_step
#print axioms HodgePilot.OpposedFiltration.F_eq_piece_sup_succ
#print axioms HodgePilot.OpposedFiltration.iSupIndep_piece
#print axioms HodgePilot.OpposedFiltration.iSup_piece_eq_top
#print axioms HodgePilot.OpposedFiltration.toQHodgeStructure
#print axioms HodgePilot.QHodgeStructure.toOpposedFiltration
#print axioms HodgePilot.QHodgeStructure.toOpposedFiltration_toQHodgeStructure
#print axioms HodgePilot.OpposedFiltration.filtration_toQHodgeStructure
#print axioms HodgePilot.OpposedFiltration.toQHodgeStructure_toOpposedFiltration
#print axioms HodgePilot.HodgeStructCat.toModuleCat
#print axioms HodgePilot.Iexp_eq_zpow
#print axioms HodgePilot.tatePolarization
#print axioms HodgePilot.weightOnePolarization
#print axioms HodgePilot.iSupIndep_biSup_fiber
#print axioms HodgePilot.biSup_fiber_eq_iSup
#print axioms DirectSum.IsInternal.mapEquiv
#print axioms DirectSum.IsInternal.regroup
#print axioms HodgePilot.tensorEquiv
#print axioms HodgePilot.sigmaQR_tensorEquiv
#print axioms HodgePilot.isInternal_tensor_family
#print axioms HodgePilot.isInternal_tensorPiece
#print axioms HodgePilot.tensorPiece_supported
#print axioms HodgePilot.map_sigma_summand
#print axioms HodgePilot.tensorPiece_conj_symm
#print axioms HodgePilot.QHodgeStructure.tensor
#print axioms HodgePilot.sigmaDual
#print axioms HodgePilot.sigmaDual_sigmaDual
#print axioms HodgePilot.map_sigmaDual_dualAnnihilator
#print axioms HodgePilot.dualEquiv
#print axioms HodgePilot.dualEquiv_tmul
#print axioms HodgePilot.sigmaQR_dualEquiv
#print axioms HodgePilot.map_sigmaQ_map_dualEquiv_symm
#print axioms HodgePilot.map_sigmaQ_otherPieces
#print axioms HodgePilot.biInf_otherPieces_le
#print axioms HodgePilot.iSupIndep_dualPieceAux
#print axioms HodgePilot.iSup_dualPieceAux_eq_top
#print axioms HodgePilot.isInternal_dualPieceAux
#print axioms HodgePilot.isInternal_dualPiece
#print axioms HodgePilot.dualPiece_supported
#print axioms HodgePilot.map_sigmaDual_dualPieceAux
#print axioms HodgePilot.dualPiece_conj_symm
#print axioms HodgePilot.QHodgeStructure.dual
#print axioms HodgePilot.QHodgeStructure.weightCast
#print axioms HodgePilot.QHodgeStructure.hom
#print axioms DirectSum.IsInternal.proj
#print axioms DirectSum.IsInternal.sum_coe_proj
#print axioms iSupIndep.eq_of_le_of_iSup_eq_top
#print axioms HodgePilot.QHodgeStructure.twist
#print axioms HodgePilot.hodgeUnit
#print axioms HodgePilot.baseChange_contractLeft_tensorEquiv
#print axioms HodgePilot.dualEquiv_baseChange_eval
#print axioms HodgePilot.endoOfTensor_injective
#print axioms HodgePilot.endoOfTensor_coev_eq_id
#print axioms HodgePilot.map_baseChange_contractLeft_summand
#print axioms HodgePilot.QHodgeStructure.evalHom
#print axioms HodgePilot.HodgeHom.map_H_eq
#print axioms HodgePilot.HodgeHom.inverse
#print axioms HodgePilot.QHodgeStructure.doubleDualHom
#print axioms HodgePilot.QHodgeStructure.doubleDualHom_bijective
#print axioms HodgePilot.QHodgeStructure.doubleDualIso
#print axioms HodgePilot.exists_endoOfTensor_eq_proj
#print axioms HodgePilot.coev_one_mem
#print axioms HodgePilot.QHodgeStructure.coevalHom
#print axioms HodgePilot.evalHom_assoc_coevalHom
#print axioms HodgePilot.evalHom_assoc_coevalHom'
#print axioms HodgePilot.baseChange_lid_tensorEquiv
#print axioms HodgePilot.baseChange_rid_tensorEquiv
#print axioms HodgePilot.baseChange_assoc_tensorEquiv
#print axioms HodgePilot.baseChange_map_tensorEquiv
#print axioms HodgePilot.HodgeHom.castWeight
#print axioms HodgePilot.HodgeHom.tensorHom
#print axioms HodgePilot.QHodgeStructure.leftUnitorHom
#print axioms HodgePilot.QHodgeStructure.rightUnitorHom
#print axioms HodgePilot.QHodgeStructure.leftUnitorHom_bijective
#print axioms HodgePilot.QHodgeStructure.rightUnitorHom_bijective
#print axioms HodgePilot.QHodgeStructure.leftUnitorInv
#print axioms HodgePilot.QHodgeStructure.rightUnitorInv
#print axioms HodgePilot.QHodgeStructure.leftUnitorIso
#print axioms HodgePilot.QHodgeStructure.rightUnitorIso
#print axioms HodgePilot.assoc_summand_le
#print axioms HodgePilot.QHodgeStructure.assocHom
#print axioms HodgePilot.QHodgeStructure.assocHom_bijective
#print axioms HodgePilot.QHodgeStructure.assocInv
#print axioms HodgePilot.QHodgeStructure.assocIso
#print axioms HodgePilot.evalHom_assocHom_coevalHom'
#print axioms HodgePilot.evalHom_assocHom_coevalHom
#print axioms HodgePilot.baseChange_comm_tensorEquiv
#print axioms HodgePilot.QHodgeStructure.weightCast_weightCast
#print axioms HodgePilot.QHodgeStructure.weightCast_rfl
#print axioms HodgePilot.HodgeHom.weightCast
#print axioms HodgePilot.map_baseChange_comm_summand
#print axioms HodgePilot.map_baseChange_comm_tensorPiece
#print axioms HodgePilot.QHodgeStructure.braidHom
#print axioms HodgePilot.QHodgeStructure.braidHom_bijective
#print axioms HodgePilot.QHodgeStructure.braidHom_comp_braidHom
#print axioms HodgePilot.QHodgeStructure.braidHom_braidHom
#print axioms HodgePilot.QHodgeStructure.braidIso
#print axioms HodgePilot.QHodgeStructure.braidIso_inv
#print axioms HodgePilot.braidHom_hexagon

/-! Coherence layer: pentagon, triangle, hexagon as morphisms of Hodge
structures; bundled monoidal-category instance at weight 0. -/

#print axioms HodgePilot.assocHom_pentagon_linear
#print axioms HodgePilot.assocHom_pentagon
#print axioms HodgePilot.unitor_triangle_linear
#print axioms HodgePilot.unitor_triangle
#print axioms HodgePilot.braidHom_hexagon_hom
#print axioms HodgePilot.HodgeStructCat.monoidalCategory

/-! Additive layer: Hom groups, preadditive structure, zero object,
binary biproducts — HodgeStructCat n as an additive category. -/

#print axioms HodgePilot.HodgeHom.ext
#print axioms HodgePilot.HodgeHom.instZero
#print axioms HodgePilot.HodgeHom.zero_toLinearMap
#print axioms HodgePilot.HodgeHom.instAdd
#print axioms HodgePilot.HodgeHom.add_toLinearMap
#print axioms HodgePilot.HodgeHom.instNeg
#print axioms HodgePilot.HodgeHom.neg_toLinearMap
#print axioms HodgePilot.HodgeHom.instAddCommGroup
#print axioms HodgePilot.HodgeHom.comp_add
#print axioms HodgePilot.HodgeHom.add_comp
#print axioms HodgePilot.HodgeHom.comp_zero
#print axioms HodgePilot.HodgeHom.zero_comp
#print axioms HodgePilot.HodgeStructCat.preadditive
#print axioms HodgePilot.HodgeStructCat.add_toLinearMap
#print axioms HodgePilot.HodgeStructCat.zero_toLinearMap'
#print axioms HodgePilot.HodgeStructCat.neg_toLinearMap
#print axioms HodgePilot.iSupIndep_prod
#print axioms HodgePilot.iSup_prod_eq_top
#print axioms HodgePilot.isInternal_prod
#print axioms HodgePilot.prodBaseChange
#print axioms HodgePilot.prodBaseChange_tmul
#print axioms HodgePilot.prodBaseChange_tmul_pair
#print axioms HodgePilot.prodBaseChange_symm_tmul
#print axioms HodgePilot.prodBaseChange_sigmaQR
#print axioms HodgePilot.sigmaQR_prodBaseChange_symm
#print axioms HodgePilot.map_sigma_prodPiece
#print axioms HodgePilot.QHodgeStructure.prod
#print axioms HodgePilot.QHodgeStructure.prod_H
#print axioms HodgePilot.prodBaseChange_baseChange_inl
#print axioms HodgePilot.prodBaseChange_baseChange_inr
#print axioms HodgePilot.baseChange_fst
#print axioms HodgePilot.baseChange_snd
#print axioms HodgePilot.QHodgeStructure.inlHom
#print axioms HodgePilot.QHodgeStructure.inrHom
#print axioms HodgePilot.QHodgeStructure.fstHom
#print axioms HodgePilot.QHodgeStructure.sndHom
#print axioms HodgePilot.QHodgeStructure.inlHom_toLinearMap
#print axioms HodgePilot.QHodgeStructure.inrHom_toLinearMap
#print axioms HodgePilot.QHodgeStructure.fstHom_toLinearMap
#print axioms HodgePilot.QHodgeStructure.sndHom_toLinearMap
#print axioms HodgePilot.QHodgeStructure.fstHom_comp_inlHom
#print axioms HodgePilot.QHodgeStructure.sndHom_comp_inrHom
#print axioms HodgePilot.QHodgeStructure.fstHom_comp_inrHom
#print axioms HodgePilot.QHodgeStructure.sndHom_comp_inlHom
#print axioms HodgePilot.QHodgeStructure.inlHom_fstHom_add_inrHom_sndHom
#print axioms HodgePilot.QHodgeStructure.zero
#print axioms HodgePilot.instModuleFinitePUnit
#print axioms HodgePilot.HodgeStructCat.zeroObj
#print axioms HodgePilot.HodgeStructCat.isZero_zeroObj
#print axioms HodgePilot.HodgeStructCat.hasZeroObject
#print axioms HodgePilot.HodgeStructCat.binaryBicone
#print axioms HodgePilot.HodgeStructCat.hasBinaryBiproducts

/-! Abelian layer: strictness for all morphisms, kernel/cokernel/image/
coimage Hodge structures, and the bijective coimage-to-image comparison. -/

#print axioms HodgePilot.sigmaQR_baseChange
#print axioms HodgePilot.sigmaQ_baseChange
#print axioms HodgePilot.HodgeHom.baseChange_proj_comm
#print axioms HodgePilot.HodgeHom.map_H_eq_range_inf
#print axioms DirectSum.IsInternal.comap_of_injective
#print axioms DirectSum.IsInternal.map_of_surjective
#print axioms HodgePilot.map_sigmaQ_comap_baseChange
#print axioms HodgePilot.map_sigmaQ_map_baseChange
#print axioms HodgePilot.subtype_baseChange_injective
#print axioms HodgePilot.ker_baseChange_eq_range
#print axioms HodgePilot.ker_mkQ_baseChange
#print axioms HodgePilot.mkQ_baseChange_surjective
#print axioms HodgePilot.HodgeHom.proj_mem_ker_baseChange
#print axioms HodgePilot.HodgeHom.kernel
#print axioms HodgePilot.HodgeHom.kernel_H
#print axioms HodgePilot.HodgeHom.kernelIncl
#print axioms HodgePilot.HodgeHom.kernelIncl_toLinearMap
#print axioms HodgePilot.HodgeHom.toLinearMap_comp_kernelIncl
#print axioms HodgePilot.HodgeHom.proj_mem_range_baseChange
#print axioms HodgePilot.HodgeHom.cokernel
#print axioms HodgePilot.HodgeHom.cokernel_H
#print axioms HodgePilot.HodgeHom.cokernelProj
#print axioms HodgePilot.HodgeHom.cokernelProj_toLinearMap
#print axioms HodgePilot.HodgeHom.cokernelProj_comp_toLinearMap
#print axioms HodgePilot.range_subtype_baseChange
#print axioms HodgePilot.ker_mkQ_baseChange_subtype
#print axioms HodgePilot.HodgeHom.image
#print axioms HodgePilot.HodgeHom.image_H
#print axioms HodgePilot.HodgeHom.imageIncl
#print axioms HodgePilot.HodgeHom.imageIncl_toLinearMap
#print axioms HodgePilot.HodgeHom.coimage
#print axioms HodgePilot.HodgeHom.coimage_H
#print axioms HodgePilot.HodgeHom.coimageToImageLinear
#print axioms HodgePilot.HodgeHom.coimageToImageLinear_comp_mkQ
#print axioms HodgePilot.HodgeHom.subtype_comp_coimageToImage_comp_mkQ
#print axioms HodgePilot.HodgeHom.subtype_coimageToImage_apply
#print axioms HodgePilot.HodgeHom.coimageToImage
#print axioms HodgePilot.HodgeHom.coimageToImage_toLinearMap
#print axioms HodgePilot.HodgeHom.coimageToImage_bijective

/-! Capstone: kernels and cokernels in the limits API, isomorphism iff
bijective, and the bundled Abelian instance — every weight, every
universe. -/

#print axioms HodgePilot.HodgeHom.kernelLift
#print axioms HodgePilot.HodgeHom.kernelLift_toLinearMap
#print axioms HodgePilot.HodgeHom.kernelIncl_comp_kernelLift
#print axioms HodgePilot.HodgeHom.kernelLift_unique
#print axioms HodgePilot.HodgeHom.cokernelDesc
#print axioms HodgePilot.HodgeHom.cokernelDesc_toLinearMap
#print axioms HodgePilot.HodgeHom.cokernelDesc_comp_cokernelProj
#print axioms HodgePilot.HodgeHom.cokernelDesc_unique
#print axioms HodgePilot.bijective_of_factorization
#print axioms HodgePilot.HodgeStructCat.toLinearMap_congr
#print axioms HodgePilot.HodgeStructCat.kernelObj
#print axioms HodgePilot.HodgeStructCat.kernelι
#print axioms HodgePilot.HodgeStructCat.kernelι_comp
#print axioms HodgePilot.HodgeStructCat.kernelFork
#print axioms HodgePilot.HodgeStructCat.kernelForkIsLimit
#print axioms HodgePilot.HodgeStructCat.hasKernels
#print axioms HodgePilot.HodgeStructCat.cokernelObj
#print axioms HodgePilot.HodgeStructCat.cokernelπ
#print axioms HodgePilot.HodgeStructCat.comp_cokernelπ
#print axioms HodgePilot.HodgeStructCat.cokernelCofork
#print axioms HodgePilot.HodgeStructCat.cokernelCoforkIsColimit
#print axioms HodgePilot.HodgeStructCat.hasCokernels
#print axioms HodgePilot.HodgeStructCat.hasFiniteProducts
#print axioms HodgePilot.HodgeStructCat.iso_hom_toLinearMap_bijective
#print axioms HodgePilot.HodgeStructCat.iso_inv_toLinearMap_bijective
#print axioms HodgePilot.HodgeStructCat.isoOfBijective
#print axioms HodgePilot.HodgeStructCat.isIso_of_bijective
#print axioms HodgePilot.HodgeStructCat.isIso_iff_bijective
#print axioms HodgePilot.HodgeStructCat.kernelι_toLinearMap_injective
#print axioms HodgePilot.HodgeStructCat.range_kernelι_toLinearMap
#print axioms HodgePilot.HodgeStructCat.kernelIso
#print axioms HodgePilot.HodgeStructCat.kernelIso_hom_comp_kernelι
#print axioms HodgePilot.HodgeStructCat.kernel_ι_toLinearMap_injective
#print axioms HodgePilot.HodgeStructCat.range_kernel_ι_toLinearMap
#print axioms HodgePilot.HodgeStructCat.cokernelπ_toLinearMap_surjective
#print axioms HodgePilot.HodgeStructCat.ker_cokernelπ_toLinearMap
#print axioms HodgePilot.HodgeStructCat.cokernelIso
#print axioms HodgePilot.HodgeStructCat.cokernelπ_comp_cokernelIso_inv
#print axioms HodgePilot.HodgeStructCat.cokernel_π_toLinearMap_surjective
#print axioms HodgePilot.HodgeStructCat.ker_cokernel_π_toLinearMap
#print axioms HodgePilot.HodgeStructCat.coimageImageComparison_toLinearMap_bijective
#print axioms HodgePilot.HodgeStructCat.coimageImageComparison_isIso
#print axioms HodgePilot.HodgeStructCat.abelian

/-! Symmetric structure and the fiber functor: braided/symmetric
instances at weight 0; the forgetful functor to ModuleCat ℚ as a
faithful, exact, braided monoidal functor. -/

#print axioms HodgePilot.HodgeStructCat.braidingIso
#print axioms HodgePilot.HodgeStructCat.braidingIso_hom_toLinearMap
#print axioms HodgePilot.HodgeStructCat.braidedCategory
#print axioms HodgePilot.HodgeStructCat.symmetricCategory
#print axioms HodgePilot.HodgeStructCat.fiberFunctor
#print axioms HodgePilot.HodgeStructCat.fiberFunctorCoreMonoidal
#print axioms HodgePilot.HodgeStructCat.fiberFunctorMonoidal
#print axioms HodgePilot.HodgeStructCat.fiberFunctorBraided
#print axioms HodgePilot.HodgeStructCat.fiberFunctor_faithful
#print axioms HodgePilot.HodgeStructCat.toModuleCat_additive
#print axioms HodgePilot.HodgeStructCat.map_kernelι_comp
#print axioms HodgePilot.HodgeStructCat.mapKernelForkIsLimit
#print axioms HodgePilot.HodgeStructCat.toModuleCat_preservesKernels
#print axioms HodgePilot.HodgeStructCat.map_comp_cokernelπ
#print axioms HodgePilot.HodgeStructCat.mapCokernelCoforkIsColimit
#print axioms HodgePilot.HodgeStructCat.toModuleCat_preservesCokernels
#print axioms HodgePilot.HodgeStructCat.toModuleCat_preservesFiniteLimits
#print axioms HodgePilot.HodgeStructCat.toModuleCat_preservesFiniteColimits

/-! Graded total category: all weights in one symmetric monoidal
category, weight as data (no casts); every object rigid/dualizable
(bundled RigidCategory instance); inclusion and fiber functors. -/

#print axioms HodgePilot.oneTmul_injective
#print axioms HodgePilot.tensorPiece_map_le
#print axioms HodgePilot.HodgeStruct.of
#print axioms HodgePilot.HodgeStruct.Hom.ext'
#print axioms HodgePilot.HodgeStruct.Hom.id
#print axioms HodgePilot.HodgeStruct.Hom.comp
#print axioms HodgePilot.HodgeStruct.Hom.comp_id
#print axioms HodgePilot.HodgeStruct.Hom.id_comp
#print axioms HodgePilot.HodgeStruct.Hom.comp_assoc
#print axioms HodgePilot.HodgeStruct.category
#print axioms HodgePilot.HodgeStruct.hom_ext
#print axioms HodgePilot.HodgeStruct.id_toLinearMap
#print axioms HodgePilot.HodgeStruct.comp_toLinearMap
#print axioms HodgePilot.HodgeStruct.homZero
#print axioms HodgePilot.HodgeStruct.zero_toLinearMap
#print axioms HodgePilot.HodgeStruct.toLinearMap_eq_zero_of_weight_ne
#print axioms HodgePilot.HodgeStruct.eq_zero_of_weight_ne
#print axioms HodgePilot.HodgeStruct.tensorObj
#print axioms HodgePilot.HodgeStruct.Hom.tensor
#print axioms HodgePilot.HodgeStruct.Hom.tensor_toLinearMap
#print axioms HodgePilot.HodgeStruct.unitObj
#print axioms HodgePilot.HodgeStruct.assocHom
#print axioms HodgePilot.HodgeStruct.assocInv
#print axioms HodgePilot.HodgeStruct.assocIso
#print axioms HodgePilot.HodgeStruct.leftUnitorHom
#print axioms HodgePilot.HodgeStruct.leftUnitorInv
#print axioms HodgePilot.HodgeStruct.leftUnitorIso
#print axioms HodgePilot.HodgeStruct.rightUnitorHom
#print axioms HodgePilot.HodgeStruct.rightUnitorInv
#print axioms HodgePilot.HodgeStruct.rightUnitorIso
#print axioms HodgePilot.HodgeStruct.monoidalCategory
#print axioms HodgePilot.HodgeStruct.braidHom
#print axioms HodgePilot.HodgeStruct.braidingIso
#print axioms HodgePilot.HodgeStruct.braidedCategory
#print axioms HodgePilot.HodgeStruct.symmetricCategory
#print axioms HodgePilot.HodgeStruct.Hom.ofHodgeHom
#print axioms HodgePilot.HodgeStruct.incl
#print axioms HodgePilot.HodgeStruct.incl_faithful
#print axioms HodgePilot.HodgeStruct.inclCoreMonoidal
#print axioms HodgePilot.HodgeStruct.inclMonoidal
#print axioms HodgePilot.HodgeStruct.inclBraided
#print axioms HodgePilot.HodgeStruct.toModuleCat
#print axioms HodgePilot.HodgeStruct.toModuleCat_obj
#print axioms HodgePilot.HodgeStruct.toModuleCat_map
#print axioms HodgePilot.HodgeStruct.toModuleCat_faithful
#print axioms HodgePilot.HodgeStruct.incl_comp_toModuleCat
#print axioms HodgePilot.HodgeStruct.toModuleCatCoreMonoidal
#print axioms HodgePilot.HodgeStruct.toModuleCatMonoidal
#print axioms HodgePilot.HodgeStruct.toModuleCatBraided
#print axioms HodgePilot.HodgeStruct.dualObj
#print axioms HodgePilot.HodgeStruct.evalHom
#print axioms HodgePilot.HodgeStruct.coevalHom
#print axioms HodgePilot.HodgeStruct.exactPairing
#print axioms HodgePilot.HodgeStruct.hasRightDual
#print axioms HodgePilot.HodgeStruct.rightRigidCategory
#print axioms HodgePilot.HodgeStruct.rigidCategory

/-! Internality infrastructure for finitely-supported graded constructions. -/

#print axioms HodgePilot.iSupIndep_sigma_of_le
#print axioms HodgePilot.iSupIndep_prod_of_le
#print axioms HodgePilot.biSup_fiber_snd
#print axioms HodgePilot.biSup_fiber_fst
#print axioms HodgePilot.biSup_fiber_comp
#print axioms HodgePilot.biSup_fiber_add
#print axioms HodgePilot.lof_injective
#print axioms HodgePilot.iSupIndep_range_lof
#print axioms HodgePilot.iSup_range_lof_eq_top
#print axioms HodgePilot.isInternal_range_lof
#print axioms HodgePilot.iSupIndep_map_of_injective
#print axioms HodgePilot.directSumPiece
#print axioms HodgePilot.directSumPiece_def
#print axioms HodgePilot.mem_directSumPiece_iff
#print axioms HodgePilot.directSumPiece_eq_iInf_comap
#print axioms HodgePilot.directSumPiece_congr
#print axioms HodgePilot.directSumPiece_eq_bot
#print axioms HodgePilot.iSupIndep_map_lof_prod
#print axioms HodgePilot.iSupIndep_directSumPiece
#print axioms HodgePilot.iSup_directSumPiece_eq_top
#print axioms HodgePilot.isInternal_directSumPiece
#print axioms HodgePilot.directSumPiece_map_of_comm
#print axioms HodgePilot.isInternal_biSup_fiber_add
#print axioms HodgePilot.moduleFinite_directSum
#print axioms HodgePilot.moduleFinite_directSum_of_finite
#print axioms HodgePilot.finite_conv_support
#print axioms HodgePilot.subsingleton_directSum
#print axioms HodgePilot.finite_not_subsingleton_conv
#print axioms HodgePilot.directSumBaseChange
#print axioms HodgePilot.directSumBaseChange_tmul_lof
#print axioms HodgePilot.directSumBaseChange_symm_lof_tmul
#print axioms HodgePilot.directSumBaseChange_tmul_apply
#print axioms HodgePilot.sigmaDiag
#print axioms HodgePilot.sigmaDiag_lof
#print axioms HodgePilot.sigmaDiag_apply
#print axioms HodgePilot.sigmaDiag_sigmaDiag
#print axioms HodgePilot.directSumBaseChange_sigmaQR
#print axioms HodgePilot.sigmaQR_directSumBaseChange_symm
#print axioms HodgePilot.sigmaDiag_mem_directSumPiece
#print axioms HodgePilot.map_sigma_directSumPiece

/-! Design B core: finitely-supported weight families, abelian componentwise. -/

#print axioms HodgePilot.HodgeFamily.of
#print axioms HodgePilot.HodgeFamily.of_component
#print axioms HodgePilot.HodgeFamily.ext_component
#print axioms HodgePilot.HodgeFamily.category
#print axioms HodgePilot.HodgeFamily.hom_ext
#print axioms HodgePilot.HodgeFamily.id_apply
#print axioms HodgePilot.HodgeFamily.comp_apply
#print axioms HodgePilot.HodgeFamily.eval
#print axioms HodgePilot.HodgeFamily.eval_obj
#print axioms HodgePilot.HodgeFamily.eval_map
#print axioms HodgePilot.HodgeFamily.preadditive
#print axioms HodgePilot.HodgeFamily.add_apply
#print axioms HodgePilot.HodgeFamily.zero_apply
#print axioms HodgePilot.HodgeFamily.neg_apply
#print axioms HodgePilot.HodgeFamily.zeroObj
#print axioms HodgePilot.HodgeFamily.isZero_zeroObj
#print axioms HodgePilot.HodgeFamily.hasZeroObject
#print axioms HodgePilot.HodgeFamily.biprodObj
#print axioms HodgePilot.HodgeFamily.binaryBicone
#print axioms HodgePilot.HodgeFamily.hasBinaryBiproducts
#print axioms HodgePilot.HodgeFamily.toLinearMap_congr_apply
#print axioms HodgePilot.HodgeFamily.kernelObj
#print axioms HodgePilot.HodgeFamily.kernelι
#print axioms HodgePilot.HodgeFamily.kernelι_comp
#print axioms HodgePilot.HodgeFamily.kernelFork
#print axioms HodgePilot.HodgeFamily.kernelForkIsLimit
#print axioms HodgePilot.HodgeFamily.hasKernels
#print axioms HodgePilot.HodgeFamily.cokernelObj
#print axioms HodgePilot.HodgeFamily.cokernelπ
#print axioms HodgePilot.HodgeFamily.comp_cokernelπ
#print axioms HodgePilot.HodgeFamily.cokernelCofork
#print axioms HodgePilot.HodgeFamily.cokernelCoforkIsColimit
#print axioms HodgePilot.HodgeFamily.hasCokernels
#print axioms HodgePilot.HodgeFamily.hasFiniteProducts
#print axioms HodgePilot.HodgeFamily.componentIso
#print axioms HodgePilot.HodgeFamily.iso_hom_component_bijective
#print axioms HodgePilot.HodgeFamily.iso_inv_component_bijective
#print axioms HodgePilot.HodgeFamily.isoOfBijective
#print axioms HodgePilot.HodgeFamily.isIso_of_bijective
#print axioms HodgePilot.HodgeFamily.kernelIso
#print axioms HodgePilot.HodgeFamily.kernelIso_hom_comp_kernelι
#print axioms HodgePilot.HodgeFamily.kernel_ι_component_injective
#print axioms HodgePilot.HodgeFamily.range_kernel_ι_component
#print axioms HodgePilot.HodgeFamily.cokernelIso
#print axioms HodgePilot.HodgeFamily.cokernelπ_comp_cokernelIso_inv
#print axioms HodgePilot.HodgeFamily.cokernel_π_component_surjective
#print axioms HodgePilot.HodgeFamily.ker_cokernel_π_component
#print axioms HodgePilot.HodgeFamily.coimageImageComparison_component_bijective
#print axioms HodgePilot.HodgeFamily.coimageImageComparison_isIso
#print axioms HodgePilot.HodgeFamily.abelian
#print axioms HodgePilot.HodgeHom.weightCastHom
#print axioms HodgePilot.HodgeHom.weightCastHom_toLinearMap
#print axioms HodgePilot.HodgeFamily.singleObj
#print axioms HodgePilot.HodgeFamily.singleObj_component_self
#print axioms HodgePilot.HodgeFamily.singleObj_component_of_ne
#print axioms HodgePilot.HodgeFamily.isZero_singleObj_component
#print axioms HodgePilot.HodgeFamily.weightCastHom_id
#print axioms HodgePilot.HodgeFamily.singleMap
#print axioms HodgePilot.HodgeFamily.singleMap_apply_self
#print axioms HodgePilot.HodgeFamily.singleMap_apply_of_ne
#print axioms HodgePilot.HodgeFamily.single
#print axioms HodgePilot.HodgeFamily.single_faithful
#print axioms HodgePilot.HodgeFamily.eval_obj_single
#print axioms HodgePilot.HodgeFamily.singleObj_component_pos
#print axioms HodgePilot.HodgeFamily.singleMap_apply_pos
#print axioms HodgePilot.HodgeStruct.Hom.toFixed
#print axioms HodgePilot.HodgeStruct.Hom.toFixed_toLinearMap
#print axioms HodgePilot.HodgeStruct.Hom.toFixed_comp
#print axioms HodgePilot.HodgeStruct.Hom.toFixed_comp_eq_zero
#print axioms HodgePilot.HodgeFamily.ofTotalObj
#print axioms HodgePilot.HodgeFamily.ofTotalObj_component_pos
#print axioms HodgePilot.HodgeFamily.ofTotalObj_component_self
#print axioms HodgePilot.HodgeFamily.ofTotalObj_component_of_ne
#print axioms HodgePilot.HodgeFamily.isZero_ofTotalObj_component
#print axioms HodgePilot.HodgeFamily.ofTotalMap
#print axioms HodgePilot.HodgeFamily.ofTotalMap_apply_pos
#print axioms HodgePilot.HodgeFamily.ofTotalMap_apply_of_ne_left
#print axioms HodgePilot.HodgeFamily.ofTotalMap_apply_of_ne_right
#print axioms HodgePilot.HodgeFamily.ofTotal
#print axioms HodgePilot.HodgeFamily.ofTotal_faithful
#print axioms HodgePilot.HodgeFamily.single_obj_eq_ofTotal_obj
#print axioms HodgePilot.HodgeFamily.single_map_eq_ofTotal_map
#print axioms HodgePilot.HodgeFamily.single_eq_incl_comp_ofTotal
#print axioms HodgePilot.HodgeFamily.toModuleCat
#print axioms HodgePilot.HodgeFamily.toModuleCat_obj
#print axioms HodgePilot.HodgeFamily.toModuleCat_map
#print axioms HodgePilot.HodgeFamily.toModuleCat_faithful

/-! Convolution tensor on GradedFin: abelian AND monoidal at once. -/

#print axioms HodgePilot.ConvIndex
#print axioms HodgePilot.lof_cast_eq
#print axioms HodgePilot.heq_tmul_right
#print axioms HodgePilot.heq_tmul_left
#print axioms HodgePilot.heq_lof_conv
#print axioms HodgePilot.heq_lof_conv₂
#print axioms HodgePilot.heq_lof_conv₂'
#print axioms HodgePilot.lof_bijective_of_subsingleton
#print axioms HodgePilot.lequivOfComponents
#print axioms HodgePilot.lequivOfComponents_lof
#print axioms HodgePilot.baseChange_lof_eq
#print axioms HodgePilot.directSumBaseChange_baseChange_lmap
#print axioms HodgePilot.HodgeFamily.convCarrier
#print axioms HodgePilot.HodgeFamily.convStr
#print axioms HodgePilot.HodgeFamily.convCarrier_support_finite
#print axioms HodgePilot.HodgeFamily.instModuleFiniteConvTotal
#print axioms HodgePilot.HodgeFamily.convStrTotal
#print axioms HodgePilot.HodgeFamily.convStrTotal_H
#print axioms HodgePilot.HodgeFamily.tensorObj_finite_support
#print axioms HodgePilot.HodgeFamily.tensorObj
#print axioms HodgePilot.HodgeFamily.tensorObj_component
#print axioms HodgePilot.HodgeFamily.convHom
#print axioms HodgePilot.HodgeFamily.convHom_toLinearMap
#print axioms HodgePilot.HodgeFamily.tensorHom
#print axioms HodgePilot.HodgeFamily.tensorHom_apply_toLinearMap
#print axioms HodgePilot.HodgeFamily.tensor_id
#print axioms HodgePilot.HodgeFamily.tensor_comp
#print axioms HodgePilot.HodgeFamily.unitObj
#print axioms HodgePilot.HodgeFamily.unitη
#print axioms HodgePilot.HodgeFamily.unitη_bijective
#print axioms HodgePilot.HodgeFamily.unit_component_subsingleton
#print axioms HodgePilot.HodgeFamily.unitOne
#print axioms HodgePilot.HodgeFamily.unitGen
#print axioms HodgePilot.HodgeFamily.one_tmul_unitGen_mem
#print axioms HodgePilot.HodgeFamily.tensorHom_apply_lof
#print axioms HodgePilot.HodgeFamily.leftUnitIdx
#print axioms HodgePilot.HodgeFamily.convCarrier_unit_left_subsingleton
#print axioms HodgePilot.HodgeFamily.leftUnitorInvLin
#print axioms HodgePilot.HodgeFamily.leftUnitorInvLin_apply
#print axioms HodgePilot.HodgeFamily.leftUnitorInvLin_baseChange
#print axioms HodgePilot.HodgeFamily.leftUnitorInvHom
#print axioms HodgePilot.HodgeFamily.leftUnitorInvLin_bijective
#print axioms HodgePilot.HodgeFamily.leftUnitorInv
#print axioms HodgePilot.HodgeFamily.leftUnitor
#print axioms HodgePilot.HodgeFamily.leftUnitor_inv
#print axioms HodgePilot.HodgeFamily.rightUnitIdx
#print axioms HodgePilot.HodgeFamily.convCarrier_unit_right_subsingleton
#print axioms HodgePilot.HodgeFamily.rightUnitorInvLin
#print axioms HodgePilot.HodgeFamily.rightUnitorInvLin_apply
#print axioms HodgePilot.HodgeFamily.rightUnitorInvLin_baseChange
#print axioms HodgePilot.HodgeFamily.rightUnitorInvHom
#print axioms HodgePilot.HodgeFamily.rightUnitorInvLin_bijective
#print axioms HodgePilot.HodgeFamily.rightUnitorInv
#print axioms HodgePilot.HodgeFamily.rightUnitor
#print axioms HodgePilot.HodgeFamily.rightUnitor_inv
#print axioms HodgePilot.HodgeFamily.leftUnitorInv_naturality
#print axioms HodgePilot.HodgeFamily.rightUnitorInv_naturality
#print axioms HodgePilot.HodgeFamily.leftUnitor_naturality
#print axioms HodgePilot.HodgeFamily.rightUnitor_naturality
#print axioms HodgePilot.HodgeFamily.assocMid
#print axioms HodgePilot.HodgeFamily.assocIdxFst
#print axioms HodgePilot.HodgeFamily.assocIdxSnd
#print axioms HodgePilot.HodgeFamily.assocIdxFstInv
#print axioms HodgePilot.HodgeFamily.assocIdxSndInv
#print axioms HodgePilot.HodgeFamily.assocRegroupHom
#print axioms HodgePilot.HodgeFamily.assocRegroupInv
#print axioms HodgePilot.HodgeFamily.assocRegroupHom_lof
#print axioms HodgePilot.HodgeFamily.assocRegroupInv_lof
#print axioms HodgePilot.HodgeFamily.assocRegroupInv_comp_assocRegroupHom
#print axioms HodgePilot.HodgeFamily.assocRegroupHom_comp_assocRegroupInv
#print axioms HodgePilot.HodgeFamily.assocCarrierEquiv
#print axioms HodgePilot.HodgeFamily.assocCarrierEquiv_lof
#print axioms HodgePilot.HodgeFamily.assoc_baseChange_generator
#print axioms HodgePilot.HodgeFamily.assocCarrierEquiv_maps_pieces
#print axioms HodgePilot.HodgeFamily.associatorHomAux
#print axioms HodgePilot.HodgeFamily.associatorHom
#print axioms HodgePilot.HodgeFamily.associatorHom_bijective
#print axioms HodgePilot.HodgeFamily.associator
#print axioms HodgePilot.HodgeFamily.associator_hom
#print axioms HodgePilot.HodgeFamily.associatorHom_apply
#print axioms HodgePilot.HodgeFamily.tensor_ext
#print axioms HodgePilot.HodgeFamily.tensor_left_ext
#print axioms HodgePilot.HodgeFamily.tensor_left_left_ext
#print axioms HodgePilot.HodgeFamily.tensorHom_apply_lof_tmul
#print axioms HodgePilot.HodgeFamily.associator_naturality
#print axioms HodgePilot.HodgeFamily.pentagon_aux
#print axioms HodgePilot.HodgeFamily.triangle_aux
#print axioms HodgePilot.HodgeFamily.triangle_hom
#print axioms HodgePilot.HodgeFamily.monoidalCategoryStruct
#print axioms HodgePilot.HodgeFamily.monoidalCategory
#print axioms HodgePilot.HodgeFamily.swapIdx
#print axioms HodgePilot.HodgeFamily.braidLin
#print axioms HodgePilot.HodgeFamily.braidLin_lof
#print axioms HodgePilot.HodgeFamily.braidLin_lof_tmul
#print axioms HodgePilot.HodgeFamily.braid_baseChange_lof
#print axioms HodgePilot.HodgeFamily.braidLin_maps_pieces
#print axioms HodgePilot.HodgeFamily.braidingHomAux
#print axioms HodgePilot.HodgeFamily.braidingHom
#print axioms HodgePilot.HodgeFamily.braidingHom_apply_lof_tmul
#print axioms HodgePilot.HodgeFamily.braid_braid
#print axioms HodgePilot.HodgeFamily.braiding
#print axioms HodgePilot.HodgeFamily.braiding_hom
#print axioms HodgePilot.HodgeFamily.braiding_inv
#print axioms HodgePilot.HodgeFamily.braiding_naturality_right
#print axioms HodgePilot.HodgeFamily.braiding_naturality_left
#print axioms HodgePilot.HodgeFamily.hexagon_forward_aux
#print axioms HodgePilot.HodgeFamily.braidedCategory
#print axioms HodgePilot.HodgeFamily.symmetricCategory

/-! Semisimplicity from polarizations: the splitting theorem. -/

#print axioms HodgePilot.SubHodge
#print axioms HodgePilot.SubHodge.mem_baseChange_iff
#print axioms HodgePilot.QHodgeStructure.sub
#print axioms HodgePilot.QHodgeStructure.sub_H
#print axioms HodgePilot.SubHodge.mem_sub_H_iff
#print axioms HodgePilot.SubHodge.incl
#print axioms HodgePilot.SubHodge.incl_toLinearMap
#print axioms HodgePilot.SubHodge.baseChange_eq_biSup
#print axioms HodgePilot.SubHodge.ofBiSup
#print axioms HodgePilot.SubHodge.ofKernel
#print axioms HodgePilot.SubHodge.ofImage
#print axioms HodgePilot.restrict_baseChangeℂ
#print axioms HodgePilot.baseChangeℂ_sigmaQ_sigmaQ
#print axioms HodgePilot.baseChangeℂ_pairing_eq_zero
#print axioms HodgePilot.forall_baseChange_pairing_one_tmul
#print axioms Submodule.baseChange_sup
#print axioms Submodule.baseChange_sup_of_codisjoint
#print axioms HodgePilot.Polarization.isRefl
#print axioms HodgePilot.Polarization.apply_proj_right
#print axioms HodgePilot.Polarization.apply_proj_left
#print axioms HodgePilot.Polarization.baseChange_separating
#print axioms HodgePilot.Polarization.restrict_nondegenerate
#print axioms HodgePilot.Polarization.isCompl_orthogonal
#print axioms HodgePilot.Polarization.restrict
#print axioms HodgePilot.Polarization.baseChange_orthogonal
#print axioms HodgePilot.Polarization.proj_mem_orthogonal
#print axioms HodgePilot.Polarization.orthoComplement
#print axioms HodgePilot.Polarization.orthoComplement_toSubmodule
#print axioms HodgePilot.Polarization.restrictOrtho
#print axioms HodgePilot.Polarization.sumHom
#print axioms HodgePilot.Polarization.sumHom_bijective
#print axioms HodgePilot.Polarization.splitIso
#print axioms HodgePilot.Polarization.hermitian_re_nonneg
#print axioms HodgePilot.prodBilinForm
#print axioms HodgePilot.prodBilinForm_apply
#print axioms HodgePilot.prodBilinForm_baseChangeℂ
#print axioms HodgePilot.Polarization.prod

/-! The neutral-Tannakian class proposal and its honest instances. -/

#print axioms HodgePilot.FiberFunctor
#print axioms HodgePilot.NeutralTannakianCategory
#print axioms HodgePilot.HodgeHom.instSMul
#print axioms HodgePilot.HodgeHom.smul_toLinearMap
#print axioms HodgePilot.HodgeHom.instModule
#print axioms HodgePilot.HodgeStructCat.linear
#print axioms HodgePilot.HodgeStructCat.toModuleCat_linear
#print axioms HodgePilot.HodgeStructCat.monoidalPreadditive
#print axioms HodgePilot.HodgeStructCat.monoidalLinear
#print axioms HodgePilot.HodgeStructCat.endUnitScalar
#print axioms HodgePilot.HodgeStructCat.endUnitScalar_algebraMap
#print axioms HodgePilot.HodgeStructCat.bijective_algebraMap_end_unit
#print axioms HodgePilot.HodgeStructCat.endUnitAlgEquiv
#print axioms HodgePilot.HodgeStructCat.dualObj
#print axioms HodgePilot.HodgeStructCat.dualEval
#print axioms HodgePilot.HodgeStructCat.dualCoeval
#print axioms HodgePilot.HodgeStructCat.exactPairing
#print axioms HodgePilot.HodgeStructCat.hasRightDual
#print axioms HodgePilot.HodgeStructCat.rightRigidCategory
#print axioms HodgePilot.HodgeStructCat.rigidCategory
#print axioms HodgePilot.HodgeStructCat.instFiberFunctor
#print axioms HodgePilot.HodgeStructCat.neutralTannakian
#print axioms HodgePilot.HodgeFamily.linear
#print axioms HodgePilot.HodgeFamily.eval_linear

/-! Algebraic cycles (summit-1, block 9, stage 1): the graded cycle
groups, free abelian on codimension-p points over Noetherian schemes,
pushforward along closed immersions, degree on zero-cycles. -/

#print axioms HodgePilot.Scheme.Cycle
#print axioms HodgePilot.Scheme.Cycle.single
#print axioms HodgePilot.Scheme.Cycle.single_apply
#print axioms HodgePilot.Scheme.Cycle.support_single_subset
#print axioms HodgePilot.Scheme.codim
#print axioms HodgePilot.Scheme.dimClosure
#print axioms HodgePilot.Scheme.codim_eq_ringKrullDim_stalk
#print axioms HodgePilot.Scheme.codim_genericPoint
#print axioms HodgePilot.Scheme.cyclesOfCodim
#print axioms HodgePilot.Scheme.cyclesOfDim
#print axioms HodgePilot.Scheme.mem_cyclesOfCodim_iff
#print axioms HodgePilot.Scheme.mem_cyclesOfDim_iff
#print axioms HodgePilot.Scheme.single_mem_cyclesOfCodim
#print axioms HodgePilot.Scheme.single_mem_cyclesOfDim
#print axioms HodgePilot.Scheme.Cycle.finite_support
#print axioms HodgePilot.Scheme.Cycle.finite_support_of_isNoetherian
#print axioms HodgePilot.Scheme.Cycle.toFinsupp
#print axioms HodgePilot.Scheme.Cycle.toFinsupp_apply
#print axioms HodgePilot.Scheme.Cycle.toFinsupp_symm_apply
#print axioms HodgePilot.Scheme.Cycle.toFinsupp_single
#print axioms HodgePilot.Scheme.cyclesOfCodimEquiv
#print axioms HodgePilot.Scheme.cyclesOfCodimEquivFreeAbelian
#print axioms HodgePilot.Scheme.Hom.residueDegree
#print axioms HodgePilot.Scheme.Hom.residueDegree_id
#print axioms HodgePilot.Scheme.Cycle.map
#print axioms HodgePilot.Scheme.Cycle.map_apply
#print axioms HodgePilot.Scheme.Cycle.map_id
#print axioms HodgePilot.Scheme.Cycle.map_add
#print axioms HodgePilot.Scheme.Hom.residueFieldMap_surjective
#print axioms HodgePilot.Scheme.Hom.residueFieldMap_bijective
#print axioms HodgePilot.Scheme.Hom.residueDegree_eq_one_of_isClosedImmersion
#print axioms HodgePilot.Scheme.dimClosure_map
#print axioms HodgePilot.Scheme.residueFieldDegreeOver
#print axioms HodgePilot.Scheme.Cycle.map_single
#print axioms HodgePilot.Scheme.Cycle.map_mem_cyclesOfDim
#print axioms HodgePilot.Scheme.Cycle.weightedDegree
#print axioms HodgePilot.Scheme.Cycle.weightedDegree_single
#print axioms HodgePilot.Scheme.Cycle.degree
#print axioms HodgePilot.Scheme.Cycle.degree_single

/-! Comodules (reconstruction campaign, stage 1): right comodules over a
coalgebra — the representation-theoretic substrate for Tannaka
reconstruction; no comodule API previously existed in Mathlib. -/

#print axioms HodgePilot.ComoduleStruct
#print axioms HodgePilot.Comodule
#print axioms HodgePilot.ComoduleStruct.ext
#print axioms HodgePilot.Comodule.Repr
#print axioms HodgePilot.Comodule.Repr.arbitrary
#print axioms HodgePilot.Comodule.ext
#print axioms HodgePilot.Comodule.coaction_counit_apply
#print axioms HodgePilot.Comodule.lTensor_counit_coaction
#print axioms HodgePilot.Comodule.coaction_coassoc_apply
#print axioms HodgePilot.Comodule.assoc_rTensor_coaction
#print axioms HodgePilot.Comodule.coaction_coassoc'
#print axioms HodgePilot.Comodule.sum_counit_smul
#print axioms HodgePilot.Comodule.sum_tmul_counit_eq
#print axioms HodgePilot.Comodule.sum_tmul_tmul_eq
#print axioms HodgePilot.Comodule.regular
#print axioms HodgePilot.Comodule.coaction_eq_comul
#print axioms HodgePilot.ComodHom
#print axioms HodgePilot.ComodHom.funLike
#print axioms HodgePilot.ComodHom.linearMapClass
#print axioms HodgePilot.ComodHom.coe_mk
#print axioms HodgePilot.ComodHom.toLinearMap_eq_coe
#print axioms HodgePilot.ComodHom.coe_toLinearMap
#print axioms HodgePilot.ComodHom.toLinearMap_injective
#print axioms HodgePilot.ComodHom.ext
#print axioms HodgePilot.ComodHom.congr_fun
#print axioms HodgePilot.ComodHom.coaction_comm_apply
#print axioms HodgePilot.ComodHom.id
#print axioms HodgePilot.ComodHom.coe_id
#print axioms HodgePilot.ComodHom.id_apply
#print axioms HodgePilot.ComodHom.id_toLinearMap
#print axioms HodgePilot.ComodHom.comp
#print axioms HodgePilot.ComodHom.coe_comp
#print axioms HodgePilot.ComodHom.comp_apply
#print axioms HodgePilot.ComodHom.comp_toLinearMap
#print axioms HodgePilot.ComodHom.id_comp
#print axioms HodgePilot.ComodHom.comp_id
#print axioms HodgePilot.ComodHom.comp_assoc
#print axioms HodgePilot.Comodule.Repr.induced
#print axioms HodgePilot.Comodule.base
#print axioms HodgePilot.Comodule.base_coaction_apply
#print axioms HodgePilot.ComoduleStruct.corestrict
#print axioms HodgePilot.ComoduleStruct.corestrict_coaction
#print axioms HodgePilot.ComoduleStruct.corestrict_id
#print axioms HodgePilot.ComoduleStruct.corestrict_comp
#print axioms HodgePilot.ComodHom.corestrict
#print axioms HodgePilot.ComodHom.coe_corestrict
#print axioms HodgePilot.Comodule.corestrict
#print axioms HodgePilot.Comodule.corestrict_coaction
#print axioms HodgePilot.Comodule.corestrict_id
#print axioms HodgePilot.IsCoactionInvariant
#print axioms HodgePilot.IsCoactionInvariant.coactionRestrict
#print axioms HodgePilot.IsCoactionInvariant.rTensor_subtype_comp_coactionRestrict
#print axioms HodgePilot.IsCoactionInvariant.rTensor_subtype_coactionRestrict
#print axioms HodgePilot.IsCoactionInvariant.comoduleStruct
#print axioms HodgePilot.IsCoactionInvariant.comodule
#print axioms HodgePilot.ComodHom.isCoactionInvariant_ker

/-! Chow stage 2a: order of vanishing at codimension-one points and the divisor of a rational function. -/

#print axioms HodgePilot.krullDimLE_one_quotient
#print axioms HodgePilot.Scheme.point_le_antisymm
#print axioms HodgePilot.Scheme.specializes_of_covby
#print axioms HodgePilot.Scheme.generizationPt
#print axioms HodgePilot.Scheme.fromSpecStalk_generizationPt
#print axioms HodgePilot.Scheme.le_fromSpecStalk_apply
#print axioms HodgePilot.Scheme.fromSpecStalk_apply_le
#print axioms HodgePilot.Scheme.eq_generizationPt_or_eq_closedPoint
#print axioms HodgePilot.Scheme.krullDimLE_one_stalkQuotient
#print axioms HodgePilot.Scheme.Hom.residueFieldMap_bijective_of_surjectiveOnStalks
#print axioms HodgePilot.Scheme.residueFieldEquivGenerization
#print axioms HodgePilot.Scheme.ordAt
#print axioms HodgePilot.Scheme.ordAt_apply
#print axioms HodgePilot.Scheme.ordAt_ne_zero
#print axioms HodgePilot.Scheme.divFun
#print axioms HodgePilot.Scheme.divFun_apply_of_covby
#print axioms HodgePilot.Scheme.divFun_apply_of_not_covby
#print axioms HodgePilot.Scheme.support_divFun_subset
#print axioms HodgePilot.Scheme.divFun_zero
#print axioms HodgePilot.Scheme.divFun_one
#print axioms HodgePilot.Scheme.divFun_mul
#print axioms HodgePilot.Scheme.divFun_inv
#print axioms HodgePilot.Scheme.divFun_ne_zero_iff
#print axioms HodgePilot.Scheme.divFun_div
#print axioms HodgePilot.Scheme.divFun_pow
#print axioms HodgePilot.Scheme.finite_support_divFun_mul
#print axioms HodgePilot.Scheme.finite_support_divFun_div
#print axioms HodgePilot.Scheme.div
#print axioms HodgePilot.Scheme.div_apply
#print axioms HodgePilot.Scheme.div_apply_of_covby
#print axioms HodgePilot.Scheme.div_apply_of_not_covby
#print axioms HodgePilot.Scheme.div_zero_fun
#print axioms HodgePilot.Scheme.div_one
#print axioms HodgePilot.Scheme.div_mul
#print axioms HodgePilot.Scheme.div_div
#print axioms HodgePilot.Scheme.div_inv
#print axioms HodgePilot.Scheme.support_div
#print axioms HodgePilot.Scheme.support_div_subset

/-! Chow stage 2b: local finiteness of div, rational equivalence, and the Chow group CH^p. -/

#print axioms HodgePilot.ordFrac_algebraMap_eq_one_of_isUnit
#print axioms HodgePilot.commRingCat_hom_apply
#print axioms HodgePilot.commRingCatIsoToRingEquiv_apply
#print axioms HodgePilot.Scheme.stalkSpecializes_stalkMap_stalkIso
#print axioms HodgePilot.Scheme.stalkSpecializes_stalkMap_stalkIso_apply
#print axioms HodgePilot.Scheme.residueFieldCongr_residue_apply
#print axioms HodgePilot.Scheme.residueFieldMap_residue_apply
#print axioms HodgePilot.Scheme.residueFieldIso_residue_apply
#print axioms HodgePilot.Scheme.residue_localization_algebraMap
#print axioms HodgePilot.Scheme.residueFieldEquivGenerization_residue
#print axioms HodgePilot.Scheme.ordAt_residue_stalkSpecializes_of_isUnit
#print axioms HodgePilot.Scheme.finite_setOf_covby_mem_closed
#print axioms HodgePilot.Scheme.support_divFun_finite
#print axioms HodgePilot.Scheme.divCycle
#print axioms HodgePilot.Scheme.divCycle_eq_div
#print axioms HodgePilot.Scheme.divCycle_apply
#print axioms HodgePilot.Scheme.divCycle_apply_of_covby
#print axioms HodgePilot.Scheme.divCycle_apply_of_not_covby
#print axioms HodgePilot.Scheme.divCycle_one
#print axioms HodgePilot.Scheme.divCycle_mul
#print axioms HodgePilot.Scheme.divCycle_inv
#print axioms HodgePilot.Scheme.divCycle_div
#print axioms HodgePilot.Scheme.support_divCycle
#print axioms HodgePilot.Scheme.support_divCycle_subset
#print axioms HodgePilot.Scheme.support_divCycle_finite
#print axioms HodgePilot.Scheme.divCycle_congr
#print axioms HodgePilot.Scheme.divHom
#print axioms HodgePilot.Scheme.divHom_apply
#print axioms HodgePilot.Scheme.rationallyTrivial
#print axioms HodgePilot.Scheme.rationallyTrivial_le_cyclesOfCodim
#print axioms HodgePilot.Scheme.divCycle_mem_rationallyTrivial
#print axioms HodgePilot.Scheme.ChowGroup
#print axioms HodgePilot.Scheme.cycleClass
#print axioms HodgePilot.Scheme.cycleClass_surjective
#print axioms HodgePilot.Scheme.cycleClass_eq_zero_iff
#print axioms HodgePilot.Scheme.cycleClass_eq_iff
#print axioms HodgePilot.Scheme.pointClass
#print axioms HodgePilot.Scheme.cycleClass_single
#print axioms HodgePilot.Scheme.pointClass_add
#print axioms HodgePilot.Scheme.cycleClass_divCycle
#print axioms HodgePilot.Scheme.ProperPushforwardDiv

/-! Reconstruction stage 2: the bundled category of comodules with its forgetful functor. -/

#print axioms HodgePilot.ComodHom.inverse
#print axioms HodgePilot.ComodHom.coe_inverse
#print axioms HodgePilot.ComodCat
#print axioms HodgePilot.ComodCat.instComodule
#print axioms HodgePilot.ComodCat.instCoeSort
#print axioms HodgePilot.ComodCat.moduleCat_of_toModuleCat
#print axioms HodgePilot.ComodCat.of
#print axioms HodgePilot.ComodCat.of_coaction
#print axioms HodgePilot.ComodCat.Hom
#print axioms HodgePilot.ComodCat.Hom.toComodHom'
#print axioms HodgePilot.ComodCat.category
#print axioms HodgePilot.ComodCat.concreteCategory
#print axioms HodgePilot.ComodCat.Hom.toComodHom
#print axioms HodgePilot.ComodCat.ofHom
#print axioms HodgePilot.ComodCat.Hom.toComodHom_injective
#print axioms HodgePilot.ComodCat.hom_ext
#print axioms HodgePilot.ComodCat.toComodHom_comp
#print axioms HodgePilot.ComodCat.toComodHom_id
#print axioms HodgePilot.ComodCat.hasForgetToModule
#print axioms HodgePilot.ComodCat.forget₂_obj
#print axioms HodgePilot.ComodCat.forget₂_map
#print axioms HodgePilot.ComodCat.forget₂_faithful
#print axioms HodgePilot.ComodCat.regular
#print axioms HodgePilot.ComodCat.regular_carrier
#print axioms HodgePilot.ComodCat.isIso_of_bijective
#print axioms HodgePilot.ComodCat.forget₂ReflectsIsomorphisms
#print axioms HodgePilot.ComodCat.corestrict
#print axioms HodgePilot.ComodCat.corestrict_obj_carrier
#print axioms HodgePilot.ComodCat.corestrict_map_toLinearMap
#print axioms HodgePilot.ComodCat.corestrict_comp_forget₂
#print axioms HodgePilot.ComodCat.isFinite
#print axioms HodgePilot.ComodCat.isFinite_iff
#print axioms HodgePilot.FComodCat
#print axioms HodgePilot.FComodCat.carrier
#print axioms HodgePilot.FComodCat.instCoeSort
#print axioms HodgePilot.FComodCat.obj_carrier
#print axioms HodgePilot.FComodCat.instModuleFinite
#print axioms HodgePilot.FComodCat.of
#print axioms HodgePilot.FComodCat.hom_ext
#print axioms HodgePilot.FComodCat.forget₂Full
#print axioms HodgePilot.FComodCat.corestrict
#print axioms HodgePilot.ComodHom.instZero
#print axioms HodgePilot.ComodHom.coe_zero
#print axioms HodgePilot.ComodHom.zero_apply
#print axioms HodgePilot.ComodHom.toLinearMap_zero
#print axioms HodgePilot.ComodHom.instAdd
#print axioms HodgePilot.ComodHom.coe_add
#print axioms HodgePilot.ComodHom.add_apply
#print axioms HodgePilot.ComodHom.toLinearMap_add
#print axioms HodgePilot.ComodHom.instNeg
#print axioms HodgePilot.ComodHom.coe_neg
#print axioms HodgePilot.ComodHom.neg_apply
#print axioms HodgePilot.ComodHom.toLinearMap_neg
#print axioms HodgePilot.ComodHom.instSub
#print axioms HodgePilot.ComodHom.coe_sub
#print axioms HodgePilot.ComodHom.sub_apply
#print axioms HodgePilot.ComodHom.toLinearMap_sub
#print axioms HodgePilot.ComodHom.instSMul
#print axioms HodgePilot.ComodHom.coe_smul
#print axioms HodgePilot.ComodHom.smul_apply
#print axioms HodgePilot.ComodHom.toLinearMap_smul
#print axioms HodgePilot.ComodHom.addCommGroup
#print axioms HodgePilot.ComodHom.module
#print axioms HodgePilot.ComodCat.instHomZero
#print axioms HodgePilot.ComodCat.toComodHom_zero
#print axioms HodgePilot.ComodCat.instHomAdd
#print axioms HodgePilot.ComodCat.toComodHom_add
#print axioms HodgePilot.ComodCat.instHomNeg
#print axioms HodgePilot.ComodCat.toComodHom_neg
#print axioms HodgePilot.ComodCat.instHomSub
#print axioms HodgePilot.ComodCat.toComodHom_sub
#print axioms HodgePilot.ComodCat.instHomNSMul
#print axioms HodgePilot.ComodCat.toComodHom_nsmul
#print axioms HodgePilot.ComodCat.instHomZSMul
#print axioms HodgePilot.ComodCat.toComodHom_zsmul
#print axioms HodgePilot.ComodCat.instHomSMul
#print axioms HodgePilot.ComodCat.toComodHom_rsmul
#print axioms HodgePilot.ComodCat.homAddCommGroup
#print axioms HodgePilot.ComodCat.homModule
#print axioms HodgePilot.ComodCat.preadditive
#print axioms HodgePilot.ComodCat.linear
#print axioms HodgePilot.ComodCat.forget₂Additive
#print axioms HodgePilot.ComodCat.forget₂Linear
#print axioms HodgePilot.ComoduleStruct.prod
#print axioms HodgePilot.ComoduleStruct.prod_coaction
#print axioms HodgePilot.ComodHom.inl
#print axioms HodgePilot.ComodHom.inr
#print axioms HodgePilot.ComodHom.fst
#print axioms HodgePilot.ComodHom.snd
#print axioms HodgePilot.ComodHom.inl_apply
#print axioms HodgePilot.ComodHom.inr_apply
#print axioms HodgePilot.ComodHom.fst_apply
#print axioms HodgePilot.ComodHom.snd_apply
#print axioms HodgePilot.ComodHom.inl_toLinearMap
#print axioms HodgePilot.ComodHom.inr_toLinearMap
#print axioms HodgePilot.ComodHom.fst_toLinearMap
#print axioms HodgePilot.ComodHom.snd_toLinearMap
#print axioms HodgePilot.Comodule.prod
#print axioms HodgePilot.Comodule.instPUnit
#print axioms HodgePilot.ComodCat.binaryBicone
#print axioms HodgePilot.ComodCat.binaryBicone_total
#print axioms HodgePilot.ComodCat.hasBinaryBiproducts
#print axioms HodgePilot.ComodCat.isZero_of_subsingleton
#print axioms HodgePilot.ComodCat.hasZeroObject
#print axioms HodgePilot.ComodCat.base
#print axioms HodgePilot.ComodCat.base_carrier

/-! HodgeFamily rigidity and the monoidal fiber functor. -/

#print axioms HodgePilot.fiberTensor_ext
#print axioms HodgePilot.HodgeFamily.fiberRegroup
#print axioms HodgePilot.HodgeFamily.fiberRegroup_lof
#print axioms HodgePilot.HodgeFamily.fiberMuFwd
#print axioms HodgePilot.HodgeFamily.fiberMuFwd_lof_tmul_lof
#print axioms HodgePilot.HodgeFamily.fiberMuInv
#print axioms HodgePilot.HodgeFamily.fiberMuInv_lof_lof
#print axioms HodgePilot.HodgeFamily.fiberMu
#print axioms HodgePilot.HodgeFamily.fiberMu_lof_tmul_lof
#print axioms HodgePilot.HodgeFamily.fiberMu_symm_lof_lof
#print axioms HodgePilot.HodgeFamily.fiberEpsLin
#print axioms HodgePilot.HodgeFamily.fiberEpsLin_bijective
#print axioms HodgePilot.HodgeFamily.fiberEps
#print axioms HodgePilot.HodgeFamily.fiberEps_apply_one
#print axioms HodgePilot.HodgeFamily.fiberEps_symm_lof_unitGen
#print axioms HodgePilot.HodgeFamily.fiberMuIso
#print axioms HodgePilot.HodgeFamily.fiberMuIso_hom_apply
#print axioms HodgePilot.HodgeFamily.fiberMuIso_inv_apply
#print axioms HodgePilot.HodgeFamily.fiberEpsIso
#print axioms HodgePilot.HodgeFamily.fiberEpsIso_inv_apply
#print axioms HodgePilot.HodgeFamily.toModuleCatCoreMonoidal
#print axioms HodgePilot.HodgeFamily.toModuleCatMonoidal
#print axioms HodgePilot.HodgeFamily.toModuleCatBraided
#print axioms HodgePilot.HodgeFamily.subsingleton_dual_of_subsingleton
#print axioms HodgePilot.HodgeFamily.dualObj
#print axioms HodgePilot.HodgeFamily.subsingleton_component_congr
#print axioms HodgePilot.HodgeFamily.compCast
#print axioms HodgePilot.HodgeFamily.compCast_self
#print axioms HodgePilot.HodgeFamily.heq_compCast
#print axioms HodgePilot.HodgeFamily.evalScalar
#print axioms HodgePilot.HodgeFamily.evalScalar_pos
#print axioms HodgePilot.HodgeFamily.evalScalar_neg
#print axioms HodgePilot.HodgeFamily.evalPairLin
#print axioms HodgePilot.HodgeFamily.evalPairLin_tmul
#print axioms HodgePilot.HodgeFamily.evalPairLin_maps_pieces
#print axioms HodgePilot.HodgeFamily.evalLin
#print axioms HodgePilot.HodgeFamily.evalLin_lof
#print axioms HodgePilot.HodgeFamily.toModule_baseChange_lof
#print axioms HodgePilot.HodgeFamily.evalLin_maps_pieces
#print axioms HodgePilot.HodgeFamily.evalHomAux
#print axioms HodgePilot.HodgeFamily.evalComp
#print axioms HodgePilot.HodgeFamily.evalFam
#print axioms HodgePilot.HodgeFamily.evalFam_zero
#print axioms HodgePilot.HodgeFamily.evalFam_of_ne
#print axioms HodgePilot.HodgeFamily.unitGenCast
#print axioms HodgePilot.HodgeFamily.unitGenAt
#print axioms HodgePilot.HodgeFamily.unitGenAt_zero
#print axioms HodgePilot.HodgeFamily.unitGenAt_of_ne
#print axioms HodgePilot.HodgeFamily.heq_unitGenAt
#print axioms HodgePilot.HodgeFamily.evalFam_apply_lof
#print axioms HodgePilot.HodgeFamily.coevSupport
#print axioms HodgePilot.HodgeFamily.mem_coevSupport_of_not_subsingleton
#print axioms HodgePilot.HodgeFamily.subsingleton_of_notMem_coevSupport
#print axioms HodgePilot.HodgeFamily.coevIdx
#print axioms HodgePilot.HodgeFamily.coevLin
#print axioms HodgePilot.HodgeFamily.coevLin_apply_one
#print axioms HodgePilot.HodgeFamily.coevLin_maps_pieces
#print axioms HodgePilot.HodgeFamily.coevHomAux
#print axioms HodgePilot.HodgeFamily.coevComp
#print axioms HodgePilot.HodgeFamily.coevFam
#print axioms HodgePilot.HodgeFamily.coevFam_zero
#print axioms HodgePilot.HodgeFamily.coevFam_of_ne
#print axioms HodgePilot.HodgeFamily.coevFam_apply_unitGen
#print axioms HodgePilot.HodgeFamily.heq_tmul_both
#print axioms HodgePilot.HodgeFamily.id_component_apply
#print axioms HodgePilot.HodgeFamily.leftUnitorInv_apply'
#print axioms HodgePilot.HodgeFamily.rightUnitorInv_apply'
#print axioms HodgePilot.HodgeFamily.coevaluation_one_expand
#print axioms HodgePilot.HodgeFamily.associator_inv_apply_lof
#print axioms HodgePilot.HodgeFamily.zig1_term
#print axioms HodgePilot.HodgeFamily.zig2_term
#print axioms HodgePilot.HodgeFamily.zig_eval_coeval
#print axioms HodgePilot.HodgeFamily.zig_coeval_eval
#print axioms HodgePilot.HodgeFamily.exactPairing
#print axioms HodgePilot.HodgeFamily.hasRightDual
#print axioms HodgePilot.HodgeFamily.rightRigidCategory
#print axioms HodgePilot.HodgeFamily.rigidCategory

/-! Semisimple packaging: splitting of monomorphisms into polarized objects. -/

#print axioms HodgePilot.IsSemisimpleObject
#print axioms HodgePilot.HodgeStructCat.mono_toLinearMap_injective
#print axioms HodgePilot.HodgeStructCat.mono_of_injective
#print axioms HodgePilot.HodgeStructCat.mono_iff_injective
#print axioms HodgePilot.subtype_comp_rangeRestrict
#print axioms HodgePilot.HodgeHom.corestrictImage
#print axioms HodgePilot.HodgeHom.corestrictImage_toLinearMap
#print axioms HodgePilot.SubHodge.inclHom
#print axioms HodgePilot.SubHodge.inclHom_toLinearMap
#print axioms HodgePilot.HodgeStructCat.imageCorestrict
#print axioms HodgePilot.HodgeStructCat.imageCorestrict_toLinearMap
#print axioms HodgePilot.HodgeStructCat.imageCorestrict_comp_inclHom
#print axioms HodgePilot.HodgeStructCat.imageCorestrict_bijective
#print axioms HodgePilot.Polarization.splitObj
#print axioms HodgePilot.Polarization.splitInl
#print axioms HodgePilot.Polarization.splitFst
#print axioms HodgePilot.Polarization.splitInl_comp_splitFst
#print axioms HodgePilot.Polarization.splitIso'
#print axioms HodgePilot.Polarization.splitInl_comp_splitIso_hom
#print axioms HodgePilot.Polarization.isSplitMono_of_mono
#print axioms HodgePilot.Polarization.isSemisimpleObject
#print axioms HodgePilot.HodgeStructCat.Polarizable
#print axioms HodgePilot.HodgeStructCat.isSemisimpleObject_of_polarizable
#print axioms HodgePilot.HodgeStructCat.simple_of_subHodge_trivial
#print axioms HodgePilot.SubHodge.top
#print axioms HodgePilot.SubHodge.top_toSubmodule
#print axioms HodgePilot.HodgeStructCat.exists_simple_sub
#print axioms CategoryTheory.Limits.isZero_biproduct_of_isEmpty
#print axioms CategoryTheory.Limits.biproductSumIso
#print axioms HodgePilot.HodgeStructCat.hasFiniteBiproducts
#print axioms HodgePilot.HodgeStructCat.isZero_of_subsingleton
#print axioms HodgePilot.HodgeStructCat.prodIsoBiprod
#print axioms HodgePilot.Polarization.exists_simple_biproduct_decomposition_of_finrank
#print axioms HodgePilot.Polarization.exists_simple_biproduct_decomposition


/-! Exactness of the HodgeFamily fiber functor: kernel/cokernel preservation,
preservation of finite limits and colimits, homology preservation — the last
deferred neutral-Tannakian ingredient, now closed. -/

#print axioms HodgePilot.HodgeFamily.toModuleCat_map_hom
#print axioms HodgePilot.HodgeFamily.lmap_add_toLinearMap
#print axioms HodgePilot.HodgeFamily.toModuleCat_additive
#print axioms HodgePilot.HodgeFamily.kernelι_component_injective
#print axioms HodgePilot.HodgeFamily.lmap_kernelι_injective
#print axioms HodgePilot.HodgeFamily.lmap_comp_lmap_kernelι
#print axioms HodgePilot.HodgeFamily.map_kernelι_comp
#print axioms HodgePilot.HodgeFamily.mem_range_kernelι_component
#print axioms HodgePilot.HodgeFamily.mem_range_lmap_kernelι
#print axioms HodgePilot.HodgeFamily.kernelCorestrict
#print axioms HodgePilot.HodgeFamily.kernelMapLift
#print axioms HodgePilot.HodgeFamily.kernelMapLift_comp
#print axioms HodgePilot.HodgeFamily.kernelMapLift_unique
#print axioms HodgePilot.HodgeFamily.mapKernelForkIsLimit
#print axioms HodgePilot.HodgeFamily.toModuleCat_preservesKernels
#print axioms HodgePilot.HodgeFamily.cokernelπ_component_surjective
#print axioms HodgePilot.HodgeFamily.lmap_cokernelπ_surjective
#print axioms HodgePilot.HodgeFamily.lmap_cokernelπ_comp_lmap
#print axioms HodgePilot.HodgeFamily.map_comp_cokernelπ
#print axioms HodgePilot.HodgeFamily.cokernelDescComponent
#print axioms HodgePilot.HodgeFamily.range_le_ker_descComponent
#print axioms HodgePilot.HodgeFamily.cokernelMapDesc
#print axioms HodgePilot.HodgeFamily.cokernelMapDesc_hom_lof
#print axioms HodgePilot.HodgeFamily.map_cokernelπ_comp_cokernelMapDesc
#print axioms HodgePilot.HodgeFamily.cokernelMapDesc_unique
#print axioms HodgePilot.HodgeFamily.mapCokernelCoforkIsColimit
#print axioms HodgePilot.HodgeFamily.toModuleCat_preservesCokernels
#print axioms HodgePilot.HodgeFamily.toModuleCat_preservesFiniteLimits
#print axioms HodgePilot.HodgeFamily.toModuleCat_preservesFiniteColimits
#print axioms HodgePilot.HodgeFamily.toModuleCat_preservesHomology


/-! Reconstruction stage 3: the coefficient coalgebra of a fiber functor as a
coend, its comultiplication/counit/coalgebra laws, comodule structure on every
functor value, and the instantiation on the tensor-word diagram of a single
weight-0 Hodge structure. -/

#print axioms HodgePilot.sum_basis_tmul_dualMap
#print axioms HodgePilot.coeffDiagram
#print axioms HodgePilot.coeffDiagram_obj_obj_carrier
#print axioms HodgePilot.coeffDiagram_obj_map
#print axioms HodgePilot.coeffDiagram_map_app
#print axioms HodgePilot.coeffSpace
#print axioms HodgePilot.CoeffCoalgebra
#print axioms HodgePilot.CoeffCoalgebra.instAddCommGroup
#print axioms HodgePilot.CoeffCoalgebra.instModule
#print axioms HodgePilot.matrixCoeff
#print axioms HodgePilot.matrixCoeff_comp
#print axioms HodgePilot.matrixCoeff_naturality
#print axioms HodgePilot.CoeffCoalgebra.lhom_ext
#print axioms HodgePilot.CoeffCoalgebra.lhom_ext₂
#print axioms HodgePilot.coeffCounit
#print axioms HodgePilot.coeffCounit_comp_matrixCoeff
#print axioms HodgePilot.coeffCounit_matrixCoeff
#print axioms HodgePilot.coeffBasis
#print axioms HodgePilot.comulComponent
#print axioms HodgePilot.comulComponent_tmul
#print axioms HodgePilot.comulComponent_dinatural
#print axioms HodgePilot.coeffComul
#print axioms HodgePilot.coeffComul_comp_matrixCoeff
#print axioms HodgePilot.coeffComul_matrixCoeff
#print axioms HodgePilot.CoeffCoalgebra.instCoalgebra
#print axioms HodgePilot.CoeffCoalgebra.comul_def
#print axioms HodgePilot.CoeffCoalgebra.counit_def
#print axioms HodgePilot.coeffCoalgObj
#print axioms HodgePilot.coeffCoaction
#print axioms HodgePilot.coeffCoaction_apply
#print axioms HodgePilot.coeffComodule
#print axioms HodgePilot.coeffComodule_coaction
#print axioms HodgePilot.comodHomOfMap
#print axioms HodgePilot.comodHomOfMap_toLinearMap
#print axioms HodgePilot.comodHomOfMap_apply
#print axioms HodgePilot.toComodCat
#print axioms HodgePilot.toComodCat_obj
#print axioms HodgePilot.toComodCat_map
#print axioms HodgePilot.toComodCat_comp_forget₂
#print axioms HodgePilot.toFComodCat
#print axioms HodgePilot.tensorPow
#print axioms HodgePilot.tensorPow_zero
#print axioms HodgePilot.tensorPow_succ
#print axioms HodgePilot.word
#print axioms HodgePilot.WordCat
#print axioms HodgePilot.wordFiber
#print axioms HodgePilot.wordFiber_obj
#print axioms HodgePilot.wordFiber_map
#print axioms HodgePilot.wordFiber_finite
#print axioms HodgePilot.mtCoalgebra
#print axioms HodgePilot.mtCoalgebraObj
#print axioms HodgePilot.wordToFComod
#print axioms HodgePilot.mtUnit
#print axioms HodgePilot.coeffCounit_mtUnit


/-! Analytification stage 1 (summit-1, block 2): the analytic topology on the
ℂ-points of an affine scheme, presentation independence, functoriality, closed
embeddings from surjections, comparison to the Zariski spectrum. -/

#print axioms HodgePilot.Analytic.CPoints
#print axioms HodgePilot.Analytic.toPi
#print axioms HodgePilot.Analytic.instTopCPoints
#print axioms HodgePilot.Analytic.isInducing_toPi
#print axioms HodgePilot.Analytic.injective_toPi
#print axioms HodgePilot.Analytic.isEmbedding_toPi
#print axioms HodgePilot.Analytic.instT2SpaceCPoints
#print axioms HodgePilot.Analytic.continuous_ev
#print axioms HodgePilot.Analytic.topology_eq_iInf
#print axioms HodgePilot.Analytic.isInducing_evalGen
#print axioms HodgePilot.Analytic.injective_evalGen
#print axioms HodgePilot.Analytic.isEmbedding_evalGen
#print axioms HodgePilot.Analytic.mvPolynomialEquiv
#print axioms HodgePilot.Analytic.mvPolynomialHomeomorph
#print axioms HodgePilot.Analytic.comap
#print axioms HodgePilot.Analytic.continuous_comap
#print axioms HodgePilot.Analytic.comap_id
#print axioms HodgePilot.Analytic.comap_comp
#print axioms HodgePilot.Analytic.isClosedEmbedding_comap
#print axioms HodgePilot.Analytic.toZariski
#print axioms HodgePilot.Analytic.continuous_toZariski
#print axioms HodgePilot.Analytic.isOpen_setOf_ne_zero
#print axioms HodgePilot.Analytic.evAlgHom
#print axioms HodgePilot.Analytic.evAlgHom_apply
#print axioms HodgePilot.Analytic.exists_isClosedEmbedding_of_finiteType
#print axioms HodgePilot.Analytic.instLocallyCompactSpaceCPoints
#print axioms HodgePilot.Analytic.instSecondCountableTopologyCPoints
#print axioms HodgePilot.Analytic.structMor
#print axioms HodgePilot.Analytic.bridge

/-! Algebraic de Rham cohomology (summit-1, block 5): the de Rham complex of a
commutative algebra via the presented-complex design, the exterior
differential with d ∘ d = 0, de Rham cohomology functorial in the algebra,
degree-≤1 identification with Kähler differentials, H⁰ of polynomial
algebras. -/

#print axioms HodgePilot.DeRham.DRFree
#print axioms HodgePilot.DeRham.relSet
#print axioms HodgePilot.DeRham.rel
#print axioms HodgePilot.DeRham.DR
#print axioms HodgePilot.DeRham.gen
#print axioms HodgePilot.DeRham.mk_single_eq_smul_gen
#print axioms HodgePilot.DeRham.mem_rel_add
#print axioms HodgePilot.DeRham.mem_rel_mul
#print axioms HodgePilot.DeRham.mem_rel_algebraMap
#print axioms HodgePilot.DeRham.mem_rel_alternate
#print axioms HodgePilot.DeRham.gen_update_add
#print axioms HodgePilot.DeRham.gen_update_mul
#print axioms HodgePilot.DeRham.gen_update_algebraMap
#print axioms HodgePilot.DeRham.gen_eq_zero
#print axioms HodgePilot.DeRham.gen_update_swap
#print axioms HodgePilot.DeRham.gen_cons_add
#print axioms HodgePilot.DeRham.gen_cons_mul
#print axioms HodgePilot.DeRham.gen_cons_algebraMap
#print axioms HodgePilot.DeRham.gen_cons_one
#print axioms HodgePilot.DeRham.gen_cons_smul
#print axioms HodgePilot.DeRham.gen_cons_cons_swap
#print axioms HodgePilot.DeRham.dAux
#print axioms HodgePilot.DeRham.preD
#print axioms HodgePilot.DeRham.killer
#print axioms HodgePilot.DeRham.rel_le_killer
#print axioms HodgePilot.DeRham.preD_eq_zero_of_mem_rel
#print axioms HodgePilot.DeRham.d
#print axioms HodgePilot.DeRham.d_gen
#print axioms HodgePilot.DeRham.d_d_apply_mk
#print axioms HodgePilot.DeRham.d_comp_d
#print axioms HodgePilot.DeRham.update_fin_one_apply
#print axioms HodgePilot.DeRham.rel_zero_eq_bot
#print axioms HodgePilot.DeRham.drZeroEquiv
#print axioms HodgePilot.DeRham.drFreeOneEquiv
#print axioms HodgePilot.DeRham.map_rel_one
#print axioms HodgePilot.DeRham.drOneEquiv
#print axioms HodgePilot.DeRham.drOneEquiv_mk_single
#print axioms HodgePilot.DeRham.drOneEquiv_d
#print axioms HodgePilot.DeRham.mapAux
#print axioms HodgePilot.DeRham.mapFree
#print axioms HodgePilot.DeRham.mapFree_smul
#print axioms HodgePilot.DeRham.mapFree_mem_rel
#print axioms HodgePilot.DeRham.mapFree_mem_rel_of_mem
#print axioms HodgePilot.DeRham.map
#print axioms HodgePilot.DeRham.d_comp_map
#print axioms HodgePilot.DeRham.map_id
#print axioms HodgePilot.DeRham.map_comp
#print axioms HodgePilot.deRhamComplex
#print axioms HodgePilot.deRhamCohomology
#print axioms HodgePilot.deRhamMap
#print axioms HodgePilot.deRhamMap_id
#print axioms HodgePilot.deRhamMap_comp
#print axioms HodgePilot.deRhamCohomologyMap
#print axioms HodgePilot.deRhamCohomologyMap_id
#print axioms HodgePilot.deRhamCohomologyMap_comp
#print axioms HodgePilot.deRhamComplex_sc'_f
#print axioms HodgePilot.deRhamComplex_sc'_g
#print axioms HodgePilot.h0_toCycles_range_eq_bot
#print axioms HodgePilot.map_ker_drZero
#print axioms HodgePilot.h0KernelEquiv
#print axioms HodgePilot.h0_ker_g_eq
#print axioms HodgePilot.deRhamH0Iso
#print axioms HodgePilot.kerDPolynomialEquiv
#print axioms HodgePilot.deRhamH0PolynomialIso
#print axioms HodgePilot.DeRham.mem_two
#print axioms HodgePilot.DeRham.wedge
#print axioms HodgePilot.DeRham.wedge_coe
#print axioms HodgePilot.DeRham.wedge_add_left
#print axioms HodgePilot.DeRham.wedge_smul_left
#print axioms HodgePilot.DeRham.wedge_add_right
#print axioms HodgePilot.DeRham.wedge_smul_right
#print axioms HodgePilot.DeRham.wedge_add_swap
#print axioms HodgePilot.DeRham.wedge_zero_left
#print axioms HodgePilot.DeRham.wedge_self
#print axioms HodgePilot.DeRham.tupleWedge
#print axioms HodgePilot.DeRham.tupleWedge_update_add
#print axioms HodgePilot.DeRham.tupleWedge_update_mul
#print axioms HodgePilot.DeRham.tupleWedge_update_algebraMap
#print axioms HodgePilot.DeRham.apply_eq_of_fin_two
#print axioms HodgePilot.DeRham.tupleWedge_eq_zero
#print axioms HodgePilot.DeRham.toExtAux
#print axioms HodgePilot.DeRham.toExtFree
#print axioms HodgePilot.DeRham.rel_le_ker_toExtFree
#print axioms HodgePilot.DeRham.toExt

/-! Singular cohomology with rational coefficients (first in the ecosystem):
contravariant homotopy-invariant functor by ℚ-dualizing the singular chain
complex, with the naturality package, evaluated on the analytic point-spaces
of affine ℂ-algebras. No comparison with sheaf cohomology is asserted. -/

#print axioms HodgePilot.SingularCohomology.QMod
#print axioms HodgePilot.SingularCohomology.dualFunctor
#print axioms HodgePilot.SingularCohomology.dualFunctor_additive
#print axioms HodgePilot.SingularCohomology.singularCochainFunctor
#print axioms HodgePilot.SingularCohomology.singularCohomologyFunctor
#print axioms HodgePilot.SingularCohomology.cochainShape_eq
#print axioms HodgePilot.SingularCohomology.cohomology_congr_of_homotopy
#print axioms HodgePilot.SingularCohomology.singularCohomologyMap
#print axioms HodgePilot.SingularCohomology.singularCohomologyMap_id
#print axioms HodgePilot.SingularCohomology.singularCohomologyMap_comp
#print axioms HodgePilot.SingularCohomology.analyticSpace
#print axioms HodgePilot.SingularCohomology.analyticCohomology
#print axioms HodgePilot.SingularCohomology.comapC
#print axioms HodgePilot.SingularCohomology.comapC_id
#print axioms HodgePilot.SingularCohomology.comapC_comp
#print axioms HodgePilot.SingularCohomology.analyticCohomologyMap
#print axioms HodgePilot.SingularCohomology.analyticCohomologyMap_id
#print axioms HodgePilot.SingularCohomology.analyticCohomologyMap_comp

/-! Comparison campaign S1 — sheaf cohomology of constant coefficients
("sheaf-Betti"): ℚ and ℂ coefficients, coefficient change, the analytic
junction on ℂ-points. Distinct carrier from singular cohomology; no
agreement is asserted (two-carriers discipline). -/

#print axioms HodgePilot.Betti.bettiSheafQ
#print axioms HodgePilot.Betti.bettiSheafC
#print axioms HodgePilot.Betti.bettiQ
#print axioms HodgePilot.Betti.bettiC
#print axioms HodgePilot.Betti.coeffHom
#print axioms HodgePilot.Betti.toComplexCoeffs
#print axioms HodgePilot.Betti.toComplexCoeffs_zero
#print axioms HodgePilot.Betti.toComplexCoeffs_add
#print axioms HodgePilot.Betti.anTop
#print axioms HodgePilot.Betti.analyticBettiQ
#print axioms HodgePilot.Betti.analyticToComplexCoeffs
#print axioms HodgePilot.Betti.opensTopTerminal
#print axioms HodgePilot.Betti.globalSectionsEquiv

/-! Comparison campaign S3 — hypercohomology of complexes over any abelian
category with a derived category, provably extending Mathlib's sheaf
cohomology (Ext.homEquiv), with the filtration by brutal truncation and
exactness at the middle term of a termwise short exact sequence. -/

#print axioms HodgePilot.Hyper.stupidTrunc_d_stupidTruncXIso_hom
#print axioms HodgePilot.Hyper.stupidTrunc_d_eq
#print axioms HodgePilot.Hyper.ιStupidTruncF
#print axioms HodgePilot.Hyper.ιStupidTruncF_eq
#print axioms HodgePilot.Hyper.ιStupidTruncF_eq_zero
#print axioms HodgePilot.Hyper.ιStupidTrunc
#print axioms HodgePilot.Hyper.ιStupidTrunc_f
#print axioms HodgePilot.Hyper.ιStupidTrunc_f_eq_zero
#print axioms HodgePilot.Hyper.ιStupidTrunc_naturality
#print axioms HodgePilot.Hyper.stupidTruncNatTrans
#print axioms HodgePilot.Hyper.embeddingUpIntGE_f
#print axioms HodgePilot.Hyper.embeddingUpIntGE_zero_f
#print axioms HodgePilot.Hyper.reindexZ
#print axioms HodgePilot.Hyper.reindexZMap
#print axioms HodgePilot.Hyper.reindexZMap_id
#print axioms HodgePilot.Hyper.reindexZMap_comp
#print axioms HodgePilot.Hyper.reindexZXIso
#print axioms HodgePilot.Hyper.isZero_reindexZ_X
#print axioms HodgePilot.Hyper.reindexZ_d_eq
#print axioms HodgePilot.Hyper.brutalTruncGE
#print axioms HodgePilot.Hyper.brutalTruncGEMap
#print axioms HodgePilot.Hyper.ιBrutalTruncGE
#print axioms HodgePilot.Hyper.brutalTruncGEXIso
#print axioms HodgePilot.Hyper.isZero_brutalTruncGE_X
#print axioms HodgePilot.Hyper.ιBrutalTruncGE_naturality
#print axioms HodgePilot.Hyper.hyperH
#print axioms HodgePilot.Hyper.instAddCommGroupHyperH
#print axioms HodgePilot.Hyper.hyperHMap
#print axioms HodgePilot.Hyper.hyperHMap_apply
#print axioms HodgePilot.Hyper.hyperHMap_id
#print axioms HodgePilot.Hyper.hyperHMap_comp
#print axioms HodgePilot.Hyper.hyperHMap_add
#print axioms HodgePilot.Hyper.hyperHSingleEquiv
#print axioms HodgePilot.Hyper.hyperHSingleEquiv_naturality
#print axioms HodgePilot.Hyper.hodgeFiltration
#print axioms HodgePilot.Hyper.mem_hodgeFiltration_iff
#print axioms HodgePilot.Hyper.hyperH_exact₂
#print axioms HodgePilot.Hyper.zConstSheaf
#print axioms HodgePilot.Hyper.sheafHyperH
#print axioms HodgePilot.Hyper.sheafHyperHMap
#print axioms HodgePilot.Hyper.sheafHodgeFiltration
#print axioms HodgePilot.Hyper.sheafHyperHSingleEquiv
#print axioms HodgePilot.Hyper.sheafHyperHSingleEquiv_naturality
#print axioms HodgePilot.Hyper.spaceHyperH

/-! Reconstruction stage 4: the commutative bialgebra structure on the
coefficient coalgebra of the tensor-word diagram — multiplication induced by
the tensor product of Hodge structures, unit mtUnit, both bialgebra squares.
No Hopf algebra (antipode is the next stage) and no reconstruction claimed. -/

#print axioms HodgePilot.dualDistrib_comp
#print axioms HodgePilot.dualDistrib_comp_comm
#print axioms HodgePilot.dualDistrib_comp_assoc
#print axioms HodgePilot.dualDistrib_lid_left
#print axioms HodgePilot.dualDistrib_lid_right
#print axioms HodgePilot.basis_tensorProduct_coord
#print axioms HodgePilot.HodgeStructCat.whiskerLeft_toLinearMap
#print axioms HodgePilot.HodgeStructCat.whiskerRight_toLinearMap
#print axioms HodgePilot.HodgeStructCat.associator_hom_toLinearMap
#print axioms HodgePilot.HodgeStructCat.associator_inv_toLinearMap
#print axioms HodgePilot.HodgeStructCat.leftUnitor_hom_toLinearMap
#print axioms HodgePilot.HodgeStructCat.rightUnitor_hom_toLinearMap
#print axioms HodgePilot.HodgeStructCat.braiding_hom_toLinearMap
#print axioms HodgePilot.HodgeStructCat.iso_hom_inv_toLinearMap
#print axioms HodgePilot.HodgeStructCat.iso_inv_hom_toLinearMap
#print axioms HodgePilot.HodgeStructCat.iso_inv_hom_apply
#print axioms HodgePilot.HodgeStructCat.iso_hom_inv_apply
#print axioms HodgePilot.HodgeStructCat.isoLinearEquiv
#print axioms HodgePilot.HodgeStructCat.isoLinearEquiv_apply
#print axioms HodgePilot.HodgeStructCat.isoLinearEquiv_symm_apply
#print axioms HodgePilot.CoeffCoalgebra.lhom_ext₂'
#print axioms HodgePilot.comulComponent_apply_basis
#print axioms HodgePilot.CoeffMulData
#print axioms HodgePilot.CoeffMulData.mk
#print axioms HodgePilot.CoeffMulData.mul
#print axioms HodgePilot.CoeffMulData.concat
#print axioms HodgePilot.CoeffMulData.concatInv
#print axioms HodgePilot.CoeffMulData.concatInv_concat
#print axioms HodgePilot.CoeffMulData.concat_concatInv
#print axioms HodgePilot.CoeffMulData.right
#print axioms HodgePilot.CoeffMulData.right_concat
#print axioms HodgePilot.CoeffMulData.left
#print axioms HodgePilot.CoeffMulData.left_concat
#print axioms HodgePilot.CoeffMulData.assocMor
#print axioms HodgePilot.CoeffMulData.assoc_concat
#print axioms HodgePilot.CoeffMulData.swapMor
#print axioms HodgePilot.CoeffMulData.swap_concat
#print axioms HodgePilot.CoeffMulData.one
#print axioms HodgePilot.CoeffMulData.unitVec
#print axioms HodgePilot.CoeffMulData.unitFunc
#print axioms HodgePilot.CoeffMulData.unitFunc_unitVec
#print axioms HodgePilot.CoeffMulData.lunitMor
#print axioms HodgePilot.CoeffMulData.lunit_concat
#print axioms HodgePilot.CoeffMulData.runitMor
#print axioms HodgePilot.CoeffMulData.runit_concat
#print axioms HodgePilot.CoeffMulData.unitBasis
#print axioms HodgePilot.CoeffMulData.unitBasis_default
#print axioms HodgePilot.CoeffMulData.unitBasis_coord
#print axioms HodgePilot.CoeffMulData.concatEquiv
#print axioms HodgePilot.CoeffMulData.concat_cancel
#print axioms HodgePilot.CoeffMulData.concat_cancel_left
#print axioms HodgePilot.CoeffMulData.concat_cancel_right
#print axioms HodgePilot.CoeffMulData.mulAux
#print axioms HodgePilot.CoeffMulData.mulAux_tmul
#print axioms HodgePilot.CoeffMulData.right_functional
#print axioms HodgePilot.CoeffMulData.left_functional
#print axioms HodgePilot.CoeffMulData.coeffMul
#print axioms HodgePilot.CoeffMulData.coeffMul_matrixCoeff
#print axioms HodgePilot.CoeffMulData.coeffMul_matrixCoeff_tmul
#print axioms HodgePilot.CoeffMulData.assoc_functional
#print axioms HodgePilot.CoeffMulData.coeffMul_assoc
#print axioms HodgePilot.CoeffMulData.swap_functional
#print axioms HodgePilot.CoeffMulData.coeffMul_comm
#print axioms HodgePilot.CoeffMulData.coeffOne
#print axioms HodgePilot.CoeffMulData.lunit_functional
#print axioms HodgePilot.CoeffMulData.coeffMul_coeffOne_left
#print axioms HodgePilot.CoeffMulData.runit_functional
#print axioms HodgePilot.CoeffMulData.coeffMul_coeffOne_right
#print axioms HodgePilot.CoeffMulData.compr₂_coeffMul_coeffCounit
#print axioms HodgePilot.CoeffMulData.coeffCounit_coeffOne
#print axioms HodgePilot.CoeffMulData.coeffComul_coeffOne
#print axioms HodgePilot.CoeffMulData.coeffComul_coeffMul
#print axioms HodgePilot.CoeffMulData.commRing
#print axioms HodgePilot.CoeffMulData.algebra
#print axioms HodgePilot.CoeffMulData.bialgebra
#print axioms HodgePilot.instAddWordCat
#print axioms HodgePilot.tensorPowMul
#print axioms HodgePilot.wordConcat
#print axioms HodgePilot.wordConcatHom
#print axioms HodgePilot.wordConcatInv
#print axioms HodgePilot.wordConcatInv_comp_wordConcatHom
#print axioms HodgePilot.wordConcatHom_comp_wordConcatInv
#print axioms HodgePilot.wordConcatInv_wordConcatHom_apply
#print axioms HodgePilot.wordConcatHom_wordConcatInv_apply
#print axioms HodgePilot.matrixCoeff_word_naturality
#print axioms HodgePilot.wordConcatHom_cancel
#print axioms HodgePilot.wordUnitFunc
#print axioms HodgePilot.wordUnitVec
#print axioms HodgePilot.wordUnitBasis
#print axioms HodgePilot.wordMulData
#print axioms HodgePilot.instCommRingMtCoalgebra
#print axioms HodgePilot.instAlgebraMtCoalgebra
#print axioms HodgePilot.instBialgebraMtCoalgebra
#print axioms HodgePilot.mtCoalgebra_mul_def
#print axioms HodgePilot.mtCoalgebra_one_def
#print axioms HodgePilot.matrixCoeff_mul_matrixCoeff
#print axioms HodgePilot.coeffCounit_mul
#print axioms HodgePilot.coeffComul_mul
#print axioms HodgePilot.coeffComul_mtUnit
#print axioms HodgePilot.mtBialgObj
#print axioms HodgePilot.mtCommBialgObj

/-! Comparison campaign S4(i): the de Rham presheaf on the small affine
Zariski site — ring-theoretic restriction maps, differential as presheaf
morphism, both complex assemblies, localization-shape interfaces. No sheaf
condition, no cohomology, no filtration claimed. -/

#print axioms HodgePilot.DeRhamPresheaf.Sec
#print axioms HodgePilot.DeRhamPresheaf.instCommRingSec
#print axioms HodgePilot.DeRhamPresheaf.instAlgebraSec
#print axioms HodgePilot.DeRhamPresheaf.algebraMap_sec
#print axioms HodgePilot.DeRhamPresheaf.res
#print axioms HodgePilot.DeRhamPresheaf.res_toRingHom
#print axioms HodgePilot.DeRhamPresheaf.res_apply
#print axioms HodgePilot.DeRhamPresheaf.res_id
#print axioms HodgePilot.DeRhamPresheaf.res_comp
#print axioms HodgePilot.DeRhamPresheaf.presheafOpens
#print axioms HodgePilot.DeRhamPresheaf.presheafOpens_obj
#print axioms HodgePilot.DeRhamPresheaf.presheafOpens_map
#print axioms HodgePilot.DeRhamPresheaf.presheafOpens_map_homOfLE
#print axioms HodgePilot.DeRhamPresheaf.dOpens
#print axioms HodgePilot.DeRhamPresheaf.dOpens_app
#print axioms HodgePilot.DeRhamPresheaf.dOpens_comp_dOpens
#print axioms HodgePilot.DeRhamPresheaf.complexOpens
#print axioms HodgePilot.DeRhamPresheaf.complexOpens_X
#print axioms HodgePilot.DeRhamPresheaf.complexOpens_d
#print axioms HodgePilot.DeRhamPresheaf.presheafSite
#print axioms HodgePilot.DeRhamPresheaf.presheafSite_obj
#print axioms HodgePilot.DeRhamPresheaf.presheafSite_map
#print axioms HodgePilot.DeRhamPresheaf.presheafSite_map_basicOpen
#print axioms HodgePilot.DeRhamPresheaf.dSite
#print axioms HodgePilot.DeRhamPresheaf.dSite_app
#print axioms HodgePilot.DeRhamPresheaf.dSite_comp_dSite
#print axioms HodgePilot.DeRhamPresheaf.complexSite
#print axioms HodgePilot.DeRhamPresheaf.complexSite_X
#print axioms HodgePilot.DeRhamPresheaf.complexSite_d
#print axioms HodgePilot.DeRhamPresheaf.complexFunctorOpens
#print axioms HodgePilot.DeRhamPresheaf.complexFunctorOpens_obj
#print axioms HodgePilot.DeRhamPresheaf.complexFunctorOpens_map
#print axioms HodgePilot.DeRhamPresheaf.complexFunctorOpens_obj_X
#print axioms HodgePilot.DeRhamPresheaf.complexFunctorOpens_map_f
#print axioms HodgePilot.DeRhamPresheaf.complexFunctorOpens_obj_d
#print axioms HodgePilot.DeRhamPresheaf.complexFunctorSite
#print axioms HodgePilot.DeRhamPresheaf.complexFunctorSite_obj
#print axioms HodgePilot.DeRhamPresheaf.complexFunctorSite_map
#print axioms HodgePilot.DeRhamPresheaf.resAlgebra
#print axioms HodgePilot.DeRhamPresheaf.resAlgebra_algebraMap
#print axioms HodgePilot.DeRhamPresheaf.isLocalization_away
#print axioms HodgePilot.DeRhamPresheaf.isLocalization_away_site
#print axioms HodgePilot.DeRhamPresheaf.structureRingHom
#print axioms HodgePilot.DeRhamPresheaf.cRingHom
#print axioms HodgePilot.DeRhamPresheaf.presheafSiteC
#print axioms HodgePilot.DeRhamPresheaf.complexSiteC

/-! Comparison campaign S4(ii): localization of the algebraic de Rham
complex — IsLocalizedModule for the canonical map at every degree, with the
linear equivalence to the localized module. -/

#print axioms HodgePilot.DeRham.locMapFree
#print axioms HodgePilot.DeRham.locMapFree_mem_rel
#print axioms HodgePilot.DeRham.locMap
#print axioms HodgePilot.DeRham.locMap_mk_single
#print axioms HodgePilot.DeRham.locMap_gen
#print axioms HodgePilot.DeRham.locMap_eq_map
#print axioms HodgePilot.DeRham.d_locMap
#print axioms HodgePilot.DeRham.isUnit_powers_end
#print axioms HodgePilot.DeRham.drOneEquiv_symm_D
#print axioms HodgePilot.DeRham.fin_one_tuple_eq
#print axioms HodgePilot.DeRham.locMap_one_eq
#print axioms HodgePilot.DeRham.locMap_one_isLocalizedModule
#print axioms HodgePilot.DeRham.imageSpan
#print axioms HodgePilot.DeRham.gen_mem_imageSpan_aux
#print axioms HodgePilot.DeRham.gen_mem_imageSpan
#print axioms HodgePilot.DeRham.imageSpan_eq_top
#print axioms HodgePilot.DeRham.exists_smul_eq_locMap
#print axioms HodgePilot.DeRham.locMap_surj
#print axioms HodgePilot.DeRham.wedgeInnerFree
#print axioms HodgePilot.DeRham.wedgeInnerFree_single
#print axioms HodgePilot.DeRham.rel_le_ker_wedgeInnerFree
#print axioms HodgePilot.DeRham.wedgeInner
#print axioms HodgePilot.DeRham.wedgeInner_mk_single
#print axioms HodgePilot.DeRham.wedgeInner_add
#print axioms HodgePilot.DeRham.wedgeInner_mul
#print axioms HodgePilot.DeRham.wedgeInner_algebraMap
#print axioms HodgePilot.DeRham.wedgeFree
#print axioms HodgePilot.DeRham.wedgeFree_single
#print axioms HodgePilot.DeRham.rel_le_ker_wedgeFree
#print axioms HodgePilot.DeRham.wedgeP
#print axioms HodgePilot.DeRham.wedgeP_mk_single
#print axioms HodgePilot.DeRham.wedgeP_gen
#print axioms HodgePilot.DeRham.fin_one_update_eq
#print axioms HodgePilot.DeRham.wedgeP_one_flip
#print axioms HodgePilot.DeRham.wedgeP_one_swap
#print axioms HodgePilot.DeRham.wedgeP_one_self
#print axioms HodgePilot.DeRham.gen_cons_cons_add_eq_zero
#print axioms HodgePilot.DeRham.gen_cons_cons_self
#print axioms HodgePilot.DeRham.wedgeP_wedgeP_add_eq_zero
#print axioms HodgePilot.DeRham.wedgeP_wedgeP_self
#print axioms HodgePilot.DeRham.smul_cancel_of_unit
#print axioms HodgePilot.DeRham.gen1f
#print axioms HodgePilot.DeRham.update_fin_one_const
#print axioms HodgePilot.DeRham.gen1f_add
#print axioms HodgePilot.DeRham.gen1f_mul
#print axioms HodgePilot.DeRham.gen1f_algebraMap
#print axioms HodgePilot.DeRham.locMap_gen_one
#print axioms HodgePilot.DeRham.wedgeLocMixedHom
#print axioms HodgePilot.DeRham.wedgeLocMixed0
#print axioms HodgePilot.DeRham.wedgeLocMixed
#print axioms HodgePilot.DeRham.wedgeLocMixed_locMap
#print axioms HodgePilot.DeRham.wedgeLocMixed_add_eq_zero
#print axioms HodgePilot.DeRham.wedgeLocMixed_self
#print axioms HodgePilot.DeRham.retractVal
#print axioms HodgePilot.DeRham.retractVal_zero
#print axioms HodgePilot.DeRham.retractVal_succ
#print axioms HodgePilot.DeRham.retractVal_update_add
#print axioms HodgePilot.DeRham.retractVal_update_mul
#print axioms HodgePilot.DeRham.retractVal_update_algebraMap
#print axioms HodgePilot.DeRham.retractVal_wedge_eq_zero
#print axioms HodgePilot.DeRham.retractVal_eq_zero
#print axioms HodgePilot.DeRham.retractVal_algebraMap_tuple
#print axioms HodgePilot.DeRham.retractFree
#print axioms HodgePilot.DeRham.retractFree_single
#print axioms HodgePilot.DeRham.rel_le_ker_retractFree
#print axioms HodgePilot.DeRham.retract
#print axioms HodgePilot.DeRham.retract_mk_single
#print axioms HodgePilot.DeRham.retract_comp
#print axioms HodgePilot.DeRham.locMap_exists_of_eq
#print axioms HodgePilot.DeRham.locMap_isLocalizedModule
#print axioms HodgePilot.DeRham.drLocEquiv
#print axioms HodgePilot.DeRham.drLocEquiv_mk_one

/-! Analytification stage 3: the analytic topology on the scheme-theoretic
ℂ-points of a scheme, by the cover-free final-topology route, agreeing with
the affine construction on affine opens. -/

#print axioms HodgePilot.Analytic.awayRes
#print axioms HodgePilot.Analytic.awayRes_apply
#print axioms HodgePilot.Analytic.awayRes_ne_zero
#print axioms HodgePilot.Analytic.isUnit_apply_powers
#print axioms HodgePilot.Analytic.awayLift
#print axioms HodgePilot.Analytic.awayLift_algebraMap
#print axioms HodgePilot.Analytic.awayRes_awayLift
#print axioms HodgePilot.Analytic.awayEquiv
#print axioms HodgePilot.Analytic.continuous_awayRes
#print axioms HodgePilot.Analytic.continuous_awayEquiv
#print axioms HodgePilot.Analytic.continuous_awayLift
#print axioms HodgePilot.Analytic.awayHomeomorph
#print axioms HodgePilot.Analytic.awayRes_eq_val_comp
#print axioms HodgePilot.Analytic.isOpenEmbedding_awayRes
#print axioms HodgePilot.Analytic.range_awayRes
#print axioms HodgePilot.Analytic.algHomOfSpecHom
#print axioms HodgePilot.Analytic.SpecMap_algHomOfSpecHom
#print axioms HodgePilot.Analytic.SPoints
#print axioms HodgePilot.Analytic.probe
#print axioms HodgePilot.Analytic.probe_coe
#print axioms HodgePilot.Analytic.Chart
#print axioms HodgePilot.Analytic.instTopSPoints
#print axioms HodgePilot.Analytic.topSPoints_eq
#print axioms HodgePilot.Analytic.continuous_probeChart
#print axioms HodgePilot.Analytic.continuous_of_probeCharts
#print axioms HodgePilot.Analytic.isOpen_SPoints_iff
#print axioms HodgePilot.Analytic.injective_probeChart
#print axioms HodgePilot.Analytic.bridge_eq_probe_id
#print axioms HodgePilot.Analytic.continuous_bridge
#print axioms HodgePilot.Analytic.continuous_bridge_symm
#print axioms HodgePilot.Analytic.affineSPointsHomeomorph
#print axioms HodgePilot.Analytic.affineOpenChart
#print axioms HodgePilot.Analytic.exists_chart_mem
#print axioms HodgePilot.Analytic.mem_basicOpen_toZariski
#print axioms HodgePilot.Analytic.exists_away_factor
#print axioms HodgePilot.Analytic.continuous_probe
#print axioms HodgePilot.Analytic.toSpace
#print axioms HodgePilot.Analytic.toSpace_probe
#print axioms HodgePilot.Analytic.continuous_toSpace
#print axioms HodgePilot.Analytic.isOpenMap_probeChart
#print axioms HodgePilot.Analytic.isOpenEmbedding_probeChart
#print axioms HodgePilot.Analytic.mapSPoints
#print axioms HodgePilot.Analytic.continuous_mapSPoints
#print axioms HodgePilot.Analytic.mapSPoints_id
#print axioms HodgePilot.Analytic.mapSPoints_comp
#print axioms HodgePilot.Analytic.sPointsEquivClosedPoints

/-! Reconstruction stage 4.5: the antipode on the coefficient bialgebra via
duality of Hodge structures — the coefficient Hopf algebra. No group scheme
and no reconstruction claimed. -/

#print axioms HodgePilot.HodgeStructCat.leftUnitor_inv_toLinearMap
#print axioms HodgePilot.HodgeStructCat.rightUnitor_inv_toLinearMap
#print axioms HodgePilot.HodgeStructCat.dualEval_toLinearMap
#print axioms HodgePilot.HodgeStructCat.dualCoeval_toLinearMap
#print axioms HodgePilot.HodgeStructCat.rightAdjointMate_toLinearMap
#print axioms HodgePilot.CoeffAntipodeData
#print axioms HodgePilot.CoeffAntipodeData.mk
#print axioms HodgePilot.CoeffAntipodeData.inv
#print axioms HodgePilot.CoeffAntipodeData.dualAt
#print axioms HodgePilot.CoeffAntipodeData.dualInv
#print axioms HodgePilot.CoeffAntipodeData.dualInv_dualAt
#print axioms HodgePilot.CoeffAntipodeData.dualAt_dualInv
#print axioms HodgePilot.CoeffAntipodeData.transposeMor
#print axioms HodgePilot.CoeffAntipodeData.transpose_dual
#print axioms HodgePilot.CoeffAntipodeData.evalMor
#print axioms HodgePilot.CoeffAntipodeData.eval_concat
#print axioms HodgePilot.CoeffAntipodeData.coevalMor
#print axioms HodgePilot.CoeffAntipodeData.coeval_unitVec
#print axioms HodgePilot.CoeffAntipodeData.antipodeAux
#print axioms HodgePilot.CoeffAntipodeData.antipodeAux_tmul
#print axioms HodgePilot.CoeffAntipodeData.flip_dualAt_transpose
#print axioms HodgePilot.CoeffAntipodeData.dualInv_comp
#print axioms HodgePilot.CoeffAntipodeData.coeffAntipode
#print axioms HodgePilot.CoeffAntipodeData.coeffAntipode_matrixCoeff
#print axioms HodgePilot.CoeffAntipodeData.sum_eval_functional
#print axioms HodgePilot.CoeffAntipodeData.coeval_functional
#print axioms HodgePilot.CoeffAntipodeData.antipode_convolution_left
#print axioms HodgePilot.CoeffAntipodeData.antipode_convolution_right
#print axioms HodgePilot.CoeffAntipodeData.hopfAlgebra
#print axioms HodgePilot.HodgeStructCat.doubleDualObjIso
#print axioms HodgePilot.HodgeStructCat.dualUnitIso
#print axioms HodgePilot.tensorPowIso
#print axioms HodgePilot.powDualIso
#print axioms HodgePilot.wordDual
#print axioms HodgePilot.dualWord
#print axioms HodgePilot.wordDualHom
#print axioms HodgePilot.wordDualInv
#print axioms HodgePilot.wordDualInv_wordDualHom_apply
#print axioms HodgePilot.wordDualHom_wordDualInv_apply
#print axioms HodgePilot.wordAntipodeData
#print axioms HodgePilot.instHopfAlgebraMtCoalgebra
#print axioms HodgePilot.mtCoalgebra_antipode_def
#print axioms HodgePilot.antipode_matrixCoeff
#print axioms HodgePilot.antipode_mtUnit
#print axioms HodgePilot.coeffCounit_antipode
#print axioms HodgePilot.mtAntipodeAlgHom
#print axioms HodgePilot.mtHopfObj
#print axioms HodgePilot.mtCommHopfObj

/-! Wall-1 charts S1: the Jacobian bridge — Fréchet derivatives of polynomial
maps identified with the algebraic Jacobian of a submersive presentation at
every ℂ-point; the extended-map IFT input package. No manifolds, no charts,
no dimension claims. -/

#print axioms HodgePilot.JacobianBridge.polyGrad
#print axioms HodgePilot.JacobianBridge.polyGrad_apply
#print axioms HodgePilot.JacobianBridge.polyGrad_C
#print axioms HodgePilot.JacobianBridge.polyGrad_add
#print axioms HodgePilot.JacobianBridge.polyGrad_mul_X
#print axioms HodgePilot.JacobianBridge.hasFDerivAt_eval
#print axioms HodgePilot.JacobianBridge.analyticAt_eval
#print axioms HodgePilot.JacobianBridge.hasStrictFDerivAt_eval
#print axioms HodgePilot.JacobianBridge.hasStrictFDerivAt_eval_pi
#print axioms HodgePilot.JacobianBridge.analyticAt_eval_pi
#print axioms HodgePilot.JacobianBridge.ambient
#print axioms HodgePilot.JacobianBridge.ambient_apply
#print axioms HodgePilot.JacobianBridge.ambient_algebraMap
#print axioms HodgePilot.JacobianBridge.isEmbedding_ambient
#print axioms HodgePilot.JacobianBridge.Kappa
#print axioms HodgePilot.JacobianBridge.kappaProj
#print axioms HodgePilot.JacobianBridge.kappaProj_apply
#print axioms HodgePilot.JacobianBridge.extendedMap
#print axioms HodgePilot.JacobianBridge.extendedMap_def
#print axioms HodgePilot.JacobianBridge.extendedMap_apply
#print axioms HodgePilot.JacobianBridge.analyticAt_extendedMap
#print axioms HodgePilot.JacobianBridge.extendedDeriv
#print axioms HodgePilot.JacobianBridge.extendedDeriv_apply
#print axioms HodgePilot.JacobianBridge.hasStrictFDerivAt_extendedMap
#print axioms HodgePilot.JacobianBridge.evalJacobiMatrix
#print axioms HodgePilot.JacobianBridge.evalJacobiMatrix_apply
#print axioms HodgePilot.JacobianBridge.apply_jacobian
#print axioms HodgePilot.JacobianBridge.isUnit_apply_jacobian
#print axioms HodgePilot.JacobianBridge.sumEquiv
#print axioms HodgePilot.JacobianBridge.sumEquiv_inl
#print axioms HodgePilot.JacobianBridge.sumEquiv_inr
#print axioms HodgePilot.JacobianBridge.blockMatrix
#print axioms HodgePilot.JacobianBridge.det_blockMatrix
#print axioms HodgePilot.JacobianBridge.extendedDeriv_eq_comp
#print axioms HodgePilot.JacobianBridge.bijective_extendedDeriv
#print axioms HodgePilot.JacobianBridge.extendedDerivEquiv
#print axioms HodgePilot.JacobianBridge.coe_extendedDerivEquiv
#print axioms HodgePilot.JacobianBridge.hasStrictFDerivAt_extendedMap_equiv
#print axioms HodgePilot.JacobianBridge.range_ambient

/-! Wall-1 analytic layer stage 1: the holomorphic structure sheaf via the
ω-generic smooth-sheaf machinery, holomorphic differential forms with
d ∘ d = 0, and the one-variable disc Poincaré lemma. No claims beyond
dimension one, no comparison, no resolution claims. -/

#print axioms HodgePilot.holomorphicSheaf
#print axioms HodgePilot.holomorphicSheafOfChartedSpace
#print axioms HodgePilot.holomorphicSheaf_obj_eq
#print axioms HodgePilot.holomorphicSheaf.instCommRingSections
#print axioms HodgePilot.holomorphicSheaf.coeFun
#print axioms HodgePilot.contMDiff_omega_iff_analyticOnNhd
#print axioms HodgePilot.holomorphicSheaf.contMDiff_section
#print axioms HodgePilot.sectionExtend
#print axioms HodgePilot.sectionExtend_apply_of_mem
#print axioms HodgePilot.analyticOnNhd_sectionExtend
#print axioms HodgePilot.sectionOfAnalyticOnNhd
#print axioms HodgePilot.sectionOfAnalyticOnNhd_apply
#print axioms HodgePilot.sectionExtend_sectionOfAnalyticOnNhd
#print axioms HodgePilot.constSection
#print axioms HodgePilot.constRingHom
#print axioms HodgePilot.map_constSection
#print axioms HodgePilot.holomorphicPresheafCommRing
#print axioms HodgePilot.holomorphicSheafCommRing
#print axioms HodgePilot.holomorphicSheafEval
#print axioms HodgePilot.holomorphicSheafEval_germ
#print axioms HodgePilot.holomorphicSheafEval_surjective
#print axioms HodgePilot.AnalyticOnNhd.extDeriv_analytic
#print axioms HodgePilot.extDeriv_extDeriv_of_analytic
#print axioms HodgePilot.coeff1
#print axioms HodgePilot.alt_fin1_eq
#print axioms HodgePilot.exists_primitive_form

/-! Wall-2 stage 1: the dlog layer — logarithmic differentials at ring and
presheaf level toward the p = 1 cycle class map. No cycle class map claimed
yet. -/

#print axioms HodgePilot.DLog.konst
#print axioms HodgePilot.DLog.update_konst
#print axioms HodgePilot.DLog.gen_konst_add
#print axioms HodgePilot.DLog.gen_konst_mul
#print axioms HodgePilot.DLog.gen_konst_algebraMap
#print axioms HodgePilot.DLog.gen_konst_one
#print axioms HodgePilot.DLog.dlog
#print axioms HodgePilot.DLog.dlog_mul
#print axioms HodgePilot.DLog.dlog_one
#print axioms HodgePilot.DLog.dlogHom
#print axioms HodgePilot.DLog.dlogHom_apply
#print axioms HodgePilot.DLog.dlog_inv
#print axioms HodgePilot.DLog.d_dlog
#print axioms HodgePilot.DLog.map_dlog
#print axioms HodgePilot.DLog.brutalTruncGE_d_eq
#print axioms HodgePilot.DLog.ιBrutalTruncGE_f
#print axioms HodgePilot.DLog.comp_reindexZ_d_of_comp_d_eq_zero
#print axioms HodgePilot.DLog.singleToReindexZ
#print axioms HodgePilot.DLog.singleToBrutalTruncGE
#print axioms HodgePilot.DLog.singleToReindexZ_f_one
#print axioms HodgePilot.DLog.singleToBrutalTruncGE_f_one
#print axioms HodgePilot.DLog.singleToBrutalTruncGE_ι
#print axioms HodgePilot.DLog.singleShiftedHom
#print axioms HodgePilot.DLog.chernShape
#print axioms HodgePilot.DLog.chernShape_apply
#print axioms HodgePilot.DLog.singleFunctor_obj_eq
#print axioms HodgePilot.DLog.instToAddCommGrpIsEquivalence
#print axioms HodgePilot.DLog.ringUnitsAb
#print axioms HodgePilot.DLog.instRingUnitsAbPreservesLimits
#print axioms HodgePilot.DLog.unitsAb
#print axioms HodgePilot.DLog.unitsAb_sections
#print axioms HodgePilot.DLog.unitsAb_restrict
#print axioms HodgePilot.DLog.unitsH
#print axioms HodgePilot.DLog.instAddCommGroupUnitsH
#print axioms HodgePilot.DLog.unitsH1
#print axioms HodgePilot.DLog.unitsAffine
#print axioms HodgePilot.DLog.unitsAffine_presheaf
#print axioms HodgePilot.DLog.unitsAffine_sections
#print axioms HodgePilot.DLog.unitsAffineH
#print axioms HodgePilot.DLog.instAddCommGroupUnitsAffineH
#print axioms HodgePilot.DLog.drAbOpens
#print axioms HodgePilot.DLog.drAbOpens_obj
#print axioms HodgePilot.DLog.drAbOpens_map
#print axioms HodgePilot.DLog.dAbOpens
#print axioms HodgePilot.DLog.dAbOpens_app
#print axioms HodgePilot.DLog.dAbOpens_comp_dAbOpens
#print axioms HodgePilot.DLog.drComplexAbOpens
#print axioms HodgePilot.DLog.drComplexAbOpens_X
#print axioms HodgePilot.DLog.drComplexAbOpens_d
#print axioms HodgePilot.DLog.dlogOpens
#print axioms HodgePilot.DLog.dlogOpens_app
#print axioms HodgePilot.DLog.dlogOpens_comp_dAbOpens
#print axioms HodgePilot.DLog.dlogOpens_comp_d
#print axioms HodgePilot.DLog.dlogSingle
#print axioms HodgePilot.DLog.dlogSingleFull
#print axioms HodgePilot.DLog.dlogSingle_ι
#print axioms HodgePilot.DLog.siteRestrict
#print axioms HodgePilot.DLog.instSiteRestrictAdditive
#print axioms HodgePilot.DLog.drAbSite
#print axioms HodgePilot.DLog.drAbSite_eq_presheafSite
#print axioms HodgePilot.DLog.drComplexAbSite
#print axioms HodgePilot.DLog.drComplexAbSite_X
#print axioms HodgePilot.DLog.drComplexAbSite_d
#print axioms HodgePilot.DLog.dlogSite
#print axioms HodgePilot.DLog.dlogSite_app
#print axioms HodgePilot.DLog.dlogSite_comp_d
#print axioms HodgePilot.DLog.dlogSingleSite
#print axioms HodgePilot.DLog.dlogSingleSiteFull
#print axioms HodgePilot.DLog.dlogSingleSite_ι

/-! Comparison campaign S4(iii) — THE ASSEMBLY: sheaf condition for the de
Rham presheaf via the localization theorem, the de Rham sheaf complex, and
scheme-level de Rham hypercohomology with its filtration by brutal
truncation. Both sides of the future Betti–de Rham comparison now exist as
constructed objects; no comparison theorem is claimed. -/

#print axioms HodgePilot.DeRhamSheaf.map_smul_alg
#print axioms HodgePilot.DeRhamSheaf.locAlgEquiv
#print axioms HodgePilot.DeRhamSheaf.locToC
#print axioms HodgePilot.DeRhamSheaf.cToLoc
#print axioms HodgePilot.DeRhamSheaf.locToC_algebraMap
#print axioms HodgePilot.DeRhamSheaf.cToLoc_algebraMap
#print axioms HodgePilot.DeRhamSheaf.locToC_comp_toAlgHom
#print axioms HodgePilot.DeRhamSheaf.cToLoc_comp_toAlgHom
#print axioms HodgePilot.DeRhamSheaf.drMap_locToC_locMap
#print axioms HodgePilot.DeRhamSheaf.drMap_cToLoc_map
#print axioms HodgePilot.DeRhamSheaf.drMap_locToC_cToLoc
#print axioms HodgePilot.DeRhamSheaf.exists_map_eq_pow_smul
#print axioms HodgePilot.DeRhamSheaf.exists_pow_smul_eq_of_map_eq
#print axioms HodgePilot.DeRhamSheaf.eq_zero_of_pow_smul_eq_zero
#print axioms HodgePilot.DeRhamSheaf.sheafToPresheaf_additive
#print axioms HodgePilot.DeRhamSheaf.whiskeringLeft_obj_additive
#print axioms HodgePilot.DeRhamSheaf.sheafPushforwardContinuous_additive
#print axioms HodgePilot.DeRhamSheaf.isScalarTower_res
#print axioms HodgePilot.DeRhamSheaf.exists_res_map_eq_pow_smul
#print axioms HodgePilot.DeRhamSheaf.exists_pow_smul_eq_of_res_map_eq
#print axioms HodgePilot.DeRhamSheaf.eq_zero_of_res_pow_smul_eq_zero
#print axioms HodgePilot.DeRhamSheaf.basicOpen_mul_le_left
#print axioms HodgePilot.DeRhamSheaf.basicOpen_mul_le_right
#print axioms HodgePilot.DeRhamSheaf.res_res
#print axioms HodgePilot.DeRhamSheaf.map_res_map_res
#print axioms HodgePilot.DeRhamSheaf.eq_of_res_map_eq_of_span
#print axioms HodgePilot.DeRhamSheaf.exists_glue
#print axioms HodgePilot.DeRhamSheaf.basicOpen_mul_site_le_left
#print axioms HodgePilot.DeRhamSheaf.basicOpen_mul_site_le_right
#print axioms HodgePilot.DeRhamSheaf.basicOpen_res_le
#print axioms HodgePilot.DeRhamSheaf.isSheaf_forget
#print axioms HodgePilot.DeRhamSheaf.isSheaf_presheafSite
#print axioms HodgePilot.DeRhamSheaf.deRhamSheaf
#print axioms HodgePilot.DeRhamSheaf.isSheaf_presheafSiteAb
#print axioms HodgePilot.DeRhamSheaf.deRhamSheafAb
#print axioms HodgePilot.DeRhamSheaf.dSheafAb
#print axioms HodgePilot.DeRhamSheaf.dSheafAb_comp_dSheafAb
#print axioms HodgePilot.DeRhamSheaf.deRhamSheafComplexN
#print axioms HodgePilot.DeRhamSheaf.deRhamSheafComplexN_X
#print axioms HodgePilot.DeRhamSheaf.deRhamSheafComplexN_d
#print axioms HodgePilot.DeRhamSheaf.deRhamSheafComplex
#print axioms HodgePilot.DeRhamSheaf.hyperHdR
#print axioms HodgePilot.DeRhamSheaf.hodgeFiltrationDR
#print axioms HodgePilot.DeRhamSheaf.mem_hodgeFiltrationDR_iff
#print axioms HodgePilot.DeRhamSheaf.sheafEquiv_functor_additive
#print axioms HodgePilot.DeRhamSheaf.deRhamSheafSpace
#print axioms HodgePilot.DeRhamSheaf.deRhamSheafComplexSpaceN
#print axioms HodgePilot.DeRhamSheaf.hyperHdRSpace
#print axioms HodgePilot.DeRhamSheaf.HyperHdRSpaceAgreement
#print axioms HodgePilot.DeRhamSheaf.hyperHdRC
#print axioms HodgePilot.DeRhamSheaf.hodgeFiltrationDRC
#print axioms HodgePilot.DeRhamSheaf.BettiDeRhamComparison

/-! Reconstruction stage 5: the affine group scheme associated to the
coefficient Hopf algebra, with its functor of points. No Mumford–Tate claim,
no reconstruction theorem. -/

#print axioms HodgePilot.convInvOfCommAlgebra
#print axioms HodgePilot.conv_inv_def
#print axioms HodgePilot.convGroupOfCommAlgebra
#print axioms HodgePilot.convPointsMulEquiv
#print axioms HodgePilot.convPointsMulEquiv_apply
#print axioms HodgePilot.convPointsMulEquiv_symm_apply
#print axioms HodgePilot.convPointsMulEquiv_inv
#print axioms HodgePilot.coeffGroupScheme
#print axioms HodgePilot.coeffGroupScheme_X
#print axioms HodgePilot.coeffGroupScheme_mul_unop_hom
#print axioms HodgePilot.coeffGroupScheme_one_unop_hom
#print axioms HodgePilot.coeffGroupScheme_inv_unop_hom
#print axioms HodgePilot.inverse_coeffGroupScheme
#print axioms HodgePilot.CoeffPoints
#print axioms HodgePilot.coeffRatPoints
#print axioms HodgePilot.coeffPointsMulEquiv
#print axioms HodgePilot.coeffPointsMulEquiv_naturality
#print axioms HodgePilot.coeffPointsMap
#print axioms HodgePilot.coeffPointsMap_apply
#print axioms HodgePilot.coeffPointsFunctor
#print axioms HodgePilot.coeffPointsFunctor_obj
#print axioms HodgePilot.coeffPointsFunctor_map
#print axioms HodgePilot.coeffPointsFunctor_map_ofHom
#print axioms HodgePilot.CoeffPoints.ext_matrixCoeff
#print axioms HodgePilot.coeffPoints_one_matrixCoeff
#print axioms HodgePilot.coeffPoints_mul_matrixCoeff
#print axioms HodgePilot.coeffPoints_inv_apply
#print axioms HodgePilot.coeffPoints_inv_matrixCoeff

/-! Resolution campaign RA1+RA2: stalk detection of quasi-isomorphisms
(packaging the points-of-sites machinery) and the holomorphic de Rham
complex of abelian sheaves on ℂⁿ with its augmentation from the constant
sheaf. No exactness, no resolution statement, no comparison claimed. -/

#print axioms HodgePilot.StalkDetect.hyperHEquivOfQuasiIso
#print axioms HodgePilot.StalkDetect.hyperHEquivOfQuasiIso_apply
#print axioms HodgePilot.StalkDetect.sheafHyperHEquivOfQuasiIso
#print axioms HodgePilot.StalkDetect.sheafHyperHEquivOfQuasiIso_apply
#print axioms HodgePilot.StalkDetect.stalkAt
#print axioms HodgePilot.StalkDetect.stalkAtAdditive
#print axioms HodgePilot.StalkDetect.quasiIso_of_stalkwise_quasiIso
#print axioms HodgePilot.StalkDetect.stalkwise_quasiIso_of_quasiIso
#print axioms HodgePilot.StalkDetect.fiberPt
#print axioms HodgePilot.StalkDetect.germ
#print axioms HodgePilot.StalkDetect.germ_res
#print axioms HodgePilot.StalkDetect.germ_jointly_surjective
#print axioms HodgePilot.StalkDetect.germ_eq_iff
#print axioms HodgePilot.StalkDetect.germ_naturality
#print axioms HodgePilot.StalkDetect.constFiberIso
#print axioms HodgePilot.StalkDetect.toPresheafFiber_constFiberIso
#print axioms HodgePilot.StalkDetect.stalkConstIso
#print axioms HodgePilot.StalkDetect.toPresheafFiber_const_eq_constFiberIso_inv
#print axioms HodgePilot.StalkDetect.toSheafify_comp_germ
#print axioms HodgePilot.StalkDetect.toSheafify_germ_stalkConstIso
#print axioms HodgePilot.StalkDetect.omegaSheaf
#print axioms HodgePilot.StalkDetect.omegaSheaf_obj_eq
#print axioms HodgePilot.StalkDetect.omegaSheaf.instAddCommGroupSections
#print axioms HodgePilot.StalkDetect.sectionExtendV
#print axioms HodgePilot.StalkDetect.sectionExtendV_apply_of_mem
#print axioms HodgePilot.StalkDetect.analyticOnNhd_sectionExtendV
#print axioms HodgePilot.StalkDetect.sectionOfAnalyticOnNhdV
#print axioms HodgePilot.StalkDetect.sectionOfAnalyticOnNhdV_apply
#print axioms HodgePilot.StalkDetect.sectionExtendV_map_eq
#print axioms HodgePilot.StalkDetect.omegaPresheafAb
#print axioms HodgePilot.StalkDetect.omegaSheafAb
#print axioms HodgePilot.StalkDetect.omegaSheafAb_obj
#print axioms HodgePilot.StalkDetect.FormSpace
#print axioms HodgePilot.StalkDetect.formSheafAb
#print axioms HodgePilot.StalkDetect.dSection
#print axioms HodgePilot.StalkDetect.dSection_apply
#print axioms HodgePilot.StalkDetect.dSection_add
#print axioms HodgePilot.StalkDetect.dSection_map
#print axioms HodgePilot.StalkDetect.extDeriv_const_eq_zero
#print axioms HodgePilot.StalkDetect.dSection_dSection
#print axioms HodgePilot.StalkDetect.dPresheafAb
#print axioms HodgePilot.StalkDetect.dSheafForms
#print axioms HodgePilot.StalkDetect.dSheafForms_comp_dSheafForms
#print axioms HodgePilot.StalkDetect.holomorphicDeRhamComplexN
#print axioms HodgePilot.StalkDetect.holomorphicDeRhamComplexN_X
#print axioms HodgePilot.StalkDetect.holomorphicDeRhamComplexN_d
#print axioms HodgePilot.StalkDetect.holomorphicDeRhamComplexN_d_zero_one
#print axioms HodgePilot.StalkDetect.holomorphicDeRhamComplexZ
#print axioms HodgePilot.StalkDetect.constFormSection
#print axioms HodgePilot.StalkDetect.constFormSection_add
#print axioms HodgePilot.StalkDetect.augmentPresheaf
#print axioms HodgePilot.StalkDetect.augment
#print axioms HodgePilot.StalkDetect.augment_homEquiv
#print axioms HodgePilot.StalkDetect.sheafToPresheafAdditive
#print axioms HodgePilot.StalkDetect.toSheafify_comp_augment
#print axioms HodgePilot.StalkDetect.augmentPresheaf_comp_d
#print axioms HodgePilot.StalkDetect.augment_comp_dSheafForms
#print axioms HodgePilot.StalkDetect.augment_comp_d

/-! Resolution campaign RA3+RA4: the one-variable resolution — the constant
sheaf resolves by the holomorphic de Rham complex on opens of ℂ (stalkwise
via disc primitives), with the induced identification of sheaf cohomology
with holomorphic de Rham hypercohomology in dimension one. Everything is
analytic-side-internal; no algebraic-analytic comparison is claimed. -/

#print axioms HodgePilot.DiscResolution.comp_reindexZ_d_of_comp_d_eq_zero₀
#print axioms HodgePilot.DiscResolution.singleZeroToReindexZ
#print axioms HodgePilot.DiscResolution.singleZeroToReindexZ_f_zero
#print axioms HodgePilot.DiscResolution.oneVec
#print axioms HodgePilot.DiscResolution.pi_alt_fin1_eq
#print axioms HodgePilot.DiscResolution.formSpace_apply_eq_zero
#print axioms HodgePilot.DiscResolution.formSpace_subsingleton
#print axioms HodgePilot.DiscResolution.exists_primitive_form_pi
#print axioms HodgePilot.DiscResolution.const_of_extDeriv_eq_zero
#print axioms HodgePilot.DiscResolution.isZero_formSheafAb_two
#print axioms HodgePilot.DiscResolution.isZero_deRhamZ_X_two
#print axioms HodgePilot.DiscResolution.isZero_deRhamZ_X_neg
#print axioms HodgePilot.DiscResolution.stalk_augment_stalkConstIso_inv
#print axioms HodgePilot.DiscResolution.stalk_augment_injective
#print axioms HodgePilot.DiscResolution.stalk_exact_deg0
#print axioms HodgePilot.DiscResolution.stalk_exact_deg1
#print axioms HodgePilot.DiscResolution.resolutionMap
#print axioms HodgePilot.DiscResolution.resolutionMap_f_zero
#print axioms HodgePilot.DiscResolution.stalkReindex0
#print axioms HodgePilot.DiscResolution.stalkReindex1
#print axioms HodgePilot.DiscResolution.stalkSingle0
#print axioms HodgePilot.DiscResolution.stalk_d_zero_one
#print axioms HodgePilot.DiscResolution.stalk_resolutionMap_f_zero
#print axioms HodgePilot.DiscResolution.quasiIso_stalk_resolutionMap
#print axioms HodgePilot.DiscResolution.quasiIso_resolutionMap
#print axioms HodgePilot.DiscResolution.analyticDeRhamEquiv
#print axioms HodgePilot.DiscResolution.analyticDeRhamEquiv_apply

/-! GAGA-campaign opener GG.S0+GG.S1: pullback exactness packaging and
hypercohomology transport along π⁻¹ — the plumbing for a future constructed
comparison morphism. Its iso-ness is not claimed anywhere. -/

#print axioms HodgePilot.PullbackExact.pullbackPreservesFiniteLimits
#print axioms HodgePilot.PullbackExact.pullbackPreservesFiniteColimits
#print axioms HodgePilot.PullbackExact.pullbackAdditive
#print axioms HodgePilot.PullbackExact.pullbackConstantSheafIso
#print axioms HodgePilot.PullbackExact.pullbackConstantSheafObjIso
#print axioms HodgePilot.PullbackExact.constHPullback
#print axioms HodgePilot.PullbackExact.bettiMap
#print axioms HodgePilot.PullbackExact.bettiMapC
#print axioms HodgePilot.HyperPullback.mapStupidTruncF
#print axioms HodgePilot.HyperPullback.mapStupidTruncF_eq
#print axioms HodgePilot.HyperPullback.mapStupidTruncF_eq_zero
#print axioms HodgePilot.HyperPullback.mapStupidTrunc
#print axioms HodgePilot.HyperPullback.mapStupidTrunc_f
#print axioms HodgePilot.HyperPullback.mapStupidTrunc_ι
#print axioms HodgePilot.HyperPullback.mapBrutalTruncGE
#print axioms HodgePilot.HyperPullback.mapBrutalTruncGE_ι
#print axioms HodgePilot.HyperPullback.hyperHMapOf
#print axioms HodgePilot.HyperPullback.hyperHMapOf_apply
#print axioms HodgePilot.HyperPullback.hyperHMapOf_naturality
#print axioms HodgePilot.HyperPullback.hyperHMapOf_hodgeFiltration_le
#print axioms HodgePilot.HyperPullback.sheafPullbackFunctor
#print axioms HodgePilot.HyperPullback.sheafPullbackFunctor_preservesFiniteLimits
#print axioms HodgePilot.HyperPullback.sheafPullbackFunctor_preservesFiniteColimits
#print axioms HodgePilot.HyperPullback.sheafPullbackFunctor_additive
#print axioms HodgePilot.HyperPullback.sheafPullbackHyperHMap
#print axioms HodgePilot.HyperPullback.sheafPullback_hodgeFiltration_le

/-! Chern campaign CC-S1: functoriality of sheaf cohomology under
continuous maps (cohomology pullback), consumed by three campaigns.
Nothing about Chern classes. -/

#print axioms HodgePilot.PullbackCohomology.pullbackAb
#print axioms HodgePilot.PullbackCohomology.instPreservesFiniteLimitsPullbackAb
#print axioms HodgePilot.PullbackCohomology.instIsLeftAdjointPullbackAb
#print axioms HodgePilot.PullbackCohomology.instPreservesFiniteColimitsPullbackAb
#print axioms HodgePilot.PullbackCohomology.instAdditivePushforwardAb
#print axioms HodgePilot.PullbackCohomology.instAdditivePullbackAb
#print axioms HodgePilot.PullbackCohomology.pushforwardSectionsIso
#print axioms HodgePilot.PullbackCohomology.pullbackConstantSheafIso
#print axioms HodgePilot.PullbackCohomology.pullbackConstIso
#print axioms HodgePilot.PullbackCohomology.pullbackConstIso_naturality
#print axioms HodgePilot.PullbackCohomology.pullbackZIso
#print axioms HodgePilot.PullbackCohomology.pullbackH
#print axioms HodgePilot.PullbackCohomology.pullbackH_apply
#print axioms HodgePilot.PullbackCohomology.pullbackH_naturality
#print axioms HodgePilot.PullbackCohomology.pullbackH_constMap_comm
#print axioms HodgePilot.PullbackCohomology.bettiPullbackIsoQ
#print axioms HodgePilot.PullbackCohomology.bettiPullbackIsoC
#print axioms HodgePilot.PullbackCohomology.bettiMap
#print axioms HodgePilot.PullbackCohomology.bettiMapC
#print axioms HodgePilot.PullbackCohomology.bettiMap_zero
#print axioms HodgePilot.PullbackCohomology.bettiMap_add
#print axioms HodgePilot.PullbackCohomology.toComplexCoeffs_bettiMap
#print axioms HodgePilot.PullbackCohomology.schemeBettiMap
#print axioms HodgePilot.PullbackCohomology.analyticBettiMap
#print axioms HodgePilot.PullbackCohomology.hyperHPullback
#print axioms HodgePilot.PullbackCohomology.hyperHPullback_apply
#print axioms HodgePilot.PullbackCohomology.hyperHPullback_naturality_aux
#print axioms HodgePilot.PullbackCohomology.hyperHPullback_naturality
#print axioms HodgePilot.PullbackCohomology.spaceHyperHPullback

/-! Wall-1 charts S2: the slice-chart engine — partial homeomorphisms on
the ℂ-points of a submersive presentation from the analytic inverse
function theorem. No manifold instance, no dimension claims. -/

#print axioms HodgePilot.SliceChart.apply_aeval
#print axioms HodgePilot.SliceChart.eval_relation_ambient
#print axioms HodgePilot.SliceChart.iftChart
#print axioms HodgePilot.SliceChart.iftChart_coe
#print axioms HodgePilot.SliceChart.mem_iftChart_source
#print axioms HodgePilot.SliceChart.chartFun
#print axioms HodgePilot.SliceChart.chartFun_apply
#print axioms HodgePilot.SliceChart.iftChart_ambient
#print axioms HodgePilot.SliceChart.chartSource
#print axioms HodgePilot.SliceChart.mem_chartSource_iff
#print axioms HodgePilot.SliceChart.mem_chartSource_self
#print axioms HodgePilot.SliceChart.isOpen_chartSource
#print axioms HodgePilot.SliceChart.chartTarget
#print axioms HodgePilot.SliceChart.mem_chartTarget_iff
#print axioms HodgePilot.SliceChart.isOpen_chartTarget
#print axioms HodgePilot.SliceChart.chartInv
#print axioms HodgePilot.SliceChart.symm_mem_range_ambient
#print axioms HodgePilot.SliceChart.ambient_chartInv
#print axioms HodgePilot.SliceChart.chartFun_mem_chartTarget
#print axioms HodgePilot.SliceChart.chartInv_mem_chartSource
#print axioms HodgePilot.SliceChart.chartInv_chartFun
#print axioms HodgePilot.SliceChart.chartFun_chartInv
#print axioms HodgePilot.SliceChart.continuous_chartFun
#print axioms HodgePilot.SliceChart.continuousOn_chartInv
#print axioms HodgePilot.SliceChart.sliceChartPartialEquiv
#print axioms HodgePilot.SliceChart.sliceChart
#print axioms HodgePilot.SliceChart.sliceChart_apply
#print axioms HodgePilot.SliceChart.sliceChart_symm_apply
#print axioms HodgePilot.SliceChart.sliceChart_source
#print axioms HodgePilot.SliceChart.sliceChart_target
#print axioms HodgePilot.SliceChart.mem_sliceChart_source
#print axioms HodgePilot.SliceChart.ambient_sliceChart_symm
#print axioms HodgePilot.SliceChart.analyticAt_iftChart_symm
#print axioms HodgePilot.SliceChart.analyticAt_iftChart_symm_of_mem
#print axioms HodgePilot.SliceChart.analyticAt_symm_section
#print axioms HodgePilot.SliceChart.analyticAt_symm_section_of_mem
#print axioms HodgePilot.SliceChart.analyticAt_eval_symm_section
#print axioms HodgePilot.SliceChart.analyticAt_eval_symm_section_of_mem
#print axioms HodgePilot.SliceChart.sliceChart_symm_apply_eq_eval
#print axioms HodgePilot.SliceChart.analyticAt_sliceChart_symm_apply_center
#print axioms HodgePilot.SliceChart.analyticAt_sliceChart_symm_apply
#print axioms HodgePilot.SliceChart.sliceChartOfSubmersive
#print axioms HodgePilot.SliceChart.sliceChartOfSubmersive_def
#print axioms HodgePilot.SliceChart.mem_sliceChartOfSubmersive_source
#print axioms HodgePilot.SliceChart.analyticAt_sliceChartOfSubmersive_symm_apply

/-! Wall-2 stage 2: the first Chern class composite c₁ from H¹ of the units
sheaf into the first Hodge-filtration step of de Rham hypercohomology. -/

#print axioms HodgePilot.CycleClassOne.chernShape_comp_hyperHMap
#print axioms HodgePilot.CycleClassOne.dlogSheaf
#print axioms HodgePilot.CycleClassOne.dlogSheaf_hom
#print axioms HodgePilot.CycleClassOne.dlogSheaf_app
#print axioms HodgePilot.CycleClassOne.dlogSheaf_comp_d
#print axioms HodgePilot.CycleClassOne.chernOneSingle
#print axioms HodgePilot.CycleClassOne.chernOneSingleFull
#print axioms HodgePilot.CycleClassOne.chernOneSingle_ι
#print axioms HodgePilot.CycleClassOne.chernOneTrunc
#print axioms HodgePilot.CycleClassOne.chernOne
#print axioms HodgePilot.CycleClassOne.chernOne_apply
#print axioms HodgePilot.CycleClassOne.chernOneFull
#print axioms HodgePilot.CycleClassOne.chernOne_eq_full
#print axioms HodgePilot.CycleClassOne.chernOne_mem_hodgeFiltrationDR
#print axioms HodgePilot.CycleClassOne.range_chernOne_le
#print axioms HodgePilot.CycleClassOne.chernOneF
#print axioms HodgePilot.CycleClassOne.chernOneF_coe
#print axioms HodgePilot.CycleClassOne.chernOneC
#print axioms HodgePilot.CycleClassOne.chernOneC_mem_hodgeFiltrationDRC
#print axioms HodgePilot.CycleClassOne.chernOneCF

/-! Wall-1 Poincaré route P1 stage 1: polydisc/torus Cauchy integral
formula material — the several-complex-variables opener. No Poincaré
claims beyond the memo's stage-1 rung. -/

#print axioms HodgePilot.PolydiscCauchy.polydisc
#print axioms HodgePilot.PolydiscCauchy.closedPolydisc
#print axioms HodgePilot.PolydiscCauchy.mem_polydisc
#print axioms HodgePilot.PolydiscCauchy.mem_closedPolydisc
#print axioms HodgePilot.PolydiscCauchy.polydisc_subset_closedPolydisc
#print axioms HodgePilot.PolydiscCauchy.cons_mem_closedPolydisc
#print axioms HodgePilot.PolydiscCauchy.continuous_torusMap
#print axioms HodgePilot.PolydiscCauchy.norm_torusMap_apply_sub_center
#print axioms HodgePilot.PolydiscCauchy.torusMap_mem_closedPolydisc
#print axioms HodgePilot.PolydiscCauchy.torusMap_sub_ne_zero
#print axioms HodgePilot.PolydiscCauchy.torusIntegrable_kernel_smul
#print axioms HodgePilot.PolydiscCauchy.torusIntegral_sub_inv_smul
#print axioms HodgePilot.PolydiscCauchy.torusIntegral_sub_inv_smul_of_subset
#print axioms HodgePilot.PolydiscCauchy.torusIntegral_sub_inv_mul
#print axioms HodgePilot.PolydiscCauchy.two_pi_I_pow_ne_zero
#print axioms HodgePilot.PolydiscCauchy.inv_smul_torusIntegral_sub_inv
#print axioms HodgePilot.PolydiscCauchy.torusIntegral_sub_inv_smul_center

/-! Wall-1 charts S3 — the manifold flag: the analytic space of C-points of a
smooth affine presentation is a complex manifold (bundled IsManifold omega
instance), with the dimension-model atlas and the affine-space and G_m
anchors. Relative dimension = number of generators minus relations; no
Krull-dimension claim. Recovered from budget-cutoff salvage; audit lines
generated and kernel-verified by the main session. -/

#print axioms HodgePilot.ChartsStandardSmooth.nat_card_kappa
#print axioms HodgePilot.ChartsStandardSmooth.kappaEquivFin
#print axioms HodgePilot.ChartsStandardSmooth.reindexHomeomorph
#print axioms HodgePilot.ChartsStandardSmooth.finChart
#print axioms HodgePilot.ChartsStandardSmooth.finChart_apply
#print axioms HodgePilot.ChartsStandardSmooth.finChart_symm_apply
#print axioms HodgePilot.ChartsStandardSmooth.finChart_source
#print axioms HodgePilot.ChartsStandardSmooth.finChart_target
#print axioms HodgePilot.ChartsStandardSmooth.mem_finChart_source
#print axioms HodgePilot.ChartsStandardSmooth.mem_finChart_target
#print axioms HodgePilot.ChartsStandardSmooth.finChart_apply_symm
#print axioms HodgePilot.ChartsStandardSmooth.chartedSpaceCPoints
#print axioms HodgePilot.ChartsStandardSmooth.mem_atlas_chartedSpaceCPoints
#print axioms HodgePilot.ChartsStandardSmooth.isManifold_cpoints
#print axioms HodgePilot.ChartsStandardSmooth.chartedSpaceCPointsDimension
#print axioms HodgePilot.ChartsStandardSmooth.isManifold_cpoints_dimension
#print axioms HodgePilot.ChartsStandardSmooth.affinePresentation
#print axioms HodgePilot.ChartsStandardSmooth.affinePresentation_dimension
#print axioms HodgePilot.ChartsStandardSmooth.affineKappaEquiv
#print axioms HodgePilot.ChartsStandardSmooth.instChartedSpaceAffine
#print axioms HodgePilot.ChartsStandardSmooth.instIsManifoldAffine
#print axioms HodgePilot.ChartsStandardSmooth.gmRelation
#print axioms HodgePilot.ChartsStandardSmooth.GmRing
#print axioms HodgePilot.ChartsStandardSmooth.gmPre
#print axioms HodgePilot.ChartsStandardSmooth.gmPre_jacobiMatrix
#print axioms HodgePilot.ChartsStandardSmooth.gmPre_jacobian
#print axioms HodgePilot.ChartsStandardSmooth.isUnit_gmPre_jacobian
#print axioms HodgePilot.ChartsStandardSmooth.gmPresentation
#print axioms HodgePilot.ChartsStandardSmooth.gmPresentation_dimension
#print axioms HodgePilot.ChartsStandardSmooth.gmKappaEquiv
#print axioms HodgePilot.ChartsStandardSmooth.instChartedSpaceGm
#print axioms HodgePilot.ChartsStandardSmooth.instIsManifoldGm

/-! Track B stage B6: anchor computations for the coefficient Hopf algebra —
the trivial/unit anchor and the Tate anchor with its points group. No
Mumford-Tate claim, no reconstruction. -/

#print axioms HodgePilot.unitHodgeObj
#print axioms HodgePilot.matrixCoeff_emptyWord
#print axioms HodgePilot.unitPowIso
#print axioms HodgePilot.dualUnitPowIso
#print axioms HodgePilot.unitWordIso
#print axioms HodgePilot.matrixCoeff_unitWord
#print axioms HodgePilot.unit_counit_smul_one
#print axioms HodgePilot.unitCoeffAlgHom_ext
#print axioms HodgePilot.instSubsingletonUnitCoeffAlgHom
#print axioms HodgePilot.instUniqueUnitCoeffAlgHom
#print axioms HodgePilot.unitCoeffAlgEquiv
#print axioms HodgePilot.unitCoeffAlgEquiv_apply
#print axioms HodgePilot.unitCoeffAlgEquiv_symm_apply
#print axioms HodgePilot.unitCoeffBialgEquiv
#print axioms HodgePilot.unit_antipode_apply
#print axioms HodgePilot.coeffPoints_unit_eq_one
#print axioms HodgePilot.unitCoeffGroupScheme_points_subsingleton
#print axioms HodgePilot.laurentEvalAlgHom
#print axioms HodgePilot.laurentEvalAlgHom_apply
#print axioms HodgePilot.laurentEvalAlgHom_T
#print axioms HodgePilot.laurentUnit
#print axioms HodgePilot.laurentUnit_val
#print axioms HodgePilot.laurentUnit_inv
#print axioms HodgePilot.algHom_laurent_T_zpow
#print axioms HodgePilot.algHom_laurent_ext
#print axioms HodgePilot.laurentPointsUnitsEquiv
#print axioms HodgePilot.laurentPointsUnitsEquiv_apply
#print axioms HodgePilot.laurentPointsUnitsEquiv_symm_apply
#print axioms HodgePilot.laurentPointsUnitsEquiv_inv
#print axioms HodgePilot.gmHopfObj
#print axioms HodgePilot.gmGroupScheme
#print axioms HodgePilot.gmGroupScheme_X
#print axioms HodgePilot.gmGroupScheme_mul_unop_hom
#print axioms HodgePilot.gmGroupScheme_one_unop_hom
#print axioms HodgePilot.gmGroupScheme_inv_unop_hom
#print axioms HodgePilot.inverse_gmGroupScheme
#print axioms HodgePilot.gmPointsMulEquiv
#print axioms HodgePilot.gmPointsMulEquiv_apply_val
#print axioms HodgePilot.gmPointsFunctor
#print axioms HodgePilot.gmPointsFunctor_obj

/-! GAGA campaign stage 2: the model-space algebraic-to-analytic forms chain
map and comparison-morphism assembly (repaired-forward salvage). Iso-ness of
nothing is claimed. -/

#print axioms HodgePilot.ComparisonAffine.wedge1
#print axioms HodgePilot.ComparisonAffine.wedge1_add_left
#print axioms HodgePilot.ComparisonAffine.wedge1_smul_left
#print axioms HodgePilot.ComparisonAffine.wedge1_add_right
#print axioms HodgePilot.ComparisonAffine.wedge1_smul_right
#print axioms HodgePilot.ComparisonAffine.wedge1_zero_right
#print axioms HodgePilot.ComparisonAffine.comp_smulRight_smulRight
#print axioms HodgePilot.ComparisonAffine.wedge1_wedge1_self
#print axioms HodgePilot.ComparisonAffine.wedge1_wedge1_anticomm
#print axioms HodgePilot.ComparisonAffine.formOfTuple
#print axioms HodgePilot.ComparisonAffine.formOfTuple_cons
#print axioms HodgePilot.ComparisonAffine.formOfTuple_succ
#print axioms HodgePilot.ComparisonAffine.formOfTuple_update_add
#print axioms HodgePilot.ComparisonAffine.formOfTuple_update_smul
#print axioms HodgePilot.ComparisonAffine.formOfTupleML
#print axioms HodgePilot.ComparisonAffine.formOfTupleML_apply
#print axioms HodgePilot.ComparisonAffine.wedge1_formOfTuple_eq_zero_of_mem
#print axioms HodgePilot.ComparisonAffine.formOfTuple_eq_zero_of_eq
#print axioms HodgePilot.ComparisonAffine.smul_compContinuousLinearMap
#print axioms HodgePilot.ComparisonAffine.wedge1_compContinuousLinearMap
#print axioms HodgePilot.ComparisonAffine.formOfTuple_compContinuousLinearMap
#print axioms HodgePilot.ComparisonAffine.fderiv_eval
#print axioms HodgePilot.ComparisonAffine.polyGrad_mul
#print axioms HodgePilot.ComparisonAffine.polyGrad_algebraMap
#print axioms HodgePilot.ComparisonAffine.Poly
#print axioms HodgePilot.ComparisonAffine.FormFn
#print axioms HodgePilot.ComparisonAffine.evRing
#print axioms HodgePilot.ComparisonAffine.instModulePolyFormFn
#print axioms HodgePilot.ComparisonAffine.poly_smul_apply
#print axioms HodgePilot.ComparisonAffine.algForm
#print axioms HodgePilot.ComparisonAffine.algForm_apply
#print axioms HodgePilot.ComparisonAffine.algFormLin
#print axioms HodgePilot.ComparisonAffine.algFormLin_apply
#print axioms HodgePilot.ComparisonAffine.algForm_eq_sum
#print axioms HodgePilot.ComparisonAffine.analyticOnNhd_algForm
#print axioms HodgePilot.ComparisonAffine.preRealize
#print axioms HodgePilot.ComparisonAffine.preRealize_single
#print axioms HodgePilot.ComparisonAffine.polyGrad_comp_update
#print axioms HodgePilot.ComparisonAffine.preRealize_eq_zero_of_mem_relSet
#print axioms HodgePilot.ComparisonAffine.rel_le_ker_preRealize
#print axioms HodgePilot.ComparisonAffine.drRealize
#print axioms HodgePilot.ComparisonAffine.drRealize_mk
#print axioms HodgePilot.ComparisonAffine.drRealize_mk_single
#print axioms HodgePilot.ComparisonAffine.drRealize_gen
#print axioms HodgePilot.ComparisonAffine.analyticOnNhd_drRealize
#print axioms HodgePilot.ComparisonAffine.tailProjForm
#print axioms HodgePilot.ComparisonAffine.coeffForm
#print axioms HodgePilot.ComparisonAffine.extDeriv_coeffForm
#print axioms HodgePilot.ComparisonAffine.evalPi
#print axioms HodgePilot.ComparisonAffine.fderiv_evalPi
#print axioms HodgePilot.ComparisonAffine.analyticAt_evalPi
#print axioms HodgePilot.ComparisonAffine.algForm_eq_pullback
#print axioms HodgePilot.ComparisonAffine.extDeriv_algForm
#print axioms HodgePilot.ComparisonAffine.extDeriv_drRealize
#print axioms HodgePilot.ComparisonAffine.anSite
#print axioms HodgePilot.ComparisonAffine.realizeSection
#print axioms HodgePilot.ComparisonAffine.realizeSection_val
#print axioms HodgePilot.ComparisonAffine.realizeSection_add
#print axioms HodgePilot.ComparisonAffine.comparisonPresheaf
#print axioms HodgePilot.ComparisonAffine.comparisonSheaf
#print axioms HodgePilot.ComparisonAffine.comparisonSheaf_homEquiv
#print axioms HodgePilot.ComparisonAffine.dAb
#print axioms HodgePilot.ComparisonAffine.dAb_comp_dAb
#print axioms HodgePilot.ComparisonAffine.comparisonPresheaf_square
#print axioms HodgePilot.ComparisonAffine.comparisonSheaf_square
#print axioms HodgePilot.ComparisonAffine.algConstComplexN
#print axioms HodgePilot.ComparisonAffine.algConstComplexN_X
#print axioms HodgePilot.ComparisonAffine.algConstComplexN_d
#print axioms HodgePilot.ComparisonAffine.comparisonChainMapN
#print axioms HodgePilot.ComparisonAffine.comparisonChainMapN_f
#print axioms HodgePilot.ComparisonAffine.algConstComplex
#print axioms HodgePilot.ComparisonAffine.comparisonChainMap
#print axioms HodgePilot.ComparisonAffine.hyperHMap_hodgeFiltration_le
#print axioms HodgePilot.ComparisonAffine.comparisonHyperH
#print axioms HodgePilot.ComparisonAffine.comparisonHyperH_hodgeFiltration_le

/-! Wall-1 charts stage 4: manifold structure extended from standard-smooth
presentations to smooth affine schemes. Relative-dimension phrasing only. -/

#print axioms HodgePilot.ChartsSmoothAffine.exists_mul_pow_eq
#print axioms HodgePilot.ChartsSmoothAffine.awayLift_apply_eq_mul_inv
#print axioms HodgePilot.ChartsSmoothAffine.exists_mem_ne_zero
#print axioms HodgePilot.ChartsSmoothAffine.reindexHomeomorph_symm_apply
#print axioms HodgePilot.ChartsSmoothAffine.reindexHomeomorph_apply_symm_index
#print axioms HodgePilot.ChartsSmoothAffine.analyticAt_reindexHomeomorph_symm
#print axioms HodgePilot.ChartsSmoothAffine.analyticAt_finChart_symm_apply
#print axioms HodgePilot.ChartsSmoothAffine.Patch
#print axioms HodgePilot.ChartsSmoothAffine.Patch.Loc
#print axioms HodgePilot.ChartsSmoothAffine.Patch.kappaEquiv
#print axioms HodgePilot.ChartsSmoothAffine.Patch.ofIsStandardSmooth
#print axioms HodgePilot.ChartsSmoothAffine.Patch.ofIsStandardSmooth_r
#print axioms HodgePilot.ChartsSmoothAffine.patchEmb
#print axioms HodgePilot.ChartsSmoothAffine.patchEmb_apply
#print axioms HodgePilot.ChartsSmoothAffine.patchEmb_source
#print axioms HodgePilot.ChartsSmoothAffine.patchEmb_target
#print axioms HodgePilot.ChartsSmoothAffine.patchEmb_symm_apply
#print axioms HodgePilot.ChartsSmoothAffine.patchChart
#print axioms HodgePilot.ChartsSmoothAffine.patchChart_eq_trans
#print axioms HodgePilot.ChartsSmoothAffine.patchChart_source_subset
#print axioms HodgePilot.ChartsSmoothAffine.mem_patchChart_source
#print axioms HodgePilot.ChartsSmoothAffine.patchChart_apply
#print axioms HodgePilot.ChartsSmoothAffine.patchChart_symm_apply
#print axioms HodgePilot.ChartsSmoothAffine.patchChart_target
#print axioms HodgePilot.ChartsSmoothAffine.analyticAt_patchChart_symm_apply
#print axioms HodgePilot.ChartsSmoothAffine.analyticAt_patchChart_trans
#print axioms HodgePilot.ChartsSmoothAffine.PatchAssignment
#print axioms HodgePilot.ChartsSmoothAffine.chartedSpaceSmoothAffine
#print axioms HodgePilot.ChartsSmoothAffine.isManifold_smoothAffine
#print axioms HodgePilot.ChartsSmoothAffine.patchAssignmentOfCover
#print axioms HodgePilot.ChartsSmoothAffine.exists_cover_of_locally
#print axioms HodgePilot.ChartsSmoothAffine.patchAssignmentOfLocally
#print axioms HodgePilot.ChartsSmoothAffine.locally_of_isStandardSmoothOfRelativeDimension
#print axioms HodgePilot.ChartsSmoothAffine.exists_chartedSpace_isManifold_of_locally
#print axioms HodgePilot.ChartsSmoothAffine.locally_of_smoothOfRelativeDimension
#print axioms HodgePilot.ChartsSmoothAffine.chartedSpaceSmoothAffineScheme
#print axioms HodgePilot.ChartsSmoothAffine.isManifold_smoothAffineScheme
#print axioms HodgePilot.ChartsSmoothAffine.exists_chartedSpace_isManifold_of_smoothOfRelativeDimension

/-! The junction (RA5): a constructed additive morphism from space-side
algebraic de Rham hypercohomology toward the cohomology of the analytic
point-space — unconditional pullback leg plus the full comparison-map shape
with its two missing inputs as named hypotheses. Iso-ness of nothing is
claimed; no comparison theorem is stated, implied, or approached. -/

#print axioms HodgePilot.Junction.evalMatrix
#print axioms HodgePilot.Junction.evalMatrix_apply
#print axioms HodgePilot.Junction.wedgeAlt
#print axioms HodgePilot.Junction.wedgeAlt_apply
#print axioms HodgePilot.Junction.wedgeAlt_norm_le
#print axioms HodgePilot.Junction.wedge
#print axioms HodgePilot.Junction.wedge_apply
#print axioms HodgePilot.Junction.wedge_norm_le
#print axioms HodgePilot.Junction.evalMatrix_update
#print axioms HodgePilot.Junction.wedge_update_add
#print axioms HodgePilot.Junction.wedge_update_smul
#print axioms HodgePilot.Junction.wedgeMultilinear
#print axioms HodgePilot.Junction.wedgeMultilinear_apply
#print axioms HodgePilot.Junction.wedgeMultilinear_norm_le
#print axioms HodgePilot.Junction.wedgeCMM
#print axioms HodgePilot.Junction.wedgeCMM_apply
#print axioms HodgePilot.Junction.analyticOnNhd_wedge
#print axioms HodgePilot.Junction.pushforwardAb
#print axioms HodgePilot.Junction.instAdditivePushforwardAb
#print axioms HodgePilot.Junction.pullbackPushforwardAdj
#print axioms HodgePilot.Junction.counitComplexMap
#print axioms HodgePilot.Junction.counitComplexMap_f
#print axioms HodgePilot.Junction.junctionHyperH
#print axioms HodgePilot.Junction.junctionHyperH_apply
#print axioms HodgePilot.Junction.deRhamJunction
#print axioms HodgePilot.Junction.deRhamJunctionPullback
#print axioms HodgePilot.Junction.analyticToZariskiHom
#print axioms HodgePilot.Junction.deRhamJunctionPullbackAn
#print axioms HodgePilot.Junction.deRhamJunctionAn
#print axioms HodgePilot.Junction.junctionToBettiOfInputs

/-! Wall-1 Poincaré route P1 stage 2: several-complex-variables campaign
continuation (polydisc Cauchy material). No Poincaré claims beyond the
memo's stage-2 rung; no comparison of any kind. -/

#print axioms HodgePilot.PolydiscCauchy.summable_prod_pow_of_lt_one
#print axioms HodgePilot.PolydiscCauchy.hasSum_prod_geometric_of_norm_lt_one
#print axioms HodgePilot.PolydiscCauchy.hasSum_cauchyKernel
#print axioms HodgePilot.PolydiscCauchy.isCompact_closedPolydisc
#print axioms HodgePilot.PolydiscCauchy.torusIntegrable_pow_kernel_smul
#print axioms HodgePilot.PolydiscCauchy.cauchyCoeff
#print axioms HodgePilot.PolydiscCauchy.norm_two_pi_I
#print axioms HodgePilot.PolydiscCauchy.norm_cauchyCoeff_le
#print axioms HodgePilot.PolydiscCauchy.hasSum_torusIntegral_pow_kernel_smul
#print axioms HodgePilot.PolydiscCauchy.hasSum_cauchyCoeff_smul
#print axioms HodgePilot.PolydiscCauchy.monomialCM
#print axioms HodgePilot.PolydiscCauchy.monomialCM_apply_diag
#print axioms HodgePilot.PolydiscCauchy.norm_monomialCM_le
#print axioms HodgePilot.PolydiscCauchy.polydiscSeries
#print axioms HodgePilot.PolydiscCauchy.polydiscSeries_apply_diag
#print axioms HodgePilot.PolydiscCauchy.hasSum_polydiscSeries_fiber
#print axioms HodgePilot.PolydiscCauchy.le_radius_polydiscSeries
#print axioms HodgePilot.PolydiscCauchy.hasFPowerSeriesOnBall_polydiscSeries
#print axioms HodgePilot.PolydiscCauchy.analyticAt_of_differentiableOn_closedPolydisc
#print axioms HodgePilot.PolydiscCauchy.analyticAt_of_mem_polydisc
#print axioms HodgePilot.PolydiscCauchy.analyticOnNhd_polydisc
#print axioms HodgePilot.JunctionForms.reindexZCompatF
#print axioms HodgePilot.JunctionForms.reindexZCompatF_natCast
#print axioms HodgePilot.JunctionForms.reindexZCompatHom
#print axioms HodgePilot.JunctionForms.modelToAn
#print axioms HodgePilot.JunctionForms.modelToZariski
#print axioms HodgePilot.JunctionForms.zarTop
#print axioms HodgePilot.JunctionForms.zarSite
#print axioms HodgePilot.JunctionForms.instAdditivePushforwardModel
#print axioms HodgePilot.JunctionForms.zarConstComplexN
#print axioms HodgePilot.JunctionForms.zarConstComplexN_X
#print axioms HodgePilot.JunctionForms.zarConstComplexN_d
#print axioms HodgePilot.JunctionForms.zarConstComplex
#print axioms HodgePilot.JunctionForms.zarComparisonPresheaf
#print axioms HodgePilot.JunctionForms.zarComparisonSheaf
#print axioms HodgePilot.JunctionForms.zarComparisonPresheaf_square
#print axioms HodgePilot.JunctionForms.zarComparisonSheaf_square
#print axioms HodgePilot.JunctionForms.zarComparisonChainMapN
#print axioms HodgePilot.JunctionForms.zarComparisonChainMapN_f
#print axioms HodgePilot.JunctionForms.formsInput
#print axioms HodgePilot.JunctionForms.pushforwardComparison
#print axioms HodgePilot.JunctionForms.junctionForms
#print axioms HodgePilot.JunctionForms.junctionFormsToBettiOfInput
#print axioms HodgePilot.ChartsGlue.comap_apply
#print axioms HodgePilot.ChartsGlue.exists_probe_eq
#print axioms HodgePilot.ChartsGlue.exists_probe_factor
#print axioms HodgePilot.ChartsGlue.SPatch
#print axioms HodgePilot.ChartsGlue.probeOPH
#print axioms HodgePilot.ChartsGlue.probeOPH_apply
#print axioms HodgePilot.ChartsGlue.probeOPH_source
#print axioms HodgePilot.ChartsGlue.probeOPH_target
#print axioms HodgePilot.ChartsGlue.probeOPH_symm_probe
#print axioms HodgePilot.ChartsGlue.glueChart
#print axioms HodgePilot.ChartsGlue.glueChart_def
#print axioms HodgePilot.ChartsGlue.glueChart_apply
#print axioms HodgePilot.ChartsGlue.glueChart_symm_apply
#print axioms HodgePilot.ChartsGlue.glueChart_source
#print axioms HodgePilot.ChartsGlue.glueChart_target
#print axioms HodgePilot.ChartsGlue.probe_mem_glueChart_source
#print axioms HodgePilot.ChartsGlue.mem_glueChart_source_center
#print axioms HodgePilot.ChartsGlue.mem_glueChart_trans_source
#print axioms HodgePilot.ChartsGlue.analyticAt_transition_eval
#print axioms HodgePilot.ChartsGlue.analyticAt_glueChart_trans
#print axioms HodgePilot.ChartsGlue.SPatchAssignment
#print axioms HodgePilot.ChartsGlue.chartedSpaceSPoints
#print axioms HodgePilot.ChartsGlue.isManifold_sPoints
#print axioms HodgePilot.ChartsGlue.smoothOfRelativeDimension_chartRing
#print axioms HodgePilot.ChartsGlue.exists_sPatch_probe_eq
#print axioms HodgePilot.ChartsGlue.sPatchAssignmentOfSmooth
#print axioms HodgePilot.ChartsGlue.chartedSpaceSPointsSmooth
#print axioms HodgePilot.ChartsGlue.isManifold_sPointsSmooth
#print axioms HodgePilot.ChartsGlue.exists_chartedSpace_isManifold_sPoints
#print axioms HodgePilot.ChartsGlue.isManifold_sPoints_affine
#print axioms HodgePilot.groupSchemeIsoOfBialgEquiv
#print axioms HodgePilot.pointsMulEquivOfGrpIso
#print axioms HodgePilot.mumfordTateHopf
#print axioms HodgePilot.mumfordTateHopf_def
#print axioms HodgePilot.mumfordTateGroup
#print axioms HodgePilot.mumfordTateGroup_eq_coeffGroupScheme
#print axioms HodgePilot.mumfordTateGroup_def
#print axioms HodgePilot.mumfordTateGroup_X
#print axioms HodgePilot.inverse_mumfordTateGroup
#print axioms HodgePilot.MumfordTatePoints
#print axioms HodgePilot.mumfordTateRatPoints
#print axioms HodgePilot.mumfordTatePointsMulEquiv
#print axioms HodgePilot.MumfordTatePoints.ext_matrixCoeff
#print axioms HodgePilot.mumfordTatePointsFunctor
#print axioms HodgePilot.mumfordTatePointsFunctor_obj
#print axioms HodgePilot.trivialGroupScheme
#print axioms HodgePilot.trivialGroupScheme_X
#print axioms HodgePilot.trivialGroupScheme_X_eq_tensorUnit
#print axioms HodgePilot.trivialGroupSchemeIsoGrpTrivial
#print axioms HodgePilot.trivialGroupScheme_points_subsingleton
#print axioms HodgePilot.mumfordTateHopfUnitIso
#print axioms HodgePilot.mumfordTateGroupUnitIso
#print axioms HodgePilot.mumfordTateGroupUnitIsoGrpTrivial
#print axioms HodgePilot.mumfordTatePoints_unit_eq_one
#print axioms HodgePilot.mumfordTateGroup_unit_points_subsingleton
#print axioms HodgePilot.MumfordTateIsTrivial
#print axioms HodgePilot.MumfordTateIsGm
#print axioms HodgePilot.mumfordTateIsTrivial_unit
#print axioms HodgePilot.nonempty_iso_trivial_of_isTrivial
#print axioms HodgePilot.nonempty_iso_gm_of_isGm
#print axioms HodgePilot.mumfordTatePoints_units_of_isGm
#print axioms HodgePilot.bialgEquiv_rat_laurent_false
#print axioms HodgePilot.not_mumfordTateIsGm_of_isTrivial
#print axioms HodgePilot.not_mumfordTateIsGm_unit
#print axioms HodgePilot.MumfordTateWordGenerated
#print axioms HodgePilot.CartierClass.instDecidableMemGenericPoint
#print axioms HodgePilot.CartierClass.functionFieldUnitsAb
#print axioms HodgePilot.CartierClass.KUnitsAb
#print axioms HodgePilot.CartierClass.KUnitsAb_obj
#print axioms HodgePilot.CartierClass.KUnitsAb_obj_of_mem
#print axioms HodgePilot.CartierClass.KUnitsAb_map_of_mem
#print axioms HodgePilot.CartierClass.germUnitsHom
#print axioms HodgePilot.CartierClass.germUnitsHom_eq
#print axioms HodgePilot.CartierClass.germUnitsHom_naturality
#print axioms HodgePilot.CartierClass.unitsToKNat
#print axioms HodgePilot.CartierClass.unitsToK
#print axioms HodgePilot.CartierClass.unitsToK_hom
#print axioms HodgePilot.CartierClass.unitsToK_app_of_mem
#print axioms HodgePilot.CartierClass.germUnitsHom_injective
#print axioms HodgePilot.CartierClass.subsingleton_unitsAb_obj_of_notMem
#print axioms HodgePilot.CartierClass.instMonoUnitsToK
#print axioms HodgePilot.CartierClass.divisorsAb
#print axioms HodgePilot.CartierClass.divisorsπ
#print axioms HodgePilot.CartierClass.instEpiDivisorsπ
#print axioms HodgePilot.CartierClass.cartierSC
#print axioms HodgePilot.CartierClass.cartierSC_f
#print axioms HodgePilot.CartierClass.cartierSC_g
#print axioms HodgePilot.CartierClass.cartierSC_X₁
#print axioms HodgePilot.CartierClass.cartierSC_X₂
#print axioms HodgePilot.CartierClass.cartierSC_X₃
#print axioms HodgePilot.CartierClass.cartierSC_shortExact
#print axioms HodgePilot.CartierClass.CDiv
#print axioms HodgePilot.CartierClass.instAddCommGroupCDiv
#print axioms HodgePilot.CartierClass.opensTopIsTerminal
#print axioms HodgePilot.CartierClass.cdivSectionsEquiv
#print axioms HodgePilot.CartierClass.cartierδ
#print axioms HodgePilot.CartierClass.divisorsπ_comp_cartierδ
#print axioms HodgePilot.CartierClass.cdivClass
#print axioms HodgePilot.CartierClass.cdivClass_apply
#print axioms HodgePilot.CartierClass.kSectionsTopEquiv
#print axioms HodgePilot.CartierClass.kUnitsH0Equiv
#print axioms HodgePilot.CartierClass.divOf
#print axioms HodgePilot.CartierClass.divOf_apply
#print axioms HodgePilot.CartierClass.cdivClass_divOf
#print axioms HodgePilot.CartierClass.cdivClass_eq_zero_iff
#print axioms HodgePilot.CartierClass.sheafEquiv_inverse_additive
#print axioms HodgePilot.CartierClass.KUnitsAffine
#print axioms HodgePilot.CartierClass.divisorsAffine
#print axioms HodgePilot.CartierClass.divisorsπAffine
#print axioms HodgePilot.CartierClass.cartierSCAffine
#print axioms HodgePilot.CartierClass.cartierSCAffine_X₁
#print axioms HodgePilot.CartierClass.cartierSCAffine_X₂
#print axioms HodgePilot.CartierClass.cartierSCAffine_X₃
#print axioms HodgePilot.CartierClass.cartierSCAffine_g
#print axioms HodgePilot.CartierClass.cartierSCAffine_shortExact
#print axioms HodgePilot.CartierClass.cartierδAffine
#print axioms HodgePilot.CartierClass.divisorsπAffine_comp_cartierδAffine
#print axioms HodgePilot.CartierClass.CDivAffine
#print axioms HodgePilot.CartierClass.instAddCommGroupCDivAffine
#print axioms HodgePilot.CartierClass.cdivClassAffine
#print axioms HodgePilot.CartierClass.cdivClassAffine_apply
#print axioms HodgePilot.CartierClass.cdivClassAffine_principal
#print axioms HodgePilot.CartierClass.cdivCycleClass
#print axioms HodgePilot.CartierClass.cdivCycleClass_apply
#print axioms HodgePilot.CartierClass.cdivCycleClass_coe
#print axioms HodgePilot.CartierClass.cdivCycleClass_mem
#print axioms HodgePilot.CartierClass.cdivCycleClass_principal
#print axioms HodgePilot.CartierClass.cdivCycleClassC
#print axioms HodgePilot.CartierClass.cdivCycleClassC_principal
#print axioms HodgePilot.CartierClass.residueUnits
#print axioms HodgePilot.CartierClass.CartierWeilComparison
#print axioms HodgePilot.CartierClass.WeilCartierOnRegular
#print axioms HodgePilot.CartierClass.CDivSiteAgreement
#print axioms HodgePilot.HodgePredicate.uLegSpace
#print axioms HodgePilot.HodgePredicate.dRSpaceFiltrationC
#print axioms HodgePilot.HodgePredicate.uLeg
#print axioms HodgePilot.HodgePredicate.dRSpaceFiltration
#print axioms HodgePilot.HodgePredicate.IsHodgeClassOfInputs
#print axioms HodgePilot.HodgePredicate.hodgeShapeOfInputs
#print axioms HodgePilot.HodgePredicate.IsHodgeClassOfInputsProper
#print axioms HodgePilot.HodgePredicate.hodgeShapeOfInputsProper
#print axioms HodgePilot.PolydiscPoincare.isOpen_polydisc
#print axioms HodgePilot.PolydiscPoincare.closedBall_eq_closedPolydisc
#print axioms HodgePilot.PolydiscPoincare.analyticOnNhd_of_differentiableOn
#print axioms HodgePilot.PolydiscPoincare.DiscStar
#print axioms HodgePilot.PolydiscPoincare.discStar_polydisc
#print axioms HodgePilot.PolydiscPoincare.discStar_ball
#print axioms HodgePilot.PolydiscPoincare.segMap
#print axioms HodgePilot.PolydiscPoincare.segMap_mem
#print axioms HodgePilot.PolydiscPoincare.segMap_one
#print axioms HodgePilot.PolydiscPoincare.continuousOn_segMap
#print axioms HodgePilot.PolydiscPoincare.removeNth_succ_cons
#print axioms HodgePilot.PolydiscPoincare.curryApplyCLM
#print axioms HodgePilot.PolydiscPoincare.curryApplyCLM_apply
#print axioms HodgePilot.PolydiscPoincare.norm_curryApplyCLM_le
#print axioms HodgePilot.PolydiscPoincare.isBoundedBilinearMap_curryApply
#print axioms HodgePilot.PolydiscPoincare.radialIntegrand
#print axioms HodgePilot.PolydiscPoincare.radialIntegrandFDeriv
#print axioms HodgePilot.PolydiscPoincare.radialContract
#print axioms HodgePilot.PolydiscPoincare.continuousOn_radialIntegrand
#print axioms HodgePilot.PolydiscPoincare.intervalIntegrable_radialIntegrand
#print axioms HodgePilot.PolydiscPoincare.hasFDerivAt_radialIntegrand
#print axioms HodgePilot.PolydiscPoincare.hasFDerivAt_radialContract
#print axioms HodgePilot.PolydiscPoincare.analyticOnNhd_radialContract
#print axioms HodgePilot.PolydiscPoincare.hasDerivAt_comp_ofReal
#print axioms HodgePilot.PolydiscPoincare.lipschitzWith_clm_apply
#print axioms HodgePilot.PolydiscPoincare.alternatizeUncurryFin_apply_complexSign
#print axioms HodgePilot.PolydiscPoincare.fderiv_contraction_of_closed
#print axioms HodgePilot.PolydiscPoincare.alternatizeUncurryFin_radialIntegrandFDeriv
#print axioms HodgePilot.PolydiscPoincare.extDeriv_radialContract_of_closed
#print axioms HodgePilot.PolydiscPoincare.exists_primitive_form_discStar
#print axioms HodgePilot.PolydiscPoincare.exists_primitive_form_polydisc
#print axioms HodgePilot.PolydiscPoincare.exists_primitive_form_ball
#print axioms HodgePilot.PolydiscPoincare.exists_primitive_form_locally
#print axioms HodgePilot.PolydiscPoincare.const_of_extDeriv_eq_zero_ball
#print axioms HodgePilot.HodgePredicateAn.augmentSingle
#print axioms HodgePilot.HodgePredicateAn.augmentSingle_f_zero
#print axioms HodgePilot.HodgePredicateAn.uLegAn
#print axioms HodgePilot.HodgePredicateAn.globalFormsFiltration
#print axioms HodgePilot.HodgePredicateAn.IsHodgeClassAn
#print axioms HodgePilot.HodgePredicateAn.isHodgeClassAn_def
#print axioms HodgePilot.HodgePredicateAn.instIsNoetherianRingPolyCarrier
#print axioms HodgePilot.HodgePredicateAn.hodgeShapeAnOfInput
#print axioms HodgePilot.PolydiscResolution.stalk_augment_stalkConstIso_inv
#print axioms HodgePilot.PolydiscResolution.stalk_augment_injective
#print axioms HodgePilot.PolydiscResolution.stalk_exact_deg0
#print axioms HodgePilot.PolydiscResolution.stalk_exact_pos
#print axioms HodgePilot.PolydiscResolution.resolutionMap
#print axioms HodgePilot.PolydiscResolution.resolutionMap_f_zero
#print axioms HodgePilot.PolydiscResolution.stalkReindex
#print axioms HodgePilot.PolydiscResolution.stalkSingle0
#print axioms HodgePilot.PolydiscResolution.stalk_d
#print axioms HodgePilot.PolydiscResolution.stalk_resolutionMap_f_zero
#print axioms HodgePilot.PolydiscResolution.quasiIso_stalk_resolutionMap
#print axioms HodgePilot.PolydiscResolution.quasiIso_resolutionMap
#print axioms HodgePilot.PolydiscResolution.analyticDeRhamEquiv
#print axioms HodgePilot.PolydiscResolution.analyticDeRhamEquiv_apply
#print axioms HodgePilot.PolydiscResolution.analyticResolutionInput
#print axioms HodgePilot.PolydiscResolution.quasiIso_analyticResolutionInput
#print axioms HodgePilot.PolydiscResolution.junctionFormsToBetti
#print axioms HodgePilot.DeRhamSpaceAgree.homAddEquivOfIsos
#print axioms HodgePilot.DeRhamSpaceAgree.homAddEquivOfFullyFaithful
#print axioms HodgePilot.DeRhamSpaceAgree.locMorphism_isLocalizedEquivalence
#print axioms HodgePilot.DeRhamSpaceAgree.mapDerivedCategory_isEquivalence
#print axioms HodgePilot.DeRhamSpaceAgree.mapDerivedCategoryFullyFaithful
#print axioms HodgePilot.DeRhamSpaceAgree.mapDCSingleObjIso
#print axioms HodgePilot.DeRhamSpaceAgree.mapDCShiftQIso
#print axioms HodgePilot.DeRhamSpaceAgree.hyperHEquiv
#print axioms HodgePilot.DeRhamSpaceAgree.hyperHCongr
#print axioms HodgePilot.DeRhamSpaceAgree.mapExtendXIso
#print axioms HodgePilot.DeRhamSpaceAgree.mapExtendXIso_d
#print axioms HodgePilot.DeRhamSpaceAgree.mapExtendIso
#print axioms HodgePilot.DeRhamSpaceAgree.mapReindexZIso
#print axioms HodgePilot.DeRhamSpaceAgree.siteToSpaceEquiv
#print axioms HodgePilot.DeRhamSpaceAgree.siteToSpaceEquiv_functor_additive
#print axioms HodgePilot.DeRhamSpaceAgree.zConstSheafSpaceIso
#print axioms HodgePilot.DeRhamSpaceAgree.hyperHdRSpaceEquiv
#print axioms HodgePilot.DeRhamSpaceAgree.hyperHdRSpaceAgreement
#print axioms HodgePilot.BettiQModule.qCoeffHom
#print axioms HodgePilot.BettiQModule.qCoeffHom_one
#print axioms HodgePilot.BettiQModule.qCoeffHom_mul
#print axioms HodgePilot.BettiQModule.qCoeffHom_add
#print axioms HodgePilot.BettiQModule.qSheafHom
#print axioms HodgePilot.BettiQModule.qSheafHom_one
#print axioms HodgePilot.BettiQModule.qSheafHom_mul
#print axioms HodgePilot.BettiQModule.qSheafHom_add
#print axioms HodgePilot.BettiQModule.instSMulRatBettiQ
#print axioms HodgePilot.BettiQModule.smul_def
#print axioms HodgePilot.BettiQModule.instModuleRatBettiQ
#print axioms HodgePilot.BettiQModule.exists_zsmul_eq_iff_mem_span
#print axioms HodgePilot.BettiQModule.hodgeShapeOfInputs_iff_span
#print axioms HodgePilot.BettiQModule.hodgeShapeOfInputsProper_iff_span
#print axioms HodgePilot.LocallyContractible.slcOfNormed
#print axioms HodgePilot.LocallyContractible.slcOfNormedComplex
#print axioms HodgePilot.LocallyContractible.slcModel
#print axioms HodgePilot.LocallyContractible.slcOfIsOpen
#print axioms HodgePilot.LocallyContractible.slcOfIsOpenModel
#print axioms HodgePilot.LocallyContractible.stronglyLocallyContractibleSpace_of_locally
#print axioms HodgePilot.LocallyContractible.stronglyLocallyContractibleSpace_sPointsSmooth
#print axioms HodgePilot.LocallyContractible.locPathConnectedSpace_sPointsSmooth
#print axioms HodgePilot.LocallyContractible.locallyContractibleSpace_sPointsSmooth
#print axioms HodgePilot.LocallyContractible.stronglyLocallyContractibleSpace_sPoints_affine
#print axioms HodgePilot.LocallyContractible.stronglyLocallyContractibleSpace_cPoints
#print axioms HodgePilot.LocallyContractible.locPathConnectedSpace_cPoints
#print axioms HodgePilot.LocallyContractible.locallyContractibleSpace_cPoints
#print axioms HodgePilot.DeRham.hom_ext
#print axioms HodgePilot.DeRham.genWedge
#print axioms HodgePilot.DeRham.genWedge_comp_update
#print axioms HodgePilot.DeRham.genWedge_update_add
#print axioms HodgePilot.DeRham.genWedge_update_mul
#print axioms HodgePilot.DeRham.genWedge_update_algebraMap
#print axioms HodgePilot.DeRham.genWedge_eq_zero
#print axioms HodgePilot.DeRham.toExteriorFree
#print axioms HodgePilot.DeRham.toExteriorFree_single
#print axioms HodgePilot.DeRham.rel_le_ker_toExteriorFree
#print axioms HodgePilot.DeRham.toExterior
#print axioms HodgePilot.DeRham.toExterior_mk_single
#print axioms HodgePilot.DeRham.toExterior_gen
#print axioms HodgePilot.DeRham.consAux
#print axioms HodgePilot.DeRham.consAux_single
#print axioms HodgePilot.DeRham.rel_le_ker_consAux
#print axioms HodgePilot.DeRham.consMap
#print axioms HodgePilot.DeRham.consMap_mk_single
#print axioms HodgePilot.DeRham.consMap_gen
#print axioms HodgePilot.DeRham.consHom
#print axioms HodgePilot.DeRham.consHom_single
#print axioms HodgePilot.DeRham.kerTotal_le_ker_consHom
#print axioms HodgePilot.DeRham.consQ
#print axioms HodgePilot.DeRham.consQ_D
#print axioms HodgePilot.DeRham.consQ₂
#print axioms HodgePilot.DeRham.consQ₂_apply
#print axioms HodgePilot.DeRham.consQ₂_add_swap
#print axioms HodgePilot.DeRham.consQ₂_self
#print axioms HodgePilot.DeRham.alphaMulti
#print axioms HodgePilot.DeRham.alphaMulti_zero_apply
#print axioms HodgePilot.DeRham.alphaMulti_succ_apply
#print axioms HodgePilot.DeRham.consQ_alphaMulti_eq_zero
#print axioms HodgePilot.DeRham.alphaMulti_eq_zero_of_eq
#print axioms HodgePilot.DeRham.alphaAlt
#print axioms HodgePilot.DeRham.alphaAlt_coe
#print axioms HodgePilot.DeRham.alphaMulti_apply_D
#print axioms HodgePilot.DeRham.ofExterior
#print axioms HodgePilot.DeRham.ofExterior_ιMulti
#print axioms HodgePilot.DeRham.ofExterior_comp_toExterior
#print axioms HodgePilot.DeRham.multilinearMap_ext_D
#print axioms HodgePilot.DeRham.toExterior_alphaMulti
#print axioms HodgePilot.DeRham.toExterior_comp_ofExterior
#print axioms HodgePilot.DeRham.exteriorPowerEquiv
#print axioms HodgePilot.DeRham.exteriorPowerEquiv_mk_single
#print axioms HodgePilot.DeRham.exteriorPowerEquiv_gen
#print axioms HodgePilot.DeRham.exteriorPowerEquiv_symm_ιMulti
#print axioms HodgePilot.DeRham.oneEquiv_exteriorPowerEquiv
#print axioms HodgePilot.DeRham.toExterior_d_mk_single
#print axioms HodgePilot.ComparisonLocalize.nvLocus
#print axioms HodgePilot.ComparisonLocalize.mem_nvLocus
#print axioms HodgePilot.ComparisonLocalize.nvLocus_mul_le_left
#print axioms HodgePilot.ComparisonLocalize.eval_pow_ne_zero
#print axioms HodgePilot.ComparisonLocalize.polySMulSection
#print axioms HodgePilot.ComparisonLocalize.instSMulPolySections
#print axioms HodgePilot.ComparisonLocalize.instModulePolySections
#print axioms HodgePilot.ComparisonLocalize.polySmul_val
#print axioms HodgePilot.ComparisonLocalize.sections_add_val
#print axioms HodgePilot.ComparisonLocalize.invEvalSMulSection
#print axioms HodgePilot.ComparisonLocalize.invEvalSMulSection_val
#print axioms HodgePilot.ComparisonLocalize.invEval_smul_cancel
#print axioms HodgePilot.ComparisonLocalize.smul_invEval_cancel
#print axioms HodgePilot.ComparisonLocalize.isUnit_algebraMap_end
#print axioms HodgePilot.ComparisonLocalize.smul_cancel_of_ne_zero
#print axioms HodgePilot.ComparisonLocalize.realizeToNv
#print axioms HodgePilot.ComparisonLocalize.realizeToNv_val
#print axioms HodgePilot.ComparisonLocalize.localizedRealize
#print axioms HodgePilot.ComparisonLocalize.localizedRealize_locMap
#print axioms HodgePilot.ComparisonLocalize.localizedRealize_val_smul_locMap
#print axioms HodgePilot.ComparisonLocalize.d_smul_wedgeP
#print axioms HodgePilot.ComparisonLocalize.locMap_wedgeP_gen
#print axioms HodgePilot.ComparisonLocalize.drRealize_wedgeP_gen
#print axioms HodgePilot.ComparisonLocalize.localizedRealize_wedgeP_val
#print axioms HodgePilot.ComparisonLocalize.dSection_localizedRealize
#print axioms HodgePilot.ComparisonLocalize.sectionsRes
#print axioms HodgePilot.ComparisonLocalize.sectionsRes_val
#print axioms HodgePilot.ComparisonLocalize.isUnit_algebraMap_away_mul_left
#print axioms HodgePilot.ComparisonLocalize.awayToAwayMul
#print axioms HodgePilot.ComparisonLocalize.awayToAwayMul_algebraMap
#print axioms HodgePilot.ComparisonLocalize.crossMulDR
#print axioms HodgePilot.ComparisonLocalize.crossMulDR_locMap
#print axioms HodgePilot.ComparisonLocalize.localizedRealize_mul_compat
#print axioms HodgePilot.ComparisonLocalize.localizedRealize_mul_val
#print axioms HodgePilot.ComparisonLocalize.φPoly
#print axioms HodgePilot.ComparisonLocalize.polyToSec
#print axioms HodgePilot.ComparisonLocalize.dfOpen
#print axioms HodgePilot.ComparisonLocalize.dfOpen_eq_basicOpen
#print axioms HodgePilot.ComparisonLocalize.modelToZariski_apply
#print axioms HodgePilot.ComparisonLocalize.aeval_apply_eq_eval
#print axioms HodgePilot.ComparisonLocalize.modelToZariski_mem_dfOpen
#print axioms HodgePilot.ComparisonLocalize.dfOpen_mul_le_left
#print axioms HodgePilot.ComparisonLocalize.exists_dfOpen_le
#print axioms HodgePilot.ComparisonLocalize.secToLoc
#print axioms HodgePilot.ComparisonLocalize.secToLoc_res
#print axioms HodgePilot.ComparisonLocalize.φPoly_eq
#print axioms HodgePilot.ComparisonLocalize.secToLocA
#print axioms HodgePilot.ComparisonLocalize.secToLoc_res_mul
#print axioms HodgePilot.ComparisonLocalize.basicSec
#print axioms HodgePilot.ComparisonLocalize.secToLocA_res_mul
#print axioms HodgePilot.ComparisonLocalize.basicSec_congr_poly
#print axioms HodgePilot.ComparisonLocalize.basicSec_mul
#print axioms HodgePilot.ComparisonLocalize.secVal
#print axioms HodgePilot.ComparisonLocalize.secVal_spec
#print axioms HodgePilot.ComparisonLocalize.instDecidableMemZariski
#print axioms HodgePilot.ComparisonLocalize.secValExt
#print axioms HodgePilot.ComparisonLocalize.secValExt_eq_on
#print axioms HodgePilot.ComparisonLocalize.analyticOnNhd_secValExt
#print axioms HodgePilot.ComparisonLocalize.secRealize
#print axioms HodgePilot.ComparisonLocalize.secRealize_val
#print axioms HodgePilot.ComparisonLocalize.secVal_add
#print axioms HodgePilot.ComparisonLocalize.secVal_res
#print axioms HodgePilot.ComparisonLocalize.secRealize_d
#print axioms HodgePilot.ComparisonLocalize.locComparisonPresheaf
#print axioms HodgePilot.ComparisonLocalize.locComparisonSite
#print axioms HodgePilot.ComparisonLocalize.locComparisonPresheaf_square
#print axioms HodgePilot.ComparisonLocalize.locComparisonSite_square
#print axioms HodgePilot.ComparisonLocalize.locComparisonSheaf
#print axioms HodgePilot.ComparisonLocalize.locChainMapN
#print axioms HodgePilot.ComparisonLocalize.formsInputDR
#print axioms HodgePilot.ComparisonLocalize.junctionDR
#print axioms HodgePilot.ComparisonLocalize.junctionDRToBetti
#print axioms HodgePilot.ComparisonLocalize.junctionDRFromSite
#print axioms HodgePilot.ComparisonLocalize.IsHodgeClassAnDR
#print axioms HodgePilot.ComparisonLocalize.isHodgeClassAnDR_def
#print axioms HodgePilot.ComparisonLocalize.hodgeShapeAnDROfInput
#print axioms HodgePilot.AnalyticFormsCharts.GluedChart
#print axioms HodgePilot.AnalyticFormsCharts.imageOpen
#print axioms HodgePilot.AnalyticFormsCharts.imageOpen_coe
#print axioms HodgePilot.AnalyticFormsCharts.mem_imageOpen_iff
#print axioms HodgePilot.AnalyticFormsCharts.mem_target_of_mem_imageOpen
#print axioms HodgePilot.AnalyticFormsCharts.symm_mem_of_mem_imageOpen
#print axioms HodgePilot.AnalyticFormsCharts.mem_imageOpen_of_source
#print axioms HodgePilot.AnalyticFormsCharts.transition_mem_imageOpen
#print axioms HodgePilot.AnalyticFormsCharts.imageOpen_mono
#print axioms HodgePilot.AnalyticFormsCharts.imageOpen_iSup_le
#print axioms HodgePilot.AnalyticFormsCharts.exists_gluedChart_mem_source
#print axioms HodgePilot.AnalyticFormsCharts.analyticAt_transFun
#print axioms HodgePilot.AnalyticFormsCharts.IsCompat
#print axioms HodgePilot.AnalyticFormsCharts.sectionExtendV_add
#print axioms HodgePilot.AnalyticFormsCharts.sectionExtendV_zero
#print axioms HodgePilot.AnalyticFormsCharts.sectionExtendV_neg
#print axioms HodgePilot.AnalyticFormsCharts.add_compContinuousLinearMap
#print axioms HodgePilot.AnalyticFormsCharts.zero_compContinuousLinearMap
#print axioms HodgePilot.AnalyticFormsCharts.neg_compContinuousLinearMap
#print axioms HodgePilot.AnalyticFormsCharts.compContinuousLinearMap_comp
#print axioms HodgePilot.AnalyticFormsCharts.compContinuousLinearMap_id
#print axioms HodgePilot.AnalyticFormsCharts.constOfIsEmpty_compContinuousLinearMap
#print axioms HodgePilot.AnalyticFormsCharts.compatSubgroup
#print axioms HodgePilot.AnalyticFormsCharts.isCompat_map
#print axioms HodgePilot.AnalyticFormsCharts.restrictCompatHom
#print axioms HodgePilot.AnalyticFormsCharts.formPresheafChartsAb
#print axioms HodgePilot.AnalyticFormsCharts.formPresheafChartsAb_map_apply
#print axioms HodgePilot.AnalyticFormsCharts.isSheafUniqueGluing_formPresheafChartsAb
#print axioms HodgePilot.AnalyticFormsCharts.formSheafChartsAb
#print axioms HodgePilot.AnalyticFormsCharts.formSheafChartsAb_obj
#print axioms HodgePilot.AnalyticFormsCharts.isCompat_dSection
#print axioms HodgePilot.AnalyticFormsCharts.dPresheafChartsAb
#print axioms HodgePilot.AnalyticFormsCharts.dSheafFormsCharts
#print axioms HodgePilot.AnalyticFormsCharts.dSheafFormsCharts_comp_dSheafFormsCharts
#print axioms HodgePilot.AnalyticFormsCharts.analyticDeRhamComplexChartsN
#print axioms HodgePilot.AnalyticFormsCharts.analyticDeRhamComplexChartsN_X
#print axioms HodgePilot.AnalyticFormsCharts.analyticDeRhamComplexChartsN_d
#print axioms HodgePilot.AnalyticFormsCharts.analyticDeRhamComplexChartsN_d_zero_one
#print axioms HodgePilot.AnalyticFormsCharts.analyticDeRhamComplexChartsZ
#print axioms HodgePilot.AnalyticFormsCharts.constFamily
#print axioms HodgePilot.AnalyticFormsCharts.constFamily_add
#print axioms HodgePilot.AnalyticFormsCharts.augmentPresheafCharts
#print axioms HodgePilot.AnalyticFormsCharts.augmentCharts
#print axioms HodgePilot.AnalyticFormsCharts.augmentCharts_homEquiv
#print axioms HodgePilot.AnalyticFormsCharts.toSheafify_comp_augmentCharts
#print axioms HodgePilot.AnalyticFormsCharts.augmentPresheafCharts_comp_d
#print axioms HodgePilot.AnalyticFormsCharts.augmentCharts_comp_dSheafFormsCharts
#print axioms HodgePilot.AnalyticFormsCharts.augmentCharts_comp_d
#print axioms HodgePilot.AnalyticFormsCharts.augmentSingleCharts
#print axioms HodgePilot.AnalyticFormsCharts.augmentSingleCharts_f_zero
#print axioms HodgePilot.AnalyticFormsCharts.analyticOnNhd_pullback
#print axioms HodgePilot.AnalyticFormsCharts.pullbackFamily
#print axioms HodgePilot.AnalyticFormsCharts.pullbackFamily_apply
#print axioms HodgePilot.AnalyticFormsCharts.isCompat_pullbackFamily
#print axioms HodgePilot.AnalyticFormsCharts.pullbackFamily_self
#print axioms HodgePilot.AnalyticFormsCharts.pullbackFamily_component
#print axioms HodgePilot.AnalyticFormsCharts.chartSectionEquiv
#print axioms HodgePilot.AnalyticFormsCharts.chartSectionEquiv_apply
#print axioms HodgePilot.AnalyticFormsCharts.chartSectionEquiv_map
#print axioms HodgePilot.AnalyticFormsCharts.chartSectionEquiv_dSection
#print axioms HodgePilot.AnalyticFormsCharts.chartSectionEquiv_augment
#print axioms HodgePilot.generatedBy
#print axioms HodgePilot.GeneratedSub
#print axioms HodgePilot.WordPresentation
#print axioms HodgePilot.generatedBy_iff_nonempty
#print axioms HodgePilot.word_mem
#print axioms HodgePilot.wordSum_mem
#print axioms HodgePilot.mem_of_retract
#print axioms HodgePilot.mem_of_iso
#print axioms HodgePilot.unit_mem
#print axioms HodgePilot.mem_of_isZero
#print axioms HodgePilot.biprod_mem
#print axioms HodgePilot.wordCoaction
#print axioms HodgePilot.wordCoaction_naturality
#print axioms HodgePilot.wordCoaction_naturality_apply
#print axioms HodgePilot.WordPresentation.proj
#print axioms HodgePilot.WordPresentation.inj
#print axioms HodgePilot.WordPresentation.total
#print axioms HodgePilot.WordPresentation.total_apply
#print axioms HodgePilot.WordPresentation.coaction
#print axioms HodgePilot.WordPresentation.coaction_apply
#print axioms HodgePilot.WordPresentation.coaction_comp_word
#print axioms HodgePilot.WordPresentation.coaction_comp_word_apply
#print axioms HodgePilot.WordPresentation.coaction_counit_law
#print axioms HodgePilot.WordPresentation.coaction_coassoc_law
#print axioms HodgePilot.WordPresentation.comodule
#print axioms HodgePilot.WordPresentation.coaction_naturality
#print axioms HodgePilot.WordPresentation.coaction_eq
#print axioms HodgePilot.WordPresentation.coaction_word
#print axioms HodgePilot.thePresentation
#print axioms HodgePilot.memberComodule
#print axioms HodgePilot.memberComodule_coaction
#print axioms HodgePilot.memberComodHom
#print axioms HodgePilot.memberComodHom_toLinearMap
#print axioms HodgePilot.toComod
#print axioms HodgePilot.toComod_obj
#print axioms HodgePilot.toComod_map
#print axioms HodgePilot.toComod_comp_forget₂
#print axioms HodgePilot.toComod_faithful
#print axioms HodgePilot.wordIncl
#print axioms HodgePilot.wordIncl_comp_ι
#print axioms HodgePilot.wordCompare
#print axioms HodgePilot.wordCompareInv
#print axioms HodgePilot.wordTriangle
#print axioms HodgePilot.ToComodFullAtPolarizableWords
#print axioms HodgePilot.mumfordTateWordGenerated_unit
