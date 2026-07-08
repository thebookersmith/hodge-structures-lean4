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
