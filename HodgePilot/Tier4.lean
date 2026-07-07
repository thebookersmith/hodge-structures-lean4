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
