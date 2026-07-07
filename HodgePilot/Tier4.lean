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
