/-
Copyright (c) 2026 Paul-Olivier Dehaye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HookRH.Rewrite.FinitePlaces.HallJacobiTrudi
import HookRH.Rewrite.FinitePlaces.HallGiambelli
import HookRH.Rewrite.FinitePlaces.HallGiambelliIdentity
import HookRH.Rewrite.FinitePlaces.HallPowerSums
import HookRH.Layers.Places.TateNormalization
import HookRH.Layers.Places.TateGaussian
import HookRH.Rewrite.Skeleton.ExactChain
import HookRH.Rewrite.Skeleton.ExactFinal
import HookRH.Rewrite.Bounds.ExactBoxes
import HookRH.Rewrite.Bounds.ExplicitExponents
import HookRH.Rewrite.Bounds.KernelSize
import HookRH.Rewrite.Bounds.OtherExponents
import HookRH.Layers.RecursionTheorems
import HookRH.Rewrite.Bounds.DurfeeStaircase
import HookRH.Rewrite.FinitePlaces.QGiambelli
import HookRH.Rewrite.FinitePlaces.QJacobiTrudi
import HookRH.Rewrite.InfinitePlaces.Giambelli
import HookRH.Rewrite.InfinitePlaces.Cauchy
import HookRH.Rewrite.FinitePlaces.HallIdentity
import HookRH.Rewrite.FinitePlaces.GreenDegree
import HookRH.Rewrite.FinitePlaces.QHooks
import HookRH.Rewrite.InfinitePlaces.JacobiTrudi
import HookRH.Rewrite.InfinitePlaces.FrameConstant
import HookRH.Complements.RelativeLift
import HookRH.Complements.RelativeDirection
import HookRH.Appendix.UpperBoundPlaces
import HookRH.Rewrite.InfinitePlaces.OneRowHooks
import HookRH.Appendix.HeckeRatioPlaces
import HookRH.Rewrite.Skeleton.LiftCostPlaces
import HookRH.Appendix.DirectionPlaces
import HookRH.Rewrite.Skeleton.GramPlaces
import HookRH.Complements.CentredGRHData
import HookRH.Complements.CentredThetaSum
import HookRH.Complements.CentredKernel
import HookRH.Layers.Places.CentredTwists
import HookRH.Complements.CentredIntegrated
import HookRH.Rewrite.InfinitePlaces.StaircaseColumns
import HookRH.Layers.Places.CentredWeights
import HookRH.Complements.CentredJets
import HookRH.Complements.CentredWeil
import HookRH.Complements.CentredFock
import HookRH.Complements.CentredAdelicSum
import HookRH.Rewrite.InfinitePlaces.Bridge
import HookRH.Complements.RelativeFockBridge
import HookRH.Complements.Radial
/-! Axiom audit. Expected: `propext`, `Classical.choice`, `Quot.sound` only. -/
#print axioms HookRH.Fock.hwv_unique
#print axioms HookRH.fock_highestOne
#print axioms HookRH.hookNumber_eq_prod_hookProd
#print axioms HookRH.fockHookStatement
#print axioms HookRH.fock_prod_sum_monomial
#print axioms HookRH.Fock.fischer_hwv_eq_hookProd
#print axioms HookRH.Fock.evalI_detD_hwv_mul_det
#print axioms RelativeFock.relativeNorm_prod_one
#print axioms RelativeFock.towerMellin_succ
#print axioms HookRH.fockPairing_prod_places
#print axioms HookRH.hookNumber_eq_prod_places
#print axioms HookRH.hookNumber_eq_prod_radial_div_angular
#print axioms HookRH.radial_ratio_eq_towerMellin
#print axioms HookRH.hookNumber_ratio_eq_towerMellin
#print axioms HookRH.Centred.prod_rel
#print axioms HookRH.CentredAdelicSum.adelicSum_equiv_fst
#print axioms HookRH.CentredAdelicSum.prod_relScale
#print axioms HookRH.CentredAdelicSum.relScale_eq
#print axioms HookRH.CentredAdelicSum.relScale_eq_one_iff
#print axioms HookRH.isVacuum_comap
#print axioms HookRH.CentredAdelicSum.centredSum_equiv_fst
#print axioms HookRH.CentredAdelicSum.relVac_apply
#print axioms HookRH.CentredAdelicSum.modelEquiv
#print axioms HookRH.CentredAdelicSum.measurePreserving_relInv
#print axioms HookRH.CentredAdelicSum.tmul_modelEquiv
#print axioms HookRH.CentredAdelicSum.modelEquiv_heisenbergOp
#print axioms HookRH.CentredAdelicSum.adeleMatrix_mulVec_centredSum
#print axioms HookRH.CentredAdelicSum.omega_tmul
#print axioms HookRH.CentredAdelicSum.theta_tmul_modelEquiv
#print axioms HookRH.CentredAdelicSum.vecAtPoint_eq_centredSum
#print axioms HookRH.CentredAdelicSum.beta_centredImage_mul_finite_eq_one
#print axioms HookRH.CentredAdelicSum.pullForm_relInvCLM_apply
#print axioms HookRH.CentredAdelicSum.centredTheta_translate_finiteImage
#print axioms HookRH.TowerWeights.centre_liftWeight
#print axioms HookRH.TowerWeights.liftWeight_eq_mean_add_centre
#print axioms HookRH.Staircase.colsMinus_eq
#print axioms HookRH.Staircase.colsMinus_indep
#print axioms HookRH.CentredAdelicSum.centredIntegrated_modelEquiv
#print axioms HookRH.CentredAdelicSum.relInv_centredCoord
#print axioms HookRH.CentredAdelicSum.rho_centredIntegrated
#print axioms HookRH.CentredAdelicSum.omega_centredIntegrated
#print axioms HookRH.CentredAdelicSum.centredIntegrated_centredIntegrated
#print axioms HookRH.CentredTwists.realPairWeil_add_const
#print axioms HookRH.CentredTwists.realPairWeil_targetWeight
#print axioms HookRH.CentredTwists.realPairWeil_neg_liftWeight
#print axioms HookRH.CentredTwists.detExp_descentPair_indep
#print axioms HookRH.CentredTwists.realPairWeil_detExp_descentPair
#print axioms HookRH.CentredAdelicSum.le_norm_centredCoord
#print axioms HookRH.CentredAdelicSum.tsum_inv_norm_centredCoord_pow_le
#print axioms HookRH.CentredAdelicSum.modelInner_modelEquiv
#print axioms HookRH.CentredAdelicSum.fockInner_realHeisenbergOp_eq
#print axioms HookRH.CentredAdelicSum.dataInner_traceChar_centred
#print axioms HookRH.CentredAdelicSum.norm_le_mul_norm_relInv
#print axioms HookRH.CentredAdelicSum.norm_modelInner_heisenbergOp_le
#print axioms HookRH.CentredAdelicSum.norm_mean_theta_sub_fockInner_le_centred
#print axioms HookRH.CentredAdelicSum.exists_norm_modKernel_sub_fockInner_le_centred
#print axioms HookRH.CentredAdelicSum.imJ_eq
#print axioms HookRH.CentredAdelicSum.relScale_eq_one
#print axioms HookRH.CentredAdelicSum.centredCoord_eq_realCoord
#print axioms HookRH.CentredAdelicSum.centredSum_eq_adelicSum
#print axioms HookRH.CentredAdelicSum.commonScale_inv_eq
#print axioms HookRH.GramPlaces.localGramLe_of_covolumeLe_of_indexLe
#print axioms HookRH.GramPlaces.gram_product_formula
#print axioms HookRH.GramPlaces.covolume_add_index_nonneg_basis
#print axioms HookRH.GramPlaces.localClearedGramLe_completion
#print axioms HookRH.GramPlaces.cleared_gram_product_formula
#print axioms HookRH.GramPlaces.covolume_add_index_nonneg_places
#print axioms HookRH.GramPlaces.heightLe_twist_ratio
#print axioms HookRH.LiftCostPlaces.localTwistedLe_comparisonDet
#print axioms HookRH.LiftCostPlaces.heightLe_comparisonDet_ratio
#print axioms HookRH.DirectionPlaces.directionAmount_eq_sum_places
#print axioms HookRH.DirectionPlaces.localDirection_eq_zero
#print axioms HookRH.HeckeRatioPlaces.heightLe_norm_trivialLift_sq_places
#print axioms HookRH.HeckeRatioPlaces.rpow_neg_localPrimeSumTotal
#print axioms HookRH.HeckeRatioPlaces.exists_isTestForm_le_norm_inner_places
#print axioms HookRH.HeckeRatioPlaces.heightLe_inv_ratio_places
#print axioms HookRH.hookProd_oneRow
#print axioms HookRH.hookNumber_oneRow
#print axioms HookRH.hookNumber_descentPair_eq_prod_factorial
#print axioms HookRH.jetSize_eq_log_hookProd
#print axioms HookRH.localDirection_none_eq
#print axioms HookRH.UpperBoundPlaces.log_invGainFactor_eq
#print axioms HookRH.UpperBoundPlaces.log_norm_invGainFactor
#print axioms HookRH.UpperBoundPlaces.log_invGainFactor_add_sum_eq_zero
#print axioms HookRH.UpperBoundPlaces.exists_family_localGramLe
#print axioms HookRH.RelativeDirection.jetSize_eq_log_Gamma
#print axioms HookRH.RelativeDirection.localDirection_none_eq_mean_add_relative
#print axioms HookRH.RelativeDirection.localDirection_none_eq_towerMellin
#print axioms HookRH.RelativeLift.relPart_comp_equiv
#print axioms HookRH.RelativeLift.meanR_comp_equiv
#print axioms HookRH.RelativeLift.sum_jetSize_eq_mean_add_relative
#print axioms HookRH.RelativeLift.exists_log_norm_map_norm_sq_trivialLift_relative
#print axioms HookRH.FrameConstant.hookNumberMinus_eq_pow
#print axioms HookRH.FrameConstant.hookProd_dvd_hookNumberMinus
#print axioms HookRH.hookProd_mul_det_jacobiTrudi
#print axioms HookRH.hookProdWith_mul_prod
#print axioms HookRH.qHookProd_mul_prod
#print axioms HookRH.qHookProd_neg_mul_prod
#print axioms HookRH.GreenDegree.torusOrder_mul
#print axioms HookRH.GreenDegree.labelChar_one_mul_eq_card
#print axioms HookRH.GreenDegree.torusOrder_le_pow
#print axioms HookRH.GreenDegree.labelChar_degree_bounds_of_exact
#print axioms HookRH.HallIdentity.mul_apply_idClass
#print axioms HookRH.HallIdentity.specialize_mul
#print axioms HookRH.HallIdentity.specialize_triv
#print axioms HookRH.HallIdentity.specialize_triv_mul_triv
#print axioms HookRH.det_cauchy_mul
#print axioms HookRH.hookProd_eq_durfee
#print axioms HookRH.hookProd_mul_det_giambelli
#print axioms HookRH.qHookProd_mul_det_qJacobiTrudi
#print axioms HookRH.hookProd_rowLen_le
#print axioms HookRH.FrameConstant.hookNumberMinus_le_exp_of_exact
#print axioms HookRH.hookProdWith_eq_durfee
#print axioms HookRH.det_cauchyMul_mul
#print axioms HookRH.qHookProd_mul_det_qGiambelli
#print axioms HookRH.HallIdentity.isHomog_mul
#print axioms HookRH.HallIdentity.specialize_prod
#print axioms HookRH.HallIdentity.specialize_det_jtMatrix
#print axioms HookRH.qJacobiTrudi_entry
#print axioms HookRH.specialize_det_jtMatrix_mul
#print axioms HookRH.sign_revPerm
#print axioms HookRH.specialize_det_jtMatrix_mul'
#print axioms HookRH.HallIdentity.specialize_det_of_isHomog
#print axioms HookRH.isHomog_schur
#print axioms HookRH.sum_Ioi_ell_rev
#print axioms HookRH.specialize_schur_mul_hookProd
#print axioms HookRH.schur_apply_one_mul_hookProd
#print axioms HookRH.hookProdWith_hookShape
#print axioms HookRH.specialize_hookChar
#print axioms HookRH.specialize_det_giambelli_mul
#print axioms HookRH.sum_leg_rows
#print axioms HookRH.sum_eq_frobenius
#print axioms HookRH.sum_mul_eq_frobenius
#print axioms HookRH.specialize_det_giambelli_eq
#print axioms HookRH.dualSeq_conv
#print axioms HookRH.det_of_unit_rows
#print axioms HookRH.det_jtR_eq
#print axioms HookRH.hookChar_eq
#print axioms HookRH.schur_eq_det_giambelliMatrix
#print axioms HookRH.GreenDegree.card_GL_eq
#print axioms HookRH.GreenDegree.specialize_labelChar_mul_torusOrder
#print axioms HookRH.GreenDegree.specialize_labelChar
#print axioms HookRH.hookSign_eq
#print axioms HookRH.hookChar_eq_neg_one_pow
#print axioms HookRH.specialize_powerSum
#print axioms HookRH.specialize_labelChar_eq_prod_powerSum
#print axioms HookRH.qPochhammer_inv_base
#print axioms HookRH.specializeT_mul
#print axioms HookRH.specializeT_triv
#print axioms HookRH.specializeT_schur_mul
#print axioms HookRH.specializeT_hookChar
#print axioms HookRH.specializeT_det_giambelli_mul
#print axioms HookRH.specializeT_powerSum
#print axioms HookRH.specializeT_labelChar
#print axioms HookRH.TateGaussian.tateGaussian_mass
#print axioms HookRH.TateGaussian.tateGaussian_moment
#print axioms HookRH.TateGaussian.tateGaussian_mellin
#print axioms HookRH.TateGaussian.tateGaussian_moment_eq_zetaC
#print axioms HookRH.TateGaussian.tateGaussian_monomial
#print axioms HookRH.ExactChain.liftDeterminant_div_one
#print axioms HookRH.ExactChain.twistFactor_one
#print axioms HookRH.ExactChain.chainDeterminant_div_one_eq
#print axioms HookRH.IndexExponent.card_increasingPairs
#print axioms HookRH.IndexExponent.card_parabolic_blockNumber
#print axioms HookRH.ExactExponent.exists_stdLevelIndex_lastLevel_eq_explicit
#print axioms HookRH.ExactExchange.adjExp_eq
#print axioms HookRH.ExactExchange.exists_triangleTransposedLift_adjoint_comm
#print axioms HookRH.ExactExchange.exists_triangleLift_triangleTransposedLift_comm
#print axioms HookRH.ExactTriangle.exists_isTriangle
#print axioms HookRH.ExactTriangle.exists_inner_weightedChain_eq
#print axioms HookRH.ExactE.div_chainDeterminant_one_eq
#print axioms HookRH.ExactFinal.twistFactor_eq
#print axioms HookRH.ExactFinal.chainDeterminant_div_one_eq_euler
#print axioms HookRH.ExactBoxes.boxes_colsMinus_eq
#print axioms HookRH.ExactBoxes.boxes_colsMinus_le
#print axioms HookRH.ExactBoxes.two_mul_sq_t_mul_boxes_le
#print axioms HookRH.ExactBoxes.hookNumberMinus_le_staircase
#print axioms HookRH.ExplicitExponents.hookNumberMinus_le_exp_x54
#print axioms HookRH.ExplicitExponents.card_columnFilling_le_exp_x54
#print axioms HookRH.ExplicitExponents.card_prod_mul_card_tightFrameIndex_mul_sq_le_54
#print axioms HookRH.ExplicitExponents.isNegligible_twistError_49
#print axioms HookRH.ExplicitExponents.sum_twistError_mul_log_le_x₁
#print axioms HookRH.sum_le_durfee
#print axioms HookRH.durfee_mul_le_len_mul
#print axioms HookRH.hookProd_le_durfee
#print axioms HookRH.DurfeeStaircase.hookNumberMinus_le_durfee
#print axioms HookRH.DurfeeStaircase.hookNumberMinus_le_exp_x54_durfee
#print axioms HookRH.KernelSize.M_pow_mul_card_mul_exp_le_x40
#print axioms HookRH.KernelSize.card_added_le
#print axioms HookRH.KernelSize.card_firstFactor_le
#print axioms HookRH.OtherExponents.isNegligible_padicValNat_oddClassBound_298
#print axioms HookRH.OtherExponents.isNegligible_denominatorError_918
#print axioms HookRH.Recursion.boxesFrob_eq_sum
#print axioms HookRH.Recursion.frobenius_conj
