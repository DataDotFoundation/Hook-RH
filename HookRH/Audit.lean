import HookRH.Bridge
import HookRH.RelativeFockBridge

/-! Axiom audit. Expected: `propext`, `Classical.choice`, `Quot.sound`, and
`HookRH.sorryAnalysisAx` (one postponed analysis step, `HookRH.Fock.hwv_unique`). -/
#print axioms HookRH.fock_highestOne
#print axioms HookRH.hookNumber_eq_prod_hookProd
#print axioms HookRH.fockHookStatement
#print axioms HookRH.fock_prod_sum_monomial
#print axioms HookRH.Fock.fischer_hwv_eq_hookProd
#print axioms HookRH.Fock.evalI_detD_hwv_mul_det
#print axioms RelativeFock.relativeNorm_prod_one
#print axioms RelativeFock.towerMellin_succ
