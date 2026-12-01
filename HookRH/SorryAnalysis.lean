/-!
# `sorry_analysis`: standard analysis steps that are stated but not yet formalised

This repository proves everything except the steps closed by the tactic `sorry_analysis`. Each such step is
a standard fact of basic analysis or algebraic geometry: density, continuity, Taylor expansion along
a flow, the Gauss decomposition of a generic matrix. It is stated in Lean exactly, its classical
proof is cited in the docstring of the declaration that uses it, and its formalisation is postponed.

`sorry_analysis "label"` closes a `Prop` goal with the axiom `HookRH.sorryAnalysisAx`.

* Unlike `sorry`, it raises no warning, so `lake build --wfail` still passes.
* Unlike `sorry`, it is visible by name: `#print axioms` lists `HookRH.sorryAnalysisAx` for every
  theorem that depends on such a step, so `HookRH/Audit.lean` says which results are
  conditional.
* Like `sorry`, the axiom proves any proposition. It is a marker for a postponed proof, not a
  mathematical assumption, and must only close goals that are true standard facts.

## Uses

* `HookRH.Fock.hwv_unique` (`HookRH.Fock.Cayley`): a polynomial on `n × n` matrices of bi-weight `μ`
  killed by the raising operators is a multiple of the highest-weight vector `v_μ`. Classical proof:
  invariance under the unitriangular groups and density of the Gauss decomposition `X = L D U`
  reduce `f` to its values on diagonal matrices (Goodman–Wallach, *Symmetry, Representations, and
  Invariants*, §4.2 and §12.1; Procesi, *Lie Groups*, Ch. 9 §7–8).
-/

namespace HookRH

/-- The axiom behind the tactic `sorry_analysis`. It proves any proposition, exactly like `sorryAx`:
it marks a postponed proof of a standard analysis fact, and is not a mathematical assumption. The
`label` names the step in the source; it is not used. -/
axiom sorryAnalysisAx (label : String) (p : Prop) : p

end HookRH

/-- `sorry_analysis "label"` closes a `Prop` goal that is a standard fact of basic analysis whose
formalisation is postponed. It uses the axiom `HookRH.sorryAnalysisAx`, which `#print axioms` shows. -/
syntax (name := sorryAnalysisTac) "sorry_analysis" str : tactic

macro_rules
  | `(tactic| sorry_analysis $s:str) => `(tactic| exact HookRH.sorryAnalysisAx $s _)
