import PCP4BinaryComputable
import Pcp5Lean.PCP5Unconditional

namespace PCP4

open Turing Pcp5Lean.PCP5Problem Pcp5Lean.EndToEnd Section2Halting

set_option linter.style.haveILetI false in
/-- A computable reduction of the universal halting problem, landing only
in legal four-pair instances. This transfer needs uniform correctness and
explicit computability on input words for each fixed source. -/
theorem reduction_of_fixed_source
    (compile : ∀ {m k}, HaltingMachine m k → List (Fin (k+1)) → Nat × List Tag)
    (effective : ∀ {m k} (H : HaltingMachine m k), Computable (compile H))
    (correct : ∀ {m k} (H : HaltingMachine m k) (w : List (Fin (k+1))),
      GuardedOutput (sourceHalts H w) (compile H w)) :
    ∃ f : Nat.Partrec.Code → BinaryInstance,
      Computable f ∧ (∀ x, FourLegal (f x)) ∧
        ∀ x, (Nat.Partrec.Code.eval x 0).Dom ↔ OrdinaryMatch (f x) := by
  classical
  obtain ⟨c, hc⟩ := exists_universal_supported_tm0
  letI : Inhabited PartrecToTM2.Λ' :=
    ⟨PartrecToTM2.trNormal c PartrecToTM2.Cont'.halt⟩
  let M := TM1to0.tr (TM2to1.tr PartrecToTM2.tr)
  obtain ⟨S, hs⟩ := universal_tm0_finite_support c
  letI : Inhabited {q // q ∈ S} := SupportedTM0.supportInhabited M S hs
  let M' := SupportedTM0.finiteMachine M S hs
  obtain ⟨m, k, H, input, hi, he⟩ := finite_tm0_to_source M'
  let init : Nat.Partrec.Code → List UniversalAlphabet := fun x =>
    TM2to1.trInit PartrecToTM2.K'.main (PartrecToTM2.trList [Encodable.encode x])
  have input_comp : Computable (fun x => input (init x)) :=
    (hi.comp universal_tm0_input_primrec).to_comp
  let f (x : Nat.Partrec.Code) :=
    binaryTiles (compile H (input (init x))).1 (compile H (input (init x))).2
  refine ⟨f, binaryTiles_computable.comp ((effective H).comp input_comp),
    fun _ => binaryTiles_legal _ _, ?_⟩
  intro x
  have h₁ := hc x
  have h₂ := SupportedTM0.finiteMachine_eval_dom M S hs (init x)
  have h₃ := he (init x)
  have hr := h₁.symm.trans (h₂.symm.trans (h₃.symm.trans
    (guarded_output_iff_fourSolvable (correct H (input (init x))))))
  exact hr.trans ⟨And.right, fun sol => ⟨binaryTiles_legal _ _, sol⟩⟩

theorem not_computable_of_fixed_source
    (compile : ∀ {m k}, HaltingMachine m k → List (Fin (k+1)) → Nat × List Tag)
    (effective : ∀ {m k} (H : HaltingMachine m k), Computable (compile H))
    (correct : ∀ {m k} (H : HaltingMachine m k) (w : List (Fin (k+1))),
      GuardedOutput (sourceHalts H w) (compile H w)) :
    ¬ ComputablePred FourSolvable := by
  intro decision
  obtain ⟨f, hf, valid, hc⟩ := reduction_of_fixed_source @compile effective correct
  apply ComputablePred.halting_problem 0
  apply ComputablePred.computable_of_manyOneReducible _ decision
  exact ⟨f, hf, fun x => (hc x).trans ⟨fun s => ⟨valid x, s⟩, And.right⟩⟩

end PCP4
