import PCP4SourceCorrect
import PCP4LayoutComputable
import PCP4Hardness
import Pcp5Lean.PCP5PaddingComputable

namespace PCP4

open Pcp5Lean.EndToEnd Pcp5Lean.PCP5Problem Section2Halting

/-- The guarded compiler is primitive recursive on the input word of any
fixed finite source machine, using the existing certified parser of that
source's cyclic seed. -/
theorem fixed_source_primrec {m k : Nat} (H : HaltingMachine m k) :
    Primrec (Source.fromFixedSource compile H) :=
  (Primrec.const _).pair
    ((fixed_compile_primrec (program H).period (halt H).val (app (program H))
      (fixed_app_primrec (program H))).comp (cyclic_seed_queue_primrec H))

def fromSourcePairs {m k : Nat} (H : HaltingMachine m k) (w : List (Fin (k+1))) :
    BinaryInstance :=
  let out := Source.fromFixedSource compile H w
  binaryTiles out.1 out.2

theorem fromSourcePairs_legal {m k : Nat} (H : HaltingMachine m k) (w : List (Fin (k+1))) :
    FourLegal (fromSourcePairs H w) :=
  binaryTiles_legal _ _

/-- Full semantic equivalence for the concrete four-pair reduction. -/
theorem source_halts_iff_four_pairs {m k : Nat} (H : HaltingMachine m k) (w : List (Fin (k+1))) :
    sourceHalts H w ↔ OrdinaryMatch (fromSourcePairs H w) :=
  (guarded_output_iff_fourSolvable (fromFixedSource_correct H w)).trans
    ⟨And.right, fun yes => ⟨fromSourcePairs_legal H w, yes⟩⟩

/-- The universal halting problem reduces computably to ordinary binary PCP,
and the output always has exactly four distinct nonempty pairs. -/
theorem halting_reduces_to_four_pairs :
    ∃ f : Nat.Partrec.Code → BinaryInstance,
      Computable f ∧ (∀ x, FourLegal (f x)) ∧
        ∀ x, (Nat.Partrec.Code.eval x 0).Dom ↔ OrdinaryMatch (f x) :=
  reduction_of_fixed_source (@Source.fromFixedSource compile)
    (fun H => (fixed_source_primrec H).to_comp) fromFixedSource_correct

/-- Ordinary binary PCP with exactly four distinct nonerasing pairs is
undecidable. Index sequences are nonempty and otherwise unrestricted. -/
theorem solvable_not_computable : ¬ ComputablePred FourSolvable :=
  not_computable_of_fixed_source (@Source.fromFixedSource compile)
    (fun H => (fixed_source_primrec H).to_comp) fromFixedSource_correct

/-- Even a solver promised four distinct nonerasing pairs cannot be computable.
Its answer on inputs outside the promise is unconstrained. -/
theorem no_computable_promise_solver :
    ¬ ∃ d : BinaryInstance → Prop, ComputablePred d ∧
      ∀ p, FourLegal p → (d p ↔ OrdinaryMatch p) := by
  rintro ⟨d, hdec, hspec⟩
  obtain ⟨f, hf, hl, hr⟩ := halting_reduces_to_four_pairs
  apply ComputablePred.halting_problem 0
  apply ComputablePred.computable_of_manyOneReducible _ hdec
  exact ⟨f, hf, fun x => (hr x).trans (hspec (f x) (hl x)).symm⟩

/-- The ordinary four-pair predicate without additional promises. It allows
empty row entries and repeated pairs, although the reduction needs neither. -/
def OrdinaryFourSolvable (ps : BinaryInstance) : Prop :=
  ps.length = 4 ∧ OrdinaryMatch ps

theorem ordinary_four_solvable_not_computable : ¬ ComputablePred OrdinaryFourSolvable := by
  intro decision
  apply no_computable_promise_solver
  exact ⟨OrdinaryFourSolvable, decision, fun _ valid =>
    ⟨And.right, fun sol => ⟨valid.1, sol⟩⟩⟩

def IndexedOrdinaryFourSolvable (ps : BinaryInstance) : Prop :=
  ps.length = 4 ∧ IndexedBinaryMatch ps

theorem indexed_ordinary_four_solvable_not_computable :
    ¬ ComputablePred IndexedOrdinaryFourSolvable := by
  intro decision
  apply ordinary_four_solvable_not_computable
  apply ComputablePred.computable_of_manyOneReducible _ decision
  exact ⟨id, Computable.id, fun ps => and_congr Iff.rfl (ordinaryMatch_iff_indexed ps)⟩

#print axioms source_halts_iff_four_pairs
#print axioms halting_reduces_to_four_pairs
#print axioms solvable_not_computable
#print axioms no_computable_promise_solver
#print axioms ordinary_four_solvable_not_computable
#print axioms indexed_ordinary_four_solvable_not_computable

end PCP4
