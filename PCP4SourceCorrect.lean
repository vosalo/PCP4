import PCP4Compiler
import PCP4Source
import PCP4BinaryComputable

namespace PCP4

open Pcp5Lean.Simulation
open Pcp5Lean.Simulation.RepairedCompilerCorrect
open Pcp5Lean.EndToEnd Section2Halting

set_option maxRecDepth 4096
set_option maxHeartbeats 0

/-- The guarded compiler specializes to the actual, repaired cyclic source
    from Halava's published Lean companion, not an abstract source axiom. -/
theorem fromFixedSource_correct {m k : Nat} (H : HaltingMachine m k)
    (w : List (Fin (k+1))) :
    GuardedOutput (sourceHalts H w) (Source.fromFixedSource compile H w) := by
  let P := program H
  let h := halt H
  let a := seed H w
  have bounds := seed_and_halt_bounds H w
  have hp : 2 ≤ P.period := by
    have hh : 0 < h.val ∧ h.val < P.period := bounds.2.2
    omega
  let A := app P
  let u := compile P.period h A a.queue
  have ho : Source.fromFixedSource compile H w = (guardedK P.period, u) := rfl
  rw [ho]
  unfold GuardedOutput
  dsimp only
  refine ⟨guardedK_pos hp,
    compile_exact (h:=h.val) (apps:=A) (seed:=a.queue) hp,
    compile_start (h:=h.val) (apps:=A) (seed:=a.queue) hp,
    compile_guard (h:=h.val) (apps:=A) (seed:=a.queue) hp, ?_⟩
  have hcfg : Source.config a = ⟨cyclicZero P.period hp, a.queue⟩ := by
    have hpc : a.pc = cyclicZero P.period hp := Fin.ext bounds.1
    unfold Source.config
    rw [hpc]
  have hnext : advancePC P = cyclicNext := by
    funext i
    rfl
  have happ : P.appendant = (fun i : Fin P.period => A i.val) := by
    funext i
    exact (app_correct P i).symm
  symm
  apply compiled_reaches_iff_cyclic hp h A a.queue (sourceHalts H w)
  · intro hs
    have res := Source.halting_source_path H w hs
    change ∃ d : FIFO.Cfg (Fin P.period),
      FIFO.QuietRun (advancePC P) P.appendant h (Source.config a) d ∧
      FIFO.Fires h d ∧ FIFO.SafeSuffix (advancePC P) h (advancePC P h) (d.queue.drop 1) at res
    simpa only [hcfg, hnext, happ] using res
  · intro hn
    have res := Source.nonhalting_source_path H w hn
    change ∃ path : Nat → FIFO.Cfg (Fin P.period), path 0 = Source.config a ∧
      (∀ n, FIFO.Step (advancePC P) P.appendant (path n) (path (n+1))) ∧
      (∀ n, ¬ FIFO.Fires h (path n)) at res
    simpa only [hcfg, hnext, happ] using res

#print axioms fromFixedSource_correct

end PCP4
