import PCP4FIFO
import Pcp5Lean.EndToEnd

namespace PCP4.Source

open Pcp5Lean.Simulation Pcp5Lean.Simulation.Stage1
open Pcp5Lean.Simulation.RepairedCompilerCorrect
open Pcp5Lean.Simulation.RepairedHalting
open Pcp5Lean.EndToEnd Section2Halting

def config {P : CyclicProgram} (x : CyclicConfig P) : FIFO.Cfg (Fin P.period) :=
  ⟨x.pc, x.queue⟩

theorem step {P : CyclicProgram} {a b : CyclicConfig P}
    (h : CyclicStep P a b) :
    FIFO.Step (advancePC P) P.appendant (config a) (config b) := by
  cases h with
  | read i v tail => exact FIFO.Step.read i v tail

theorem fires {P : CyclicProgram} {h : Fin P.period} {c : CyclicConfig P} :
    FIFO.Fires h (config c) ↔ Fires P h c := Iff.rfl

theorem quiet {P : CyclicProgram} {h : Fin P.period} {n : Nat}
    {a b : CyclicConfig P} (run : SafeRun P h n a b) :
    FIFO.QuietRun (advancePC P) P.appendant h (config a) (config b) := by
  induction run with
  | zero a => exact FIFO.QuietRun.nil (config a)
  | cons quiet₀ st _ ih =>
    exact FIFO.QuietRun.cons (fun hf => quiet₀ (fires.mp hf)) (step st) ih

theorem safeSuffix_of_position {P : CyclicProgram} {h : Fin P.period}
    (i : Fin P.period) (r : List Bool)
    (safe : ∀ j < r.length, ∀ tail, r.drop j = true :: tail →
      (i.val + j) % P.period ≠ h.val) :
    FIFO.SafeSuffix (advancePC P) h i r := by
  induction r generalizing i with
  | nil => exact True.intro
  | cons v r ih =>
    constructor
    · rintro ⟨rfl, rfl⟩
      exact safe 0 (by simp) r rfl (by simp [Nat.mod_eq_of_lt i.isLt])
    · apply ih
      intro j hj tail hd
      have out := safe (j+1) (by simp; omega) tail hd
      simpa only [advancePC, Nat.mod_add_mod, Nat.add_assoc, Nat.add_comm 1 j] using out

/-- A real first firing in the checked cyclic source, with the old suffix
safe independently of the replacement appendant. -/
theorem halting_source_path {m k : Nat} (H : HaltingMachine m k)
    (w : List (Fin (k+1))) (hs : sourceHalts H w) :
    let P := program H
    let h := halt H
    let a := seed H w
    ∃ b : FIFO.Cfg (Fin P.period),
      FIFO.QuietRun (advancePC P) P.appendant h (config a) b ∧ FIFO.Fires h b ∧
        FIFO.SafeSuffix (advancePC P) h (advancePC P h) (b.queue.drop 1) := by
  let P := program H
  let h := halt H
  obtain ⟨t, b, run, fire⟩ := source_halt_fires H w hs
  obtain ⟨hpc, r, hqueue⟩ := fire
  change b.pc = h at hpc
  have hb : b = (⟨h, true :: r⟩ : CyclicConfig P) := by
    cases b with
    | mk pc q =>
      change pc = h at hpc
      change q = true :: r at hqueue
      cases hpc
      cases hqueue
      rfl
  subst b
  have hrs := ((compiler_correct H w).2.2.1 t r run).1 []
  change ∀ j < r.length, ∀ d,
    CyclicRun P j ⟨advancePC P h, r ++ []⟩ d → ¬ Fires P h d at hrs
  have hr : ∀ j < r.length, ∀ d, CyclicRun P j ⟨advancePC P h, r⟩ d → ¬ Fires P h d := by
    simpa only [List.append_nil] using hrs
  refine ⟨⟨h, true :: r⟩, quiet run, ⟨rfl, r, rfl⟩, ?_⟩
  change FIFO.SafeSuffix (advancePC P) h (advancePC P h) r
  apply safeSuffix_of_position
  simpa only [advancePC, Pcp5Lean.Simulation.nextPhase] using residual_positions P h r hr

/-- A coherent infinite nonfiring path in the checked cyclic source. -/
theorem nonhalting_source_path {m k : Nat} (H : HaltingMachine m k)
    (w : List (Fin (k+1))) (hn : ¬ sourceHalts H w) :
    let P := program H
    let h := halt H
    let a := seed H w
    ∃ path : Nat → FIFO.Cfg (Fin P.period), path 0 = config a ∧
      (∀ n, FIFO.Step (advancePC P) P.appendant (path n) (path (n+1))) ∧
      (∀ n, ¬ FIFO.Fires h (path n)) := by
  let P := program H
  let h := halt H
  let a := seed H w
  have all := (Section2GlobalHalting.source_all_prefixes_iff_no_halt H w).mpr hn
  have progress := (compiler_correct H w).2.2.2 all
  obtain ⟨cfg, start, walk, never⟩ := path_of_safe_prefixes P h a progress.1 progress.2
  exact ⟨fun n => config (cfg n), congrArg config start, fun n => step (walk n),
    fun n hf => never n (fires.mp hf)⟩

/-- Extract the data for a compiler phrased in a total natural-number lookup. -/
def fromFixedSource
    (compile : Nat → Nat → (Nat → List Bool) → List Bool → List PCP4.Tag)
    {m k : Nat} (H : HaltingMachine m k) (w : List (Fin (k+1))) : Nat × List PCP4.Tag :=
  let P := program H
  (24 * P.period - 1, compile P.period (halt H).val (app P) (seed H w).queue)

end PCP4.Source
