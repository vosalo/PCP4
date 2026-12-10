import PCP4CompilerControl
import PCP4LayoutSamples
import PCP4Drain

namespace PCP4

/-- The guarded physical compiler implements the cyclic halt signal. Only the
    two actual path alternatives of the cyclic source are hypotheses. -/
theorem compiled_reaches_iff_cyclic {p : Nat} (hp : 2 ≤ p) (h : Fin p)
    (apps : Nat → List Bool) (seed : List Bool) (halts : Prop)
    (onhalt : halts → ∃ d : FIFO.Cfg (Fin p),
      FIFO.QuietRun cyclicNext (fun i => apps i.val) h ⟨cyclicZero p hp, seed⟩ d ∧
      FIFO.Fires h d ∧ FIFO.SafeSuffix cyclicNext h (cyclicNext h) (d.queue.drop 1))
    (onloop : ¬ halts → ∃ path : Nat → FIFO.Cfg (Fin p),
      path 0 = ⟨cyclicZero p hp, seed⟩ ∧
      (∀ n, FIFO.Step cyclicNext (fun i => apps i.val) (path n) (path (n+1))) ∧
      (∀ n, ¬ FIFO.Fires h (path n))) :
    Reaches (guardedK p) (compile p h apps seed)
      (((compile p h apps seed) ++ [Tag.b]).drop (2*guardedK p)) ↔ halts := by
  apply compiled_reaches_of_macros hp h apps seed halts ?_ ?_ ?_ onhalt onloop
  · intro i b rest hb
    let n := normalCount p (guardedRows p apps seed) i b
    have hg := guardedRows_large hp apps seed
    have he := normalExtra_ge p i b.1
    have hn : 0 < n := by unfold n normalCount; omega
    exact ⟨n, hn, normal_traceN hp i.isLt hb rest⟩
  · intro i m rest hm hrest hform
    obtain ⟨t,v⟩ := m
    change t = .halt at hm
    subst t
    obtain ⟨q, _, hlen⟩ := compile_exact (h:=h.val) (apps:=apps) (seed:=seed) hp
    have hg := guardedRows_large hp apps seed
    have hs : 2*clockD p+3 ≤ guardedRows p apps seed := by
      change 2*guardedD p+3 ≤ _
      omega
    exact reaches_of_halt_blocks (p:=p) (s:=guardedRows p apps seed)
      (tableEntry p h apps seed) (compile p h apps seed) v rest (phase p i)
      hp hs (fun j hj r => tableEntry_odd (r:=r) hj) (phase_lt i.isLt)
      (phase_mod_two i.isLt) hrest hlen hform
  · rw [compiledP_append (h:=h.val) (apps:=apps) (seed:=seed) hp]
    exact (bootstrap_traceN h.val apps seed hp).trace

#print axioms compiled_reaches_iff_cyclic

/-- A standalone covering theorem for the cyclic-to-PCP(4) part of the proof.
    Exact tile count, distinctness and nonemptiness are given by the
    `binaryTiles_*` theorems. -/
theorem compiled_pcp_iff_cyclic {p : Nat} (hp : 2 ≤ p) (h : Fin p)
    (apps : Nat → List Bool) (seed : List Bool) (halts : Prop)
    (onhalt : halts → ∃ d : FIFO.Cfg (Fin p),
      FIFO.QuietRun cyclicNext (fun i => apps i.val) h ⟨cyclicZero p hp, seed⟩ d ∧
      FIFO.Fires h d ∧ FIFO.SafeSuffix cyclicNext h (cyclicNext h) (d.queue.drop 1))
    (onloop : ¬ halts → ∃ path : Nat → FIFO.Cfg (Fin p),
      path 0 = ⟨cyclicZero p hp, seed⟩ ∧
      (∀ n, FIFO.Step cyclicNext (fun i => apps i.val) (path n) (path (n+1))) ∧
      (∀ n, ¬ FIFO.Fires h (path n))) :
    OrdinaryMatch (binaryTiles (guardedK p) (compile p h apps seed)) ↔ halts := by
  obtain ⟨q,hq,hlen⟩ := compile_exact (h:=h.val) (apps:=apps) (seed:=seed) hp
  exact (ordinary_binary_four_pairs_iff_guarded_tag (guardedK_pos hp) hq hlen
    (compile_start hp) (compile_guard hp)).trans
      (compiled_reaches_iff_cyclic hp h apps seed halts onhalt onloop)

#print axioms compiled_pcp_iff_cyclic

end PCP4
