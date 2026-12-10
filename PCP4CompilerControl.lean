import PCP4Layout
import PCP4FIFO

namespace PCP4

def cyclicNext {p : Nat} (i : Fin p) : Fin p :=
  ⟨(i.val+1)%p, Nat.mod_lt _ (by have := i.isLt; omega)⟩

def cyclicZero (p : Nat) (hp : 2 ≤ p) : Fin p := ⟨0, by omega⟩

def layoutOcc (p h : Nat) (apps : Nat → List Bool) (seed : List Bool)
    (i : Nat) (bs : List Block) : List Tag :=
  (physicalWord (guardedD p) (compiledP p h apps seed) bs).drop (phase p i)

def layoutEmit (p h : Nat) (apps : Nat → List Bool) (seed : List Bool)
    (i : Nat) (b : Block) : List Block :=
  normalOutput p h apps seed i (whichTrack p i b) b

theorem nextInstr_clock {p : Nat} (i : Fin p) (b : Block) :
    nextInstr p i.val b.1 = (FIFO.clock cyclicNext i (FIFO.viewBlock b)).val := by
  obtain ⟨t,v⟩ := b
  cases t <;> rfl

theorem layoutEmit_pad (p h : Nat) (apps : Nat → List Bool) (seed : List Bool)
    (i : Nat) (b : Block) (hb : FIFO.viewBlock b = .pad) :
    FIFO.Pads FIFO.viewBlock (layoutEmit p h apps seed i b) := by
  have he : wanted h apps i b.1 = [] := by
    obtain ⟨t,v⟩ := b
    cases t <;> simp_all [FIFO.viewBlock, FIFO.viewKind, wanted]
  unfold layoutEmit normalOutput
  rw [he]
  exact FIFO.padded_empty_emits_pad _ _ _

theorem viewBlock_bit_iff (b : Block) (x : Bool) :
    FIFO.viewBlock b = .bit x ↔ b.1 = .bit x := by
  obtain ⟨t,v⟩ := b
  cases t <;> simp [FIFO.viewBlock, FIFO.viewKind]

theorem layoutEmit_bit {p : Nat} (h : Fin p) (apps : Nat → List Bool) (seed : List Bool)
    (i : Fin p) (b : Block) (x : Bool) (hb : FIFO.viewBlock b = .bit x)
    (hh : ¬ (i = h ∧ x = true)) :
    FIFO.Plain FIFO.viewBlock (layoutEmit p h.val apps seed i.val b) ∧
      FIFO.project FIFO.viewBlock (layoutEmit p h.val apps seed i.val b) =
        (if x then apps i.val else []) := by
  have he : wanted h.val apps i.val b.1 =
      (if x then apps i.val else []).map Kind.bit := by
    rw [(viewBlock_bit_iff b x).mp hb]
    cases x with
    | false => rfl
    | true =>
      have hn : i.val ≠ h.val := fun e => hh ⟨Fin.ext e, rfl⟩
      simp [wanted, hn]
  unfold layoutEmit normalOutput
  rw [he]
  exact FIFO.padded_bits_emits _ _ _ _

theorem layoutEmit_halt {p : Nat} (h : Fin p) (apps : Nat → List Bool) (seed : List Bool)
    (b : Block) (hb : FIFO.viewBlock b = .bit true) :
    ∃ qs m rs, layoutEmit p h.val apps seed h.val b = qs ++ m :: rs ∧
      FIFO.Pads FIFO.viewBlock qs ∧ FIFO.viewBlock m = .mark ∧ FIFO.Pads FIFO.viewBlock rs := by
  have he : wanted h.val apps h.val b.1 = [.halt] := by
    rw [(viewBlock_bit_iff b true).mp hb]
    simp [wanted]
  unfold layoutEmit normalOutput
  rw [he]
  exact FIFO.padded_marker_emits _ _ _

theorem bootstrap_projection (p : Nat) (apps : Nat → List Bool) (seed : List Bool) :
    FIFO.Plain FIFO.viewBlock (bootstrapOutput p apps seed) ∧
      FIFO.project FIFO.viewBlock (bootstrapOutput p apps seed) = seed :=
  FIFO.padded_bits_emits _ _ _ _

/-- Compose the finite layout and FIFO facts. The physical traversal
    obligations are proved separately before this theorem is instantiated. -/
theorem compiled_reaches_of_macros {p : Nat} (hp : 2 ≤ p) (h : Fin p)
    (apps : Nat → List Bool) (seed : List Bool) (halts : Prop)
    (walk : ∀ (i : Fin p) b rest, b.1 ≠ .halt →
      FIFO.PosTrace (guardedK p) (compile p h apps seed)
        (layoutOcc p h apps seed i (b :: rest))
        (layoutOcc p h apps seed (nextInstr p i b.1)
          (rest ++ layoutEmit p h apps seed i b)))
    (drain : ∀ (i : Fin p) m rest, m.1 = .halt → (∀ b ∈ rest, b.1 ≠ .halt) →
      FIFO.LengthForm (guardedK p) (layoutOcc p h apps seed i (m :: rest)) →
      Reaches (guardedK p) (compile p h apps seed) (layoutOcc p h apps seed i (m :: rest)))
    (boot : Trace (guardedK p) (compile p h apps seed)
      ((compiledP p h apps seed).drop (2*guardedK p))
      (layoutOcc p h apps seed 0 (bootstrapOutput p apps seed)))
    (onhalt : halts → ∃ d : FIFO.Cfg (Fin p),
      FIFO.QuietRun cyclicNext (fun i => apps i.val) h ⟨cyclicZero p hp, seed⟩ d ∧
      FIFO.Fires h d ∧ FIFO.SafeSuffix cyclicNext h (cyclicNext h) (d.queue.drop 1))
    (onloop : ¬ halts → ∃ path : Nat → FIFO.Cfg (Fin p),
      path 0 = ⟨cyclicZero p hp, seed⟩ ∧
      (∀ n, FIFO.Step cyclicNext (fun i => apps i.val) (path n) (path (n+1))) ∧
      (∀ n, ¬ FIFO.Fires h (path n))) :
    Reaches (guardedK p) (compile p h apps seed)
      (((compile p h apps seed) ++ [Tag.b]).drop (2*guardedK p)) ↔ halts := by
  obtain ⟨q,hq,hlen⟩ := compile_exact (h:=h.val) (apps:=apps) (seed:=seed) hp
  have hk := guardedK_pos hp
  let F : FIFO.FIFOSpec (Fin p) Block (List Tag) := FIFO.ofTag _ q _ hk hlen
    cyclicNext h (fun i => apps i.val) FIFO.viewBlock
    (fun i => layoutOcc p h apps seed i.val) (fun i => layoutEmit p h apps seed i.val)
    (by
      intro i b rest hb
      rw [← nextInstr_clock]
      exact walk i b rest (fun e => hb ((FIFO.viewBlock_mark_iff b).mpr e)))
    (fun i b => layoutEmit_pad p h apps seed i b)
    (fun i b x => layoutEmit_bit h apps seed i b x)
    (layoutEmit_halt h apps seed)
    (by
      intro i m rest hm hrest hgood
      exact drain i m rest ((FIFO.viewBlock_mark_iff m).mp hm)
        ((FIFO.viewBlock_plain_iff rest).mp hrest) hgood)
  have he := compiledP_append (h:=h.val) (apps:=apps) (seed:=seed) hp
  have hstart := initial_length_form hlen hq
  rw [he] at boot
  have hgood := boot.length_form hk hlen hstart
  have proj := bootstrap_projection p apps seed
  have done := FIFO.settles_iff_source F halts ⟨cyclicZero p hp, seed⟩
    onhalt onloop (bootstrapOutput p apps seed) proj.1 proj.2 hgood
  exact (boot.reaches_iff hk).trans done

end PCP4
