import PCP4Walk
import PCP4Tokens

/-!
High-level control of the guarded-tag compiler. This module separates the
queue logic from the physical traversal and parity implementation. A positive
motion is supplied by the physical compiler, not axiomatized.
-/

namespace PCP4.FIFO

inductive Role
  | pad
  | bit (x : Bool)
  | mark
  deriving DecidableEq, Repr

def project {B : Type} (view : B → Role) (q : List B) : List Bool :=
  q.filterMap (fun b => match view b with
    | .bit x => some x
    | _ => none)

def Plain {B : Type} (view : B → Role) (q : List B) : Prop :=
  ∀ b ∈ q, view b ≠ .mark

def Pads {B : Type} (view : B → Role) (q : List B) : Prop :=
  ∀ b ∈ q, view b = .pad

@[simp] theorem project_nil {B : Type} (view : B → Role) : project view [] = [] := rfl

theorem project_append {B : Type} (view : B → Role) (q r : List B) :
    project view (q ++ r) = project view q ++ project view r := List.filterMap_append

theorem project_cons_pad {B : Type} {view : B → Role} {b : B} (h : view b = .pad) (q : List B) :
    project view (b :: q) = project view q := by
  simp [project, h]

theorem project_cons_bit {B : Type} {view : B → Role} {b : B} {x : Bool}
    (h : view b = .bit x) (q : List B) :
    project view (b :: q) = x :: project view q := by
  simp [project, h]

theorem pads_project_nil {B : Type} {view : B → Role} {q : List B}
    (h : Pads view q) : project view q = [] := by
  simp only [project, List.filterMap_eq_nil_iff]
  intro b hb
  simp [h b hb]

theorem pads_plain {B : Type} {view : B → Role} {q : List B}
    (h : Pads view q) : Plain view q := by
  intro b hb
  simp [h b hb]

theorem plain_append {B : Type} {view : B → Role} {q r : List B}
    (hq : Plain view q) (hr : Plain view r) : Plain view (q ++ r) := by
  intro b hb
  rcases List.mem_append.mp hb with h | h
  · exact hq b h
  · exact hr b h

theorem plain_tail {B : Type} {view : B → Role} {b : B} {q : List B}
    (h : Plain view (b :: q)) : Plain view q := fun c hc => h c (List.mem_cons_of_mem _ hc)

theorem plain_head {B : Type} {view : B → Role} {b : B} {q : List B}
    (h : Plain view (b :: q)) : view b ≠ .mark := h b (by simp)

def clock {I : Type} (next : I → I) (i : I) (role : Role) : I :=
  match role with
  | .bit _ => next i
  | _ => i

structure Cfg (I : Type) where
  pc : I
  queue : List Bool

inductive Step {I : Type} (next : I → I) (app : I → List Bool) :
    Cfg I → Cfg I → Prop
  | read (i : I) (x : Bool) (tail : List Bool) :
      Step next app ⟨i, x :: tail⟩ ⟨next i, tail ++ (if x then app i else [])⟩

def Fires {I : Type} (halt : I) (c : Cfg I) : Prop :=
  c.pc = halt ∧ ∃ tail, c.queue = true :: tail

inductive QuietRun {I : Type} (next : I → I) (app : I → List Bool) (halt : I) :
    Cfg I → Cfg I → Prop
  | nil (c : Cfg I) : QuietRun next app halt c c
  | cons {c d e : Cfg I} :
      ¬ Fires halt c → Step next app c d → QuietRun next app halt d e →
      QuietRun next app halt c e

/-- No firing while consuming the fixed initial prefix, independent of
    appendants that might subsequently be placed behind it. -/
def SafeSuffix {I : Type} (next : I → I) (halt : I) (i : I) : List Bool → Prop
  | [] => True
  | x :: r => ¬ (i = halt ∧ x = true) ∧ SafeSuffix next halt (next i) r

/-- Abstract implementation of the compiler's ordinary block traversals
    and marker cleanup. Instantiate motion with positive physical traces,
    and settles with deterministic singleton-b reachability. -/
structure FIFOSpec (I B W : Type) where
  next : I → I
  halt : I
  app : I → List Bool
  view : B → Role
  occ : I → List B → W
  emit : I → B → List B
  motion : W → W → Prop
  settles : W → Prop
  good : W → Prop
  motion_trans : ∀ {w z t}, motion w z → motion z t → motion w t
  motion_back : ∀ {w z}, motion w z → settles z → settles w
  motion_good : ∀ {w z}, motion w z → good w → good z
  motion_infinite : ∀ path : Nat → W, (∀ n, motion (path n) (path (n+1))) → ¬ settles (path 0)
  walk : ∀ i b rest, view b ≠ .mark →
    motion (occ i (b :: rest)) (occ (clock next i (view b)) (rest ++ emit i b))
  emits_pad : ∀ i b, view b = .pad → Pads view (emit i b)
  emits_bit : ∀ i b x, view b = .bit x → ¬ (i = halt ∧ x = true) →
    Plain view (emit i b) ∧ project view (emit i b) = (if x then app i else [])
  emits_halt : ∀ b, view b = .bit true →
    ∃ qs m rs, emit halt b = qs ++ m :: rs ∧ Pads view qs ∧ view m = .mark ∧ Pads view rs
  drain : ∀ i m rest, view m = .mark → Plain view rest → good (occ i (m :: rest)) →
    settles (occ i (m :: rest))

variable {I B W : Type} (F : FIFOSpec I B W)

/-- One cyclic step. Inspect only the designated old prefix until its first bit;
    pads encountered in that prefix may freely append more pads at the rear. -/
theorem move_bit_old (i : I) (x : Bool) (r : List Bool) (old extra : List B)
    (ho : Plain F.view old) (he : Plain F.view extra)
    (hp : project F.view old = x :: r) (nf : ¬ (i = F.halt ∧ x = true)) :
    ∃ out : List B, Plain F.view out ∧
      project F.view out = r ++ project F.view extra ++ (if x then F.app i else []) ∧
      F.motion (F.occ i (old ++ extra)) (F.occ (F.next i) out) := by
  induction old generalizing extra with
  | nil => simp at hp
  | cons b old ih =>
    have hhead := plain_head ho
    have htail := plain_tail ho
    have hw := F.walk i b (old ++ extra) hhead
    cases hv : F.view b with
    | mark => exact (hhead hv).elim
    | pad =>
      have ep := F.emits_pad i b hv
      have hp' : project F.view old = x :: r := by
        simpa [project_cons_pad hv] using hp
      obtain ⟨out, pout, qout, hout⟩ :=
        ih (extra ++ F.emit i b) htail (plain_append he (pads_plain ep)) hp'
      refine ⟨out, pout, ?_, F.motion_trans ?_ hout⟩
      · simpa [project_append, pads_project_nil ep] using qout
      · simpa [clock, hv, List.append_assoc] using hw
    | bit y =>
      have hy : y = x ∧ project F.view old = r := by
        simpa [project_cons_bit hv] using hp
      obtain ⟨rfl, hp'⟩ := hy
      obtain ⟨ep, eq⟩ := F.emits_bit i b y hv nf
      refine ⟨(old ++ extra) ++ F.emit i b,
        plain_append (plain_append htail he) ep, ?_, ?_⟩
      · rw [project_append, project_append, hp', eq]
      · simpa [clock, hv] using hw

theorem move_step {c d : Cfg I} (s : Step F.next F.app c d)
    (nf : ¬ Fires F.halt c) {old : List B} (ho : Plain F.view old)
    (hp : project F.view old = c.queue) :
    ∃ out : List B, Plain F.view out ∧ project F.view out = d.queue ∧
      F.motion (F.occ c.pc old) (F.occ d.pc out) := by
  cases s with
  | read i x r =>
    have nf' : ¬ (i = F.halt ∧ x = true) := by
      intro ⟨hi, hx⟩
      exact nf ⟨hi, r, by simp [hx]⟩
    obtain ⟨out, pout, qout, hout⟩ := move_bit_old F i x r old [] ho
      (by simp [Plain]) hp nf'
    exact ⟨out, pout, by simpa using qout, by simpa using hout⟩

/-- Safe old material is exhausted before the marker, even when each
    processed block emits new material. All such material goes after it. -/
theorem settle_before_mark (i : I) (old : List B) (m : B) (rest : List B)
    (ho : Plain F.view old) (hm : F.view m = .mark) (hr : Plain F.view rest)
    (safe : SafeSuffix F.next F.halt i (project F.view old))
    (hg : F.good (F.occ i (old ++ m :: rest))) :
    F.settles (F.occ i (old ++ m :: rest)) := by
  induction old generalizing i rest with
  | nil => exact F.drain i m rest hm hr hg
  | cons b old ih =>
    have hhead := plain_head ho
    have htail := plain_tail ho
    have hw := F.walk i b (old ++ m :: rest) hhead
    cases hv : F.view b with
    | mark => exact (hhead hv).elim
    | pad =>
      have ep := pads_plain (F.emits_pad i b hv)
      have hw' : F.motion (F.occ i ((b :: old) ++ m :: rest))
          (F.occ i (old ++ m :: (rest ++ F.emit i b))) := by
        simpa [clock, hv, List.append_assoc] using hw
      exact F.motion_back hw' (ih i _ htail (plain_append hr ep)
        (by simpa [project_cons_pad hv] using safe) (F.motion_good hw' hg))
    | bit x =>
      have ss : ¬ (i = F.halt ∧ x = true) ∧
          SafeSuffix F.next F.halt (F.next i) (project F.view old) := by
        simpa [project_cons_bit hv, SafeSuffix] using safe
      have ep := (F.emits_bit i b x hv ss.1).1
      have hw' : F.motion (F.occ i ((b :: old) ++ m :: rest))
          (F.occ (F.next i) (old ++ m :: (rest ++ F.emit i b))) := by
        simpa [clock, hv, List.append_assoc] using hw
      exact F.motion_back hw' (ih (F.next i) _ htail (plain_append hr ep) ss.2
        (F.motion_good hw' hg))

/-- Process the first projected one at the designated instruction, inserting
    the marker after the old queue instead of executing the cyclic appendant. -/
theorem settle_first_fire (old extra : List B) (r : List Bool)
    (ho : Plain F.view old) (he : Plain F.view extra)
    (hp : project F.view old = true :: r)
    (safe : SafeSuffix F.next F.halt (F.next F.halt) (r ++ project F.view extra))
    (hg : F.good (F.occ F.halt (old ++ extra))) :
    F.settles (F.occ F.halt (old ++ extra)) := by
  induction old generalizing extra with
  | nil => simp at hp
  | cons b old ih =>
    have hhead := plain_head ho
    have htail := plain_tail ho
    have hw := F.walk F.halt b (old ++ extra) hhead
    cases hv : F.view b with
    | mark => exact (hhead hv).elim
    | pad =>
      have ep := F.emits_pad F.halt b hv
      have hw' : F.motion (F.occ F.halt ((b :: old) ++ extra))
          (F.occ F.halt (old ++ (extra ++ F.emit F.halt b))) := by
        simpa [clock, hv, List.append_assoc] using hw
      exact F.motion_back hw' (ih _ htail (plain_append he (pads_plain ep))
        (by simpa [project_cons_pad hv] using hp)
        (by simpa [project_append, pads_project_nil ep] using safe) (F.motion_good hw' hg))
    | bit x =>
      have hxy : x = true ∧ project F.view old = r := by
        simpa [project_cons_bit hv] using hp
      obtain ⟨rfl, hr⟩ := hxy
      obtain ⟨qs, m, rs, hs, hqs, hm, hrs⟩ := F.emits_halt b hv
      have hw' : F.motion (F.occ F.halt ((b :: old) ++ extra))
          (F.occ (F.next F.halt) (((old ++ extra) ++ qs) ++ m :: rs)) := by
        simpa [clock, hv, hs, List.append_assoc] using hw
      exact F.motion_back hw' (settle_before_mark F (F.next F.halt) ((old ++ extra) ++ qs) m rs
        (plain_append (plain_append htail he) (pads_plain hqs)) hm (pads_plain hrs)
        (by simpa [project_append, hr, pads_project_nil hqs] using safe) (F.motion_good hw' hg))

theorem settles_of_first_fire {c d : Cfg I}
    (run : QuietRun F.next F.app F.halt c d)
    (fire : Fires F.halt d)
    (safe : SafeSuffix F.next F.halt (F.next F.halt) (d.queue.drop 1))
    (old : List B) (ho : Plain F.view old) (hp : project F.view old = c.queue)
    (hg : F.good (F.occ c.pc old)) : F.settles (F.occ c.pc old) := by
  induction run generalizing old with
  | nil c =>
    obtain ⟨hc, r, hq⟩ := fire
    rw [hc] at hg ⊢
    have hs : SafeSuffix F.next F.halt (F.next F.halt) (r ++ project F.view ([] : List B)) := by
      simpa [hq] using safe
    simpa using settle_first_fire F old [] r ho (by simp [Plain]) (hp.trans hq) hs (by simpa using hg)
  | cons nf st run ih =>
    obtain ⟨out, pout, qout, hout⟩ := move_step F st nf ho hp
    exact F.motion_back hout (ih fire safe out pout qout (F.motion_good hout hg))

/-- Lift an infinite stream of logical steps to an infinite stream of
    nonempty physical macro motions. Neutral blocks cannot starve the next
    logical bit, because move_step consumes only a fixed old prefix. -/
theorem not_settles_of_nonfiring (path : Nat → Cfg I)
    (step : ∀ n, Step F.next F.app (path n) (path (n+1)))
    (quiet : ∀ n, ¬ Fires F.halt (path n))
    (old : List B) (ho : Plain F.view old) (hp : project F.view old = (path 0).queue) :
    ¬ F.settles (F.occ (path 0).pc old) := by
  let Enc (n : Nat) := {q : List B // Plain F.view q ∧ project F.view q = (path n).queue}
  have advance (n : Nat) (q : Enc n) : ∃ q' : Enc (n+1),
      F.motion (F.occ (path n).pc q.val) (F.occ (path (n+1)).pc q'.val) := by
    obtain ⟨out, pout, qout, hout⟩ := move_step F (step n) (quiet n) q.property.1 q.property.2
    exact ⟨⟨out, pout, qout⟩, hout⟩
  let lifted : (n : Nat) → Enc n := fun n =>
    Nat.rec (motive := Enc) ⟨old, ho, hp⟩ (fun n q => Classical.choose (advance n q)) n
  let physical (n : Nat) := F.occ (path n).pc (lifted n).val
  have moves (n : Nat) : F.motion (physical n) (physical (n+1)) :=
    Classical.choose_spec (advance n (lifted n))
  exact F.motion_infinite physical moves

theorem settles_iff_source (halts : Prop) (c : Cfg I)
    (onhalt : halts → ∃ d : Cfg I, QuietRun F.next F.app F.halt c d ∧
      Fires F.halt d ∧ SafeSuffix F.next F.halt (F.next F.halt) (d.queue.drop 1))
    (onloop : ¬ halts → ∃ path : Nat → Cfg I, path 0 = c ∧
      (∀ n, Step F.next F.app (path n) (path (n+1))) ∧ (∀ n, ¬ Fires F.halt (path n)))
    (old : List B) (ho : Plain F.view old) (hp : project F.view old = c.queue)
    (hg : F.good (F.occ c.pc old)) : F.settles (F.occ c.pc old) ↔ halts := by
  constructor
  · intro h
    by_cases hh : halts
    · exact hh
    · obtain ⟨path, h0, hstep, hquiet⟩ := onloop hh
      have hh' := not_settles_of_nonfiring F path hstep hquiet old ho (by rw [h0]; exact hp)
      rw [h0] at hh'
      exact (hh' h).elim
  · intro hh
    obtain ⟨d, run, firing, safe⟩ := onhalt hh
    exact settles_of_first_fire F run firing safe old ho hp hg

/-- Shorthand for the congruence invariant on physical queue lengths. -/
def LengthForm (k : Nat) (w : List Tag) : Prop :=
  ∃ a : Nat, w.length = 1+k*a

def PosTrace (k : Nat) (u : List Tag) (w z : List Tag) : Prop :=
  ∃ n : Nat, 0 < n ∧ TraceN k u n w z

/-- Implement the generic motion interface with concrete deterministic tag
    steps. Only the multi-step implementations of individual traversals
    and final cleanup remain as inputs. -/
def ofTag (k q : Nat) (u : List Tag) (hk : 0 < k) (hu : u.length = k*q)
    (next : I → I) (halt : I) (app : I → List Bool) (view : B → Role)
    (occ : I → List B → List Tag) (emit : I → B → List B)
    (walk : ∀ i b rest, view b ≠ .mark →
      PosTrace k u (occ i (b :: rest)) (occ (clock next i (view b)) (rest ++ emit i b)))
    (epad : ∀ i b, view b = .pad → Pads view (emit i b))
    (ebit : ∀ i b x, view b = .bit x → ¬ (i = halt ∧ x = true) →
      Plain view (emit i b) ∧ project view (emit i b) = (if x then app i else []))
    (ehalt : ∀ b, view b = .bit true →
      ∃ qs m rs, emit halt b = qs ++ m :: rs ∧ Pads view qs ∧ view m = .mark ∧ Pads view rs)
    (drain : ∀ i m rest, view m = .mark → Plain view rest → LengthForm k (occ i (m :: rest)) →
      Reaches k u (occ i (m :: rest))) : FIFOSpec I B (List Tag) where
  next := next
  halt := halt
  app := app
  view := view
  occ := occ
  emit := emit
  motion := PosTrace k u
  settles := Reaches k u
  good := LengthForm k
  motion_trans := by
    intro w z t ⟨n, hn, r⟩ ⟨m, hm, s⟩
    exact ⟨n+m, by omega, r.trans s⟩
  motion_back := by
    intro w z ⟨_, _, h⟩ rr
    exact h.prepend_reaches rr
  motion_good := by
    intro w z ⟨_, _, h⟩ hl
    exact h.length_form hk hu hl
  motion_infinite := infinite_macro_not_reaches hk
  walk := walk
  emits_pad := epad
  emits_bit := ebit
  emits_halt := ehalt
  drain := drain

/-- Determinism permits moving the reachability question past an already
    proved bootstrap trace, in both directions. -/
theorem reaches_iff_after {k : Nat} {u w z : List Tag}
    (hk : 0 < k) (r : Trace k u w z) : Reaches k u w ↔ Reaches k u z := by
  refine ⟨?_, r.prepend_reaches⟩
  obtain ⟨n, tr⟩ := r
  induction tr with
  | nil => exact id
  | cons st _ ih =>
    intro h
    apply ih
    cases h with
    | stop =>
      have hl := st.legal
      simp only [List.length_singleton] at hl
      omega
    | more x rest hlegal rr =>
      have h' := st.deterministic (.more x rest hlegal)
      rwa [h']

/-- Generic tail drain in odd mode. Each remaining old normal block is
    consumed without producing a new block. It can only lengthen the
    unary tail, tracked here by its length n. -/
theorem reaches_odd_sweep {k q : Nat} {u : List Tag}
    (hk : 0 < k) (hu : u.length = k*q) (view : B → Role)
    (admit : Nat → Prop) (occOdd : Nat → List B → Nat → List Tag)
    (base : ∀ z n, ∃ len, occOdd z [] n = List.replicate len Tag.b)
    (sweep : ∀ z b rest n, admit z → view b ≠ .mark →
      ∃ z' n', admit z' ∧ Trace k u (occOdd z (b :: rest) n) (occOdd z' rest n'))
    (z : Nat) (old : List B) (n : Nat) (hz : admit z)
    (ho : Plain view old) (hg : LengthForm k (occOdd z old n)) :
    Reaches k u (occOdd z old n) := by
  induction old generalizing z n with
  | nil =>
    obtain ⟨len, hlen⟩ := base z n
    obtain ⟨a, ha⟩ := hg
    rw [hlen, List.length_replicate] at ha
    rw [hlen, ha]
    exact all_b_drain k u a
  | cons b old ih =>
    obtain ⟨z', n', hz', hmove⟩ := sweep z b old n hz (plain_head ho)
    exact hmove.prepend_reaches (ih z' n' hz' (plain_tail ho) (hmove.length_form hk hu hg))

/-- Once an actual marker traversal has submitted the suffix to odd mode,
    all remaining normal blocks drain. -/
theorem reaches_after_marker {k q : Nat} {u : List Tag}
    (hk : 0 < k) (hu : u.length = k*q) (view : B → Role)
    (admit : Nat → Prop) (occOdd : Nat → List B → Nat → List Tag)
    (base : ∀ z n, ∃ len, occOdd z [] n = List.replicate len Tag.b)
    (sweep : ∀ z b rest n, admit z → view b ≠ .mark →
      ∃ z' n', admit z' ∧ Trace k u (occOdd z (b :: rest) n) (occOdd z' rest n'))
    (old : List B) (ho : Plain view old)
    (initial : List Tag) (hg : LengthForm k initial)
    (marker_walk : ∃ z n, admit z ∧ Trace k u initial (occOdd z old n)) :
    Reaches k u initial := by
  obtain ⟨z, n, hz, hmove⟩ := marker_walk
  exact hmove.prepend_reaches (reaches_odd_sweep hk hu view admit occOdd base sweep z old n hz ho
    (hmove.length_form hk hu hg))

def viewKind : Kind → Role
  | .bit x => .bit x
  | .halt => .mark
  | .pad1 | .pad2 => .pad

def viewBlock (b : Block) : Role := viewKind b.1

theorem viewBlock_mark_iff (b : Block) : viewBlock b = .mark ↔ b.1 = .halt := by
  obtain ⟨t, v⟩ := b
  cases t <;> simp [viewBlock, viewKind]

theorem viewBlock_plain_iff (q : List Block) : Plain viewBlock q ↔ ∀ b ∈ q, b.1 ≠ .halt := by
  constructor
  · intro h b hb hm
    exact h b hb ((viewBlock_mark_iff b).2 hm)
  · intro h b hb hm
    exact h b hb ((viewBlock_mark_iff b).1 hm)

theorem viewBlock_of_pad {b : Block} (h : IsPad b) : viewBlock b = .pad := by
  rcases h with hp | hp <;> simp [viewBlock, viewKind, hp]

theorem viewBlock_pad_iff (b : Block) : viewBlock b = .pad ↔ IsPad b := by
  obtain ⟨t, v⟩ := b
  cases t <;> simp [viewBlock, viewKind, IsPad]

theorem viewBlock_bit_iff (b : Block) (x : Bool) : viewBlock b = .bit x ↔ b.1 = .bit x := by
  obtain ⟨t, v⟩ := b
  cases t <;> simp [viewBlock, viewKind]

def pickKind : Kind → Option Bool
  | .bit x => some x
  | _ => none

theorem padded_empty_emits_pad (d N bias : Nat) :
    Pads viewBlock (padded d N bias []) := by
  intro b hb
  have hh : b.1 ∈ (padded d N bias []).map Prod.fst := List.mem_map.mpr ⟨b, hb, rfl⟩
  rw [padded_kind] at hh
  simp [layout, List.mem_replicate] at hh
  apply viewBlock_of_pad
  rcases hh with h | ⟨_, h⟩ | ⟨_, h⟩ | h
  · exact Or.inl h
  · exact Or.inl h
  · exact Or.inr h
  · exact Or.inl h

theorem padded_bits_emits (d N bias : Nat) (xs : List Bool) :
    Plain viewBlock (padded d N bias (xs.map Kind.bit)) ∧
      project viewBlock (padded d N bias (xs.map Kind.bit)) = xs := by
  constructor
  · rw [viewBlock_plain_iff]
    apply padded_plain
    intro t ht
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp ht
    simp
  · have hp : (fun b : Block => match viewBlock b with | .bit x => some x | _ => none)
        = (fun b : Block => pickKind b.1) := by
      funext b
      cases hb : b.1 <;> simp [viewBlock, viewKind, pickKind, hb]
    rw [project, hp, padded_project d N bias (xs.map Kind.bit) pickKind rfl rfl]
    induction xs with
    | nil => rfl
    | cons x xs ih => simp [pickKind, ih]

theorem padded_marker_emits (d N bias : Nat) :
    ∃ qs m rs, padded d N bias [.halt] = qs ++ m :: rs ∧
      Pads viewBlock qs ∧ viewBlock m = .mark ∧ Pads viewBlock rs := by
  obtain ⟨qs, v, rs, h, hq, hr⟩ := padded_halt_split d N bias
  exact ⟨qs, (.halt, v), rs, h, fun b hb => viewBlock_of_pad (hq b hb), rfl,
    fun b hb => viewBlock_of_pad (hr b hb)⟩

#print axioms settles_iff_source
#print axioms ofTag
#print axioms reaches_after_marker

end PCP4.FIFO
