import PCP4Reduction

namespace PCP4

inductive TagStep (k : Nat) (u : List Tag) : List Tag → List Tag → Prop
  | more (x : Tag) (r : List Tag) (legal : k+1 ≤ (x::r).length) :
      TagStep k u (x::r) ((x::r).drop (k+1) ++ appendant u x)

theorem TagStep.legal {k : Nat} {u w w' : List Tag}
    (h : TagStep k u w w') : k+1 ≤ w.length := by
  cases h with
  | more _ _ hw => exact hw

theorem TagStep.deterministic {k : Nat} {u w x y : List Tag}
    (l : TagStep k u w x) (r : TagStep k u w y) : x = y := by
  cases l
  cases r
  rfl

inductive TraceN (k : Nat) (u : List Tag) : Nat → List Tag → List Tag → Prop
  | nil (w : List Tag) : TraceN k u 0 w w
  | cons {n : Nat} {w x y : List Tag} (h : TagStep k u w x)
      (rest : TraceN k u n x y) : TraceN k u (n+1) w y

def Trace (k : Nat) (u : List Tag) (w y : List Tag) : Prop :=
  ∃ n, TraceN k u n w y

theorem TraceN.trans {k : Nat} {u w x y : List Tag} {n m : Nat}
    (p : TraceN k u n w x) (q : TraceN k u m x y) :
    TraceN k u (n+m) w y := by
  induction p with
  | nil => simpa only [Nat.zero_add] using q
  | @cons n _ _ _ h _ ih =>
    rw [show n + 1 + m = n + m + 1 by omega]
    exact .cons h (ih q)

theorem TraceN.trace {k : Nat} {u w y : List Tag} {n : Nat}
    (h : TraceN k u n w y) : Trace k u w y := ⟨n,h⟩

theorem Trace.nil {k : Nat} {u : List Tag} (w : List Tag) : Trace k u w w :=
  (TraceN.nil w).trace

theorem Trace.cons {k : Nat} {u w x y : List Tag}
    (h : TagStep k u w x) (q : Trace k u x y) : Trace k u w y := by
  obtain ⟨n,hn⟩ := q
  exact (TraceN.cons h hn).trace

theorem Trace.trans {k : Nat} {u w x y : List Tag}
    (p : Trace k u w x) (q : Trace k u x y) : Trace k u w y := by
  obtain ⟨n,hn⟩ := p
  obtain ⟨m,hm⟩ := q
  exact (hn.trans hm).trace

theorem TraceN.prepend_reaches {k : Nat} {u w y : List Tag} {n : Nat}
    (p : TraceN k u n w y) (q : Reaches k u y) : Reaches k u w := by
  induction p with
  | nil => exact q
  | cons h _ ih => cases h; exact Reaches.more _ _ ‹_› (ih q)

theorem Trace.prepend_reaches {k : Nat} {u w y : List Tag}
    (p : Trace k u w y) (q : Reaches k u y) : Reaches k u w := by
  obtain ⟨_,h⟩ := p
  exact h.prepend_reaches q

theorem reaches_iff_trace {k : Nat} {u w : List Tag} :
    Reaches k u w ↔ Trace k u w [Tag.b] := by
  constructor
  · intro h
    induction h with
    | stop => exact .nil _
    | more x r legal _ ih => exact .cons (.more x r legal) ih
  · intro h
    exact h.prepend_reaches .stop

theorem trace_bound_to_stop {k : Nat} {u w y : List Tag} {n m : Nat}
    (hk : 0 < k) (p : TraceN k u n w [Tag.b]) (q : TraceN k u m w y) :
    m ≤ n := by
  generalize he : [Tag.b] = z at p
  induction p generalizing m y with
  | nil =>
    cases q with
    | nil => exact Nat.le_refl _
    | cons h _ =>
      have hlen := h.legal
      rw [← he] at hlen
      simp only [List.length_singleton] at hlen
      omega
  | cons h₁ _ ih =>
    cases q with
    | nil => exact Nat.zero_le _
    | cons h₂ q₂ =>
      cases h₁.deterministic h₂
      exact Nat.succ_le_succ (ih q₂ he)

theorem infinite_macro_not_reaches {k : Nat} {u : List Tag}
    (hk : 0 < k) (w : Nat → List Tag)
    (steps : ∀ i, ∃ n, 0 < n ∧ TraceN k u n (w i) (w (i+1))) :
    ¬ Reaches k u (w 0) := by
  have pref (i : Nat) : ∃ n, i ≤ n ∧ TraceN k u n (w 0) (w i) := by
    induction i with
    | zero => exact ⟨0, Nat.le_refl _, .nil _⟩
    | succ i ih =>
      obtain ⟨n, hn, tr⟩ := ih
      obtain ⟨m, hm, nt⟩ := steps i
      exact ⟨n+m, by omega, tr.trans nt⟩
  intro rr
  obtain ⟨m, tr⟩ := reaches_iff_trace.mp rr
  obtain ⟨n, hn, lg⟩ := pref (m+1)
  have := trace_bound_to_stop hk tr lg
  omega

theorem appendant_length_pos (u : List Tag) (x : Tag) :
    0 < (appendant u x).length := by
  cases x <;> simp [appendant]

theorem flatMap_appendant_length_ge (u w : List Tag) :
    w.length ≤ (w.flatMap (appendant u)).length := by
  induction w with
  | nil => exact Nat.le_refl _
  | cons x r h =>
    simp only [List.length_cons, List.flatMap_cons, List.length_append]
    have := appendant_length_pos u x
    omega

theorem TagStep.length_form {k q : Nat} {u w y : List Tag}
    (p : TagStep k u w y) (hk : 0 < k) (hu : u.length = k*q)
    (hw : ∃ a : Nat, w.length = 1+k*a) :
    ∃ a : Nat, y.length = 1+k*a := by
  obtain ⟨a,ha⟩ := hw
  cases p with
  | more x r hl =>
    have hp : a ≠ 0 := by
      intro he
      simp only [he, Nat.mul_zero, Nat.add_zero] at ha
      omega
    obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp
    have hlen : (x::r).length-(k+1) = k*b := by
      rw [ha, Nat.mul_succ]
      omega
    cases x with
    | b => exact ⟨b,by simp only [appendant, List.length_append, List.length_drop,
        hlen, List.length_singleton, Nat.add_comm]⟩
    | c =>
      exact ⟨b+q, by simp only [List.length_append, List.length_drop, hlen, appendant,
        List.length_singleton, hu, Nat.mul_add]; omega⟩

theorem TraceN.length_form {k q : Nat} {u w y : List Tag} {n : Nat}
    (p : TraceN k u n w y) (hk : 0 < k) (hu : u.length = k*q)
    (hw : ∃ a : Nat, w.length = 1+k*a) :
    ∃ a : Nat, y.length = 1+k*a := by
  induction p with
  | nil => exact hw
  | cons h _ ih => exact ih (h.length_form hk hu hw)

theorem Trace.length_form {k q : Nat} {u w y : List Tag}
    (p : Trace k u w y) (hk : 0 < k) (hu : u.length = k*q)
    (hw : ∃ a : Nat, w.length = 1+k*a) :
    ∃ a : Nat, y.length = 1+k*a := by
  obtain ⟨_,p⟩ := p
  exact p.length_form hk hu hw

theorem replicate_append_replicate {α : Type} (x : α) (m n : Nat) :
    List.replicate m x ++ List.replicate n x = List.replicate (m+n) x := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.succ_add, List.replicate_succ, List.cons_append, ih,
      List.replicate_succ]

theorem all_b_drain (k : Nat) (u : List Tag) (a : Nat) :
    Reaches k u (List.replicate (1+k*a) .b) := by
  induction a with
  | zero => simpa using (Reaches.stop (k:=k) (u:=u))
  | succ a ih =>
    have hsz : 1 + k*(a+1) = (k*(a+1)) + 1 := by omega
    rw [hsz, List.replicate_succ]
    have hlen : k+1 ≤ (Tag.b :: List.replicate (k*(a+1)) Tag.b).length := by
      simp only [List.length_cons, List.length_replicate, Nat.mul_succ]
      omega
    apply Reaches.more _ _ hlen
    rw [← List.replicate_succ, List.drop_replicate]
    have hsub : k*(a+1)+1-(k+1) = k*a := by rw [Nat.mul_succ]; omega
    rw [hsub]
    change Reaches k u (List.replicate (k*a) Tag.b ++ List.replicate 1 Tag.b)
    rw [replicate_append_replicate, Nat.add_comm]
    exact ih

def samples (k z n : Nat) (w : List Tag) : List Tag :=
  match n with
  | 0 => []
  | n+1 => (w[z]?).getD .b :: samples k (z+(k+1)) n w

@[simp] theorem samples_length (k z n : Nat) (w : List Tag) :
    (samples k z n w).length = n := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih => simp only [samples, List.length_cons, ih]

theorem samples_getElem? (k z n : Nat) (w : List Tag) (i : Nat) (hi : i<n) :
    (samples k z n w)[i]? = some ((w[z+i*(k+1)]?).getD .b) := by
  induction n generalizing z i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => simp [samples]
    | succ i =>
      have hidx : z+(k+1)+i*(k+1) = z+(i+1)*(k+1) := by rw [Nat.succ_mul]; omega
      have hi' : i < n := by omega
      simp only [samples, List.getElem?_cons_succ, ih (z+(k+1)) i hi', hidx]

theorem TagStep.of_head {k : Nat} {u w : List Tag} {x : Tag}
    (head : w[0]? = some x) (legal : k+1 ≤ w.length) :
    TagStep k u w (w.drop (k+1) ++ appendant u x) := by
  cases w with
  | nil => simp at head
  | cons y ys =>
    simp only [List.getElem?_cons_zero, Option.some.injEq] at head
    cases head
    exact .more _ _ legal

/-- Traverse one FIFO block in exactly `n` legal primitive steps. All but
the last deletion stay in the block. The last deletion may consume letters
in the preexisting tail or letters emitted by earlier steps, but never
depends on the letters emitted by the last step itself. -/
theorem traverseN (k : Nat) (u block : List Tag) (z n : Nat) (tail : List Tag)
    (hn : 0 < n)
    (last : z+(n-1)*(k+1) < block.length)
    (atEnd : block.length ≤ z+n*(k+1))
    (room : k+1 ≤ tail.length+n-1) :
    TraceN k u n (block.drop z ++ tail)
      ((tail ++ (samples k z n block).flatMap (appendant u)).drop
        (z+n*(k+1)-block.length)) := by
  induction n generalizing z tail with
  | zero => omega
  | succ n ih =>
    have last' : z+n*(k+1) < block.length := by
      simpa only [Nat.succ_sub_one] using last
    have start : z < block.length := by omega
    let x := (block[z]?).getD Tag.b
    have head : (block.drop z ++ tail)[0]? = some x := by
      rw [List.getElem?_append_left (by simp only [List.length_drop]; omega),
        List.getElem?_drop, Nat.add_zero]
      rw [List.getElem?_eq_getElem start]
      simp [x, List.getElem?_eq_getElem start]
    cases n with
    | zero =>
      have fit : (block.drop z).length ≤ k+1 := by
        simp only [List.length_drop, Nat.zero_add, Nat.one_mul] at atEnd ⊢
        omega
      have legal : k+1 ≤ (block.drop z ++ tail).length := by
        simp only [List.length_append, List.length_drop] at *
        omega
      let r := z+(k+1)-block.length
      have cut : (block.drop z ++ tail).drop (k+1) = tail.drop r := by
        rw [List.drop_append, List.drop_eq_nil_of_le fit, List.nil_append]
        congr 1
        simp only [List.length_drop, r]
        omega
      have room' : r ≤ tail.length := by dsimp [r]; omega
      have sw : TagStep k u (block.drop z ++ tail) (tail.drop r ++ appendant u x) := by
        rw [← cut]
        exact .of_head head legal
      have hz : (samples k z 1 block).flatMap (appendant u) = appendant u x := by
        simp [samples, x]
      change TraceN k u 1 (block.drop z ++ tail)
        ((tail ++ (samples k z 1 block).flatMap (appendant u)).drop (z+1*(k+1)-block.length))
      rw [hz, Nat.one_mul, List.drop_append_of_le_length room']
      exact .cons sw (.nil _)
    | succ n =>
      have stride : k+1 ≤ (n+1)*(k+1) := Nat.le_mul_of_pos_left _ (by omega)
      have fit : k+1 ≤ (block.drop z).length := by
        simp only [List.length_drop]
        omega
      have legal : k+1 ≤ (block.drop z ++ tail).length := by
        simp only [List.length_append]
        omega
      let tail' := tail ++ appendant u x
      have sw : TagStep k u (block.drop z ++ tail) (block.drop (z+(k+1)) ++ tail') := by
        have h := TagStep.of_head (u:=u) head legal
        rwa [List.drop_append_of_le_length fit, List.drop_drop, List.append_assoc] at h
      have last'' : z+(k+1)+((n+1)-1)*(k+1) < block.length := by
        rw [Nat.add_sub_cancel, show z+(k+1)+n*(k+1)=z+(n+1)*(k+1) by
          rw [Nat.succ_mul]; omega]
        exact last'
      have idx : z+(k+1)+(n+1)*(k+1) = z+(n+2)*(k+1) := by
        rw [Nat.succ_mul (n+1) (k+1)]
        omega
      have atEnd' : block.length ≤ z+(k+1)+(n+1)*(k+1) := by
        rwa [idx]
      have room' : k+1 ≤ tail'.length+(n+1)-1 := by
        have hp := appendant_length_pos u x
        simp only [tail', List.length_append]
        omega
      have rem := ih (z+(k+1)) tail' (by omega) last'' atEnd' room'
      have tr := TraceN.cons sw rem
      rw [idx] at tr
      simpa only [samples, List.flatMap_cons, x, tail', List.append_assoc] using tr

theorem traverse (k : Nat) (u block : List Tag) (z n : Nat) (tail : List Tag)
    (hn : 0 < n)
    (last : z+(n-1)*(k+1) < block.length)
    (atEnd : block.length ≤ z+n*(k+1))
    (room : k+1 ≤ tail.length+n-1) :
    Trace k u (block.drop z ++ tail)
      ((tail ++ (samples k z n block).flatMap (appendant u)).drop
        (z+n*(k+1)-block.length)) :=
  (traverseN k u block z n tail hn last atEnd room).trace

theorem TagStep.reaches_iff {k : Nat} {u w y : List Tag} (hk : k > 0)
    (s : TagStep k u w y) : Reaches k u w ↔ Reaches k u y := by
  constructor
  · intro h
    cases h with
    | stop =>
      have h := s.legal
      simp only [List.length_singleton] at h
      omega
    | more x r legal run =>
      rw [← s.deterministic (.more x r legal)] at run
      exact run
  · intro h
    exact (TraceN.cons s (.nil _)).prepend_reaches h

theorem TraceN.reaches_iff {k n : Nat} {u w y : List Tag} (hk : k > 0)
    (s : TraceN k u n w y) : Reaches k u w ↔ Reaches k u y := by
  induction s with
  | nil => rfl
  | cons h _ ih => exact (h.reaches_iff hk).trans ih

theorem Trace.reaches_iff {k : Nat} {u w y : List Tag} (hk : k > 0)
    (s : Trace k u w y) : Reaches k u w ↔ Reaches k u y := by
  obtain ⟨_,h⟩ := s
  exact h.reaches_iff hk

/-- A family of block traversals operating in a closed mode, each emitting
only `b`, can drain any finite list of those blocks to an all-`b` queue. -/
theorem drain_block_chain {k : Nat} {u : List Tag} {α : Type}
    (physical : α → List Tag) (mode : Nat → Prop)
    (run : ∀ (bl : α) (z : Nat) (tail : List Tag), mode z →
      ∃ (z' out : Nat), mode z' ∧
        Trace k u ((physical bl ++ tail).drop z)
          ((tail ++ List.replicate out Tag.b).drop z'))
    (bs : List α) (z m : Nat) (hz : mode z) :
    ∃ n, Trace k u ((bs.flatMap physical ++ List.replicate m Tag.b).drop z)
      (List.replicate n Tag.b) := by
  induction bs generalizing z m with
  | nil =>
    refine ⟨m-z, ?_⟩
    simp only [List.flatMap_nil, List.nil_append, List.drop_replicate]
    exact .nil _
  | cons bl bs ih =>
    obtain ⟨z', out, hz', first⟩ := run bl z (bs.flatMap physical ++ List.replicate m Tag.b) hz
    obtain ⟨n, rem⟩ := ih z' (m+out) hz'
    rw [List.append_assoc, replicate_append_replicate] at first
    rw [List.flatMap_cons, List.append_assoc]
    exact ⟨n, first.trans rem⟩

theorem initial_length_form {k q : Nat} {u : List Tag}
    (hu : u.length = k*q) (hq : 2 ≤ q) :
    ∃ a : Nat, ((u ++ [Tag.b]).drop (2*k)).length = 1+k*a := by
  refine ⟨q-2, ?_⟩
  have hq' := Nat.mul_le_mul_left k hq
  simp only [List.length_drop, List.length_append, List.length_singleton, hu]
  rw [Nat.mul_sub_left_distrib, Nat.mul_comm k 2] at *
  omega

theorem reaches_of_trace_to_all_b {k q l : Nat} {u w : List Tag}
    (hk : k > 0) (hu : u.length = k*q) (hw : ∃ a : Nat, w.length = 1+k*a)
    (p : Trace k u w (List.replicate l Tag.b)) : Reaches k u w := by
  have ⟨a,ha⟩ := p.length_form hk hu hw
  simp only [List.length_replicate] at ha
  rw [ha] at p
  exact p.prepend_reaches (all_b_drain k u a)

end PCP4
