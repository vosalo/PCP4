import Lean

/-!
The ordinary four-tile part of the guarded-tag reduction, checkpoint 1.
No constraint on the index sequence is part of 'Match'.
-/

namespace PCP4

inductive Tag where
  | b | c
  deriving DecidableEq, Repr

inductive Letter where
  | zero | a | z
  deriving DecidableEq, Repr

inductive Tile where
  | D | C | B | A
  deriving DecidableEq, Repr

abbrev Word := List Letter

/-- The deletion number is k + 1. -/
def code (k : Nat) : Tag → Word
  | .b => List.replicate k .zero ++ [.a, .z]
  | .c => [.a]

def encode (k : Nat) (w : List Tag) : Word :=
  w.flatMap (code k)

def top (k : Nat) : Tile → Word
  | .D | .B => code k .b
  | .C | .A => code k .c

def bottom (k : Nat) (u : List Tag) : Tile → Word
  | .D | .C => [.zero]
  | .B => [.a, .z]
  | .A => [.a, .z] ++ encode k u

def rowsEqual (k : Nat) (u : List Tag) (ts : List Tile) : Prop :=
  ts.flatMap (top k) = ts.flatMap (bottom k u)

def Match (k : Nat) (u : List Tag) : Prop :=
  ∃ ts : List Tile, ts ≠ [] ∧ rowsEqual k u ts

/-- The four displayed pairs are distinct, for every parameter. -/
theorem tilePair_injective (k : Nat) (u : List Tag) :
    ∀ l r : Tile, (top k l, bottom k u l) = (top k r, bottom k u r) → l = r := by
  intro l r e
  have ht := congrArg Prod.fst e
  have hb := congrArg Prod.snd e
  have hbc : code k .b ≠ code k .c := by
    intro h
    have hl := congrArg List.length h
    simp [code] at hl
  cases l <;> cases r <;> first
    | rfl
    | exact False.elim (hbc ht)
    | exact False.elim (hbc ht.symm)
    | simp [bottom] at hb

theorem top_nonempty (k : Nat) (t : Tile) : top k t ≠ [] := by
  cases t <;> simp [top, code]

theorem bottom_nonempty (k : Nat) (u : List Tag) (t : Tile) :
    bottom k u t ≠ [] := by
  cases t <;> simp [bottom]

inductive State where
  | ready
  | zeros (n : Nat)
  | needZ
  | bad
  deriving DecidableEq, Repr

def step (k : Nat) : State → Letter → State
  | .ready, .a => .ready
  | .ready, .zero => .zeros 1
  | .zeros n, .zero => .zeros (n + 1)
  | .zeros n, .a => if n = k then .needZ else .bad
  | .needZ, .z => .ready
  | _, _ => .bad

def scan (k : Nat) (s : State) (w : Word) : State :=
  w.foldl (step k) s

@[simp] theorem scan_nil (k : Nat) (s : State) :
    scan k s [] = s := rfl

@[simp] theorem scan_cons (k : Nat) (s : State) (c : Letter) (w : Word) :
    scan k s (c :: w) = scan k (step k s c) w := rfl

theorem scan_append (k : Nat) (s : State) (v w : Word) :
    scan k s (v ++ w) = scan k (scan k s v) w := by
  induction v generalizing s with
  | nil => rfl
  | cons c v ih => simpa only [List.cons_append, scan_cons] using ih (step k s c)

@[simp] theorem scan_bad (k : Nat) (w : Word) :
    scan k .bad w = .bad := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    rw [scan_cons]
    cases c <;> exact ih

def pending : Nat → State
  | 0 => .ready
  | n+1 => .zeros (n+1)

theorem step_pending_zero (k n : Nat) :
    step k (pending n) .zero = pending (n+1) := by
  cases n <;> rfl

theorem scan_zero_run (k n j : Nat) :
    scan k (pending n) (List.replicate j .zero) = pending (n+j) := by
  induction j generalizing n with
  | zero => simp
  | succ j ih =>
    rw [List.replicate_succ, scan_cons, step_pending_zero, ih]
    congr 1
    omega

theorem scan_az (k n : Nat) (hk : k > 0) :
    scan k (pending n) [.a,.z] = if n=k then .ready else .bad := by
  cases n with
  | zero => simp [pending, step, Nat.ne_of_lt hk]
  | succ n =>
    by_cases h : n+1 = k <;> simp [pending, step, h]

theorem scan_code (k : Nat) (hk : k > 0) (t : Tag) :
    scan k .ready (code k t) = .ready := by
  cases t with
  | b =>
    change scan k (pending 0) (List.replicate k .zero ++ [.a,.z]) = .ready
    rw [scan_append, scan_zero_run, Nat.zero_add, scan_az k k hk, ite_eq_left rfl]
  | c => rfl

theorem scan_encode (k : Nat) (hk : k > 0) (w : List Tag) :
    scan k .ready (encode k w) = .ready := by
  induction w with
  | nil => rfl
  | cons t w ih =>
    change scan k .ready (code k t ++ encode k w) = .ready
    rwa [scan_append, scan_code k hk]

theorem scan_top (k : Nat) (hk : k > 0) (ts : List Tile) :
    scan k .ready (ts.flatMap (top k)) = .ready := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    change scan k .ready (top k t ++ ts.flatMap (top k)) = .ready
    rw [scan_append]
    cases t <;> simpa only [top, scan_code k hk] using ih

/-- Syntax of k deletions followed by a producer, repeated until the end.
The accumulator counts deletions since the last producer. -/
def Grouped (k : Nat) : Nat → List Tile → Prop
  | n, [] => n = 0
  | n, .D :: ts | n, .C :: ts => Grouped k (n+1) ts
  | n, .B :: ts | n, .A :: ts => n = k ∧ Grouped k 0 ts

theorem pending_ready (n : Nat) : pending n = .ready ↔ n = 0 := by
  cases n <;> simp [pending]

theorem scan_prod (k n : Nat) (hk : k > 0) (u : List Tag) :
    scan k (pending n) ([.a,.z] ++ encode k u) =
      if n=k then .ready else .bad := by
  rw [scan_append, scan_az k n hk]
  by_cases h : n=k <;> simp [h, scan_encode k hk]

theorem scan_bottom_iff (k : Nat) (hk : k > 0) (u : List Tag)
    (n : Nat) (ts : List Tile) :
    scan k (pending n) (ts.flatMap (bottom k u)) = .ready ↔ Grouped k n ts := by
  induction ts generalizing n with
  | nil => exact pending_ready n
  | cons t ts ih =>
    change scan k (pending n) (bottom k u t ++ ts.flatMap (bottom k u)) = .ready ↔ _
    rw [scan_append]
    cases t with
    | D =>
      change scan k (step k (pending n) .zero) _ = .ready ↔ Grouped k (n+1) ts
      rw [step_pending_zero]
      exact ih _
    | C =>
      change scan k (step k (pending n) .zero) _ = .ready ↔ Grouped k (n+1) ts
      rw [step_pending_zero]
      exact ih _
    | B =>
      rw [bottom, scan_az k n hk]
      by_cases h : n=k <;> simp [h, Grouped, ← ih 0, pending]
    | A =>
      rw [bottom, scan_prod k n hk u]
      by_cases h : n=k <;> simp [h, Grouped, ← ih 0, pending]

/-- Every ordinary equality obeys the group structure, without imposing it
on the definition of a match. -/
theorem grouping_of_equality {k : Nat} (hk : k > 0) {u : List Tag}
    {ts : List Tile} (h : rowsEqual k u ts) : Grouped k 0 ts := by
  apply (scan_bottom_iff k hk u 0 ts).mp
  change scan k .ready (ts.flatMap (bottom k u)) = .ready
  unfold rowsEqual at h
  rw [← h]
  exact scan_top k hk ts

#print axioms tilePair_injective
#print axioms grouping_of_equality

end PCP4
