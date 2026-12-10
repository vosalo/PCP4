import PCP4Tokens

namespace PCP4

def guardedD (p : Nat) : Nat := 24*p
def guardedK (p : Nat) : Nat := guardedD p - 1

/-- An ordinary column is identifiable by its remainder modulo 24. -/
def slot (j : Nat) : Option Block :=
  match j % 24 with
  | 20 => some (.bit false, false)
  | 18 => some (.bit false, true)
  | 16 => some (.bit true, false)
  | 14 => some (.bit true, true)
  | 12 => some (.pad1, false)
  | 10 => some (.pad1, true)
  | 8 => some (.pad2, false)
  | 6 => some (.pad2, true)
  | _ => none

def slotPC (p j : Nat) : Nat := p - 1 - j/24

theorem guardedD_ge {p : Nat} (hp : 2 ≤ p) : 48 ≤ guardedD p := by
  unfold guardedD
  omega

theorem guardedK_add_one {p : Nat} (hp : 2 ≤ p) : guardedK p + 1 = guardedD p := by
  have := guardedD_ge hp
  unfold guardedK
  omega

theorem guardedK_pos {p : Nat} (hp : 2 ≤ p) : 0 < guardedK p := by
  have := guardedD_ge hp
  unfold guardedK
  omega

theorem bootstrap_slot_none (p : Nat) : slot (guardedD p - 2) = none := by
  cases p with
  | zero => rfl
  | succ p =>
    have hh : (guardedD (p+1)-2)%24=22 := by unfold guardedD; omega
    rw [slot, hh]
    rfl

theorem odd_slot_none {j : Nat} (h : j%2 = 1) : slot j = none := by
  unfold slot
  split <;> first | rfl | omega

theorem slot_pc_lt {p j : Nat} (hp : 2 ≤ p) :
    slotPC p j < p := by
  unfold slotPC
  omega

/-- The non-bootstrap even tracks. The track is expressed by the
unwrapped nonnegative subtraction z_i - (a-d). -/
theorem slot_correct {p i : Nat} (hi : i < p) (b : Block) (hb : b.1 ≠ .halt) :
    let j := guardedD p - 2 - 24*i - (leading (guardedD p) b - guardedD p)
    slot j = some b ∧ slotPC p j = i ∧ j ≠ guardedD p - 2 ∧ j < guardedD p := by
  obtain ⟨t,v⟩ := b
  have hp : 0 < p := by omega
  cases t with
  | bit x =>
    cases x <;> cases v <;>
      dsimp [guardedD, leading, leadBias, slotPC] <;>
      (refine ⟨?_, by omega, by omega, by omega⟩
       unfold slot
       first
       | rw [show (24*p-2-24*i-(24*p+2-24*p))%24=20 by omega]
       | rw [show (24*p-2-24*i-(24*p+4-24*p))%24=18 by omega]
       | rw [show (24*p-2-24*i-(24*p+6-24*p))%24=16 by omega]
       | rw [show (24*p-2-24*i-(24*p+8-24*p))%24=14 by omega]) <;> rfl
  | pad1 =>
    cases v <;>
      dsimp [guardedD, leading, leadBias, slotPC] <;>
      (refine ⟨?_, by omega, by omega, by omega⟩
       unfold slot
       first
       | rw [show (24*p-2-24*i-(24*p+10-24*p))%24=12 by omega]
       | rw [show (24*p-2-24*i-(24*p+12-24*p))%24=10 by omega]) <;> rfl
  | pad2 =>
    cases v <;>
      dsimp [guardedD, leading, leadBias, slotPC] <;>
      (refine ⟨?_, by omega, by omega, by omega⟩
       unfold slot
       first
       | rw [show (24*p-2-24*i-(24*p+14-24*p))%24=8 by omega]
       | rw [show (24*p-2-24*i-(24*p+16-24*p))%24=6 by omega]) <;> rfl
  | halt => exact (hb rfl).elim

def semanticBudget (p : Nat) (apps : Nat → List Bool) (seed : List Bool) : Nat :=
  seed.length + 1 + ((List.range p).map (fun i => (apps i).length)).sum

def paddingFactor (d budget : Nat) : Nat :=
  2*d + 3 + (4*d+1)*budget + 2*(3*d+1) + (3*d)*(4*d+1)

def guardedRows (p : Nat) (apps : Nat → List Bool) (seed : List Bool) : Nat :=
  1 + guardedK p * paddingFactor (guardedD p) (semanticBudget p apps seed)

theorem guardedRows_bound {p : Nat} (hp : 2 ≤ p) (apps : Nat → List Bool) (seed : List Bool) :
    paddingFactor (guardedD p) (semanticBudget p apps seed) ≤ guardedRows p apps seed - 1 := by
  have mul := Nat.le_mul_of_pos_left
    (paddingFactor (guardedD p) (semanticBudget p apps seed)) (guardedK_pos hp)
  simpa only [guardedRows, Nat.add_sub_cancel_left] using mul

theorem semanticBudget_seed (p : Nat) (apps : Nat → List Bool) (seed : List Bool) :
    seed.length ≤ semanticBudget p apps seed := by
  unfold semanticBudget
  omega

theorem semanticBudget_one (p : Nat) (apps : Nat → List Bool) (seed : List Bool) :
    1 ≤ semanticBudget p apps seed := by
  unfold semanticBudget
  omega

theorem nat_le_sum_of_mem {xs : List Nat} {n : Nat} (h : n ∈ xs) :
    n ≤ xs.sum := by
  induction xs with
  | nil => simp at h
  | cons a xs ih =>
    simp only [List.mem_cons] at h
    rw [List.sum_cons]
    rcases h with rfl | h
    · omega
    · have := ih h
      omega

theorem semanticBudget_apps {p i : Nat} (hi : i < p) (apps : Nat → List Bool)
    (seed : List Bool) : (apps i).length ≤ semanticBudget p apps seed := by
  have hh : (apps i).length ∈ (List.range p).map (fun j => (apps j).length) :=
    List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩
  have hh := nat_le_sum_of_mem hh
  unfold semanticBudget
  omega

def wanted (h : Nat) (apps : Nat → List Bool) (i : Nat) (t : Kind) : List Kind :=
  match t with
  | .bit true => if i=h then [.halt] else (apps i).map Kind.bit
  | _ => []

theorem wanted_budget {p h i : Nat} (hi : i<p) (apps : Nat → List Bool) (seed : List Bool) (t : Kind) :
    (wanted h apps i t).length ≤ semanticBudget p apps seed := by
  cases t with
  | bit x =>
    cases x with
    | false => simp [wanted]
    | true =>
      by_cases hh : i=h
      · simpa [wanted, hh] using semanticBudget_one p apps seed
      · simpa [wanted, hh] using semanticBudget_apps hi apps seed
  | pad1 | pad2 | halt => simp [wanted]

theorem guarded_length_arithmetic {p : Nat} (hp : 2 ≤ p) (apps : Nat → List Bool) (seed : List Bool) :
    let f := paddingFactor (guardedD p) (semanticBudget p apps seed)
    guardedD p * guardedRows p apps seed - 1 = guardedK p * (1 + guardedD p*f) := by
  dsimp only [guardedRows]
  rw [Nat.mul_add, Nat.mul_one, Nat.mul_left_comm, Nat.mul_add, Nat.mul_one]
  have hd := guardedD_ge hp
  unfold guardedK
  omega

end PCP4
