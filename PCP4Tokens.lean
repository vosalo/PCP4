import PCP4Reduction

namespace PCP4

inductive Kind where
  | bit (x : Bool)
  | pad1
  | pad2
  | halt
  deriving DecidableEq, Repr

abbrev Block := Kind × Bool

def outerLength (d : Nat) : Kind → Nat
  | .bit _ => 3*d+24
  | .pad1 => 3*d
  | .pad2 => 4*d
  | .halt => 3*d+1

def leadBias : Kind → Nat
  | .bit false => 2
  | .bit true => 6
  | .pad1 => 10
  | .pad2 => 14
  | .halt => 1

def leading (d : Nat) (b : Block) : Nat :=
  d + leadBias b.1 + (if b.2 then 2 else 0)

def trailing (d : Nat) (b : Block) : Nat :=
  outerLength d b.1 - leading d b

def tokenLength (d : Nat) (t : Kind) : Nat := outerLength d t + 1

def token (d : Nat) (b : Block) : List Tag :=
  List.replicate (leading d b) .b ++ [.c] ++ List.replicate (trailing d b) .b

def tokenWord (d : Nat) (bs : List Block) : List Tag := bs.flatMap (token d)

def physical (d : Nat) (pword : List Tag) (b : Block) : List Tag :=
  List.replicate (leading d b) .b ++ pword ++ List.replicate (trailing d b) .b

def physicalWord (d : Nat) (pword : List Tag) (bs : List Block) : List Tag :=
  bs.flatMap (physical d pword)

def emit (pword : List Tag) : Tag → List Tag
  | .b => [.b]
  | .c => pword

def emitWord (pword : List Tag) (s : List Tag) : List Tag := s.flatMap (emit pword)

theorem leading_ge (d : Nat) (b : Block) : d ≤ leading d b := by
  unfold leading
  omega

theorem leading_add_two (d : Nat) (t : Kind) :
    leading d (t,true) = leading d (t,false) + 2 := by
  simp [leading]

theorem leading_le (d : Nat) (hd : d ≥ 48) (b : Block) :
    leading d b ≤ outerLength d b.1 := by
  obtain ⟨t,v⟩ := b
  cases t with
  | bit x => cases x <;> cases v <;> simp [leading, leadBias, outerLength] <;> omega
  | pad1 | pad2 | halt => cases v <;> simp [leading, leadBias, outerLength] <;> omega

theorem trailing_ge (d : Nat) (hd : d ≥ 48) (b : Block) : d ≤ trailing d b := by
  obtain ⟨t,v⟩ := b
  cases t with
  | bit x => cases x <;> cases v <;> simp [trailing, leading, leadBias, outerLength] <;> omega
  | pad1 | pad2 | halt => cases v <;> simp [trailing, leading, leadBias, outerLength] <;> omega

theorem token_length (d : Nat) (hd : d ≥ 48) (b : Block) :
    (token d b).length = tokenLength d b.1 := by
  have hh := leading_le d hd b
  simp [token, tokenLength, trailing]
  omega

theorem physical_length (d : Nat) (hd : d ≥ 48) (pword : List Tag) (b : Block) :
    (physical d pword b).length = pword.length + outerLength d b.1 := by
  have hh := leading_le d hd b
  simp [physical, trailing]
  omega

theorem emitWord_append (pword x y : List Tag) :
    emitWord pword (x ++ y) = emitWord pword x ++ emitWord pword y := List.flatMap_append

@[simp] theorem emitWord_replicate_b (pword : List Tag) (n : Nat) :
    emitWord pword (List.replicate n Tag.b) = List.replicate n Tag.b := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ]
    change Tag.b :: emitWord pword (List.replicate n Tag.b) = _
    rw [ih]

theorem emitWord_token (d : Nat) (pword : List Tag) (b : Block) :
    emitWord pword (token d b) = physical d pword b := by
  rw [token, physical, emitWord_append, emitWord_append, emitWord_replicate_b, emitWord_replicate_b]
  simp [emitWord, emit]

theorem emitWord_tokenWord (d : Nat) (pword : List Tag) (bs : List Block) :
    emitWord pword (tokenWord d bs) = physicalWord d pword bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    change emitWord pword (token d b ++ tokenWord d bs) =
      physical d pword b ++ physicalWord d pword bs
    rw [emitWord_append, emitWord_token, ih]

def kindWordLength (d : Nat) (ks : List Kind) : Nat :=
  (ks.map (tokenLength d)).sum

def coin1 (d : Nat) : Nat := 3*d+1

def coin2 (d : Nat) : Nat := 4*d+1

/-- 4d+1 is invertible modulo 3d+1, with inverse 3d-2. -/
theorem inverse_coin (d : Nat) (hd : 1 ≤ d) :
    coin2 d * (coin1 d - 3) = 1 + coin1 d * (coin2 d - 4) := by
  have hh : coin1 d * 4 ≤ coin1 d * coin2 d := by
    exact Nat.mul_le_mul_left _ (by unfold coin2; omega)
  rw [Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib,
    Nat.mul_comm (coin2 d) (coin1 d), Nat.mul_comm (coin2 d) 3, Nat.mul_comm (coin1 d) 4]
  rw [Nat.mul_comm (coin1 d) 4] at hh
  unfold coin1 coin2 at *
  omega

def count2 (d N : Nat) : Nat := (N * (coin1 d - 3)) % coin1 d

def count1 (d N : Nat) : Nat := (N - coin2 d * count2 d N) / coin1 d

theorem count2_lt (d N : Nat) : count2 d N < coin1 d :=
  Nat.mod_lt _ (by unfold coin1; omega)

theorem coin_division (d N : Nat) (hd : 1 ≤ d)
    (hN : (coin1 d - 1) * coin2 d ≤ N) :
    coin1 d * count1 d N + coin2 d * count2 d N = N := by
  have hsmall : coin2 d * count2 d N ≤ N := by
    have hh := Nat.mul_le_mul_left (coin2 d) (Nat.le_sub_one_of_lt (count2_lt d N))
    exact Nat.le_trans hh (by rwa [Nat.mul_comm (coin2 d)])
  have hmod : (coin2 d * count2 d N) % coin1 d = N % coin1 d := by
    unfold count2
    rw [Nat.mul_mod_mod, ← Nat.mul_assoc, Nat.mul_comm (coin2 d) N,
      Nat.mul_assoc, inverse_coin d hd, Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc,
      Nat.mul_comm N (coin1 d), Nat.mul_assoc, Nat.add_mul_mod_self_left]
  have h₁ := Nat.mod_add_div N (coin1 d)
  have h₂ := Nat.mod_add_div (coin2 d * count2 d N) (coin1 d)
  have h₃ : coin1 d * ((coin2 d * count2 d N) / coin1 d) ≤ coin1 d * (N / coin1 d) := by
    omega
  have hsub :
      N - coin2 d * count2 d N =
        coin1 d * (N / coin1 d - (coin2 d * count2 d N) / coin1 d) := by
    rw [Nat.mul_sub_left_distrib]
    omega
  unfold count1
  rw [hsub, Nat.mul_div_cancel_left _ (by unfold coin1; omega)]
  rw [Nat.mul_sub_left_distrib]
  omega

def padLength (d : Nat) (want : List Kind) : Nat := kindWordLength d want + 2 * coin1 d

def layout (d N : Nat) (want : List Kind) : List Kind :=
  [.pad1] ++ want ++ List.replicate (count1 d (N-padLength d want)) .pad1 ++
    List.replicate (count2 d (N-padLength d want)) .pad2 ++ [.pad1]

theorem layout_length (d N : Nat) (want : List Kind) (hd : 1 ≤ d)
    (hN : padLength d want + (coin1 d - 1)*coin2 d ≤ N) :
    kindWordLength d (layout d N want) = N := by
  have hR : (coin1 d - 1)*coin2 d ≤ N-padLength d want := by omega
  have hh := coin_division d (N-padLength d want) hd hR
  unfold layout kindWordLength
  simp only [List.map_append, List.map_cons, List.map_nil, List.map_replicate, List.sum_append,
    List.sum_cons, List.sum_nil, Nat.add_zero, List.sum_replicate_nat]
  change coin1 d + kindWordLength d want + count1 d (N-padLength d want) * coin1 d +
    count2 d (N-padLength d want) * coin2 d + coin1 d = N
  rw [Nat.mul_comm (count1 d (N-padLength d want)), Nat.mul_comm (count2 d (N-padLength d want))]
  unfold padLength at hN hh ⊢
  omega

def choose (d bias : Nat) (t : Kind) : Block :=
  (t, (bias + leading d (t,false)) % (d-1) == 0)

def spell (d bias : Nat) : List Kind → List Block
  | [] => []
  | t::ts => choose d bias t :: spell d (bias + tokenLength d t) ts

def padded (d N bias : Nat) (want : List Kind) : List Block :=
  spell d bias (layout d N want)

@[simp] theorem choose_kind (d bias : Nat) (t : Kind) : (choose d bias t).1 = t := rfl

theorem choose_safe (d bias : Nat) (hd : d ≥ 48) (t : Kind) :
    (bias + leading d (choose d bias t)) % (d-1) ≠ 0 := by
  by_cases h : (bias + leading d (t,false)) % (d-1) = 0
  · have hh : choose d bias t = (t,true) := by simp [choose, h]
    rw [hh, leading_add_two, ← Nat.add_assoc, Nat.add_mod, h, Nat.zero_add,
      Nat.mod_mod, Nat.mod_eq_of_lt (show 2 < d-1 by omega)]
    decide
  · have hh : choose d bias t = (t,false) := by simp [choose, h]
    rwa [hh]

theorem token_c_iff (d i : Nat) (b : Block) :
    (token d b)[i]? = some Tag.c ↔ i = leading d b := by
  have he : token d b =
      List.replicate (leading d b) Tag.b ++ Tag.c :: List.replicate (trailing d b) Tag.b := by
    simp [token, List.append_assoc]
  rw [he, List.getElem?_append]
  simp only [List.length_replicate]
  by_cases hi : i < leading d b
  · rw [ite_eq_left hi, List.getElem?_replicate, ite_eq_left hi]
    simp
    omega
  · rw [ite_eq_right hi]
    by_cases hj : i = leading d b
    · simp [hj]
    · have hpos : i - leading d b = (i - leading d b - 1) + 1 := by omega
      rw [hpos, List.getElem?_cons_succ, List.getElem?_replicate]
      split <;> simp [hj]

@[simp] theorem spell_kind (d bias : Nat) (ks : List Kind) : (spell d bias ks).map Prod.fst = ks := by
  induction ks generalizing bias with
  | nil => rfl
  | cons t ts ih => simp [spell, ih]

theorem spell_length (d bias : Nat) (hd : d ≥ 48) (ks : List Kind) :
    (tokenWord d (spell d bias ks)).length = kindWordLength d ks := by
  induction ks generalizing bias with
  | nil => rfl
  | cons t ts ih =>
    change (token d (choose d bias t) ++ tokenWord d (spell d (bias+tokenLength d t) ts)).length =
      tokenLength d t + kindWordLength d ts
    rw [List.length_append, token_length d hd, choose_kind, ih]

theorem spell_safe (d bias : Nat) (hd : d ≥ 48) (ks : List Kind) :
    ∀ i, (tokenWord d (spell d bias ks))[i]? = some Tag.c →
      (i+bias) % (d-1) ≠ 0 := by
  induction ks generalizing bias with
  | nil => intro i h; simp [spell, tokenWord] at h
  | cons t ts ih =>
    intro i he
    change (token d (choose d bias t) ++ tokenWord d (spell d (bias+tokenLength d t) ts))[i]? = _ at he
    have hl : (token d (choose d bias t)).length = tokenLength d t := token_length d hd _
    by_cases hi : i < tokenLength d t
    · rw [List.getElem?_append_left (by rw [hl]; exact hi)] at he
      have hh := (token_c_iff d i _).1 he
      rw [hh, Nat.add_comm]
      exact choose_safe d bias hd t
    · rw [List.getElem?_append_right (by rw [hl]; omega), hl] at he
      have hh := ih (bias+tokenLength d t) (i-tokenLength d t) he
      have heq : i-tokenLength d t+(bias+tokenLength d t) = i+bias := by omega
      rwa [heq] at hh

@[simp] theorem padded_kind (d N bias : Nat) (want : List Kind) :
    (padded d N bias want).map Prod.fst = layout d N want := spell_kind d bias _

theorem padded_length (d N bias : Nat) (want : List Kind) (hd : d ≥ 48)
    (hN : padLength d want + (coin1 d - 1)*coin2 d ≤ N) :
    (tokenWord d (padded d N bias want)).length = N := by
  unfold padded
  rw [spell_length d bias hd, layout_length d N want (by omega) hN]

theorem padded_safe (d N bias : Nat) (hd : d ≥ 48) (want : List Kind) :
    ∀ i, (tokenWord d (padded d N bias want))[i]? = some Tag.c →
      (i+bias) % (d-1) ≠ 0 := spell_safe d bias hd _

theorem tokenWord_prefix_b (d : Nat) (bs : List Block) (hne : bs ≠ []) :
    ∃ ys, tokenWord d bs = List.replicate d Tag.b ++ ys := by
  cases bs with
  | nil => contradiction
  | cons b bs =>
    refine ⟨List.replicate (leading d b-d) Tag.b ++ [Tag.c] ++
      List.replicate (trailing d b) Tag.b ++ tokenWord d bs, ?_⟩
    change token d b ++ tokenWord d bs = _
    rw [token]
    simp only [← List.append_assoc, List.replicate_append_replicate]
    have hh : d + (leading d b-d) = leading d b := by have := leading_ge d b; omega
    rw [hh]

theorem tokenWord_suffix_b (d : Nat) (hd : d ≥ 48) (bs : List Block) (hne : bs ≠ []) :
    ∃ ys, tokenWord d bs = ys ++ List.replicate d Tag.b := by
  induction bs with
  | nil => contradiction
  | cons b bs ih =>
    change ∃ ys, token d b ++ tokenWord d bs = _
    by_cases h : bs = []
    · subst bs
      refine ⟨List.replicate (leading d b) Tag.b ++ [Tag.c] ++
        List.replicate (trailing d b-d) Tag.b, ?_⟩
      change token d b ++ [] = _
      rw [List.append_nil, token, List.append_assoc (List.replicate (leading d b) Tag.b ++ [Tag.c]),
        List.replicate_append_replicate]
      have hh : trailing d b-d+d = trailing d b := by have := trailing_ge d hd b; omega
      rw [hh]
    · obtain ⟨ys,hy⟩ := ih h
      exact ⟨token d b ++ ys, by rw [hy, List.append_assoc]⟩

theorem padded_ne (d N bias : Nat) (want : List Kind) :
    padded d N bias want ≠ [] := by
  intro h
  have hh := padded_kind d N bias want
  rw [h] at hh
  simp [layout] at hh

theorem padded_prefix_b (d N bias : Nat) (want : List Kind) :
    ∃ ys, tokenWord d (padded d N bias want) = List.replicate d Tag.b ++ ys :=
  tokenWord_prefix_b d _ (padded_ne d N bias want)

theorem padded_suffix_b (d N bias : Nat) (hd : d ≥ 48) (want : List Kind) :
    ∃ ys, tokenWord d (padded d N bias want) = ys ++ List.replicate d Tag.b :=
  tokenWord_suffix_b d hd _ (padded_ne d N bias want)

theorem padded_project {α : Type _} (d N bias : Nat) (want : List Kind)
    (pick : Kind → Option α) (h1 : pick .pad1 = none) (h2 : pick .pad2 = none) :
    (padded d N bias want).filterMap (fun b => pick b.1) = want.filterMap pick := by
  change (padded d N bias want).filterMap (pick ∘ Prod.fst) = _
  rw [← List.filterMap_map, padded_kind]
  simp [layout, h1, h2]

theorem padded_plain (d N bias : Nat) (want : List Kind)
    (plain : ∀ t ∈ want, t ≠ Kind.halt) :
    ∀ b ∈ padded d N bias want, b.1 ≠ Kind.halt := by
  intro b hb e
  have hh : b.1 ∈ (padded d N bias want).map Prod.fst := List.mem_map.mpr ⟨b,hb,rfl⟩
  rw [padded_kind, e] at hh
  simp [layout, List.mem_replicate] at hh
  exact plain .halt hh rfl

def IsPad (b : Block) : Prop := b.1 = .pad1 ∨ b.1 = .pad2

theorem spell_pads (d bias : Nat) (ks : List Kind)
    (h : ∀ t ∈ ks, t = Kind.pad1 ∨ t = Kind.pad2) :
    ∀ b ∈ spell d bias ks, IsPad b := by
  intro b hb
  have hh : b.1 ∈ (spell d bias ks).map Prod.fst := List.mem_map.mpr ⟨b,hb,rfl⟩
  rw [spell_kind] at hh
  exact h _ hh

theorem padded_halt_split (d N bias : Nat) :
    ∃ (pre : List Block) (v : Bool) (post : List Block),
      padded d N bias [.halt] = pre ++ (.halt,v) :: post ∧
        (∀ b ∈ pre, IsPad b) ∧ (∀ b ∈ post, IsPad b) := by
  let want : List Kind := [.halt]
  let R := N-padLength d want
  let ks := List.replicate (count1 d R) Kind.pad1 ++
    List.replicate (count2 d R) Kind.pad2 ++ [Kind.pad1]
  let bias' := bias+tokenLength d .pad1
  let first := choose d bias .pad1
  let middle := choose d bias' .halt
  let last := spell d (bias'+tokenLength d .halt) ks
  refine ⟨[first], middle.2, last, ?_, ?_, ?_⟩
  · rfl
  · intro b hb
    have e : b = first := List.mem_singleton.mp hb
    subst b
    exact Or.inl rfl
  · apply spell_pads
    intro t ht
    simp [ks, List.mem_replicate] at ht
    cases ht with
    | inl h => exact Or.inl h.2
    | inr h =>
      cases h with
      | inl h => exact Or.inr h.2
      | inr h => exact Or.inl h

/-- Prefix and suffix padding may be stripped to obtain the programmed track. -/
theorem padded_middle_factor (d N bias l s r : Nat) (want : List Kind)
    (hd : d ≥ 48) (hl : l ≤ d) (hr : r ≤ d)
    (hlen : (tokenWord d (padded d N bias want)).length = l+s+r) :
    let w := tokenWord d (padded d N bias want)
    w = List.replicate l Tag.b ++ (w.drop l).take s ++ List.replicate r Tag.b ∧
      ((w.drop l).take s).length = s := by
  let w := tokenWord d (padded d N bias want)
  change w = List.replicate l Tag.b ++ (w.drop l).take s ++ List.replicate r Tag.b ∧
      ((w.drop l).take s).length = s
  obtain ⟨left,hleft⟩ := padded_prefix_b d N bias want
  change w.length = l+s+r at hlen
  obtain ⟨right,hright⟩ := padded_suffix_b d N bias hd want
  have htake : w.take l = List.replicate l Tag.b := by
    change w = _ at hleft
    rw [hleft, List.take_append_of_le_length (by simp [hl]), List.take_replicate, Nat.min_eq_left hl]
  have hdrop : w.drop (l+s) = List.replicate r Tag.b := by
    change w = _ at hright
    rw [hright] at hlen
    simp only [List.length_append, List.length_replicate] at hlen
    rw [hright]
    let rem := List.replicate (d-r) Tag.b
    have hrep : List.replicate d Tag.b = rem ++ List.replicate r Tag.b := by
      unfold rem
      rw [List.replicate_append_replicate, Nat.sub_add_cancel hr]
    rw [hrep, ← List.append_assoc]
    exact List.drop_left' (by simp [rem]; omega)
  constructor
  · calc
      w = w.take l ++ w.drop l := (List.take_append_drop l w).symm
      _ = w.take l ++ ((w.drop l).take s ++ (w.drop l).drop s) :=
        congrArg (fun z => w.take l ++ z) (List.take_append_drop s (w.drop l)).symm
      _ = _ := by rw [htake, List.drop_drop, hdrop, List.append_assoc]
  · simp only [List.length_take, List.length_drop, hlen]
    omega

theorem spell_mapIdx (d bias : Nat) (ks : List Kind) :
    spell d bias ks =
      ks.mapIdx (fun i t => choose d (bias + kindWordLength d (ks.take i)) t) := by
  induction ks generalizing bias with
  | nil => rfl
  | cons t ts ih =>
    rw [spell, List.mapIdx_cons, ih]
    simp only [List.take_zero, kindWordLength, List.map_nil, List.sum_nil, Nat.add_zero,
      List.take_succ_cons, List.map_cons, List.sum_cons, Nat.add_assoc]

/-- Independently index each choice. This avoids mutable state in the
primitive-recursiveness proof. -/
theorem spell_range (d bias : Nat) (ks : List Kind) :
    spell d bias ks =
      (List.range ks.length).map (fun i =>
        choose d (bias + kindWordLength d (ks.take i)) (ks[i]?.getD .pad1)) := by
  rw [spell_mapIdx]
  apply List.ext_getElem?
  intro i
  rw [List.getElem?_mapIdx, List.getElem?_map]
  by_cases h : i < ks.length
  · rw [List.getElem?_range h, Option.map_some, List.getElem?_eq_getElem h]
    rfl
  · have hh : ks.length ≤ i := by omega
    rw [List.getElem?_eq_none hh, List.getElem?_eq_none (by simpa using hh)]
    rfl

end PCP4
