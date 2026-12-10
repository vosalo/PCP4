import PCP4Grouping

namespace PCP4

def deletion : Tag → Tile
  | .b => .D
  | .c => .C

def production : Tag → Tile
  | .b => .B
  | .c => .A

structure Group (k : Nat) where
  before : List Tag
  before_length : before.length = k
  head : Tag

def Group.tiles {k : Nat} (g : Group k) : List Tile :=
  g.before.map deletion ++ [production g.head]

def Group.rawTop {k : Nat} (g : Group k) : List Tag :=
  g.before ++ [g.head]

def Group.rawBottom {k : Nat} (u : List Tag) (g : Group k) : List Tag :=
  match g.head with
  | .b => [Tag.b]
  | .c => .b :: u

theorem grouped_decompose {k : Nat} (pre : List Tag) (ts : List Tile)
    (h : Grouped k pre.length ts) :
    ∃ gs : List (Group k), pre.map deletion ++ ts = gs.flatMap Group.tiles := by
  induction ts generalizing pre with
  | nil =>
    have hz : pre.length = 0 := h
    have he : pre = [] := List.length_eq_zero_iff.mp hz
    subst pre
    exact ⟨[], rfl⟩
  | cons t ts ih =>
    cases t with
    | D =>
      have h' : Grouped k (pre ++ [Tag.b]).length ts := by
        simpa [Grouped] using h
      obtain ⟨gs, hg⟩ := ih (pre ++ [Tag.b]) h'
      exact ⟨gs, by simpa [deletion, List.append_assoc] using hg⟩
    | C =>
      have h' : Grouped k (pre ++ [Tag.c]).length ts := by
        simpa [Grouped] using h
      obtain ⟨gs, hg⟩ := ih (pre ++ [Tag.c]) h'
      exact ⟨gs, by simpa [deletion, List.append_assoc] using hg⟩
    | B =>
      have hh : pre.length = k ∧ Grouped k 0 ts := h
      obtain ⟨gs, hg⟩ := ih [] hh.2
      have ht : ts = gs.flatMap Group.tiles := hg
      exact ⟨⟨pre, hh.1, .b⟩ :: gs, by simp [Group.tiles, production, ht, List.append_assoc]⟩
    | A =>
      have hh : pre.length = k ∧ Grouped k 0 ts := h
      obtain ⟨gs, hg⟩ := ih [] hh.2
      have ht : ts = gs.flatMap Group.tiles := hg
      exact ⟨⟨pre, hh.1, .c⟩ :: gs, by simp [Group.tiles, production, ht, List.append_assoc]⟩

theorem encode_append (k : Nat) (s t : List Tag) :
    encode k (s ++ t) = encode k s ++ encode k t := by
  simp [encode]

theorem encode_cons (k : Nat) (x : Tag) (w : List Tag) :
    encode k (x :: w) = code k x ++ encode k w := rfl

theorem encode_nil_iff (k : Nat) (w : List Tag) :
    encode k w = [] ↔ w = [] := by
  cases w with
  | nil => simp [encode]
  | cons x w =>
    cases x <;> simp [encode_cons, code]

theorem encode_injective {k : Nat} (hk : k > 0) :
    ∀ s t : List Tag, encode k s = encode k t → s = t := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  intro s
  induction s with
  | nil =>
    intro t ht
    exact ((encode_nil_iff _ t).mp ht.symm).symm
  | cons x s ih =>
    intro t ht
    cases t with
    | nil => exact False.elim (List.cons_ne_nil x s ((encode_nil_iff _ _).mp ht))
    | cons y t =>
      cases x <;> cases y <;>
        simp [encode_cons, code, List.replicate_succ] at ht
      · exact congrArg (List.cons Tag.b) (ih _ ht)
      · exact congrArg (List.cons Tag.c) (ih _ ht)

theorem top_deletions (k : Nat) (xs : List Tag) :
    (xs.map deletion).flatMap (top k) = encode k xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change top k (deletion x) ++ (xs.map deletion).flatMap (top k) = code k x ++ encode k xs
    rw [ih]
    cases x <;> rfl

theorem bottom_deletions (k : Nat) (u : List Tag) (xs : List Tag) :
    (xs.map deletion).flatMap (bottom k u) = List.replicate xs.length .zero := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change bottom k u (deletion x) ++ (xs.map deletion).flatMap (bottom k u) = _
    rw [ih]
    cases x <;> rfl

theorem top_group {k : Nat} (g : Group k) :
    (g.tiles).flatMap (top k) = encode k g.rawTop := by
  simp only [Group.tiles, Group.rawTop, List.flatMap_append, top_deletions, encode_append]
  cases g.head <;> simp [production, top, encode, List.flatMap]

theorem bottom_group {k : Nat} (u : List Tag) (g : Group k) :
    (g.tiles).flatMap (bottom k u) = encode k (g.rawBottom u) := by
  simp only [Group.tiles, List.flatMap_append, bottom_deletions, g.before_length]
  cases hg : g.head <;> simp [hg, production, bottom, Group.rawBottom, code, encode, List.append_assoc]

theorem top_groups {k : Nat} (gs : List (Group k)) :
    (gs.flatMap Group.tiles).flatMap (top k) = encode k (gs.flatMap Group.rawTop) := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    change (g.tiles ++ gs.flatMap Group.tiles).flatMap (top k) =
      encode k (g.rawTop ++ gs.flatMap Group.rawTop)
    rw [List.flatMap_append, top_group, ih, encode_append]

theorem bottom_groups {k : Nat} (u : List Tag) (gs : List (Group k)) :
    (gs.flatMap Group.tiles).flatMap (bottom k u) = encode k (gs.flatMap (Group.rawBottom u)) := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    change (g.tiles ++ gs.flatMap Group.tiles).flatMap (bottom k u) =
      encode k (g.rawBottom u ++ gs.flatMap (Group.rawBottom u))
    rw [List.flatMap_append, bottom_group, ih, encode_append]

/-- Ordinary matches are equivalent to nonempty equations between raw groups.
The groups are a consequence, not a premise, of an ordinary match. -/
theorem match_iff_rawGroups {k : Nat} (hk : k > 0) (u : List Tag) :
    Match k u ↔ ∃ gs : List (Group k), gs ≠ [] ∧
      gs.flatMap Group.rawTop = gs.flatMap (Group.rawBottom u) := by
  constructor
  · intro ⟨ts, hn, he⟩
    obtain ⟨gs, hg⟩ := grouped_decompose [] ts (grouping_of_equality hk he)
    change ts = gs.flatMap Group.tiles at hg
    subst ts
    have hg' : gs ≠ [] := by
      intro h
      subst gs
      exact hn rfl
    unfold rowsEqual at he
    rw [top_groups, bottom_groups] at he
    exact ⟨gs, hg', encode_injective hk _ _ he⟩
  · intro ⟨gs, hn, he⟩
    refine ⟨gs.flatMap Group.tiles, ?_, ?_⟩
    · cases gs with
      | nil => exact (hn rfl).elim
      | cons g gs => simp [Group.tiles, List.flatMap_cons]
    · unfold rowsEqual
      rw [top_groups, bottom_groups, he]

#print axioms match_iff_rawGroups

end PCP4
