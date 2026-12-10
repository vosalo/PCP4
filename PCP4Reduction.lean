import PCP4Continuation

namespace PCP4

def startupResidual (k : Nat) (u : List Tag) : List Tag :=
  (Tag.b :: u).drop (k+1)

theorem startup_residual_ok {k q : Nat} {u : List Tag}
    (hu : u.length = k*q) (hq : 2 ≤ q) :
    residualOK k (startupResidual k u) := by
  refine ⟨q-1, by omega, ?_⟩
  simp only [startupResidual, List.length_drop, List.length_cons, hu]
  rw [Nat.mul_sub_left_distrib, Nat.mul_one]
  omega

theorem startup_interpretation {k : Nat} {u : List Tag}
    (hk : k > 0) (hs : residualOK k (startupResidual k u)) :
    interpreting k (startupResidual k u) = (u ++ [Tag.b]).drop (2*k) := by
  obtain ⟨m, hm, hlen⟩ := hs
  have hslen : k ≤ (startupResidual k u).length := by
    rw [hlen]
    have hp : k * 1 ≤ k * m := Nat.mul_le_mul_left k (by omega)
    simpa only [Nat.mul_one] using hp
  have hdrop : startupResidual k u = u.drop k := rfl
  have hu : 2*k ≤ u.length := by
    rw [hdrop, List.length_drop] at hslen
    omega
  unfold interpreting
  rw [hdrop, List.drop_drop, List.drop_append_of_le_length hu, Nat.two_mul]

/-- The guarded tag-to-PCP reduction, both directions, for ordinary PCP
with exactly four distinct nonempty pairs. No cyclic compiler is assumed
or asserted by this theorem. The parameter k is d-1 in the paper. -/
theorem match_iff_guarded_tag_reaches {k q : Nat} {u : List Tag}
    (hk : 0 < k) (hq : 2 ≤ q) (hu : u.length = k*q)
    (start : (Tag.b :: u)[k]? = some Tag.c) (guard : LateGuard k u) :
    Match k u ↔ Reaches k u ((u ++ [Tag.b]).drop (2*k)) := by
  let Q : List Tag := .b :: u
  let S := startupResidual k u
  have hs : residualOK k S := startup_residual_ok hu hq
  have hi := startup_interpretation hk hs
  have hlong : k+1 ≤ Q.length := by
    have hm : k*1 ≤ k*q := Nat.mul_le_mul_left k (by omega)
    simp only [Nat.mul_one] at hm
    simp only [Q, List.length_cons, hu]
    omega
  rw [← hi, match_iff_rawGroups hk u]
  constructor
  · intro ⟨gs, hn, he⟩
    cases gs with
    | nil => exact (hn rfl).elim
    | cons g rest =>
      have gc : g.head = .c := first_head_c hk hu guard g rest he
      change g.rawTop ++ rawTop rest = g.rawBottom u ++ rawBottom u rest at he
      have hb : g.rawBottom u = Q := by simp [Group.rawBottom, gc, Q]
      rw [hb] at he
      have hpre : g.rawTop = Q.take (k+1) := by
        have hh := congrArg (List.take (k+1)) he
        have hl := rawTop_group_length g
        rw [List.take_append_of_le_length hlong, ← hl, List.take_left, hl] at hh
        exact hh
      have hQ : g.rawTop ++ S = Q := by
        rw [hpre]
        exact List.take_append_drop (k+1) Q
      have hr : rawTop rest = S ++ rawBottom u rest := by
        rw [← hQ, List.append_assoc] at he
        exact List.append_cancel_left he
      exact continuation_to_reaches hk hu S hs rest hr
  · intro hr
    obtain ⟨rest, he⟩ := reaches_to_continuation hk hu hr S hs rfl
    let g : Group k := ⟨Q.take k, by simp only [List.length_take]; omega, .c⟩
    have hpre : g.rawTop = Q.take (k+1) := by
      rw [List.take_add_one, show Q[k]? = some Tag.c from start]
      rfl
    have hQ : g.rawTop ++ S = Q := by
      rw [hpre]
      exact List.take_append_drop (k+1) Q
    refine ⟨g::rest, List.cons_ne_nil _ _, ?_⟩
    change g.rawTop ++ rawTop rest = Q ++ rawBottom u rest
    rw [he, ← List.append_assoc, hQ]

def binaryCode : Letter → List Bool
  | .zero => [false,false]
  | .a => [false,true]
  | .z => [true,false]

def binaryEncode (w : Word) : List Bool :=
  w.flatMap binaryCode

theorem binaryEncode_injective :
    ∀ x y : Word, binaryEncode x = binaryEncode y → x = y := by
  intro x
  induction x with
  | nil =>
    intro y h
    cases y with
    | nil => rfl
    | cons x y => cases x <;> simp [binaryEncode, binaryCode] at h
  | cons x xs ih =>
    intro y h
    cases y with
    | nil => cases x <;> simp [binaryEncode, binaryCode] at h
    | cons y ys =>
      change binaryCode x ++ binaryEncode xs = binaryCode y ++ binaryEncode ys at h
      cases x <;> cases y <;> simp [binaryCode] at h
      · exact congrArg (List.cons Letter.zero) (ih _ h)
      · exact congrArg (List.cons Letter.a) (ih _ h)
      · exact congrArg (List.cons Letter.z) (ih _ h)

def binaryPair (k : Nat) (u : List Tag) (t : Tile) : List Bool × List Bool :=
  (binaryEncode (top k t), binaryEncode (bottom k u t))

def binaryTiles (k : Nat) (u : List Tag) : List (List Bool × List Bool) :=
  [Tile.D, .C, .B, .A].map (binaryPair k u)

theorem binaryTiles_length (k : Nat) (u : List Tag) :
    (binaryTiles k u).length = 4 := rfl

theorem binaryPair_eq_iff (k : Nat) (u : List Tag) (l r : Tile) :
    binaryPair k u l = binaryPair k u r ↔ l = r := by
  constructor
  · intro h
    apply tilePair_injective k u l r
    exact Prod.ext (binaryEncode_injective _ _ (congrArg Prod.fst h))
      (binaryEncode_injective _ _ (congrArg Prod.snd h))
  · rintro rfl
    rfl

theorem binaryTiles_distinct (k : Nat) (u : List Tag) :
    (binaryTiles k u).Nodup := by
  simp [binaryTiles, List.nodup_cons, binaryPair_eq_iff]

theorem binaryEncoded_nonempty {w : Word} (h : w ≠ []) : binaryEncode w ≠ [] := by
  intro e
  apply h
  exact binaryEncode_injective w [] e

theorem binaryTiles_nonempty (k : Nat) (u : List Tag) (p : List Bool × List Bool)
    (hp : p ∈ binaryTiles k u) : p.1 ≠ [] ∧ p.2 ≠ [] := by
  obtain ⟨t, _, rfl⟩ := List.mem_map.mp hp
  exact ⟨binaryEncoded_nonempty (top_nonempty k t),
    binaryEncoded_nonempty (bottom_nonempty k u t)⟩

theorem binaryEncode_flatMap {α : Type} (f : α → Word) (xs : List α) :
    binaryEncode (xs.flatMap f) = xs.flatMap (fun x => binaryEncode (f x)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change binaryEncode (f x ++ xs.flatMap f) =
      binaryEncode (f x) ++ xs.flatMap (fun x => binaryEncode (f x))
    rw [← ih]
    exact List.flatMap_append

def BinaryMatch (k : Nat) (u : List Tag) : Prop :=
  ∃ ts : List Tile, ts ≠ [] ∧
    ts.flatMap (fun t => binaryEncode (top k t)) =
      ts.flatMap (fun t => binaryEncode (bottom k u t))

theorem binaryMatch_iff_match (k : Nat) (u : List Tag) :
    BinaryMatch k u ↔ Match k u := by
  constructor
  · intro ⟨ts, hn, he⟩
    rw [← binaryEncode_flatMap, ← binaryEncode_flatMap] at he
    exact ⟨ts, hn, binaryEncode_injective _ _ he⟩
  · intro ⟨ts, hn, he⟩
    refine ⟨ts, hn, ?_⟩
    rw [← binaryEncode_flatMap, ← binaryEncode_flatMap]
    exact congrArg binaryEncode he

theorem binaryMatch_iff_guarded_tag_reaches {k q : Nat} {u : List Tag}
    (hk : 0 < k) (hq : 2 ≤ q) (hu : u.length = k*q)
    (start : (Tag.b :: u)[k]? = some Tag.c) (guard : LateGuard k u) :
    BinaryMatch k u ↔ Reaches k u ((u ++ [Tag.b]).drop (2*k)) :=
  (binaryMatch_iff_match k u).trans (match_iff_guarded_tag_reaches hk hq hu start guard)

/-- Ordinary PCP over a list of pairs. Choices may be repeated and their
    order is unrestricted. -/
def OrdinaryMatch {α : Type} (pairs : List (List α × List α)) : Prop :=
  ∃ ps : List (List α × List α), ps ≠ [] ∧ (∀ p ∈ ps, p ∈ pairs) ∧
    ps.flatMap Prod.fst = ps.flatMap Prod.snd

theorem liftBinaryPairs (k : Nat) (u : List Tag) (ps : List (List Bool × List Bool))
    (h : ∀ p ∈ ps, p ∈ binaryTiles k u) :
    ∃ ts : List Tile, ts.map (binaryPair k u) = ps := by
  induction ps with
  | nil => exact ⟨[], rfl⟩
  | cons p ps ih =>
    obtain ⟨ts, ht⟩ := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp (h p (List.mem_cons_self))
    exact ⟨t::ts, by simp only [List.map_cons, ht]⟩

theorem binaryTiles_match_iff (k : Nat) (u : List Tag) :
    OrdinaryMatch (binaryTiles k u) ↔ BinaryMatch k u := by
  constructor
  · intro ⟨ps, hn, hm, he⟩
    obtain ⟨ts, rfl⟩ := liftBinaryPairs k u ps hm
    refine ⟨ts, fun h => hn (by rw [h]; rfl), ?_⟩
    simpa only [List.flatMap_map, Function.comp_def, binaryPair] using he
  · intro ⟨ts, hn, he⟩
    refine ⟨ts.map (binaryPair k u), fun h => hn (List.map_eq_nil_iff.mp h), ?_, ?_⟩
    · intro p hp
      obtain ⟨t, _, rfl⟩ := List.mem_map.mp hp
      apply List.mem_map.mpr
      exact ⟨t, by cases t <;> simp, rfl⟩
    · simpa only [List.flatMap_map, Function.comp_def, binaryPair] using he

/-- End point of this checkpoint. The output is an ordinary binary list of
    exactly four distinct nonempty pairs. The premise is a *guarded tag
    instance*, not yet a compiled Turing machine. -/
theorem ordinary_binary_four_pairs_iff_guarded_tag {k q : Nat} {u : List Tag}
    (hk : 0 < k) (hq : 2 ≤ q) (hu : u.length = k*q)
    (start : (Tag.b :: u)[k]? = some Tag.c) (guard : LateGuard k u) :
    OrdinaryMatch (binaryTiles k u) ↔ Reaches k u ((u ++ [Tag.b]).drop (2*k)) :=
  (binaryTiles_match_iff k u).trans (binaryMatch_iff_guarded_tag_reaches hk hq hu start guard)

#print axioms match_iff_guarded_tag_reaches
#print axioms binaryMatch_iff_guarded_tag_reaches
#print axioms ordinary_binary_four_pairs_iff_guarded_tag

end PCP4
