import PCP4Groups

namespace PCP4

def rawTop {k : Nat} (gs : List (Group k)) : List Tag :=
  gs.flatMap Group.rawTop

def rawBottom {k : Nat} (u : List Tag) (gs : List (Group k)) : List Tag :=
  gs.flatMap (Group.rawBottom u)

/-- The guard on Q = b :: u at positions past the genuine startup head k.
The separate requirement Q[k]? = some c is needed for the forward startup. -/
def LateGuard (k : Nat) (u : List Tag) : Prop :=
  ∀ i : Nat, k < i → k ∣ i → (Tag.b :: u)[i]? ≠ some Tag.c

theorem rawTop_append {k : Nat} (gs hs : List (Group k)) :
    rawTop (gs ++ hs) = rawTop gs ++ rawTop hs := List.flatMap_append

theorem rawBottom_append {k : Nat} (u : List Tag) (gs hs : List (Group k)) :
    rawBottom u (gs ++ hs) = rawBottom u gs ++ rawBottom u hs := List.flatMap_append

theorem rawTop_group_length {k : Nat} (g : Group k) :
    g.rawTop.length = k + 1 := by
  simp [Group.rawTop, g.before_length]

theorem rawTop_length {k : Nat} (gs : List (Group k)) :
    (rawTop gs).length = (k+1) * gs.length := by
  induction gs with
  | nil => simp [rawTop]
  | cons g gs ih =>
    change (g.rawTop ++ rawTop gs).length = (k+1) * (gs.length + 1)
    rw [List.length_append, rawTop_group_length, ih, Nat.mul_succ, Nat.add_comm]

theorem rawBottom_length_form {k : Nat} (u : List Tag) (q : Nat)
    (hu : u.length = k*q) (gs : List (Group k)) :
    ∃ a : Nat, (rawBottom u gs).length = gs.length + k*a := by
  induction gs with
  | nil => exact ⟨0, by simp [rawBottom]⟩
  | cons g gs ih =>
    obtain ⟨a, ha⟩ := ih
    change ∃ a', (g.rawBottom u ++ rawBottom u gs).length = (gs.length+1) + k*a'
    cases hg : g.head with
    | b =>
      refine ⟨a, ?_⟩
      simp only [Group.rawBottom, hg, List.length_append, List.length_cons, List.length_nil, ha]
      omega
    | c =>
      refine ⟨q+a, ?_⟩
      simp only [Group.rawBottom, hg, List.length_append, List.length_cons, hu, ha, Nat.mul_add]
      omega

theorem rawTop_head {k : Nat} (g : Group k) :
    g.rawTop[k]? = some g.head := by
  unfold Group.rawTop
  rw [List.getElem?_append_right (by simpa only [g.before_length] using Nat.le_refl k),
    g.before_length, Nat.sub_self]
  rfl

/-- If the lower row is behind at one group boundary of a raw match, it
cannot catch up at the next boundary. This covers signed excursions rather
than assuming the lower row is already ahead. -/
theorem negative_cannot_recover {k : Nat} {u : List Tag}
    (_hk : k > 0) {q : Nat} (hu : u.length = k*q) (guard : LateGuard k u)
    (pre : List (Group k)) (g : Group k) (rest : List (Group k))
    (eq : rawTop (pre ++ g :: rest) = rawBottom u (pre ++ g :: rest))
    (neg : (rawBottom u pre).length < (rawTop pre).length) :
    (rawBottom u (pre ++ [g])).length < (rawTop (pre ++ [g])).length := by
  let t := (rawTop pre).length
  let l := (rawBottom u pre).length
  let n := t + k
  let j := n - l
  have jf : k < j := by
    change l < t at neg
    change k < t+k-l
    omega
  apply Classical.byContradiction
  intro nf
  have recov : t+k+1 ≤ l+(g.rawBottom u).length := by
    rw [rawBottom_append, rawTop_append, List.length_append, List.length_append] at nf
    change ¬ l + (g.rawBottom u ++ []).length < t + (g.rawTop ++ []).length at nf
    simp only [List.append_nil, rawTop_group_length] at nf
    omega
  have gc : g.head = .c := by
    cases h : g.head with
    | c => rfl
    | b =>
      simp only [Group.rawBottom, h, List.length_cons, List.length_nil] at recov
      change l < t at neg
      omega
  have upper_sample : (rawTop (pre ++ g :: rest))[n]? = some g.head := by
    rw [rawTop_append, List.getElem?_append_right (show t ≤ n by simp [n])]
    change (g.rawTop ++ rawTop rest)[t+k-t]? = _
    rw [show t+k-t=k by omega, List.getElem?_append_left (by rw [rawTop_group_length]; omega)]
    exact rawTop_head g
  have lower_sample : (rawBottom u (pre ++ g :: rest))[n]? = (g.rawBottom u)[j]? := by
    rw [rawBottom_append, List.getElem?_append_right (show l ≤ n by
      change l < t at neg
      change l ≤ t+k
      omega)]
    change (g.rawBottom u ++ rawBottom u rest)[j]? = (g.rawBottom u)[j]?
    rw [List.getElem?_append_left (show j < (g.rawBottom u).length by
      change t+k-l < (g.rawBottom u).length
      omega)]
  have dj : k ∣ j := by
    obtain ⟨a, ha⟩ := rawBottom_length_form u q hu pre
    have hl : l = pre.length + k*a := ha
    have ht : t = k*pre.length + pre.length := by
      change (rawTop pre).length = _
      rw [rawTop_length, Nat.add_mul, Nat.one_mul]
    refine ⟨pre.length+1-a, ?_⟩
    change (t+k)-l = _
    rw [Nat.mul_sub_left_distrib, Nat.mul_succ, hl, ht]
    omega
  rw [eq, lower_sample, gc] at upper_sample
  exact (guard j jf dj) (by simpa only [Group.rawBottom, gc] using upper_sample)

theorem negative_prefix_impossible {k : Nat} {u : List Tag}
    (hk : k > 0) {q : Nat} (hu : u.length = k*q) (guard : LateGuard k u)
    (pre rest : List (Group k))
    (eq : rawTop (pre ++ rest) = rawBottom u (pre ++ rest))
    (neg : (rawBottom u pre).length < (rawTop pre).length) : False := by
  induction rest generalizing pre with
  | nil =>
    simp only [List.append_nil] at eq
    rw [eq] at neg
    exact (Nat.lt_irrefl _) neg
  | cons g rest ih =>
    refine ih (pre ++ [g]) ?_ (negative_cannot_recover hk hu guard pre g rest eq neg)
    simpa only [List.append_assoc, List.singleton_append] using eq

/-- Every nonempty ordinary raw group solution starts with a long producer.
Neither a forced prefix nor a restriction on the sign of a partial
balance is part of the hypothesis. -/
theorem first_head_c {k : Nat} {u : List Tag}
    (hk : k > 0) {q : Nat} (hu : u.length = k*q) (guard : LateGuard k u)
    (g : Group k) (rest : List (Group k))
    (eq : rawTop (g :: rest) = rawBottom u (g :: rest)) : g.head = .c := by
  cases h : g.head with
  | c => rfl
  | b =>
    exfalso
    refine negative_prefix_impossible hk hu guard [g] rest eq ?_
    have ht : (rawTop [g]).length = k+1 := by simp [rawTop_length]
    have hb : (rawBottom u [g]).length = 1 := by
      simp [rawBottom, Group.rawBottom, h]
    omega

#print axioms first_head_c

end PCP4
