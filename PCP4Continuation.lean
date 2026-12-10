import PCP4Startup

namespace PCP4

def interpreting (k : Nat) (s : List Tag) : List Tag :=
  s.drop k ++ [.b]

def appendant (u : List Tag) : Tag → List Tag
  | .b => [.b]
  | .c => u ++ [.b]

/-- Deterministic delete-(k+1) tag computation reaching the singleton b. -/
inductive Reaches (k : Nat) (u : List Tag) : List Tag → Prop
  | stop : Reaches k u [.b]
  | more (x : Tag) (r : List Tag) (legal : k+1 ≤ (x::r).length)
      (run : Reaches k u ((x::r).drop (k+1) ++ appendant u x)) :
      Reaches k u (x::r)

def residualOK (k : Nat) (s : List Tag) : Prop :=
  ∃ m : Nat, 0 < m ∧ s.length = k*m

def afterGroup {k : Nat} (u s : List Tag) (g : Group k) :=
  s.drop (k+1) ++ g.rawBottom u

theorem residual_cases {k : Nat} {s : List Tag} (_hk : k > 0) (hs : residualOK k s) :
    s.length = k ∨ 2*k ≤ s.length := by
  obtain ⟨m, hm, hlen⟩ := hs
  by_cases h : m=1
  · left
    simp [hlen, h]
  · right
    rw [hlen, Nat.mul_comm 2 k]
    exact Nat.mul_le_mul_left k (by omega)

theorem residual_after {k : Nat} {u s : List Tag} {q : Nat}
    (hu : u.length = k*q) (hs : residualOK k s) (hlarge : 2*k ≤ s.length)
    (hk : k > 0) (g : Group k) : residualOK k (afterGroup u s g) := by
  obtain ⟨m, hm, hlen⟩ := hs
  have hm2 : 2 ≤ m := by
    by_cases h : m=1
    · simp [hlen, h] at hlarge
      omega
    · omega
  have hsub : k*(m-1) = k*m-k := by
    rw [Nat.mul_sub_left_distrib, Nat.mul_one]
  cases hg : g.head with
  | b =>
    refine ⟨m-1, by omega, ?_⟩
    simp only [afterGroup, List.length_append, List.length_drop, Group.rawBottom, hg,
      List.length_cons, List.length_nil, hlen, hsub]
    rw [← hlen]
    omega
  | c =>
    refine ⟨(m-1)+q, by omega, ?_⟩
    simp only [afterGroup, List.length_append, List.length_drop, Group.rawBottom, hg,
      List.length_cons, hlen, hu, Nat.mul_add, hsub]
    omega

theorem interpreting_after {k : Nat} {u s : List Tag} (hk : k > 0)
    (hlarge : 2*k ≤ s.length) (g : Group k) :
    interpreting k (afterGroup u s g) =
      (interpreting k s).drop (k+1) ++ appendant u g.head := by
  have h₂ : k ≤ (s.drop (k+1)).length + 1 := by simp only [List.length_drop]; omega
  have hreorder : k+1+k = k+(k+1) := by omega
  have hshift : g.rawBottom u ++ [.b] = [.b] ++ appendant u g.head := by
    cases hg : g.head <;> simp [Group.rawBottom, hg, appendant]
  unfold interpreting afterGroup
  rw [← List.drop_append_of_le_length (show k ≤ (s.drop (k+1) ++ g.rawBottom u).length by
    cases h : g.head <;> simp only [List.length_append, List.length_drop, Group.rawBottom, h,
      List.length_cons, List.length_nil] <;> omega)]
  rw [List.append_assoc, hshift, ← List.append_assoc]
  rw [List.drop_append_of_le_length (by simpa only [List.length_append, List.length_singleton] using h₂)]
  congr 1
  by_cases h : k ≤ (s.drop (k+1)).length
  · have h₁ : k+1 ≤ (s.drop k).length := by
      simp only [List.length_drop] at h ⊢
      omega
    rw [List.drop_append_of_le_length h, List.drop_append_of_le_length h₁,
      List.drop_drop, List.drop_drop, hreorder]
  · have he : (s.drop (k+1)).length + 1 = k := by omega
    have hh : (s.drop (k+1) ++ [Tag.b]).length = k := by
      simpa only [List.length_append, List.length_singleton] using he
    have hh' : (s.drop k ++ [Tag.b]).length ≤ k+1 := by
      simp only [List.length_append, List.length_singleton, List.length_drop] at he ⊢
      omega
    rw [List.drop_eq_nil_of_le (Nat.le_of_eq hh), List.drop_eq_nil_of_le hh']

theorem interpreting_head {k : Nat} {s : List Tag} (h : k < s.length) :
    (interpreting k s)[0]? = s[k]? := by
  unfold interpreting
  rw [List.getElem?_append_left (by simp only [List.length_drop]; omega), List.getElem?_drop,
    Nat.add_zero]

theorem continuation_to_reaches {k : Nat} {u : List Tag} (hk : k > 0)
    {q : Nat} (hu : u.length = k*q) (s : List Tag) (hs : residualOK k s)
    (gs : List (Group k)) (h : rawTop gs = s ++ rawBottom u gs) :
    Reaches k u (interpreting k s) := by
  induction gs generalizing s with
  | nil =>
    have hnil : s = [] := by simpa [rawTop, rawBottom] using h.symm
    obtain ⟨m, hm, hlen⟩ := hs
    have hh : 0 < k*m := Nat.mul_pos hk hm
    simp [hnil] at hlen
    omega
  | cons g gs ih =>
    rcases residual_cases hk hs with hshort | hlarge
    · simpa only [interpreting, List.drop_eq_nil_of_le (Nat.le_of_eq hshort), List.nil_append]
        using (Reaches.stop (k:=k) (u:=u))
    have hlong : k+1 ≤ s.length := by omega
    have hpre : g.rawTop = s.take (k+1) := by
      have hh := congrArg (List.take (k+1)) h
      change (g.rawTop ++ rawTop gs).take (k+1) = (s ++ rawBottom u (g::gs)).take (k+1) at hh
      have hl := rawTop_group_length g
      rw [List.take_append_of_le_length hlong, ← hl, List.take_left, hl] at hh
      exact hh
    have hhead : (interpreting k s)[0]? = some g.head := by
      rw [interpreting_head (by omega), ← rawTop_head g, hpre]
      simp only [List.getElem?_take, Nat.lt_succ_self, ite_true]
    have hs' := residual_after hu hs hlarge hk g
    have hrest : rawTop gs = afterGroup u s g ++ rawBottom u gs := by
      have hh := h
      change g.rawTop ++ rawTop gs =
        s ++ (g.rawBottom u ++ rawBottom u gs) at hh
      have eqs := List.take_append_drop (k+1) s
      rw [← hpre] at eqs
      rw [← eqs, List.append_assoc, ← List.append_assoc (s.drop (k+1))] at hh
      exact List.append_cancel_left hh
    have hr := ih _ hs' hrest
    rw [interpreting_after hk hlarge g] at hr
    cases e : interpreting k s with
    | nil => simp [e] at hhead
    | cons x xs =>
      simp only [e, List.getElem?_cons_zero, Option.some.injEq] at hhead
      subst x
      rw [e] at hr
      have hlen : k+1 ≤ (g.head::xs).length := by
        rw [← e]
        simp only [interpreting, List.length_append, List.length_drop, List.length_singleton]
        omega
      exact Reaches.more _ _ hlen hr

theorem reaches_to_continuation {k : Nat} {u : List Tag} (hk : k > 0)
    {q : Nat} (hu : u.length = k*q) {w : List Tag}
    (run : Reaches k u w) (s : List Tag) (hs : residualOK k s)
    (he : interpreting k s = w) :
    ∃ gs : List (Group k), rawTop gs = s ++ rawBottom u gs := by
  induction run generalizing s with
  | stop =>
    have hlen := congrArg List.length he
    simp only [interpreting, List.length_append, List.length_drop, List.length_singleton] at hlen
    have hshort : s.length = k := by
      rcases residual_cases hk hs with h|h <;> omega
    let g : Group k := ⟨s,hshort,.b⟩
    exact ⟨[g], by simp [rawTop, rawBottom, Group.rawTop, Group.rawBottom, g]⟩
  | more x r legal run ih =>
    have hlarge : 2*k ≤ s.length := by
      rcases residual_cases hk hs with hshort | hlarge
      · have hb : interpreting k s = [.b] := by
          simp [interpreting, List.drop_eq_nil_of_le (Nat.le_of_eq hshort)]
        rw [← he, hb] at legal
        simp at legal
        omega
      · exact hlarge
    have hlong : k+1 ≤ s.length := by omega
    have hhead : s[k]? = some x := by
      rw [← interpreting_head (by omega), he]
      rfl
    let g : Group k := ⟨s.take k, by simp only [List.length_take]; omega, x⟩
    have hpre : g.rawTop = s.take (k+1) := by
      rw [List.take_add_one, hhead]
      rfl
    have he' : interpreting k (afterGroup u s g) = (x::r).drop (k+1) ++ appendant u x := by
      rw [interpreting_after hk hlarge, he]
    obtain ⟨gs, hg⟩ := ih _ (residual_after hu hs hlarge hk g) he'
    refine ⟨g::gs, ?_⟩
    change g.rawTop ++ rawTop gs = s ++ (g.rawBottom u ++ rawBottom u gs)
    rw [hg, hpre]
    simp only [afterGroup, ← List.append_assoc]
    rw [List.take_append_drop]

#print axioms continuation_to_reaches
#print axioms reaches_to_continuation

end PCP4
