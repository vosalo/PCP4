import PCP4LayoutBasics
import PCP4Tracks

namespace PCP4

def normalOutput (p h : Nat) (apps : Nat → List Bool) (seed : List Bool)
    (i j : Nat) (b : Block) : List Block :=
  padded (guardedD p) (guardedRows p apps seed + normalExtra p i b.1) j
    (wanted h apps i b.1)

def bootstrapOutput (p : Nat) (apps : Nat → List Bool) (seed : List Bool) : List Block :=
  padded (guardedD p) (guardedRows p apps seed - 1) (guardedD p) (seed.map Kind.bit)

def tableEntry (p h : Nat) (apps : Nat → List Bool) (seed : List Bool)
    (j r : Nat) : Tag :=
  if j = guardedD p - 2 then
    if r = 0 then .c
    else ((tokenWord (guardedD p) (bootstrapOutput p apps seed))[r-1]?).getD .b
  else
    match slot j with
    | none => .b
    | some b =>
      ((tokenWord (guardedD p) (normalOutput p h apps seed (slotPC p j) j b))[r+1]?).getD .b

def compiledP (p h : Nat) (apps : Nat → List Bool) (seed : List Bool) : List Tag :=
  (List.range (guardedD p * guardedRows p apps seed)).map
    (fun n => tableEntry p h apps seed (n % guardedD p) (n / guardedD p))

def compile (p h : Nat) (apps : Nat → List Bool) (seed : List Bool) : List Tag :=
  let w := compiledP p h apps seed
  w.take (w.length-1)

theorem tokenLength_bound {d : Nat} (hd : 48 ≤ d) (t : Kind) :
    tokenLength d t ≤ 4*d+1 := by
  cases t <;> simp only [tokenLength, outerLength] <;> omega

theorem kindWordLength_bound {d : Nat} (hd : 48 ≤ d) (ts : List Kind) :
    kindWordLength d ts ≤ (4*d+1)*ts.length := by
  induction ts with
  | nil => simp [kindWordLength]
  | cons t ts ih =>
    have h := tokenLength_bound hd t
    change tokenLength d t + kindWordLength d ts ≤ (4*d+1)*(ts.length+1)
    rw [Nat.mul_succ]
    omega

theorem enough_padding {p : Nat} (hp : 2 ≤ p) (apps : Nat → List Bool) (seed : List Bool)
    (ts : List Kind) (ht : ts.length ≤ semanticBudget p apps seed)
    (N : Nat) (hn : guardedRows p apps seed - 1 ≤ N) :
    padLength (guardedD p) ts + (coin1 (guardedD p)-1)*coin2 (guardedD p) ≤ N := by
  have ha := kindWordLength_bound (guardedD_ge hp) ts
  have hb := Nat.mul_le_mul_left (4*guardedD p+1) ht
  have hs := guardedRows_bound hp apps seed
  have hc : coin1 (guardedD p)-1 = 3*guardedD p := by simp [coin1]
  rw [hc]
  unfold paddingFactor at hs
  unfold padLength coin1 coin2
  omega

theorem normalOutput_length {p : Nat} (hp : 2 ≤ p) (h : Nat) (apps : Nat → List Bool)
    (seed : List Bool) {i : Nat} (hi : i<p) (j : Nat) (b : Block) :
    (tokenWord (guardedD p) (normalOutput p h apps seed i j b)).length =
      guardedRows p apps seed + normalExtra p i b.1 := by
  exact padded_length _ _ _ _ (guardedD_ge hp)
    (enough_padding hp apps seed _ (wanted_budget hi apps seed b.1) _ (by omega))

theorem bootstrapOutput_length {p : Nat} (hp : 2 ≤ p) (apps : Nat → List Bool)
    (seed : List Bool) :
    (tokenWord (guardedD p) (bootstrapOutput p apps seed)).length =
      guardedRows p apps seed - 1 := by
  exact padded_length _ _ _ _ (guardedD_ge hp)
    (enough_padding hp apps seed _ (by simpa using semanticBudget_seed p apps seed) _ (by omega))

theorem guardedRows_large {p : Nat} (hp : 2 ≤ p) (apps : Nat → List Bool) (seed : List Bool) :
    2*guardedD p+3 ≤ guardedRows p apps seed - 1 := by
  have := guardedRows_bound hp apps seed
  unfold paddingFactor at this
  omega

@[simp] theorem compiledP_length (p h : Nat) (apps : Nat → List Bool) (seed : List Bool) :
    (compiledP p h apps seed).length = guardedD p * guardedRows p apps seed := by
  simp [compiledP]

theorem compiledP_get {p h : Nat} {apps : Nat → List Bool} {seed : List Bool} {n : Nat}
    (hn : n < guardedD p * guardedRows p apps seed) :
    (compiledP p h apps seed)[n]? = some (tableEntry p h apps seed (n%guardedD p) (n/guardedD p)) := by
  simp only [compiledP, List.getElem?_map, List.getElem?_range hn, Option.map_some]

theorem compiledP_at {p h j r : Nat} {apps : Nat → List Bool} {seed : List Bool}
    (hj : j < guardedD p) (hr : r < guardedRows p apps seed) :
    (compiledP p h apps seed)[guardedD p*r+j]? = some (tableEntry p h apps seed j r) := by
  have hd : 0 < guardedD p := by omega
  have ha := Nat.mul_le_mul_left (guardedD p) (show r+1 ≤ guardedRows p apps seed by omega)
  rw [Nat.mul_succ] at ha
  have hn : guardedD p*r+j < guardedD p * guardedRows p apps seed := by omega
  rw [compiledP_get hn, Nat.add_comm (guardedD p*r) j, Nat.add_mul_mod_self_left,
    Nat.add_mul_div_left j r hd, Nat.mod_eq_of_lt hj, Nat.div_eq_of_lt hj, Nat.zero_add]

theorem tableEntry_odd {p h j r : Nat} {apps : Nat → List Bool} {seed : List Bool}
    (hj : j%2 = 1) : tableEntry p h apps seed j r = .b := by
  unfold tableEntry
  have hh : j ≠ guardedD p-2 := by unfold guardedD; omega
  simp [hh, odd_slot_none hj]

theorem tableEntry_head (p h : Nat) (apps : Nat → List Bool) (seed : List Bool) :
    tableEntry p h apps seed (guardedD p-2) 0 = .c := by
  simp [tableEntry]

theorem tableEntry_bootstrap (p h : Nat) (apps : Nat → List Bool) (seed : List Bool) (r : Nat) :
    tableEntry p h apps seed (guardedD p-2) (r+1) =
      ((tokenWord (guardedD p) (bootstrapOutput p apps seed))[r]?).getD .b := by
  simp [tableEntry]

theorem tableEntry_normal {p h i : Nat} {apps : Nat → List Bool} {seed : List Bool}
    (hi : i<p) (b : Block) (hb : b.1 ≠ .halt) (r : Nat) :
    let j := guardedD p - 2 - 24*i - (leading (guardedD p) b - guardedD p)
    tableEntry p h apps seed j r =
      ((tokenWord (guardedD p) (normalOutput p h apps seed i j b))[r+1]?).getD .b := by
  dsimp only
  have ⟨hbj, hij, hj, _⟩ := slot_correct hi b hb
  simp only [tableEntry, ite_eq_right hj, hbj, hij]

theorem getD_b_eq_c {x : Option Tag} (h : x.getD .b = Tag.c) : x = some .c := by
  cases x <;> simp_all [Option.getD]

theorem tableEntry_c_guard {p h j r : Nat} {apps : Nat → List Bool} {seed : List Bool}
    (hp : 2 ≤ p) (hc : tableEntry p h apps seed j r = .c)
    (hdvd : guardedK p ∣ r+j+1) : j = guardedD p-2 ∧ r=0 := by
  have hd := guardedD_ge hp
  have hn := Nat.mod_eq_zero_of_dvd hdvd
  by_cases hj : j = guardedD p-2
  · subst j
    by_cases hr : r=0
    · exact ⟨rfl, hr⟩
    · simp only [tableEntry, ite_eq_right hr] at hc
      have hh := padded_safe (guardedD p) (guardedRows p apps seed-1) (guardedD p) hd
        (seed.map Kind.bit) (r-1) (getD_b_eq_c hc)
      have qe : r-1+guardedD p = r+(guardedD p-2)+1 := by omega
      exact False.elim (hh (by simpa only [guardedK, ← qe] using hn))
  · simp only [tableEntry, ite_eq_right hj] at hc
    cases hs : slot j with
    | none => simp [hs] at hc
    | some b =>
      simp only [hs] at hc
      have hh := padded_safe (guardedD p)
        (guardedRows p apps seed + normalExtra p (slotPC p j) b.1)
        j hd (wanted h apps (slotPC p j) b.1) (r+1) (getD_b_eq_c hc)
      have qe : r+1+j = r+j+1 := by omega
      exact False.elim (hh (by simpa only [guardedK, qe] using hn))

theorem compiledP_c_guard {p h n : Nat} {apps : Nat → List Bool} {seed : List Bool}
    (hp : 2 ≤ p) (hc : (compiledP p h apps seed)[n]? = some Tag.c)
    (hdvd : guardedK p ∣ n+1) : n=guardedD p-2 := by
  have hd := guardedD_ge hp
  have hdk := guardedK_add_one hp
  have hn : n < guardedD p * guardedRows p apps seed := by
    by_cases hlarge : guardedD p * guardedRows p apps seed ≤ n
    · have hx : (compiledP p h apps seed)[n]? = none := by
        apply List.getElem?_eq_none
        simpa only [compiledP_length] using hlarge
      rw [hx] at hc
      contradiction
    · omega
  rw [compiledP_get hn, Option.some.injEq] at hc
  let r := n / guardedD p
  let j := n % guardedD p
  have nt : guardedD p*r+j=n := Nat.div_add_mod n (guardedD p)
  have he : n+1=(r+j+1)+(guardedK p)*r := by
    rw [← hdk, Nat.add_mul, Nat.one_mul] at nt
    omega
  have hdvd' : guardedK p ∣ r+j+1 :=
    (Nat.dvd_add_iff_left (Nat.dvd_mul_right (guardedK p) r)).mpr (by simpa only [← he] using hdvd)
  have ⟨hj, hr⟩ := tableEntry_c_guard hp hc hdvd'
  change j = guardedD p-2 at hj
  change r = 0 at hr
  rw [hr, hj, Nat.mul_zero, Nat.zero_add] at nt
  exact nt.symm

theorem compiledP_odd_b {p h n : Nat} {apps : Nat → List Bool} {seed : List Bool}
    (_hp : 2 ≤ p) (hn : n < (compiledP p h apps seed).length) (ho : n%2=1) :
    (compiledP p h apps seed)[n]? = some Tag.b := by
  rw [compiledP_length] at hn
  rw [compiledP_get hn]
  have hm : (n % guardedD p)%2 = 1 := by
    have hD : 2 ∣ guardedD p := ⟨12*p, by unfold guardedD; omega⟩
    rw [Nat.mod_mod_of_dvd _ hD, ho]
  rw [tableEntry_odd hm]

theorem compiledP_start {p h : Nat} {apps : Nat → List Bool} {seed : List Bool}
    (hp : 2 ≤ p) : (compiledP p h apps seed)[guardedD p-2]? = some Tag.c := by
  have hd := guardedD_ge hp
  have hs := guardedRows_large hp apps seed
  have ha := compiledP_at (p:=p) (h:=h) (apps:=apps) (seed:=seed)
    (j:=guardedD p-2) (r:=0) (by omega) (by omega)
  simpa only [Nat.mul_zero, Nat.zero_add, tableEntry_head] using ha

theorem compiledP_append {p h : Nat} {apps : Nat → List Bool} {seed : List Bool}
    (hp : 2 ≤ p) :
    compiledP p h apps seed = compile p h apps seed ++ [Tag.b] := by
  let W := compiledP p h apps seed
  let n := W.length - 1
  have hd := guardedD_ge hp
  have hs := guardedRows_large hp apps seed
  have hpos : 0 < W.length := by
    simp only [W, compiledP_length]
    exact Nat.mul_pos (by omega) (by omega)
  have hlt : n < W.length := by dsimp [n]; omega
  have hn : n%2=1 := by
    simp only [n, W, compiledP_length]
    have hD : 2 ∣ guardedD p := ⟨12*p, by unfold guardedD; omega⟩
    have hh : 2 ∣ guardedD p * guardedRows p apps seed := Nat.dvd_mul_right_of_dvd hD _
    have hm := Nat.mod_eq_zero_of_dvd hh
    have hp' : 0 < guardedD p * guardedRows p apps seed := by simpa only [W, compiledP_length] using hpos
    omega
  have hg := compiledP_odd_b hp hlt hn
  rw [List.getElem?_eq_getElem hlt, Option.some.injEq] at hg
  have hdrop := List.drop_eq_getElem_cons hlt
  have hend : W.length ≤ n+1 := by dsimp [n]; omega
  rw [hg, List.drop_eq_nil_of_le hend] at hdrop
  change W = W.take n ++ [Tag.b]
  rw [← hdrop, List.take_append_drop]

theorem compile_exact {p h : Nat} {apps : Nat → List Bool} {seed : List Bool} (hp : 2 ≤ p) :
    ∃ q, 2 ≤ q ∧ (compile p h apps seed).length = guardedK p*q := by
  let f := paddingFactor (guardedD p) (semanticBudget p apps seed)
  refine ⟨1 + guardedD p*f, ?_, ?_⟩
  · have hh : 0 < f := by unfold f paddingFactor; omega
    have hd := guardedD_ge hp
    have := Nat.mul_pos (by omega : 0 < guardedD p) hh
    omega
  · unfold compile
    simp only [List.length_take, Nat.min_eq_left (Nat.sub_le _ _), compiledP_length]
    exact guarded_length_arithmetic hp apps seed

theorem compile_start {p h : Nat} {apps : Nat → List Bool} {seed : List Bool}
    (hp : 2 ≤ p) : (Tag.b :: compile p h apps seed)[guardedK p]? = some Tag.c := by
  have hd := guardedD_ge hp
  have hs := guardedRows_large hp apps seed
  have he : guardedK p = (guardedD p-2)+1 := by unfold guardedK; omega
  rw [he, List.getElem?_cons_succ]
  unfold compile
  rw [List.getElem?_take, ite_eq_left (show guardedD p-2 <
      (compiledP p h apps seed).length-1 by
    rw [compiledP_length]
    have hh0 : guardedD p ≤ guardedRows p apps seed * guardedD p :=
      Nat.le_mul_of_pos_left _ (by omega)
    have hh : guardedD p ≤ guardedD p*guardedRows p apps seed := by
      simpa only [Nat.mul_comm] using hh0
    omega)]
  exact compiledP_start hp

theorem compile_guard {p h : Nat} {apps : Nat → List Bool} {seed : List Bool}
    (hp : 2 ≤ p) : LateGuard (guardedK p) (compile p h apps seed) := by
  intro i hi hd hc
  cases i with
  | zero => omega
  | succ n =>
    rw [List.getElem?_cons_succ] at hc
    unfold compile at hc
    rw [List.getElem?_take] at hc
    split at hc
    · have hh := compiledP_c_guard hp hc hd
      rw [hh] at hi
      unfold guardedK at hi
      have hD := guardedD_ge hp
      omega
    · contradiction

end PCP4
