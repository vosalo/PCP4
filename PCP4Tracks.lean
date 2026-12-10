import PCP4Tokens

namespace PCP4

/-- Turn indexed tracks into a word, with track number the first argument
of the table and row number the second. -/
def assemble (d s : Nat) (track : Nat → Nat → Tag) : List Tag :=
  (List.range (d*s)).map fun i => track (i % d) (i / d)

@[simp] theorem assemble_length (d s : Nat) (track : Nat → Nat → Tag) :
    (assemble d s track).length = d*s := by
  simp [assemble]

theorem assemble_getElem? {d s i : Nat} (track : Nat → Nat → Tag) (hi : i < d*s) :
    (assemble d s track)[i]? = some (track (i%d) (i/d)) := by
  simp [assemble, List.getElem?_range hi]

theorem assemble_at {d s j r : Nat} (track : Nat → Nat → Tag)
    (hj : j < d) (hr : r < s) :
    (assemble d s track)[j+r*d]? = some (track j r) := by
  have hd : 0 < d := by omega
  have hmul := Nat.mul_le_mul_right d (show r+1 ≤ s by omega)
  rw [Nat.add_mul, Nat.one_mul] at hmul
  have hi : j+r*d < d*s := by rw [Nat.mul_comm d s]; omega
  rw [assemble_getElem? track hi, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj,
    Nat.add_mul_div_right _ _ hd, Nat.div_eq_of_lt hj, Nat.zero_add]

def clockD (p : Nat) : Nat := 24*p

def phase (p i : Nat) : Nat := clockD p - 2 - 24*i

def whichTrack (p i : Nat) (b : Block) : Nat := phase p i - (leading (clockD p) b-clockD p)

def normalExtra (p i : Nat) (kind : Kind) : Nat :=
  match kind with
  | .bit _ => if i+1 < p then 3 else 4
  | .pad1 => 3
  | .pad2 => 4
  | .halt => 3

def normalCount (p s i : Nat) (b : Block) : Nat := s + normalExtra p i b.1

def nextInstr (p i : Nat) (kind : Kind) : Nat :=
  match kind with
  | .bit _ => (i+1)%p
  | _ => i

theorem clockD_ge {p : Nat} (hp : 2 ≤ p) : 48 ≤ clockD p := by
  unfold clockD
  omega

theorem clockD_mod_two (p : Nat) : clockD p % 2 = 0 := by
  unfold clockD
  omega

theorem phase_ge {p i : Nat} (hi : i < p) : 22 ≤ phase p i := by
  unfold phase clockD
  omega

theorem phase_lt {p i : Nat} (hi : i < p) : phase p i < clockD p := by
  unfold phase clockD
  omega

theorem phase_mod_two {p i : Nat} (hi : i < p) : phase p i % 2 = 0 := by
  unfold phase clockD
  omega

theorem phase_zero (p : Nat) : phase p 0 = clockD p-2 := by
  simp [phase]

theorem phase_succ {p i : Nat} (hi : i+1 < p) :
    phase p (i+1) = phase p i - 24 := by
  unfold phase clockD
  omega

theorem phase_notlast {p i : Nat} (hi : i+1 < p) : 46 ≤ phase p i := by
  unfold phase clockD
  omega

theorem phase_last {p i : Nat} (hi : i < p) (h : ¬ i+1 < p) : phase p i = 22 := by
  unfold phase clockD
  omega

theorem nextInstr_lt {p i : Nat} (hi : i < p) (t : Kind) : nextInstr p i t < p := by
  cases t <;> simp [nextInstr, hi, Nat.mod_lt _ (by omega : 0<p)]

theorem normal_bias {d : Nat} {b : Block} (hb : b.1 ≠ .halt) :
    2 ≤ leading d b-d ∧ leading d b-d ≤ 16 ∧ (leading d b-d)%2=0 := by
  obtain ⟨t,v⟩ := b
  cases t with
  | halt => exact (hb rfl).elim
  | pad1 | pad2 => cases v <;> simp [leading, leadBias] <;> omega
  | bit x => cases x <;> cases v <;> simp [leading, leadBias] <;> omega

theorem normal_bias_inj {d : Nat} {b c : Block} (hb : b.1 ≠ .halt) (hc : c.1 ≠ .halt)
    (h : leading d b-d = leading d c-d) : b = c := by
  obtain ⟨t,v⟩ := b
  obtain ⟨u,w⟩ := c
  rcases t with (_ | _) | _ | _ | _ <;>
  rcases u with (_ | _) | _ | _ | _ <;>
  cases v <;> cases w <;> simp_all [leading, leadBias] <;> omega

theorem whichTrack_lt {p i : Nat} {b : Block} (hi : i < p) :
    whichTrack p i b < clockD p := by
  have hz := phase_lt hi
  unfold whichTrack
  omega

theorem whichTrack_mod_two {p i : Nat} {b : Block} (hi : i < p) (hb : b.1 ≠ .halt) :
    whichTrack p i b % 2 = 0 := by
  obtain ⟨_,hr,he⟩ := normal_bias (d := clockD p) hb
  have hz := phase_mod_two hi
  have hz' := phase_ge hi
  unfold whichTrack
  omega

theorem whichTrack_ne_boot {p i : Nat} {b : Block} (hi : i < p) (hb : b.1 ≠ .halt) :
    whichTrack p i b ≠ clockD p-2 := by
  have hr := (normal_bias (d := clockD p) hb).1
  unfold whichTrack phase
  unfold clockD at *
  omega

theorem whichTrack_inj {p i j : Nat} {b c : Block}
    (hi : i < p) (hj : j < p) (hb : b.1 ≠ .halt) (hc : c.1 ≠ .halt)
    (he : whichTrack p i b = whichTrack p j c) : i = j ∧ b = c := by
  have a := normal_bias (d := clockD p) hb
  have a' := normal_bias (d := clockD p) hc
  unfold whichTrack phase clockD at he
  unfold clockD at a a'
  have e : i = j := by omega
  refine ⟨e, normal_bias_inj (d := clockD p) hb hc ?_⟩
  subst j
  unfold clockD
  omega

/-- Normal blocks contribute exactly one leading b to their sampled word.
The first interior sample is at the absolute index phase+d, and in the
interior that sample has track index whichTrack. -/
theorem normal_leading_geometry {p i : Nat} {b : Block} (hi : i < p) (hb : b.1 ≠ .halt) :
    phase p i < leading (clockD p) b ∧
    phase p i+clockD p = leading (clockD p) b+whichTrack p i b := by
  have h := leading_ge (clockD p) b
  have hz := phase_lt hi
  have hz' := phase_ge hi
  have hr := (normal_bias (d := clockD p) hb).2.1
  unfold whichTrack
  omega

theorem normalExtra_ge (p i : Nat) (t : Kind) : 3 ≤ normalExtra p i t := by
  cases t with
  | bit x => by_cases h : i+1<p <;> simp [normalExtra, h]
  | pad1 | pad2 | halt => simp [normalExtra]

/-- All the arithmetic needed to move across an ordinary physical block.
The divisibility clock depends on the kind but not the token variant. -/
theorem normal_geometry {p s i : Nat} {b : Block} {P : List Tag}
    (hp : 2 ≤ p) (hi : i < p) (_hs : 0 < s) (hb : b.1 ≠ .halt)
    (hlen : P.length = clockD p*s) :
    let d := clockD p
    let z := phase p i
    let n := normalCount p s i b
    let w := physical d P b
    z < d ∧ z+(n-1)*d < w.length ∧ w.length ≤ z+n*d ∧
      z+n*d-w.length = phase p (nextInstr p i b.1) := by
  have hd := clockD_ge hp
  have hz := phase_lt hi
  have hz' := phase_ge hi
  have hw := physical_length (clockD p) hd P b
  rw [hlen] at hw
  dsimp only
  refine ⟨hz, ?_⟩
  rw [hw]
  have hscomm : clockD p*s = s*clockD p := Nat.mul_comm _ _
  rw [hscomm]
  obtain ⟨t,v⟩ := b
  cases t with
  | halt => exact (hb rfl).elim
  | pad1 =>
    change phase p i+(s+3-1)*clockD p < s*clockD p+3*clockD p ∧
      s*clockD p+3*clockD p ≤ phase p i+(s+3)*clockD p ∧
      phase p i+(s+3)*clockD p-(s*clockD p+3*clockD p)=phase p i
    rw [show s+3-1=s+2 by omega]
    simp only [Nat.add_mul]
    omega
  | pad2 =>
    change phase p i+(s+4-1)*clockD p < s*clockD p+4*clockD p ∧
      s*clockD p+4*clockD p ≤ phase p i+(s+4)*clockD p ∧
      phase p i+(s+4)*clockD p-(s*clockD p+4*clockD p)=phase p i
    rw [show s+4-1=s+3 by omega]
    simp only [Nat.add_mul]
    omega
  | bit x =>
    by_cases h : i+1 < p
    · have h' := Nat.mod_eq_of_lt h
      have hh := phase_succ h
      have hz'' := phase_notlast h
      simp only [normalCount, normalExtra, h, ↓reduceIte, outerLength, nextInstr, h', hh]
      rw [show s+3-1=s+2 by omega]
      simp only [Nat.add_mul]
      omega
    · have h' : (i+1)%p=0 := by rw [show i+1=p by omega, Nat.mod_self]
      have hh := phase_last hi h
      simp only [normalCount, normalExtra, h, ↓reduceIte, outerLength, nextInstr, h',
        phase_zero, hh]
      rw [show s+4-1=s+3 by omega]
      simp only [Nat.add_mul]
      omega

/-- For an arbitrary entry offset, the number of samples in a stride-d
traversal before crossing the block end. -/
def coverCount (d l z : Nat) : Nat := (l-1-z)/d + 1

def overrun (d l z : Nat) : Nat := z+coverCount d l z*d-l

theorem cover_geometry {d l z : Nat} (hd : 0 < d) (hz : z < l) :
    z+(coverCount d l z-1)*d < l ∧
    l ≤ z+coverCount d l z*d ∧ overrun d l z < d := by
  have h := Nat.mod_add_div (l-1-z) d
  rw [Nat.mul_comm d] at h
  have hlt : (l-1-z)%d < d := Nat.mod_lt _ hd
  simp only [overrun, coverCount, Nat.add_sub_cancel, Nat.add_mul, Nat.one_mul]
  omega

theorem coverCount_ge {d s l z : Nat} (hd : 0 < d) (hz : z < d)
    (hzl : z < l) (hL : d*s ≤ l) : s ≤ coverCount d l z := by
  have hcover := (cover_geometry hd hzl).2.1
  by_cases hn : s ≤ coverCount d l z
  · exact hn
  have hm := Nat.mul_le_mul_right d (show coverCount d l z+1 ≤ s by omega)
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm s d] at hm
  omega

theorem overrun_mod_two {d l z : Nat} (hd : 0 < d) (he : d%2 = 0) (hz : z < l) :
    overrun d l z%2 = (z+l)%2 := by
  have h := (cover_geometry hd hz).2.1
  have hq : (coverCount d l z*d)%2=0 := by simp [Nat.mul_mod, he]
  unfold overrun
  omega

theorem assembly_odd {d s i : Nat} {track : Nat → Nat → Tag}
    (hd : d%2 = 0) (tr : ∀ j r, j%2=1 → track j r=.b)
    (hi : i < d*s) (ho : i%2=1) :
    (assemble d s track)[i]? = some .b := by
  have hdvd : 2 ∣ d := Nat.dvd_of_mod_eq_zero hd
  rw [assemble_getElem? track hi, tr]
  rwa [Nat.mod_mod_of_dvd _ hdvd]

theorem physical_get_b_parity {p s i : Nat} {track : Nat → Nat → Tag}
    (_hp : 2 ≤ p) (tr : ∀ j r, j%2=1 → track j r=.b)
    (b : Block) (hi : i < (physical (clockD p) (assemble (clockD p) s track) b).length)
    (ho : (i+leading (clockD p) b)%2=1) :
    (physical (clockD p) (assemble (clockD p) s track) b)[i]? = some .b := by
  rw [physical, List.append_assoc]
  by_cases hb : i < leading (clockD p) b
  · rw [List.getElem?_append_left (by simpa only [List.length_replicate] using hb),
      List.getElem?_replicate, ite_eq_left hb]
  · rw [List.getElem?_append_right (by simpa only [List.length_replicate] using show leading (clockD p) b ≤ i by omega), List.length_replicate]
    by_cases hi' : i-leading (clockD p) b < clockD p*s
    · rw [List.getElem?_append_left (by simpa only [assemble_length] using hi'),
        assembly_odd (clockD_mod_two p) tr hi' (by omega)]
    · rw [List.getElem?_append_right (by simpa only [assemble_length] using show clockD p*s ≤ i-leading (clockD p) b by omega), assemble_length,
        List.getElem?_replicate, ite_eq_left (by simp [physical] at hi; omega)]

theorem normal_leading_mod_two {p : Nat} {b : Block} (hb : b.1 ≠ .halt) :
    leading (clockD p) b % 2=0 := by
  have h1 := (normal_bias (d := clockD p) hb).2.2
  have h2 := leading_ge (clockD p) b
  have hd := clockD_mod_two p
  omega

theorem halt_leading_mod_two (p : Nat) (v : Bool) :
    leading (clockD p) (.halt,v)%2=1 := by
  cases v <;> simp [leading, leadBias, clockD] <;> omega

theorem normal_length_mod_two {p s : Nat} {b : Block} {P : List Tag}
    (hp : 2 ≤ p) (hb : b.1 ≠ .halt) (hP : P.length = clockD p*s) :
    (physical (clockD p) P b).length%2=0 := by
  rw [physical_length _ (clockD_ge hp), hP]
  have he : (clockD p*s)%2=0 := by simp [Nat.mul_mod, clockD_mod_two]
  cases ht : b.1 with
  | halt => exact (hb ht).elim
  | bit x | pad1 | pad2 =>
    rw [outerLength]
    unfold clockD at *
    omega

theorem halt_length_mod_two {p s : Nat} {P : List Tag}
    (hp : 2 ≤ p) (v : Bool) (hP : P.length = clockD p*s) :
    (physical (clockD p) P (.halt,v)).length%2=1 := by
  rw [physical_length _ (clockD_ge hp), hP]
  have he : (clockD p*s)%2=0 := by simp [Nat.mul_mod, clockD_mod_two]
  simp only [outerLength]
  unfold clockD at *
  omega

/-- Turn structural bounds on the word into a legal physical block traversal
profile. The s interior rows alone ensure at least s reads. -/
theorem physical_cover_geometry {p s z : Nat} {P : List Tag} (b : Block)
    (hp : 2 ≤ p) (hs : 0 < s) (hz : z < clockD p) (hP : P.length=clockD p*s) :
    let d := clockD p
    let L := (physical d P b).length
    let n := coverCount d L z
    z<L ∧ s ≤ n ∧ z+(n-1)*d < L ∧ L ≤ z+n*d ∧ overrun d L z < d := by
  dsimp only
  have hd := clockD_ge hp
  have hl := physical_length (clockD p) hd P b
  rw [hP] at hl
  have hmul := Nat.mul_le_mul_left (clockD p) (show 1≤s by omega)
  rw [Nat.mul_one] at hmul
  have hzl : z<(physical (clockD p) P b).length := by omega
  exact ⟨hzl, coverCount_ge (by omega) hz hzl (by omega), cover_geometry (by omega) hzl⟩

theorem physical_normal_odd_overrun {p s z : Nat} {P : List Tag} {b : Block}
    (hp : 2 ≤ p) (hs : 0 < s) (hz : z < clockD p) (hP : P.length=clockD p*s)
    (hb : b.1 ≠ .halt) (ho : z%2=1) :
    overrun (clockD p) (physical (clockD p) P b).length z % 2 = 1 := by
  have hzl := (physical_cover_geometry b hp hs hz hP).1
  have hd := clockD_ge hp
  rw [overrun_mod_two (by omega) (clockD_mod_two p) hzl]
  have hlen := normal_length_mod_two hp hb hP
  omega

theorem physical_halt_even_overrun {p s z : Nat} {P : List Tag} (v : Bool)
    (hp : 2 ≤ p) (hs : 0 < s) (hz : z < clockD p) (hP : P.length=clockD p*s)
    (he : z%2=0) :
    overrun (clockD p) (physical (clockD p) P (.halt,v)).length z % 2 = 1 := by
  have hzl := (physical_cover_geometry (.halt,v) hp hs hz hP).1
  have hd := clockD_ge hp
  rw [overrun_mod_two (by omega) (clockD_mod_two p) hzl]
  have hlen := halt_length_mod_two hp v hP
  omega

end PCP4
