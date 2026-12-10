import PCP4Layout
import PCP4Sampling

namespace PCP4

def compiledOcc (p h : Nat) (apps : Nat → List Bool) (seed : List Bool)
    (i : Nat) (bs : List Block) : List Tag :=
  (physicalWord (guardedD p) (compiledP p h apps seed) bs).drop (phase p i)

theorem normalExtra_le (p i : Nat) (t : Kind) : normalExtra p i t ≤ 4 := by
  cases t with
  | bit x => by_cases hp : i+1<p <;> simp [normalExtra, hp]
  | pad1 | pad2 | halt => simp [normalExtra]

theorem compiled_normal_samples {p h i : Nat} {apps : Nat → List Bool} {seed : List Bool}
    {b : Block} (hp : 2 ≤ p) (hi : i < p) (hb : b.1 ≠ .halt) :
    samples (guardedK p) (phase p i) (normalCount p (guardedRows p apps seed) i b)
      (physical (guardedD p) (compiledP p h apps seed) b) =
    tokenWord (guardedD p) (normalOutput p h apps seed i (whichTrack p i b) b) := by
  let d := guardedD p
  let s := guardedRows p apps seed
  let j := whichTrack p i b
  let m := normalExtra p i b.1-1
  let bs := normalOutput p h apps seed i j b
  let w := tokenWord d bs
  let mid := (w.drop 1).take s
  have hd : 48 ≤ d := guardedD_ge hp
  have hs : 0 < s := by
    have hh := guardedRows_large hp apps seed
    change 0 < guardedRows p apps seed
    omega
  have hm : m ≤ d := by
    have hh := normalExtra_le p i b.1
    change normalExtra p i b.1-1 ≤ d
    omega
  have hextra := normalExtra_ge p i b.1
  have hlen : w.length=1+s+m := by
    have hh := normalOutput_length hp h apps seed hi j b
    change w.length = s+normalExtra p i b.1 at hh
    dsimp only [m]
    omega
  have hfactor := padded_middle_factor d (s+normalExtra p i b.1) j 1 s m
    (wanted h apps i b.1) hd (by omega) hm hlen
  change w = List.replicate 1 Tag.b ++ mid ++ List.replicate m Tag.b ∧
    mid.length = s at hfactor
  have hmid : ∀ t < s, mid[t]? = some (tableEntry p h apps seed j t) := by
    intro t ht
    have ht' : 1+t < w.length := by omega
    change ((w.drop 1).take s)[t]? = _
    rw [List.getElem?_take, ite_eq_left ht, List.getElem?_drop]
    have htab : tableEntry p h apps seed j t = (w[t+1]?).getD Tag.b :=
      tableEntry_normal hi b hb t
    rw [htab]
    rw [Nat.add_comm t 1, List.getElem?_eq_getElem ht']
    rfl
  have hnorm := normal_samples_assembled (b:=b) (p:=p) (s:=s)
    (tableEntry p h apps seed) mid hp hi hs hb hfactor.2 hmid
  change samples (guardedK p) (phase p i) (normalCount p s i b)
      (physical d (compiledP p h apps seed) b) =
    Tag.b :: (mid ++ List.replicate m Tag.b) at hnorm
  rw [hnorm]
  exact hfactor.1.symm

theorem normal_traceN {p h i : Nat} {apps : Nat → List Bool} {seed : List Bool} {b : Block}
    (hp : 2 ≤ p) (hi : i < p) (hb : b.1 ≠ .halt) (bs : List Block) :
    TraceN (guardedK p) (compile p h apps seed) (normalCount p (guardedRows p apps seed) i b)
      (compiledOcc p h apps seed i (b::bs))
      (compiledOcc p h apps seed (nextInstr p i b.1)
        (bs ++ normalOutput p h apps seed i (whichTrack p i b) b)) := by
  let d := guardedD p
  let k := guardedK p
  let s := guardedRows p apps seed
  let P := compiledP p h apps seed
  let u := compile p h apps seed
  let n := normalCount p s i b
  let z := phase p i
  let tail := physicalWord d P bs
  let w := physical d P b
  have hd : 48 ≤ d := guardedD_ge hp
  have hdk : k+1=d := guardedK_add_one hp
  have hslarge : 2*d+3 ≤ s-1 := guardedRows_large hp apps seed
  have hs : 0 < s := by omega
  have hn : n ≥ s+3 := by
    change s+normalExtra p i b.1 ≥ s+3
    have hh := normalExtra_ge p i b.1
    omega
  have hplen : P.length = clockD p*s := compiledP_length p h apps seed
  have hgeo := normal_geometry hp hi hs hb hplen
  change z<d ∧ z+(n-1)*d < w.length ∧ w.length ≤ z+n*d ∧
    z+n*d-w.length = phase p (nextInstr p i b.1) at hgeo
  obtain ⟨hz, hlast, hcover, hover⟩ := hgeo
  have hroom : k+1 ≤ tail.length+n-1 := by rw [hdk]; omega
  have tr := traverseN k u w z n tail (by omega)
    (by simpa only [hdk] using hlast) (by simpa only [hdk] using hcover) hroom
  rw [hdk, hover] at tr
  have hnorm : samples k z n w =
      tokenWord d (normalOutput p h apps seed i (whichTrack p i b) b) :=
    compiled_normal_samples hp hi hb
  have hexp : P=u++[Tag.b] := compiledP_append hp
  rw [hnorm, flatMap_appendant_tokenWord, ← hexp] at tr
  have hstart : compiledOcc p h apps seed i (b::bs) = w.drop z ++ tail :=
    drop_physicalWord_cons d P b bs z (by
      have hwlen := physical_length d hd P b
      have h := leading_ge d b
      have hs' := leading_le d hd b
      change z ≤ (physical d P b).length
      rw [hwlen]
      omega)
  rw [hstart]
  change TraceN k u n (w.drop z ++ tail)
    ((physicalWord d P (bs ++ normalOutput p h apps seed i (whichTrack p i b) b)).drop
      (phase p (nextInstr p i b.1)))
  rw [show physicalWord d P (bs ++ normalOutput p h apps seed i (whichTrack p i b) b) =
    tail ++ physicalWord d P (normalOutput p h apps seed i (whichTrack p i b) b) from
      List.flatMap_append]
  exact tr

theorem compiled_bootstrap_samples {p : Nat} (h : Nat) (apps : Nat → List Bool) (seed : List Bool)
    (hp : 2 ≤ p) :
    samples (guardedK p) 0 (guardedRows p apps seed-1)
      ((compiledP p h apps seed).drop (2*guardedD p-2)) =
    tokenWord (guardedD p) (bootstrapOutput p apps seed) := by
  let d := guardedD p
  let s := guardedRows p apps seed
  let w := tokenWord d (bootstrapOutput p apps seed)
  have hlen : w.length=s-1 := bootstrapOutput_length hp apps seed
  have ho : ∀ i < s-1, w[i]? = some (tableEntry p h apps seed (clockD p-2) (i+1)) := by
    intro i hi
    have hi' : i<w.length := by omega
    rw [show clockD p=guardedD p by rfl, tableEntry_bootstrap]
    change w[i]? = some (w[i]?.getD Tag.b)
    rw [List.getElem?_eq_getElem hi']
    rfl
  exact bootstrap_samples_assembled (p:=p) (s:=s) (tableEntry p h apps seed) w hp hlen ho

/-- Bootstrap starts at row 1 and exits into the first normal block at its
instruction-zero entry offset. -/
theorem bootstrap_traceN {p : Nat} (h : Nat) (apps : Nat → List Bool) (seed : List Bool)
    (hp : 2 ≤ p) :
    TraceN (guardedK p) (compile p h apps seed) (guardedRows p apps seed-1)
      (((compile p h apps seed) ++ [Tag.b]).drop (2*guardedK p))
      (compiledOcc p h apps seed 0 (bootstrapOutput p apps seed)) := by
  let d := guardedD p
  let k := guardedK p
  let s := guardedRows p apps seed
  let P := compiledP p h apps seed
  let u := compile p h apps seed
  let n := s-1
  let w := P.drop (2*d-2)
  have hd : 48 ≤ d := guardedD_ge hp
  have hdk : k+1=d := guardedK_add_one hp
  have hslarge : 2*d+3 ≤ s-1 := guardedRows_large hp apps seed
  have hplen : P.length=d*s := compiledP_length p h apps seed
  have htwo : d*2 ≤ d*s := Nat.mul_le_mul_left d (by omega)
  have hlw : w.length = (s-2)*d+2 := by
    change (P.drop (2*d-2)).length = (s-2)*d+2
    rw [List.length_drop, hplen, Nat.mul_comm (s-2) d, Nat.mul_sub_left_distrib, Nat.mul_comm d 2]
    rw [Nat.mul_comm d 2] at htwo
    omega
  have hn' : 0 < n := by omega
  have hn : n*d = (s-2)*d+d := by
    change (s-1)*d = _
    rw [show s-1=(s-2)+1 by omega, Nat.succ_mul]
  have hlast : 0+(n-1)*d < w.length := by
    rw [Nat.zero_add, show n-1=s-2 by omega, hlw]
    omega
  have hcover : w.length ≤ 0+n*d := by rw [Nat.zero_add, hlw, hn]; omega
  have hover : 0+n*d-w.length = phase p 0 := by
    rw [Nat.zero_add, hlw, hn, phase_zero]
    change (s-2)*d+d-((s-2)*d+2)=d-2
    omega
  have hroom : k+1 ≤ ([] : List Tag).length+n-1 := by rw [hdk]; simp only [List.length_nil]; omega
  have tr := traverseN k u w 0 n [] hn'
    (by simpa only [hdk] using hlast) (by simpa only [hdk] using hcover) hroom
  rw [hdk, hover] at tr
  have hnorm : samples k 0 n w = tokenWord d (bootstrapOutput p apps seed) :=
    compiled_bootstrap_samples h apps seed hp
  have hexp : P=u++[Tag.b] := compiledP_append hp
  rw [hnorm, flatMap_appendant_tokenWord, ← hexp] at tr
  rw [← hexp, show 2*k=2*d-2 by omega]
  change TraceN k u n w ((physicalWord d P (bootstrapOutput p apps seed)).drop (phase p 0))
  simpa only [List.drop_zero, List.append_nil, List.nil_append] using tr

end PCP4
