import PCP4Tokens
import PCP4Walk
import PCP4Tracks

namespace PCP4

/-- A list recording the first `n` valid samples at stride `d`. -/
def SampleProfile (d z n : Nat) (w out : List Tag) : Prop :=
  out.length = n ∧ ∀ i < n, out[i]? = w[z + i*d]? ∧ z + i*d < w.length

theorem SampleProfile.samples_eq {k z n : Nat} {w out : List Tag}
    (h : SampleProfile (k+1) z n w out) : samples k z n w = out := by
  apply List.ext_getElem?
  intro i
  by_cases hi : i < n
  · obtain ⟨he, hn⟩ := h.2 i hi
    rw [samples_getElem? k z n w i hi, he, List.getElem?_eq_getElem hn]
    rfl
  · have hl : n ≤ i := by omega
    rw [List.getElem?_eq_none (by rw [samples_length]; exact hl),
      List.getElem?_eq_none (by rw [h.1]; exact hl)]

theorem sample_bound_from_last {d z n i : Nat} {w : List Tag}
    (hi : i < n) (hlast : z+(n-1)*d < w.length) :
    z+i*d < w.length := by
  have hh := Nat.mul_le_mul_right d (show i ≤ n-1 by omega)
  omega

/-- The first head is in the leading padding, then the interior track is sampled
in full, then all remaining sampled symbols are trailing padding. -/
theorem normal_sample_profile {d z r s m t : Nat} {pword track : List Tag}
    (hr : r ≤ z) (hz : z < d) (hp : pword.length = s*d)
    (ht : track.length = s)
    (htrack : ∀ i < s, track[i]? = pword[z-r + i*d]?)
    (hlast : z+(s+m)*d < d+r+pword.length+t) :
    SampleProfile d z (s+m+1)
      (List.replicate (d+r) Tag.b ++ pword ++ List.replicate t Tag.b)
      (Tag.b :: (track ++ List.replicate m Tag.b)) := by
  let w := List.replicate (d+r) Tag.b ++ pword ++ List.replicate t Tag.b
  have hlen : w.length = d+r+pword.length+t := by
    simp [w, Nat.add_assoc]
  refine ⟨by simp [ht], ?_⟩
  intro i hi
  have hiw : z+i*d < w.length := by
    apply sample_bound_from_last hi
    rw [hlen]
    simpa only [Nat.add_sub_cancel] using hlast
  refine ⟨?_, hiw⟩
  cases i with
  | zero =>
    change some Tag.b = w[z+0*d]?
    simp only [Nat.zero_mul, Nat.add_zero, w]
    have hprefix : z < (List.replicate (d+r) Tag.b).length := by
      simpa only [List.length_replicate] using (show z < d+r by omega)
    rw [List.append_assoc, List.getElem?_append_left hprefix]
    simp [show z < d+r by omega]
  | succ i =>
    change (track ++ List.replicate m Tag.b)[i]? = w[z+(i+1)*d]?
    have hcut : (List.replicate (d+r) Tag.b).length ≤ z+(i+1)*d := by
      simp only [List.length_replicate, Nat.succ_mul]
      omega
    have hindex : z+(i+1)*d-(List.replicate (d+r) Tag.b).length = z-r+i*d := by
      simp only [List.length_replicate, Nat.succ_mul]
      omega
    dsimp only [w]
    rw [List.append_assoc, List.getElem?_append_right hcut, hindex]
    by_cases h : i < s
    · have hp' : z-r+i*d < pword.length := by
        have hh := Nat.mul_le_mul_right d (show i+1 ≤ s by omega)
        rw [Nat.succ_mul] at hh
        omega
      rw [List.getElem?_append_left (by omega), List.getElem?_append_left hp', htrack i h]
    · have hp' : pword.length ≤ z-r+i*d := by
        have hh := Nat.mul_le_mul_right d (show s ≤ i by omega)
        omega
      have hm : i-track.length < m := by omega
      have ht' : z-r+i*d-pword.length < t := by
        rw [hlen, Nat.succ_mul] at hiw
        omega
      rw [List.getElem?_append_right (by omega), List.getElem?_append_right hp']
      simp [hm, ht']

/-- If the parity of the entry offset differs from that of the leading pad,
every interior sample is at an odd position in the appendant. -/
theorem odd_sample_profile {d z a t n : Nat} {pword : List Tag}
    (hd : d % 2 = 0) (hza : z % 2 ≠ a % 2)
    (hp : ∀ i < pword.length, i % 2 = 1 → pword[i]? = some Tag.b)
    (hlast : z+(n-1)*d < a+pword.length+t) :
    SampleProfile d z n
      (List.replicate a Tag.b ++ pword ++ List.replicate t Tag.b)
      (List.replicate n Tag.b) := by
  let w := List.replicate a Tag.b ++ pword ++ List.replicate t Tag.b
  have hlen : w.length = a+pword.length+t := by simp [w, Nat.add_assoc]
  refine ⟨List.length_replicate, ?_⟩
  intro i hi
  have hiw : z+i*d < w.length := sample_bound_from_last hi (by rw [hlen]; exact hlast)
  refine ⟨?_, hiw⟩
  rw [List.getElem?_replicate, ite_eq_left hi]
  change some Tag.b = w[z+i*d]?
  dsimp only [w]
  rw [List.append_assoc]
  by_cases ha : z+i*d < a
  · have hh : z+i*d < (List.replicate a Tag.b).length := by simpa using ha
    rw [List.getElem?_append_left hh]
    simp [ha]
  · have hh : (List.replicate a Tag.b).length ≤ z+i*d := by simp only [List.length_replicate]; omega
    rw [List.getElem?_append_right hh, List.length_replicate]
    by_cases hb : z+i*d-a < pword.length
    · have hz' : (z+i*d) % 2 = z % 2 := by
        rw [Nat.add_mod z (i*d) 2, Nat.mul_mod, hd, Nat.mul_zero, Nat.zero_mod, Nat.add_zero, Nat.mod_mod]
      have hsum : a + (z+i*d-a) = z+i*d := by omega
      have hodd : (z+i*d-a) % 2 = 1 := by
        by_cases hno : (z+i*d-a) % 2 = 1
        · exact hno
        · have hzero : (z+i*d-a) % 2 = 0 := by omega
          have hh' : (a + (z+i*d-a)) % 2 = a % 2 := by
            rw [Nat.add_mod a (z+i*d-a) 2, hzero, Nat.add_zero, Nat.mod_mod]
          rw [hsum, hz'] at hh'
          exact False.elim (hza hh')
      rw [List.getElem?_append_left hb, hp _ hb hodd]
    · rw [List.getElem?_append_right (by omega)]
      have ht : z+i*d-a-pword.length < t := by rw [hlen] at hiw; omega
      simp [ht]

/-- Initial suffix starts at row 1 in track `d-2`. -/
theorem bootstrap_sample_profile {d s : Nat} {pword out : List Tag}
    (hd : 2 ≤ d) (hlen : pword.length = s*d) (ho : out.length = s-1)
    (htrack : ∀ i < s-1, out[i]? = pword[(i+1)*d+(d-2)]?) :
    SampleProfile d 0 (s-1) (pword.drop (2*d-2)) out := by
  refine ⟨ho, ?_⟩
  intro i hi
  have hidx : (2*d-2)+(0+i*d) = (i+1)*d+(d-2) := by
    rw [Nat.succ_mul i d]
    omega
  have hh : (i+1+1)*d ≤ s*d := Nat.mul_le_mul_right d (by omega)
  rw [Nat.succ_mul] at hh
  constructor
  · rw [List.getElem?_drop, hidx]
    exact htrack i hi
  · rw [List.length_drop, hlen]
    omega

theorem flatMap_appendant_tokenWord (d : Nat) (u : List Tag) (bs : List Block) :
    (tokenWord d bs).flatMap (appendant u) = physicalWord d (u ++ [Tag.b]) bs := by
  change emitWord (u ++ [Tag.b]) (tokenWord d bs) = _
  exact emitWord_tokenWord d (u ++ [Tag.b]) bs

theorem drop_physicalWord_cons (d : Nat) (pword : List Tag) (b : Block) (bs : List Block)
    (r : Nat) (hr : r ≤ (physical d pword b).length) :
    (physicalWord d pword (b::bs)).drop r = (physical d pword b).drop r ++ physicalWord d pword bs := by
  change (physical d pword b ++ physicalWord d pword bs).drop r = _
  exact List.drop_append_of_le_length hr

/-- Read the interior of a padded token word and reattach the exterior sampled
`b`'s. The flanks may be longer than the number of exterior samples. -/
theorem reconstruct_sampled_word {d s m : Nat} {w : List Tag}
    (hd : 1 ≤ d) (hm : m ≤ d) (hdw : d ≤ w.length)
    (hlen : w.length = s+m+1)
    (hfirst : w.take d = List.replicate d Tag.b)
    (hlast : w.drop (w.length-d) = List.replicate d Tag.b) :
    Tag.b :: ((w.drop 1).take s ++ List.replicate m Tag.b) = w := by
  have hfirst' := congrArg (List.take 1) hfirst
  rw [List.take_take, List.take_replicate, Nat.min_eq_left hd] at hfirst'
  have hlast' := congrArg (List.drop (d-m)) hlast
  rw [List.drop_drop, List.drop_replicate,
    show w.length-d+(d-m)=1+s by omega, show d-(d-m)=m by omega] at hlast'
  have hmids := List.take_append_drop s (w.drop 1)
  rw [List.drop_drop, hlast'] at hmids
  change List.replicate 1 Tag.b ++ ((w.drop 1).take s ++ List.replicate m Tag.b) = w
  rw [hmids, ← hfirst', List.take_append_drop]

/-- In the assembled compiler word, the normal profile reads the prescribed
interior track, with one leading and the remaining trailing `b`'s. -/
theorem normal_samples_assembled {p s i : Nat} {b : Block}
    (tr : Nat → Nat → Tag) (mid : List Tag)
    (hp : 2 ≤ p) (hi : i < p) (hs : 0 < s) (hb : b.1 ≠ .halt)
    (hlen : mid.length = s)
    (hm : ∀ t < s, mid[t]? = some (tr (whichTrack p i b) t)) :
    samples (clockD p-1) (phase p i) (normalCount p s i b)
      (physical (clockD p) (assemble (clockD p) s tr) b) =
    Tag.b :: (mid ++ List.replicate (normalExtra p i b.1-1) Tag.b) := by
  let d := clockD p
  let z := phase p i
  let r := leading d b-d
  let m := normalExtra p i b.1-1
  let P := assemble d s tr
  have hd : 48 ≤ d := clockD_ge hp
  have hdk : d-1+1=d := by omega
  have hsplit : d+r=leading d b := Nat.add_sub_of_le (leading_ge d b)
  have hcnt : s+m+1=normalCount p s i b := by
    have h := normalExtra_ge p i b.1
    unfold m normalCount
    omega
  have hr : r ≤ z := by
    have he := (normal_bias (d := d) hb).2.1
    have hz' : 22 ≤ z := phase_ge hi
    change r ≤ 16 at he
    omega
  have hz : z < d := phase_lt hi
  have hplen : P.length=d*s := assemble_length d s tr
  have ht : ∀ t < s, mid[t]? = P[z-r+t*d]? := by
    intro t ht
    rw [hm t ht]
    exact (assemble_at tr (whichTrack_lt (b := b) hi) ht).symm
  have hlast :=
    (normal_geometry (b := b) hp hi hs hb hplen).2.1
  rw [← hcnt, Nat.add_sub_cancel] at hlast
  have hlast' : z+(s+m)*d < d+r+P.length+trailing d b := by
    rw [hsplit]
    simpa only [physical, List.length_append, List.length_replicate] using hlast
  have hprofile := normal_sample_profile hr hz (hplen.trans (Nat.mul_comm d s)) hlen ht hlast'
  rw [hcnt, hsplit] at hprofile
  apply SampleProfile.samples_eq
  change SampleProfile (d-1+1) z (normalCount p s i b) (physical d P b) _
  rw [hdk]
  exact hprofile

theorem odd_samples_assembled {p s z n : Nat} {b : Block}
    (tr : Nat → Nat → Tag) (hp : 2 ≤ p)
    (ho : ∀ j, j%2=1 → ∀ r, tr j r = Tag.b)
    (hz : z%2 ≠ (leading (clockD p) b)%2)
    (hlast : z+(n-1)*clockD p <
      (physical (clockD p) (assemble (clockD p) s tr) b).length) :
    samples (clockD p-1) z n (physical (clockD p) (assemble (clockD p) s tr) b) =
      List.replicate n Tag.b := by
  let d := clockD p
  let P := assemble d s tr
  have hpow : d % 2 = 0 := clockD_mod_two p
  have hd : 48 ≤ d := clockD_ge hp
  have hdk : d-1+1=d := by omega
  have hdiv : 2 ∣ d := Nat.dvd_iff_mod_eq_zero.mpr hpow
  have hodd : ∀ j < P.length, j%2 = 1 → P[j]? = some Tag.b := by
    intro j hj hodd
    rw [assemble_getElem? tr (by simpa only [P, assemble_length] using hj)]
    rw [ho (j%d) (by rwa [Nat.mod_mod_of_dvd j hdiv])]
  have hlast' : z+(n-1)*d < leading d b+P.length+trailing d b := by
    simpa only [physical, List.length_append, List.length_replicate] using hlast
  apply SampleProfile.samples_eq
  change SampleProfile (d-1+1) z n (physical d P b) _
  rw [hdk]
  exact odd_sample_profile hpow hz hodd hlast'

theorem bootstrap_samples_assembled {p s : Nat}
    (tr : Nat → Nat → Tag) (out : List Tag) (hp : 2 ≤ p)
    (hlen : out.length = s-1)
    (ho : ∀ i < s-1, out[i]? = some (tr (clockD p-2) (i+1))) :
    samples (clockD p-1) 0 (s-1) ((assemble (clockD p) s tr).drop (2*clockD p-2)) =
      out := by
  let d := clockD p
  have hd : 48 ≤ d := clockD_ge hp
  have hdk : d-1+1=d := by omega
  apply SampleProfile.samples_eq
  change SampleProfile (d-1+1) 0 (s-1) ((assemble d s tr).drop (2*d-2)) out
  rw [hdk]
  refine bootstrap_sample_profile (by omega) ((assemble_length d s tr).trans (Nat.mul_comm _ _))
    hlen ?_
  intro i hi
  rw [ho i hi]
  simpa only [Nat.add_comm ((i+1)*d) (d-2)] using
    (assemble_at tr (show d-2 < d by omega) (show i+1<s by omega)).symm

end PCP4
