import PCP4Sampling

namespace PCP4

private theorem appendants_of_b_run (u : List Tag) (n : Nat) :
    (List.replicate n Tag.b).flatMap (appendant u) = List.replicate n Tag.b := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, List.flatMap_cons, ih]
    rfl

/-- Legal traversal of a physical block at the opposite parity to its
leading padding. Every read is b and the exact physical overrun is retained. -/
theorem physical_walk_b {p s z : Nat} (tr : Nat → Nat → Tag) (u : List Tag)
    (b : Block) (tail : List Tag)
    (hp : 2 ≤ p) (hs : 2*clockD p+3 ≤ s)
    (htr : ∀ j, j%2=1 → ∀ r, tr j r = Tag.b)
    (hz : z < clockD p) (hopp : z%2 ≠ (leading (clockD p) b)%2) :
    let d := clockD p
    let P := assemble d s tr
    let W := physical d P b
    let n := coverCount d W.length z
    TraceN (d-1) u n ((W ++ tail).drop z)
      ((tail ++ List.replicate n Tag.b).drop (overrun d W.length z)) := by
  dsimp only
  let d := clockD p
  let P := assemble d s tr
  let W := physical d P b
  let n := coverCount d W.length z
  change TraceN (d-1) u n ((W ++ tail).drop z)
    ((tail ++ List.replicate n Tag.b).drop (overrun d W.length z))
  have hd : 48 ≤ d := clockD_ge hp
  have hdk : d-1+1 = d := by omega
  obtain ⟨hlz, hsn, hlast, hcover, _⟩ :=
    physical_cover_geometry b hp (show 0<s by omega) hz (assemble_length d s tr)
  change z < W.length at hlz
  change s ≤ n at hsn
  change z+(n-1)*d < W.length at hlast
  change W.length ≤ z+n*d at hcover
  have hsamp : samples (d-1) z n W = List.replicate n Tag.b :=
    odd_samples_assembled tr hp htr hopp hlast
  have room : d-1+1 ≤ tail.length+n-1 := by rw [hdk]; omega
  have steps := traverseN (d-1) u W z n tail (show 0<n by omega)
    (by simpa only [hdk] using hlast) (by simpa only [hdk] using hcover) room
  rw [hdk, hsamp, appendants_of_b_run] at steps
  rw [List.drop_append_of_le_length (Nat.le_of_lt hlz)]
  exact steps

/-- At odd entry parity, an ordinary block emits only b, and the next
entry offset remains in range and odd. -/
theorem physical_odd_walk {p s z : Nat} (tr : Nat → Nat → Tag) (u : List Tag)
    (b : Block) (tail : List Tag)
    (hp : 2 ≤ p) (hs : 2*clockD p+3 ≤ s)
    (htr : ∀ j, j%2=1 → ∀ r, tr j r = Tag.b)
    (hz : z < clockD p) (ho : z%2 = 1) (hb : b.1 ≠ .halt) :
    let d := clockD p
    let P := assemble d s tr
    ∃ (z' out : Nat), z' < d ∧ z'%2=1 ∧
      Trace (d-1) u ((physical d P b ++ tail).drop z)
        ((tail ++ List.replicate out Tag.b).drop z') := by
  dsimp only
  let d := clockD p
  let P := assemble d s tr
  let W := physical d P b
  let n := coverCount d W.length z
  let z' := overrun d W.length z
  have hs' : 0 < s := by omega
  have hnext : z' < d :=
    (physical_cover_geometry b hp hs' hz (assemble_length d s tr)).2.2.2.2
  have hodd : z'%2 = 1 :=
    physical_normal_odd_overrun hp hs' hz (assemble_length d s tr) hb ho
  have hopp : z%2 ≠ (leading d b)%2 := by rw [ho, normal_leading_mod_two hb]; decide
  exact ⟨z', n, hnext, hodd, (physical_walk_b tr u b tail hp hs htr hz hopp).trace⟩

/-- Processing the halt block switches the sampling parity from even to
odd and appends only b. -/
theorem physical_halt_walk {p s z : Nat} (tr : Nat → Nat → Tag) (u : List Tag)
    (v : Bool) (tail : List Tag)
    (hp : 2 ≤ p) (hs : 2*clockD p+3 ≤ s)
    (htr : ∀ j, j%2=1 → ∀ r, tr j r = Tag.b)
    (hz : z < clockD p) (he : z%2 = 0) :
    let d := clockD p
    let P := assemble d s tr
    ∃ (z' out : Nat), z' < d ∧ z'%2=1 ∧
      Trace (d-1) u ((physical d P (.halt,v) ++ tail).drop z)
        ((tail ++ List.replicate out Tag.b).drop z') := by
  dsimp only
  let d := clockD p
  let P := assemble d s tr
  let b : Block := (.halt,v)
  let W := physical d P b
  let n := coverCount d W.length z
  let z' := overrun d W.length z
  have hs' : 0 < s := by omega
  have hnext : z' < d :=
    (physical_cover_geometry b hp hs' hz (assemble_length d s tr)).2.2.2.2
  have hodd : z'%2 = 1 :=
    physical_halt_even_overrun v hp hs' hz (assemble_length d s tr) he
  have hopp : z%2 ≠ (leading d b)%2 := by
    rw [he]
    change 0 ≠ (leading d (.halt,v))%2
    rw [halt_leading_mod_two p v]
    decide
  exact ⟨z', n, hnext, hodd, (physical_walk_b tr u b tail hp hs htr hz hopp).trace⟩

/-- In odd sampling mode, finitely many pending ordinary blocks can be
swept away to a pure b tail, regardless of how many b's already follow. -/
theorem physical_odd_chain {p s : Nat} (tr : Nat → Nat → Tag) (u : List Tag)
    (bs : List Block) (z m : Nat)
    (hp : 2 ≤ p) (hs : 2*clockD p+3 ≤ s)
    (htr : ∀ j, j%2=1 → ∀ r, tr j r = Tag.b)
    (hz : z < clockD p) (ho : z%2=1) (hb : ∀ b ∈ bs, b.1 ≠ .halt) :
    let d := clockD p
    let P := assemble d s tr
    ∃ n, Trace (d-1) u ((physicalWord d P bs ++ List.replicate m Tag.b).drop z)
      (List.replicate n Tag.b) := by
  induction bs generalizing z m with
  | nil =>
    refine ⟨m-z, ?_⟩
    simp only [physicalWord, List.flatMap_nil, List.nil_append, List.drop_replicate]
    exact .nil _
  | cons b bs ih =>
    let d := clockD p
    let P := assemble d s tr
    let tail := physicalWord d P bs ++ List.replicate m Tag.b
    obtain ⟨z', out, hz', ho', walk⟩ :=
      physical_odd_walk tr u b tail hp hs htr hz ho (hb _ (by simp))
    obtain ⟨n, rem⟩ := ih z' (m+out) hz' ho' (fun c hc => hb _ (List.mem_cons_of_mem _ hc))
    have endEq : tail ++ List.replicate out Tag.b =
        physicalWord d P bs ++ List.replicate (m+out) Tag.b := by
      simp only [tail, List.append_assoc, replicate_append_replicate]
    rw [endEq] at walk
    refine ⟨n, ?_⟩
    change Trace (d-1) u ((physicalWord d P (b::bs) ++ List.replicate m Tag.b).drop z) _
    rw [show physicalWord d P (b::bs) = physical d P b ++ physicalWord d P bs by rfl,
      List.append_assoc]
    exact walk.trans rem

/-- A halt block at an even offset is read safely, switches to odd mode,
and sweeps the remaining ordinary blocks into a pure b queue. -/
theorem physical_halt_chain {p s : Nat} (tr : Nat → Nat → Tag) (u : List Tag)
    (v : Bool) (bs : List Block) (z : Nat)
    (hp : 2 ≤ p) (hs : 2*clockD p+3 ≤ s)
    (htr : ∀ j, j%2=1 → ∀ r, tr j r = Tag.b)
    (hz : z < clockD p) (he : z%2=0) (hb : ∀ b ∈ bs, b.1 ≠ .halt) :
    let d := clockD p
    let P := assemble d s tr
    ∃ n, Trace (d-1) u ((physicalWord d P ((.halt,v)::bs)).drop z)
      (List.replicate n Tag.b) := by
  let d := clockD p
  let P := assemble d s tr
  obtain ⟨z', out, hz', ho', walk⟩ :=
    physical_halt_walk tr u v (physicalWord d P bs) hp hs htr hz he
  obtain ⟨n, rem⟩ := physical_odd_chain tr u bs z' out hp hs htr hz' ho' hb
  exact ⟨n, walk.trans rem⟩

/-- If the queue is in the positive length congruence class, the pure b
tail left by a halt block drains to the singleton b. -/
theorem reaches_of_halt_blocks {p s q : Nat} (tr : Nat → Nat → Tag) (u : List Tag)
    (v : Bool) (bs : List Block) (z : Nat)
    (hp : 2 ≤ p) (hs : 2*clockD p+3 ≤ s)
    (htr : ∀ j, j%2=1 → ∀ r, tr j r = Tag.b)
    (hz : z < clockD p) (he : z%2=0) (hb : ∀ b ∈ bs, b.1 ≠ .halt)
    (hu : u.length = (clockD p-1)*q)
    (form : ∃ a : Nat,
      ((physicalWord (clockD p) (assemble (clockD p) s tr) ((.halt,v)::bs)).drop z).length
        = 1+(clockD p-1)*a) :
    Reaches (clockD p-1) u ((physicalWord (clockD p) (assemble (clockD p) s tr)
      ((.halt,v)::bs)).drop z) := by
  have hd := clockD_ge hp
  obtain ⟨_, walk⟩ := physical_halt_chain tr u v bs z hp hs htr hz he hb
  exact reaches_of_trace_to_all_b (by omega) hu form walk

end PCP4
