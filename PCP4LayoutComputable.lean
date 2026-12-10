import PCP4LayoutBasicsComputable
import PCP4Layout
import PCP4TokensComputable
import PCP4BinaryComputable

namespace PCP4

theorem fixed_bootstrapOutput_primrec (p : Nat) (apps : Nat → List Bool) :
    Primrec (bootstrapOutput p apps) := by
  have rise : Primrec (fun seed => guardedRows p apps seed - 1) :=
    Primrec.nat_sub.comp (fixed_guardedRows_primrec p apps) (Primrec.const 1)
  have kinds : Primrec (fun seed : List Bool => seed.map Kind.bit) :=
    Primrec.list_map Primrec.id ((Primrec.dom_finite Kind.bit).comp Primrec.snd).to₂
  exact (fixed_padded_primrec (guardedD p)).comp
    (rise.pair ((Primrec.const _).pair kinds))

theorem fixed_normalOutput_primrec (p h : Nat) (apps : Nat → List Bool)
    (apppr : Primrec apps) :
    Primrec (fun x : List Bool × Nat × Nat × Block =>
      normalOutput p h apps x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  let X := List Bool × Nat × Nat × Block
  have seed : Primrec (fun x : X => x.1) := Primrec.fst
  have pc : Primrec (fun x : X => x.2.1) := Primrec.fst.comp Primrec.snd
  have j : Primrec (fun x : X => x.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have b : Primrec (fun x : X => x.2.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have t : Primrec (fun x : X => x.2.2.2.1) := Primrec.fst.comp b
  have extra : Primrec (fun x : X => normalExtra p x.2.1 x.2.2.2.1) :=
    (fixed_normalExtra_primrec p).comp (pc.pair t)
  have target : Primrec (fun x : X => guardedRows p apps x.1 + normalExtra p x.2.1 x.2.2.2.1) :=
    Primrec.nat_add.comp ((fixed_guardedRows_primrec p apps).comp seed) extra
  have want : Primrec (fun x : X => wanted h apps x.2.1 x.2.2.2.1) :=
    (fixed_wanted_primrec h apps apppr).comp (pc.pair t)
  exact (fixed_padded_primrec (guardedD p)).comp (target.pair (j.pair want))

theorem fixed_tableEntry_primrec (p h : Nat) (apps : Nat → List Bool) (apppr : Primrec apps) :
    Primrec (fun x : List Bool × Nat × Nat => tableEntry p h apps x.1 x.2.1 x.2.2) := by
  let X := List Bool × Nat × Nat
  have seed : Primrec (fun x : X => x.1) := Primrec.fst
  have j : Primrec (fun x : X => x.2.1) := Primrec.fst.comp Primrec.snd
  have r : Primrec (fun x : X => x.2.2) := Primrec.snd.comp Primrec.snd
  have boot : Primrec (fun x : X => tokenWord (guardedD p) (bootstrapOutput p apps x.1)) :=
    (fixed_tokenWord_primrec (guardedD p)).comp ((fixed_bootstrapOutput_primrec p apps).comp seed)
  have bootentry : Primrec (fun x : X =>
      ((tokenWord (guardedD p) (bootstrapOutput p apps x.1))[x.2.2-1]?).getD .b) :=
    Primrec.option_getD.comp
      (Primrec.list_getElem?.comp boot (Primrec.nat_sub.comp r (Primrec.const 1)))
      (Primrec.const _)
  have atBoot : PrimrecPred (fun x : X => x.2.1 = guardedD p - 2) :=
    Primrec.eq.comp j (Primrec.const _)
  have rowZero : PrimrecPred (fun x : X => x.2.2 = 0) :=
    Primrec.eq.comp r (Primrec.const 0)
  have bootColumn := Primrec.ite rowZero (Primrec.const Tag.c) bootentry
  have getSlot : Primrec (fun x : X => slot x.2.1) := fixed_slot_primrec.comp j
  have someColumn : Primrec₂ (fun (x : X) (b : Block) =>
      ((tokenWord (guardedD p) (normalOutput p h apps x.1 (slotPC p x.2.1) x.2.1 b))[x.2.2+1]?).getD .b) := by
    have seed' := seed.comp (@Primrec.fst X Block _ _)
    have j' := j.comp (@Primrec.fst X Block _ _)
    have r' := r.comp (@Primrec.fst X Block _ _)
    have pc' := (fixed_slotPC_primrec p).comp j'
    have bout := (fixed_normalOutput_primrec p h apps apppr).comp
      (seed'.pair (pc'.pair (j'.pair (@Primrec.snd X Block _ _))))
    have enc := (fixed_tokenWord_primrec (guardedD p)).comp bout
    exact (Primrec.option_getD.comp
      (Primrec.list_getElem?.comp enc (Primrec.nat_add.comp r' (Primrec.const 1)))
      (Primrec.const _)).to₂
  exact Primrec.ite atBoot bootColumn
    ((Primrec.option_casesOn getSlot (Primrec.const Tag.b) someColumn).of_eq
      (fun x => by cases slot x.2.1 <;> rfl))

theorem fixed_compiledP_primrec (p h : Nat) (apps : Nat → List Bool) (apppr : Primrec apps) :
    Primrec (compiledP p h apps) := by
  have span : Primrec (fun w => List.range (guardedD p * guardedRows p apps w)) :=
    Primrec.list_range.comp
      (Primrec.nat_mul.comp (Primrec.const _) (fixed_guardedRows_primrec p apps))
  have entry : Primrec₂ (fun (w : List Bool) (n : Nat) =>
      tableEntry p h apps w (n % guardedD p) (n / guardedD p)) := by
    have md : Primrec (fun x : List Bool × Nat => x.2 % guardedD p) :=
      Primrec.nat_mod.comp Primrec.snd (Primrec.const _)
    have dv : Primrec (fun x : List Bool × Nat => x.2 / guardedD p) :=
      Primrec.nat_div.comp Primrec.snd (Primrec.const _)
    exact ((fixed_tableEntry_primrec p h apps apppr).comp
      (Primrec.fst.pair (md.pair dv))).to₂
  exact Primrec.list_map span entry

/-- Primitive-recursiveness of the actual finite compiler, in the seed
of any fixed cyclic program with a primitive recursive appendant table. -/
theorem fixed_compile_primrec (p h : Nat) (apps : Nat → List Bool) (apppr : Primrec apps) :
    Primrec (compile p h apps) := by
  have prod := fixed_compiledP_primrec p h apps apppr
  have n := Primrec.nat_sub.comp (Primrec.list_length.comp prod) (Primrec.const 1)
  exact Primrec.list_take.comp n prod

end PCP4
