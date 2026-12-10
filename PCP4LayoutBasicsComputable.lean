import PCP4LayoutBasics
import PCP4Tracks
import PCP4TokensComputable

namespace PCP4

theorem fixed_slot_primrec : Primrec slot := by
  let f : Fin 24 → Option Block := fun j => slot j.val
  let rem : Nat → Fin 24 := fun n => ⟨n % 24, Nat.mod_lt _ (by decide)⟩
  have hr : Primrec rem :=
    Primrec.fin_val_iff.mp (Primrec.nat_mod.comp Primrec.id (Primrec.const 24))
  apply ((Primrec.dom_finite f).comp hr).of_eq
  intro j
  simp only [f, rem, slot, Nat.mod_mod]

theorem fixed_slotPC_primrec (p : Nat) : Primrec (slotPC p) := by
  exact Primrec.nat_sub.comp (Primrec.const (p-1))
    (Primrec.nat_div.comp Primrec.id (Primrec.const 24))

theorem fixed_guardedRows_primrec (p : Nat) (apps : Nat → List Bool) :
    Primrec (guardedRows p apps) := by
  let d := guardedD p
  let c := ((List.range p).map (fun i => (apps i).length)).sum
  have pl : Primrec (fun seed : List Bool => seed.length) :=
    Primrec.list_length
  have bc : Primrec (fun seed : List Bool => seed.length+1+c) :=
    Primrec.nat_add.comp (Primrec.nat_add.comp pl (Primrec.const 1)) (Primrec.const c)
  have f : Primrec (fun seed : List Bool =>
      2*d+3+(4*d+1)*(seed.length+1+c)+2*(3*d+1)+(3*d)*(4*d+1)) :=
    Primrec.nat_add.comp
      (Primrec.nat_add.comp
        (Primrec.nat_add.comp (Primrec.const (2*d+3))
          (Primrec.nat_mul.comp (Primrec.const (4*d+1)) bc))
        (Primrec.const (2*(3*d+1)))) (Primrec.const ((3*d)*(4*d+1)))
  exact Primrec.nat_add.comp (Primrec.const 1)
    (Primrec.nat_mul.comp (Primrec.const (guardedK p)) f)

theorem fixed_wanted_primrec (h : Nat) (apps : Nat → List Bool) (apppr : Primrec apps) :
    Primrec (fun x : Nat × Kind => wanted h apps x.1 x.2) := by
  let X := Nat × Kind
  have bit : PrimrecPred (fun x : X => x.2 = Kind.bit true) :=
    Primrec.eq.comp Primrec.snd (Primrec.const _)
  have atH : PrimrecPred (fun x : X => x.1 = h) :=
    Primrec.eq.comp Primrec.fst (Primrec.const h)
  have pk : Primrec Kind.bit := Primrec.dom_bool _
  have seq : Primrec (fun x : X => (apps x.1).map Kind.bit) :=
    Primrec.list_map (apppr.comp Primrec.fst) (pk.comp Primrec.snd).to₂
  apply (Primrec.ite bit (Primrec.ite atH (Primrec.const [Kind.halt]) seq)
    (Primrec.const [])).of_eq
  intro x
  rcases x with ⟨i,t⟩
  cases t with
  | bit v => cases v <;> simp [wanted]
  | pad1 | pad2 | halt => simp [wanted]

theorem fixed_normalExtra_primrec (p : Nat) :
    Primrec (fun x : Nat × Kind => normalExtra p x.1 x.2) := by
  let X := Nat × Kind
  let isBit : Kind → Bool := fun t => match t with | .bit _ => true | _ => false
  let other : Kind → Nat := fun t => if t = .pad2 then 4 else 3
  have bit : Primrec (fun x : X => isBit x.2) :=
    (Primrec.dom_finite isBit).comp Primrec.snd
  have early : PrimrecPred (fun x : X => x.1+1<p) :=
    Primrec.nat_lt.comp (Primrec.nat_add.comp Primrec.fst (Primrec.const 1)) (Primrec.const p)
  have q : Primrec (fun x : X => other x.2) :=
    (Primrec.dom_finite other).comp Primrec.snd
  apply (Primrec.cond bit (Primrec.ite early (Primrec.const 3) (Primrec.const 4)) q).of_eq
  intro x
  rcases x with ⟨i,t⟩
  cases t <;> simp [isBit, other, normalExtra]

end PCP4
