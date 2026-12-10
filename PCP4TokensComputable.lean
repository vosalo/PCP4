import PCP4Tokens
import PCP4Alphabet
import Mathlib.Tactic.FinCases

namespace PCP4

private def kindEquiv : Kind ≃ Fin 5 where
  toFun
    | .bit false => 0
    | .bit true => 1
    | .pad1 => 2
    | .pad2 => 3
    | .halt => 4
  invFun i :=
    match i.val with
    | 0 => .bit false
    | 1 => .bit true
    | 2 => .pad1
    | 3 => .pad2
    | _ => .halt
  left_inv t := by
    cases t with
    | bit x => cases x <;> rfl
    | pad1 | pad2 | halt => rfl
  right_inv i := by fin_cases i <;> rfl

instance : Primcodable Kind := Primcodable.ofEquiv (Fin 5) kindEquiv
instance : Finite Kind := Finite.of_injective kindEquiv kindEquiv.injective

private def blockIndex (b : Block) : Fin 10 :=
  ⟨2*(kindEquiv b.1).val + (if b.2 then 1 else 0), by
    have hh := (kindEquiv b.1).isLt
    split <;> omega⟩

instance : Finite Block := Finite.of_injective blockIndex (by
  intro ⟨t,v⟩ ⟨t',v'⟩ h
  have hn := congrArg Fin.val h
  change 2*(kindEquiv t).val + (if v then 1 else 0) =
    2*(kindEquiv t').val + (if v' then 1 else 0) at hn
  have ht : t = t' := kindEquiv.injective (Fin.ext (by
    cases v <;> cases v' <;> simp at hn <;> omega))
  have hv : v = v' := by
    cases v <;> cases v' <;> simp at hn <;> first | rfl | omega
  exact Prod.ext ht hv)

theorem kindWordLength_primrec (d : Nat) : Primrec (kindWordLength d) := by
  let f : Kind × Nat → Nat := fun q => tokenLength d q.1 + q.2
  have p : Primrec f :=
    Primrec.nat_add.comp ((Primrec.dom_finite (tokenLength d)).comp Primrec.fst) Primrec.snd
  have pp := Primrec.list_foldr (Primrec.id : Primrec (@id (List Kind))) (Primrec.const 0)
    (p.comp Primrec.snd : Primrec (fun x : List Kind × (Kind × Nat) => f x.2)).to₂
  apply pp.of_eq
  intro ks
  induction ks with
  | nil => rfl
  | cons t ts ih =>
    change tokenLength d t + ts.foldr (fun a n => tokenLength d a + n) 0 =
      tokenLength d t + kindWordLength d ts
    exact congrArg (tokenLength d t + ·) ih

theorem padLength_primrec (d : Nat) : Primrec (padLength d) :=
  Primrec.nat_add.comp (kindWordLength_primrec d) (Primrec.const _)

theorem count2_primrec (d : Nat) : Primrec (count2 d) :=
  Primrec.nat_mod.comp (Primrec.nat_mul.comp Primrec.id (Primrec.const _)) (Primrec.const _)

theorem count1_primrec (d : Nat) : Primrec (count1 d) :=
  Primrec.nat_div.comp
    (Primrec.nat_sub.comp Primrec.id
      (Primrec.nat_mul.comp (Primrec.const _) (count2_primrec d))) (Primrec.const _)

theorem replicate_primrec_fixed {α : Type _} [Primcodable α] (a : α) :
    Primrec (fun n => List.replicate n a) :=
  (Primrec.list_map Primrec.list_range (Primrec₂.const a)).of_eq fun n => by simp

theorem layout_primrec (d : Nat) : Primrec₂ (layout d) := by
  let α := Nat × List Kind
  let residual : α → Nat := fun p => p.1 - padLength d p.2
  have pr : Primrec residual :=
    Primrec.nat_sub.comp Primrec.fst ((padLength_primrec d).comp Primrec.snd)
  have p1 : Primrec (fun x : α => List.replicate (count1 d (residual x)) Kind.pad1) :=
    (replicate_primrec_fixed Kind.pad1).comp ((count1_primrec d).comp pr)
  have p2 : Primrec (fun x : α => List.replicate (count2 d (residual x)) Kind.pad2) :=
    (replicate_primrec_fixed Kind.pad2).comp ((count2_primrec d).comp pr)
  exact (Primrec.list_append.comp (Primrec.list_append.comp
    (Primrec.list_append.comp (Primrec.list_append.comp (Primrec.const [Kind.pad1])
      Primrec.snd) p1) p2) (Primrec.const [Kind.pad1])).to₂

theorem choose_primrec (d : Nat) : Primrec₂ (choose d) := by
  let α := Nat × Kind
  let q : α → Nat := fun x => (x.1 + leading d (x.2,false)) % (d-1)
  have pg : Primrec (fun t : Kind => leading d (t,false)) := Primrec.dom_finite _
  have pq : Primrec q :=
    Primrec.nat_mod.comp (Primrec.nat_add.comp Primrec.fst (pg.comp Primrec.snd))
      (Primrec.const _)
  have hit : PrimrecPred (fun x : α => q x = 0) := Primrec.eq.comp pq (Primrec.const _)
  have yes : Primrec (fun x : α => (x.2,true)) := Primrec.snd.pair (Primrec.const _)
  have no : Primrec (fun x : α => (x.2,false)) := Primrec.snd.pair (Primrec.const _)
  apply (Primrec.ite hit yes no).to₂.of_eq
  intro b t
  change (if (b + leading d (t,false)) % (d-1) = 0 then (t,true) else (t,false)) =
    choose d b t
  by_cases hh : (b + leading d (t,false)) % (d-1) = 0 <;> simp [hh, choose]

theorem spell_primrec (d : Nat) : Primrec₂ (spell d) := by
  let α := Nat × List Kind
  have seq : Primrec (fun x : α => List.range x.2.length) :=
    Primrec.list_range.comp (Primrec.list_length.comp Primrec.snd)
  have first : Primrec (fun q : α × Nat => q.1.2.take q.2) :=
    Primrec.list_take.comp Primrec.snd (Primrec.snd.comp Primrec.fst)
  have selected : Primrec (fun q : α × Nat => (q.1.2[q.2]?).getD Kind.pad1) := by
    have hh := (Primrec.list_getD Kind.pad1).comp (Primrec.snd.comp
      (Primrec.fst : Primrec (Prod.fst : α × Nat → α))) Primrec.snd
    exact hh.of_eq (fun _ => List.getD_eq_getElem?_getD)
  have offset : Primrec (fun q : α × Nat =>
      q.1.1 + kindWordLength d (q.1.2.take q.2)) :=
    Primrec.nat_add.comp (Primrec.fst.comp Primrec.fst)
      ((kindWordLength_primrec d).comp first)
  have cb := (choose_primrec d).comp offset selected
  exact (Primrec.list_map seq cb.to₂).to₂.of_eq fun b ks => (spell_range d b ks).symm

theorem padded_primrec (d : Nat) :
    Primrec (fun x : Nat × Nat × List Kind => padded d x.1 x.2.1 x.2.2) :=
  (spell_primrec d).comp (Primrec.fst.comp Primrec.snd)
    ((layout_primrec d).comp Primrec.fst (Primrec.snd.comp Primrec.snd))

/-- The spelled token has a fixed deletion parameter, so its body is a map
from a finite domain. -/
theorem tokenWord_primrec (d : Nat) : Primrec (tokenWord d) :=
  Primrec.list_flatMap Primrec.id ((Primrec.dom_finite (token d)).comp Primrec.snd).to₂

theorem fixed_padded_primrec (d : Nat) :
    Primrec (fun x : Nat × Nat × List Kind => padded d x.1 x.2.1 x.2.2) := padded_primrec d

theorem fixed_tokenWord_primrec (d : Nat) : Primrec (tokenWord d) := tokenWord_primrec d

end PCP4
