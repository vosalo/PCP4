import PCP4Reduction
import PCP4Alphabet
import Mathlib.Computability.Partrec
import Mathlib.Tactic.FinCases

namespace PCP4

abbrev BinaryPair := List Bool × List Bool
abbrev BinaryInstance := List BinaryPair

def FourLegal (ps : BinaryInstance) : Prop :=
  ps.length = 4 ∧ ps.Nodup ∧ ∀ p ∈ ps, p.1 ≠ [] ∧ p.2 ≠ []

def FourSolvable (ps : BinaryInstance) : Prop := FourLegal ps ∧ OrdinaryMatch ps

/-- Conventional nonempty sequence-of-indices semantics, with no constraint
on the order or number of occurrences of an index. -/
def IndexedBinaryMatch (ps : BinaryInstance) : Prop :=
  ∃ indices : List (Fin ps.length), indices ≠ [] ∧
    indices.flatMap (fun i => (ps.get i).1) = indices.flatMap (fun i => (ps.get i).2)

private theorem lift_indices (ps chosen : BinaryInstance)
    (h : ∀ p ∈ chosen, p ∈ ps) :
    ∃ indices : List (Fin ps.length), indices.map ps.get = chosen := by
  induction chosen with
  | nil => exact ⟨[], rfl⟩
  | cons p tail ih =>
      obtain ⟨i, hi⟩ := List.get_of_mem (h p List.mem_cons_self)
      obtain ⟨indices, his⟩ := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
      exact ⟨i :: indices, by simp only [List.map_cons, hi, his]⟩

theorem ordinaryMatch_iff_indexed (ps : BinaryInstance) :
    OrdinaryMatch ps ↔ IndexedBinaryMatch ps := by
  constructor
  · intro ⟨chosen, hn, hm, he⟩
    obtain ⟨is, rfl⟩ := lift_indices ps chosen hm
    refine ⟨is, fun h => hn (by rw [h]; rfl), ?_⟩
    simpa only [List.flatMap_map] using he
  · intro ⟨is, hn, he⟩
    refine ⟨is.map ps.get, fun h => hn (List.map_eq_nil_iff.mp h), ?_, ?_⟩
    · intro p hp
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hp
      exact List.get_mem ps i
    · simpa only [List.flatMap_map] using he

/-- All four pairs are genuine, distinct, and nonempty on each side. -/
theorem binaryTiles_legal (k : Nat) (u : List Tag) : FourLegal (binaryTiles k u) :=
  ⟨binaryTiles_length k u, binaryTiles_distinct k u, binaryTiles_nonempty k u⟩

private def letterEquiv : Letter ≃ Fin 3 where
  toFun | .zero => 0 | .a => 1 | .z => 2
  invFun i := if i.val = 0 then .zero else if i.val = 1 then .a else .z
  left_inv l := by cases l <;> rfl
  right_inv i := by fin_cases i <;> rfl

instance : Primcodable Letter := Primcodable.ofEquiv (Fin 3) letterEquiv
instance : Finite Letter := Finite.of_injective letterEquiv letterEquiv.injective

/-- Uniform in the length parameter as well as the compiled word. -/
theorem binaryTiles_primrec :
    Primrec (fun p : Nat × List Tag => binaryTiles p.1 p.2) := by
  let α := Nat × List Tag
  let k : α → Nat := Prod.fst
  let u : α → List Tag := Prod.snd
  let B : α → List Bool := fun x => binaryEncode (code (k x) .b)
  let C : List Bool := binaryEncode [.a]
  let Z : List Bool := binaryEncode [.zero]
  let Q : List Bool := binaryEncode [.a,.z]
  have bc : Primrec binaryCode := Primrec.dom_finite _
  have be : Primrec binaryEncode :=
    Primrec.list_flatMap Primrec.id (bc.comp Primrec.snd).to₂
  have zr : Primrec (fun n => List.replicate n Letter.zero) := by
    have zz : Primrec₂ (fun (_ _ : Nat) => Letter.zero) := (Primrec.const Letter.zero).to₂
    have pr := Primrec.list_map Primrec.list_range zz
    apply pr.of_eq
    intro n
    induction n with
    | zero => rfl
    | succ n ih => simp [List.range_succ, ih, List.replicate_succ']
  have pB : Primrec B :=
    be.comp (Primrec.list_append.comp (zr.comp Primrec.fst) (Primrec.const _))
  have pC : Primrec (fun _ : α => C) := Primrec.const _
  have pZ : Primrec (fun _ : α => Z) := Primrec.const _
  have pQ : Primrec (fun _ : α => Q) := Primrec.const _
  have tcode : Primrec₂ code := by
    have bit : PrimrecPred (fun x : Nat × Tag => x.2 = Tag.b) :=
      Primrec.eq.comp Primrec.snd (Primrec.const _)
    have pb : Primrec (fun x : Nat × Tag => code x.1 Tag.b) :=
      Primrec.list_append.comp (zr.comp Primrec.fst) (Primrec.const _)
    apply (Primrec.ite bit pb (Primrec.const [Letter.a])).of_eq
    intro x
    cases x.2 <;> simp [code]
  have pEnc : Primrec (fun x : α => encode (k x) (u x)) := by
    exact Primrec.list_flatMap Primrec.snd (tcode.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
  have pA : Primrec (fun x : α => binaryEncode ([.a,.z] ++ encode (k x) (u x))) :=
    be.comp (Primrec.list_append.comp (Primrec.const _) pEnc)
  exact Primrec.list_cons.comp (pB.pair pZ) (Primrec.list_cons.comp (pC.pair pZ)
    (Primrec.list_cons.comp (pB.pair pQ) (Primrec.list_cons.comp (pC.pair pA)
      (Primrec.const []))))

theorem binaryTiles_computable :
    Computable (fun p : Nat × List Tag => binaryTiles p.1 p.2) :=
  binaryTiles_primrec.to_comp

/-- A proof interface, not an axiom. Any implementation must establish both
directions of the singleton property for the produced appendant, and all
of the hypotheses of the ordinary four-tile theorem. -/
def GuardedOutput (p : Prop) (g : Nat × List Tag) : Prop :=
  0 < g.1 ∧ (∃ q, 2 ≤ q ∧ g.2.length = g.1 * q) ∧
  (Tag.b :: g.2)[g.1]? = some Tag.c ∧ LateGuard g.1 g.2 ∧
  (p ↔ Reaches g.1 g.2 ((g.2 ++ [Tag.b]).drop (2 * g.1)))

theorem guarded_output_iff_fourSolvable {p : Prop} {g : Nat × List Tag}
    (h : GuardedOutput p g) :
    p ↔ FourSolvable (binaryTiles g.1 g.2) := by
  obtain ⟨hk, ⟨q, hq, hu⟩, hs, hg, he⟩ := h
  have hf := ordinary_binary_four_pairs_iff_guarded_tag hk hq hu hs hg
  exact he.trans (hf.symm.trans ⟨fun hm => ⟨binaryTiles_legal _ _, hm⟩, And.right⟩)

end PCP4
