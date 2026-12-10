import PCP4Grouping
import Mathlib.Computability.Primrec.List

namespace PCP4

def tagEquiv : Tag ≃ Bool where
  toFun | .b => false | .c => true
  invFun | false => .b | true => .c
  left_inv t := by cases t <;> rfl
  right_inv t := by cases t <;> rfl

instance : Primcodable Tag := Primcodable.ofEquiv Bool tagEquiv
instance : Finite Tag := Finite.of_injective tagEquiv tagEquiv.injective

end PCP4
