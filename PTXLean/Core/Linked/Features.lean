module

public import PTXLean.Core.Config
public import PTXLean.Core.Linked.SpecialReg
public import PTXLean.Core.Syntax

/-!
# Features the core owns: definitions

Whether an instruction may be used under a PTX version and target is decided by the features
its decoder reports. Three things are not instructions and have versions all the same: the
types a variable can be declared with (`.b128` exists from PTX 8.3), the special
registers (`%clusterid` exists from PTX 7.8 on `sm_90`) and the `mask()` operator of
initializers (from PTX 7.1, on constants from 7.3). The core names a feature for each
here, and `Check` requires it wherever the type is declared or the register is used. When
the feature is available is still the business of the feature table, like for every other
feature; the core holds no version data for them.

An instruction set that gates an instruction type should report the same feature, so that a
type has one availability however it is used.
-/

@[expose] public section

namespace PTX

/-- The feature of using a data type: its name with the leading dot, e.g. `.b128`. Types the
spec does not name have none. -/
def DataType.feature? (t : DataType) : Option Feature :=
  t.name?.map fun n => ⟨"." ++ n⟩

/-- The feature of using the `mask()` operator in an initializer (5.4.4; PTX 7.1). -/
def Init.maskFeature : Feature := ⟨"mask()"⟩

/-- The feature of applying `mask()` to an integer constant and not to an address (5.4.4;
PTX 7.3). -/
def Init.maskConstFeature : Feature := ⟨"mask() of a constant"⟩

/-- The features an initializer uses. -/
def Init.features (items : List InitItem) : List Feature :=
  (if items.any (fun | .value _ (some _) => true | _ => false) then [maskFeature] else []) ++
  (if items.any (fun | .value (.const _) (some _) => true | _ => false) then [maskConstFeature]
   else [])

namespace SpecialReg

/-- The name of a special register, e.g. `%tid` or `%envreg7`. -/
def name (r : SpecialReg) : String :=
  ((named.find? (·.2 == r)).map (·.1)).getD ""

/-- The feature of using a special register: its name. -/
def feature (r : SpecialReg) : Feature := ⟨r.name⟩

end SpecialReg

end PTX
