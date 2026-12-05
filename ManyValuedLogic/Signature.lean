/-!
# Signatures for many-valued logics

This file defines the concept of a signature in logic, which consists of a set of operation symbols,
each with a fixed arity.

## Main definitions

* `ManyValuedLogic.Signature`: A structure containing a type of operation symbols and an
  arity function.
* `ManyValuedLogic.Signature.Op.arity`: An abbreviation for the arity of an operation in a given
  signature.
-/

universe u

namespace ManyValuedLogic

/-- A signature takes a term of a certain type and assigns it an arity. -/
structure Signature where
  /-- The type of operation symbols in the signature. -/
  Op : Type u
  /-- The arity of each operation symbol. -/
  arity : Op → Nat

namespace Signature

attribute [coe] Signature.Op

instance : CoeSort Signature.{u} (Type u) := ⟨Signature.Op⟩

/-- The arity of an operation symbol `o` in the signature `S`. -/
abbrev Op.arity {S : Signature.{u}} (o : S) : Nat := S.arity o

end Signature

end ManyValuedLogic
