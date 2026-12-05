import ManyValuedLogic.Signature

/-!
# Formulas for many-valued logics

This file defines formulas over a signature `S` and a type of atoms `Atom`.

## Main definitions

* `ManyValuedLogic.Formula`: An inductive type representing formulas, built from variables (atoms)
  and operations from the signature.
* `ManyValuedLogic.Formula.subst`: Substitution of atoms by formulas in a given formula.
-/

universe u v

namespace ManyValuedLogic

/-- Formulas over a signature `S` and a type of atoms `Atom`. -/
inductive Formula (S : Signature.{u}) (Atom : Type v) where
  /-- A variable formula consisting of a single atom. -/
  | var : Atom → Formula S Atom
  /-- A formula formed by applying an operation `o` from the signature to a vector of formulas. -/
  | oper (o : S) : (Fin o.arity → Formula S Atom) → Formula S Atom

namespace Formula

variable {S : Signature.{u}} {Atom : Type v}

/-- `subst σ φ` is the formula obtained by replacing each atom `a` in `φ` with `σ a`. -/
def subst (σ : Atom → Formula S Atom) : Formula S Atom → Formula S Atom
  | var a       => σ a
  | oper o args => oper o (fun i => (args i).subst σ)

end Formula

end ManyValuedLogic
