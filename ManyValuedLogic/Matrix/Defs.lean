import Mathlib.Data.Set.Basic
import ManyValuedLogic.Formula

/-!
# Logical Matrices

This file defines logical matrices and the evaluation of formulas within them.

## Main definitions

* `ManyValuedLogic.LogicalMatrix`: A structure consisting of a set of truth values, an
  interpretation for each operation symbol in a signature, and a set of designated truth values.
* `ManyValuedLogic.LogicalMatrix.eval`: The evaluation of a formula in a logical matrix given a
  valuation of its atoms.

## Implementation notes

We use a `CoeFun` instance to allow a `LogicalMatrix` to be treated as its interpretation function.
-/

namespace ManyValuedLogic

/-- A logical matrix for a signature `S` over a type of truth values `Truth`. -/
structure LogicalMatrix (S : Signature) (Truth : Type*) where
  /-- The interpretation of each operation symbol as a function on truth values. -/
  interp      : (o : S) → (Fin o.arity → Truth) → Truth
  /-- The set of designated truth values (those representing "truth"). -/
  designated  : Set Truth

namespace LogicalMatrix

variable {Atom Truth : Type*} {S : Signature} (M : LogicalMatrix S Truth)

instance : CoeFun (LogicalMatrix S Truth)
    (fun _ => (o : S) → (Fin o.arity → Truth) → Truth) :=
  ⟨LogicalMatrix.interp⟩

attribute [coe] LogicalMatrix.interp

/-- The evaluation of a formula `φ` in the matrix `M` under the valuation `v`. -/
def eval (M : LogicalMatrix S Truth) (v : Atom → Truth) :
    Formula S Atom → Truth
  | .var a        => v a
  | .oper o args  => M o (fun i => M.eval v (args i))

/-- Evaluation is compatible with substitution. -/
lemma eval_subst (σ : Atom → Formula S Atom) (v : Atom → Truth) (φ : Formula S Atom) :
    M.eval v (φ.subst σ) = M.eval (fun a => M.eval v (σ a)) φ := by
  induction φ with
  | var a => rfl
  | oper o args ih => simp only [Formula.subst, eval, ih]

end LogicalMatrix

end ManyValuedLogic
