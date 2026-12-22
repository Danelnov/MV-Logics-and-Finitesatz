import Mathlib.Algebra.MvPolynomial.Monad
import ManyValuedLogic.Matrix.Defs

/-!
# Polynomial Translation of Formulas

This file defines how to translate formulas of a many-valued logic into multivariate polynomials
over a field `K`, given an embedding of truth values into the field.

## Main definitions

* `ManyValuedLogic.SymbolTranslation`: A structure that assigns a polynomial to each operation
  symbol of a signature, such that the polynomial represents the operation's interpretation in a
  logical matrix.
* `ManyValuedLogic.SymbolTranslation.translate`: A function that recursively translates a formula
  into a multivariate polynomial.

## Main results

* `ManyValuedLogic.SymbolTranslation.eval_translate`: The evaluation of a translated polynomial
  at a point corresponding to a valuation `v` coincides with the embedding of the formula's
  evaluation in the matrix under `v`.
-/

open MvPolynomial

namespace MvPolynomial

/-- The evaluation of a bound polynomial is the composition of evaluations. -/
theorem eval_aeval {R σ τ : Type*} [CommSemiring R] (x : τ → R)
    (g : σ → MvPolynomial τ R) (p : MvPolynomial σ R) :
    eval x (aeval g p) = eval (fun i => eval x (g i)) p := by
  have eval_comp_C : ∀ {σ} {x : σ → R}, (eval x).comp C = RingHom.id R := by
    intros; ext; simp [eval_C]
  simp [map_aeval g (eval x) p]
  rw [eval₂_eq_eval_map, eval_comp_C, map_id]

end MvPolynomial

namespace ManyValuedLogic

variable {Truth Atom K : Type*} {S : Signature} [Field K]

/-- A translation of operation symbols into polynomials that respects a matrix interpretation. -/
structure SymbolTranslation (e : Truth ↪ K) (M : LogicalMatrix S Truth) where
  /-- The polynomial representing each operation symbol. -/
  translator : (o : S) → MvPolynomial (Fin o.arity) K
  /-- The condition that the polynomial correctly represents the operation. -/
  eval_translator : ∀ (o : S) (xs : Fin o.arity → Truth),
    eval (fun i => e (xs i)) (translator o) = e (M.interp o xs)

namespace SymbolTranslation

variable {e : Truth ↪ K} {M : LogicalMatrix S Truth}

instance : CoeFun (SymbolTranslation e M)
    (fun _ => (o : S) → MvPolynomial (Fin o.arity) K) :=
  ⟨SymbolTranslation.translator⟩

attribute [coe] SymbolTranslation.translator

/-- Recursively translate a formula into a multivariate polynomial. -/
noncomputable def translate (T : SymbolTranslation e M) :
    Formula S Atom → MvPolynomial Atom K
  | .var a => X a
  |.oper o args => aeval (fun i => T.translate (args i)) (T o)

/-- The main correctness theorem for formula translation. -/
theorem eval_translate (v : Atom → Truth) (φ : Formula S Atom) (T : SymbolTranslation e M) :
    eval (fun a => e (v a)) (T.translate φ) = e (M.eval v φ) := by
  induction φ with
  | var a =>
    simp [translate, LogicalMatrix.eval]
  | oper o args ih =>
    simp only [translate, LogicalMatrix.eval, eval_aeval, ih]
    exact T.eval_translator o _

end SymbolTranslation

end ManyValuedLogic
