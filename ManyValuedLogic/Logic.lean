import Mathlib.Data.Finset.Basic

/-!
# Abstract characterization of logics

This file defines the basic properties of a propositional logic, focusing on the consequence relation.

## Main definitions

* `ManyValuedLogic.PropositionalLogic`: A typeclass for consequence relations satisfying
  reflexivity, monotonicity, and the cut rule (transitivity).
* `ManyValuedLogic.FinitaryLogic`: A typeclass for logics where consequence is determined by
  finite subsets of the premises.
-/


namespace ManyValuedLogic

/-- A typeclass for propositional logics defined by their consequence relation. -/
class PropositionalLogic {Form : Type*} (cons : Set Form → Form → Prop) : Prop where
  refl : ∀ {Γ φ}, φ ∈ Γ → cons Γ φ
  mono : ∀ {Γ Δ φ}, cons Γ φ → Γ ⊆ Δ → cons Δ φ
  cut : ∀ {Γ Δ ψ}, (∀ δ ∈ Δ, cons Γ δ) → cons Δ ψ → cons Γ ψ

/-- A logic is finitary if whenever `Γ ⊢ φ`, there exists a finite subset `Δ ⊆ Γ` such that `Δ ⊢ φ`. -/
class FinitaryLogic {Form : Type*} (cons : Set Form → Form → Prop)
    [PropositionalLogic cons] : Prop where
  finitary : ∀ {Γ φ}, cons Γ φ → ∃ Δ : Finset Form, ↑Δ ⊆ Γ ∧ cons Δ φ

end ManyValuedLogic
