import Mathlib.Data.Set.Basic
import ManyValuedLogic.Matrix.Defs
import ManyValuedLogic.Logic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.Basic

/-!
# Semantic Consequence for Logical Matrices

This file defines the semantic consequence relation induced by a logical matrix and proves its
basic properties.

## Main definitions

* `ManyValuedLogic.LogicalMatrix.consequence`: The relation `Γ ⊨_M φ` meaning that for every
  valuation `v`, if the evaluations of all formulas in `Γ` are designated, then the evaluation of `φ`
  is also designated.

## Main results

* `ManyValuedLogic.LogicalMatrix.PropositionalLogic`: The consequence relation of a matrix
  satisfies the axioms of a propositional logic (reflexivity, monotonicity, and cut).
-/

namespace ManyValuedLogic

namespace LogicalMatrix

variable {Atom Truth : Type*} {S : Signature} (M : LogicalMatrix S Truth)
  {Γ Δ : Set (Formula S Atom)} {φ : Formula S Atom}

variable (Γ φ) in
def consequence : Prop :=
  ∀ v : Atom → Truth, M.eval v '' Γ ⊆ M.designated → M.eval v φ ∈ M.designated

/-- Reflexivity of matrix consequence. -/
private theorem consequence_of_mem  (h : φ ∈ Γ) : M.consequence Γ φ :=
  fun _ hv => hv (Set.mem_image_of_mem _ h)

/-- Monotonicity of matrix consequence. -/
private theorem consequence_mono (h : M.consequence Γ φ) (h1 : Γ ⊆ Δ) : M.consequence Δ φ :=
  fun v hv => h v ((Set.image_mono h1).trans hv)

/-- The cut rule (transitivity) for matrix consequence. -/
private theorem consequence_cut (hΔΓ : ∀ δ ∈ Δ, M.consequence Γ δ) (hΔ : M.consequence Δ φ) :
    M.consequence Γ φ := by
  rw [consequence] at *
  intro v hv
  apply hΔ v
  rintro a ⟨δ, hδ, rfl⟩
  specialize hΔΓ δ hδ
  rw [consequence] at hΔΓ
  exact hΔΓ v hv

/-- Matrix consequence is structural (stable under substitutions). -/
private theorem consequence_structural (σ : Atom → Formula S Atom) (h : M.consequence Γ φ) :
    M.consequence (Formula.subst σ '' Γ) (φ.subst σ) := by
  rw [consequence] at *
  intro v hv
  rw [eval_subst]
  refine h _ ?_
  clear h
  rintro a ⟨γ, hγ, rfl⟩
  have key := hv (Set.mem_image_of_mem _ (Set.mem_image_of_mem _ hγ))
  rwa [eval_subst] at key

instance (M : LogicalMatrix S Truth) :
    PropositionalLogic (M.consequence (Atom := Atom)) where
  refl := M.consequence_of_mem
  mono := M.consequence_mono
  cut := M.consequence_cut

end LogicalMatrix

end ManyValuedLogic
