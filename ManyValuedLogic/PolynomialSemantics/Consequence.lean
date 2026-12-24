import ManyValuedLogic.Algebra.Finitesatz
import ManyValuedLogic.Logic
import Mathlib.Algebra.MvPolynomial.Variables
import Mathlib.Algebra.MvPolynomial.Rename

/-!
# Polynomial Consequence

This file defines semantic consequence in terms of multivariate polynomials and relates it to
the vanishing ideal of a set of points.

## Main definitions

* `ManyValuedLogic.polyConsequence`: A relation `polyConsequence A P f` which holds if every point
  in `A^n` that is a zero of all polynomials in `P` is also a zero of `f`.

## Main results

* `ManyValuedLogic.polyConsequence_iff_mem_vanishingIdeal`: Polynomial consequence is equivalent
  to belonging to the vanishing ideal of the common zeros of `P` in the grid.
* `ManyValuedLogic.polyConsequence_iff_mem_span_add`: Over a finite grid, polynomial consequence
  can be characterized by membership in the ideal sum of `span P` and the vanishing ideal of the
  grid.
* `ManyValuedLogic.polyConsequence.PropositionalLogic`: Polynomial consequence satisfies the
  axioms of a propositional logic.
-/

open MvPolynomial

namespace ManyValuedLogic

variable {K σ : Type*} [Field K]

/-- The polynomial consequence relation `P ⊨_A f`. -/
def polyConsequence
    (A : Set K) (P : Set (MvPolynomial σ K)) (f : MvPolynomial σ K) :
    Prop :=
  ∀ x : σ → K, (∀ i, x i ∈ A) → (∀ p ∈ P, aeval x p = 0) → aeval x f = 0

/-- Polynomial consequence depends only on the ideal spanned by the premises. -/
theorem polyConsequence_iff_span (A : Set K) (P : Set (MvPolynomial σ K))
  (f : MvPolynomial σ K) :
  polyConsequence A P f ↔ polyConsequence A (Ideal.span P : Set _) f := by
  simp only [polyConsequence]
  constructor
  . intro h x hx hP
    apply h x hx
    intro p hp
    refine hP p ?_
    exact Submodule.mem_span_of_mem hp
  . intro h x hx hP
    apply h x hx
    simp
    intro p hp
    induction hp using Submodule.span_induction with
    | zero => rfl
    | mem p' hp' => exact hP p' hp'
    | add p₁ p₂ hp₁ hp₂ ih₁ ih₂ => simp [ih₁, ih₂]
    | smul p₁ p₂ hp₂ ih => simp [ih]


section FinConsequence

variable [Fintype σ] (A : Finset K) (P : Set (MvPolynomial σ K))
  (f : MvPolynomial σ K)

/-- Characterization of polynomial consequence via the vanishing ideal of the zero locus on a
finite grid. -/
theorem polyConsequence_iff_mem_vanishingIdeal :
    polyConsequence A P f ↔
      f ∈ vanishingIdeal K (zeroLocusOn (fun _ => A) (Ideal.span P) : Set (σ → K)) := by
  rw [mem_vanishingIdeal_iff, polyConsequence_iff_span, polyConsequence]
  simp

/-- Characterization of polynomial consequence via an ideal sum, utilizing the finite version of
the Nullstellensatz. -/
theorem polyConsequence_iff_mem_span_add :
    polyConsequence A P f ↔
        f ∈ Ideal.span P + vanishingIdeal K {x | ∀ i, x i ∈ A} := by
    rw [polyConsequence_iff_mem_vanishingIdeal]
    rw [vanishingIdeal_zeroLocus_eq_ideal_sum]

end FinConsequence

section Restrict

-- TODO: make the documentation for this

variable {τ : Type*} {A : Set K}
  (ι : τ ↪ σ)
  {P : Set (MvPolynomial σ K)} {f : MvPolynomial σ K}
  {P' : Set (MvPolynomial τ K)} {f' : MvPolynomial τ K}

omit [Field K] in
private lemma exists_extend_mem (a₀ : K) (ha₀ : a₀ ∈ A)
    (b : τ → K) (hb : ∀ i, b i ∈ A) :
    ∃ w : σ → K, (∀ i, w i ∈ A) ∧ w ∘ ι = b := by
  exists (Function.extend ι b (fun _ => a₀))
  refine ⟨fun i => ?_, Function.extend_comp ι.injective b _⟩
  by_cases h : ∃ j, ι j = i
  . obtain ⟨j, rfl⟩ := h
    rw [ι.injective.extend_apply] 
    exact hb j
  . rw [Function.extend_apply' _ _ _ h]
    exact ha₀

theorem polyConsequence_iff_restrict (hA : A.Nonempty)
    (hP : P = rename ι '' P') (hf : f = rename ι f') :
    polyConsequence A P f ↔ polyConsequence A P' f' :=  by
  constructor
  . intro h b hb hP'
    obtain ⟨a₀, ha₀⟩ := hA
    obtain ⟨w, hw, rfl⟩ := exists_extend_mem ι a₀ ha₀ b hb
    simp [polyConsequence, hf, hP, aeval_rename] at h
    simp [← aeval_rename] at hP'
    exact h w hw hP'
  . intro h w hw hP'
    simp [hf, hP, aeval_rename] at ⊢ hP'
    refine h _ (fun i => hw (ι i)) ?_ 
    . simp [← aeval_rename]; exact hP'

theorem polyConsequence_iff_restrict_mem_span_add
    [Fintype τ] (A : Finset K) (hA : A.Nonempty) 
    (hP : P = rename ι '' P') (hf : f = rename ι f') :
    polyConsequence A P f ↔ 
      f' ∈ Ideal.span P' + vanishingIdeal K {x | ∀ i, x i ∈ A} := by
    rw [polyConsequence_iff_restrict ι hA hP hf]
    rw [polyConsequence_iff_mem_span_add A P' f']

end Restrict

variable (A : Set K) {P Q : Set (MvPolynomial σ K)} {f g : MvPolynomial σ K}

private theorem consequence_of_mem (h : f ∈ P) : polyConsequence A P f := by
  intro x hx hp
  exact hp f h

private theorem consequence_mono (h : polyConsequence A P f) (h1 : P ⊆ Q) :
    polyConsequence A Q f := by
  intro x hx hq
  apply h x hx
  intro p hp
  exact hq p (Set.mem_of_subset_of_mem h1 hp)

private theorem consequence_cut
    (hQP : ∀ q ∈ Q, polyConsequence A P q) (hf : polyConsequence A Q f) :
    polyConsequence A P f := by
  intro x hx hp
  apply hf x hx
  intro q hq
  exact hQP q hq x hx hp

instance (A : Set K) : PropositionalLogic (polyConsequence (σ := σ) A) where
  refl := consequence_of_mem A
  mono := consequence_mono A
  cut := consequence_cut A

end ManyValuedLogic
