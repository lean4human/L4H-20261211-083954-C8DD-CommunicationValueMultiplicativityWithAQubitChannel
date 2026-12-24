/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see the repository root LICENSE. Modified for the operator-norm proof. -/
import GoelCore
namespace QubitAdditivity

open scoped BigOperators Matrix ComplexOrder
open Filter Polynomial

section SharedSpectralHelpers

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

lemma init_le_fold_max {ι : Type*} (s : Finset ι) (b : ℝ) (f : ι → ℝ) :
    b ≤ s.fold max b f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.fold_insert ha]
    exact le_trans ih (le_max_right _ _)

lemma le_fold_max_of_mem {ι : Type*} {s : Finset ι} {b : ℝ} {f : ι → ℝ} {a : ι}
    (ha : a ∈ s) : f a ≤ s.fold max b f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at ha
  | @insert x t hx ih =>
    rw [Finset.fold_insert hx]
    rcases Finset.mem_insert.mp ha with rfl | ht
    · exact le_max_left _ _
    · exact le_trans (ih ht) (le_max_right _ _)

lemma hermEigenvalues_eq_eigenvalues {A : Matrix α α ℂ} (hA : A.IsHermitian) :
    hermEigenvalues A = hA.eigenvalues := by
  simp [hermEigenvalues, hA]

lemma hermEigenvalues_nonneg {A : Matrix α α ℂ} (hA : A.PosSemidef) (i : α) :
    0 ≤ hermEigenvalues A i := by
  rw [hermEigenvalues_eq_eigenvalues hA.isHermitian]
  exact hA.eigenvalues_nonneg i

lemma max_zero_hermEigenvalues {A : Matrix α α ℂ} (hA : A.PosSemidef) (i : α) :
    max 0 (hermEigenvalues A i) = hermEigenvalues A i :=
  max_eq_right (hermEigenvalues_nonneg hA i)

lemma trace_eq_sum_hermEigenvalues {A : Matrix α α ℂ} (hA : A.IsHermitian) :
    A.trace = ∑ i : α, (hermEigenvalues A i : ℂ) := by
  rw [hermEigenvalues_eq_eigenvalues hA]
  simpa using hA.trace_eq_sum_eigenvalues

lemma trace_re_eq_sum_hermEigenvalues {A : Matrix α α ℂ} (hA : A.IsHermitian) :
    A.trace.re = ∑ i : α, hermEigenvalues A i := by
  rw [trace_eq_sum_hermEigenvalues hA]
  simp

lemma hermEigenvalues_le_trace_re {A : Matrix α α ℂ} (hA : A.PosSemidef) (i : α) :
    hermEigenvalues A i ≤ A.trace.re := by
  rw [trace_re_eq_sum_hermEigenvalues hA.isHermitian]
  exact Finset.single_le_sum (fun j _ => hermEigenvalues_nonneg hA j) (Finset.mem_univ i)

/-- If two Hermitian matrices have the same characteristic polynomial up to a factor of `X^k`,
their nonzero eigenvalue multisets are identical, so any sum `∑ f (λ_i)` with `f 0 = 0` agrees. -/
lemma sum_hermEigenvalues_eq_of_charpoly_mul_X {A : Matrix α α ℂ} {B : Matrix β β ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hchar : (X : ℂ[X]) ^ Fintype.card β * A.charpoly =
             (X : ℂ[X]) ^ Fintype.card α * B.charpoly)
    (f : ℝ → ℝ) (hf0 : f 0 = 0) :
    ∑ i : α, f (hermEigenvalues A i) = ∑ j : β, f (hermEigenvalues B j) := by
  have h1 : ((X : ℂ[X]) ^ Fintype.card β * A.charpoly).roots =
      ((X : ℂ[X]) ^ Fintype.card α * B.charpoly).roots := congrArg Polynomial.roots hchar
  have hneA : (X : ℂ[X]) ^ Fintype.card β * A.charpoly ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero) A.charpoly_monic.ne_zero
  have hneB : (X : ℂ[X]) ^ Fintype.card α * B.charpoly ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero) B.charpoly_monic.ne_zero
  rw [Polynomial.roots_mul hneA, Polynomial.roots_mul hneB,
      Polynomial.roots_X_pow, Polynomial.roots_X_pow,
      hA.roots_charpoly_eq_eigenvalues, hB.roots_charpoly_eq_eigenvalues] at h1
  let g : ℂ → ℝ := fun z => f z.re
  have hg0 : g 0 = 0 := by simp [g, hf0]
  have hsum := congrArg (fun s : Multiset ℂ => (s.map g).sum) h1
  simp only [Multiset.map_add, Multiset.sum_add, Multiset.map_nsmul, Multiset.map_singleton,
    hg0, Multiset.sum_nsmul, Multiset.sum_singleton, smul_zero, zero_add,
    Multiset.map_map] at hsum
  have hfnA : (g ∘ (RCLike.ofReal ∘ hA.eigenvalues)) = fun i : α => f (hA.eigenvalues i) := by
    ext i; simp [g]
  have hfnB : (g ∘ (RCLike.ofReal ∘ hB.eigenvalues)) = fun j : β => f (hB.eigenvalues j) := by
    ext j; simp [g]
  rw [hfnA, hfnB] at hsum
  rw [hermEigenvalues_eq_eigenvalues hA, hermEigenvalues_eq_eigenvalues hB]
  exact hsum

/-- Nonzero eigenvalue sum equality for `A * B` and `B * A` when both are Hermitian. -/
lemma sum_hermEigenvalues_mul_comm {A : Matrix α β ℂ} {B : Matrix β α ℂ}
    (hAB : (A * B).IsHermitian) (hBA : (B * A).IsHermitian)
    (f : ℝ → ℝ) (hf0 : f 0 = 0) :
    ∑ i : α, f (hermEigenvalues (A * B) i) = ∑ j : β, f (hermEigenvalues (B * A) j) :=
  sum_hermEigenvalues_eq_of_charpoly_mul_X hAB hBA (Matrix.charpoly_mul_comm' A B) f hf0

end SharedSpectralHelpers
end QubitAdditivity
