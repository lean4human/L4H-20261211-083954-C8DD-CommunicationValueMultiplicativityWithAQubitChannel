import Mathlib

open scoped BigOperators ComplexOrder

def wishpool_target_prop : Prop :=
  let isChannel (A B : Type) [Fintype A] [Fintype B]
      [DecidableEq A] [DecidableEq B]
      (J : Matrix (A × B) (A × B) ℂ) : Prop :=
    J.PosSemidef ∧
      ∀ i j : A, (∑ k : B, J (i, k) (j, k)) = (1 : Matrix A A ℂ) i j
  let applyChoi (A B : Type) [Fintype A]
      (J : Matrix (A × B) (A × B) ℂ) (X : Matrix A A ℂ) : Matrix B B ℂ :=
    fun k l => ∑ i : A, ∑ j : A, X i j * J (i, k) (j, l)
  let communicationValue (A B : Type) [Fintype A] [Fintype B]
      [DecidableEq A] [DecidableEq B]
      (J : Matrix (A × B) (A × B) ℂ) : ℝ :=
    sSup {v : ℝ | ∃ m n : ℕ, 0 < m ∧ 0 < n ∧
      ∃ (states : Fin m → Matrix A A ℂ) (effects : Fin n → Matrix B B ℂ),
        (∀ x, (states x).PosSemidef ∧ Matrix.trace (states x) = 1) ∧
        (∀ y, (effects y).PosSemidef) ∧ (∑ y, effects y) = 1 ∧
        v = ∑ y : Fin n, sSup (Set.range (fun x : Fin m =>
          (Matrix.trace (effects y * applyChoi A B J (states x))).re))}
  ∀ (a b : ℕ), 0 < a → 0 < b →
    ∀ (J : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
      (K : Matrix (Fin a × Fin b) (Fin a × Fin b) ℂ),
      isChannel (Fin 2) (Fin 2) J →
      isChannel (Fin a) (Fin b) K →
      let productChoi :
          Matrix ((Fin 2 × Fin a) × (Fin 2 × Fin b))
            ((Fin 2 × Fin a) × (Fin 2 × Fin b)) ℂ :=
        fun u v => J (u.1.1, u.2.1) (v.1.1, v.2.1) *
          K (u.1.2, u.2.2) (v.1.2, v.2.2)
      communicationValue (Fin 2 × Fin a) (Fin 2 × Fin b) productChoi =
        communicationValue (Fin 2) (Fin 2) J * communicationValue (Fin a) (Fin b) K
