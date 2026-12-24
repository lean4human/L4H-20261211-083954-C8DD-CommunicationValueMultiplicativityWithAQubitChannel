/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see the repository root LICENSE. Modified for the operator-norm proof. -/
import Mathlib
namespace QubitAdditivity

open scoped BigOperators Matrix ComplexOrder

section BasicMatrixOps

variable {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
  [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq δ]

/-- Rank-one projector `|ψ⟩⟨ψ|` associated with a vector `ψ : α → ℂ`. -/
def pureProj (ψ : α → ℂ) : Matrix α α ℂ :=
  fun i j => ψ i * star (ψ j)

/-- Unit-norm predicate `∑ i, ‖ψ i‖² = 1`. -/
def isUnitVec (ψ : α → ℂ) : Prop :=
  ∑ i : α, ‖ψ i‖ ^ 2 = 1

/-- Density matrix predicate: positive semidefinite with trace `1`. -/
def IsDensityMatrix (ρ : Matrix α α ℂ) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

/-- Partial trace over the right subsystem `β`, returning an operator on `α`. -/
def ptraceR (ρ : Matrix (α × β) (α × β) ℂ) : Matrix α α ℂ :=
  fun i j => ∑ k : β, ρ (i, k) (j, k)

/-- Partial trace over the left subsystem `α`, returning an operator on `β`. -/
def ptraceL (ρ : Matrix (α × β) (α × β) ℂ) : Matrix β β ℂ :=
  fun i j => ∑ k : α, ρ (k, i) (k, j)

end BasicMatrixOps

section SpectralAndNorms

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

/-- Real eigenvalues of a Hermitian matrix (and `0` otherwise), avoiding dependent proof arguments
in downstream theorem signatures. -/
noncomputable def hermEigenvalues (A : Matrix α α ℂ) : α → ℝ :=
  if h : A.IsHermitian then h.eigenvalues else 0

/-- Spectral real power `A^s` evaluated on `supp(A)` (strictly positive eigenvalues) and `0` on
`ker(A)`. For positive semidefinite `A` and `s > 0` this is the usual matrix power `A^s`; for
`s < 0` it is the Moore--Penrose power on `supp(A)`. -/
noncomputable def psdPower (s : ℝ) (A : Matrix α α ℂ) : Matrix α α ℂ :=
  if h : A.IsHermitian then
    (h.eigenvectorUnitary : Matrix α α ℂ) *
      Matrix.diagonal (fun i =>
        ((if 0 < h.eigenvalues i then (h.eigenvalues i) ^ s else 0 : ℝ) : ℂ)) *
      (star (h.eigenvectorUnitary : Matrix α α ℂ))
  else 0

/-- Schatten `p`-norm `‖X‖_p = (Tr |X|^p)^{1/p}` for `1 ≤ p < ∞`. -/
noncomputable def schattenNorm (p : ℝ) (X : Matrix α β ℂ) : ℝ :=
  (∑ j : β, (max 0 (hermEigenvalues (Xᴴ * X) j)) ^ (p / 2)) ^ (1 / p)

/-- Schatten `∞`-norm (operator norm, largest singular value) `‖X‖_∞`. -/
noncomputable def schattenInftyNorm (X : Matrix α β ℂ) : ℝ :=
  Real.sqrt (Finset.univ.fold max 0 (fun j : β => max 0 (hermEigenvalues (Xᴴ * X) j)))

end SpectralAndNorms

section CPMapsAndChannels

variable {α β γ α' β' γ' : Type*}
  [Fintype α] [Fintype β] [Fintype γ] [Fintype α'] [Fintype β'] [Fintype γ']
  [DecidableEq α] [DecidableEq β] [DecidableEq γ]
  [DecidableEq α'] [DecidableEq β'] [DecidableEq γ']

/-- Action of a completely positive map given in Stinespring form `V : α → β ⊗ γ`:
`Φ_V(X) = Tr_γ(V X V*)`. -/
def cpApply (V : Matrix (β × γ) α ℂ) (X : Matrix α α ℂ) : Matrix β β ℂ :=
  ptraceR (V * X * Vᴴ)

/-- Complementary completely positive map `Φ_V^c(X) = Tr_β(V X V*)`. -/
def cpComp (V : Matrix (β × γ) α ℂ) (X : Matrix α α ℂ) : Matrix γ γ ℂ :=
  ptraceL (V * X * Vᴴ)

/-- Trace-preserving (CPTP / quantum channel) condition `V* V = I`. -/
def cpTensor (V : Matrix (β × γ) α ℂ) (W : Matrix (β' × γ') α' ℂ) :
    Matrix ((β × β') × (γ × γ')) (α × α') ℂ :=
  fun p q => V (p.1.1, p.2.1) q.1 * W (p.1.2, p.2.2) q.2

/-- Tensor product of two `Fin`-indexed Stinespring operators. -/
noncomputable def nuInfty (V : Matrix (β × γ) α ℂ) : ℝ :=
  sSup { u : ℝ | ∃ ψ : α → ℂ, isUnitVec ψ ∧ u = schattenInftyNorm (cpApply V (pureProj ψ)) }
end CPMapsAndChannels

section Section3Objects

/-- Given `|Ψ⟩ = |0⟩ ⊗ |u_0⟩ + |1⟩ ⊗ |u_1⟩` with coefficient matrices `U_0, U_1 : C → B`,
the conditional operators `P_i = U_i U_i*`, scalars `p_i = Tr(P_i)`, trace norm
`f = ‖√P_0 √P_1‖_1`, and `2 × 2` Gram matrix `G = [[p_0, f], [f, p_1]]` (Eqs. (3.3)--(3.4)). -/
noncomputable def gramMatrixG {dB dC : ℕ}
    (U0 U1 : Matrix (Fin dB) (Fin dC) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  let P0 := U0 * U0ᴴ
  let P1 := U1 * U1ᴴ
  let p0 : ℂ := P0.trace
  let p1 : ℂ := P1.trace
  let f : ℂ := (schattenNorm 1 (psdPower (1 / 2) P0 * psdPower (1 / 2) P1) : ℂ)
  !![p0, f; f, p1]

/-- Reduced bipartite operator `ρ_{AB} = Tr_C |Ψ⟩⟨Ψ|` in `2 × 2` block form `[U_i U_j*]`
(Eq. (3.2)). -/
def reducedRhoAB {dB dC : ℕ}
    (U0 U1 : Matrix (Fin dB) (Fin dC) ℂ) :
    Matrix (Fin 2 × Fin dB) (Fin 2 × Fin dB) ℂ :=
  fun p q =>
    match p.1.val, q.1.val with
    | 0, 0 => (U0 * U0ᴴ) p.2 q.2
    | 0, _ => (U0 * U1ᴴ) p.2 q.2
    | _, 0 => (U1 * U0ᴴ) p.2 q.2
    | _, _ => (U1 * U1ᴴ) p.2 q.2

end Section3Objects
end QubitAdditivity
