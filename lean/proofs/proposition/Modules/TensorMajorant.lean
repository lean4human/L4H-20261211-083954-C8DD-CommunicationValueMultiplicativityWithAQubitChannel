import OutputMajorant
import NormBridge
import GoelCP

open Matrix
open scoped BigOperators ComplexOrder Kronecker MatrixOrder Matrix.Norms.L2Operator

namespace C8DD
open QubitAdditivity

variable {a b c e f : ℕ}

private theorem nuInfty_le_one_of_majorant {A B E : Type*}
    [Fintype A] [Fintype B] [Fintype E] [DecidableEq B] [DecidableEq E]
    (V : Matrix (B × E) A ℂ) (h : IsOutputMajorant V 1) :
    nuInfty V ≤ 1 := by
  unfold nuInfty
  by_cases hne : {u : ℝ | ∃ ψ, isUnitVec ψ ∧ u = schattenInftyNorm (cpApply V (pureProj ψ))}.Nonempty
  · apply csSup_le hne
    rintro _ ⟨x,hx,rfl⟩
    have hp := pureProj_isDensityMatrix x hx
    rw [schattenInftyNorm_eq_opNorm]
    exact (CStarAlgebra.norm_le_one_iff_of_nonneg _ (cpApply_psd V hp.1).nonneg).2 (h _ hp)
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
    exact zero_le_one

/-- The endpoint theorem applied to output-normalized completely positive maps. -/
theorem tensor_majorant
    (V : Matrix (Fin 2 × Fin e) (Fin a) ℂ)
    (W : Matrix (Fin c × Fin f) (Fin b) ℂ)
    (D : Matrix (Fin 2) (Fin 2) ℂ) (E : Matrix (Fin c) (Fin c) ℂ)
    (hD : D.PosDef) (hE : E.PosDef)
    (hV : IsOutputMajorant V D) (hW : IsOutputMajorant W E)
    (hTensor : ∀ (V' : Matrix (Fin 2 × Fin e) (Fin a) ℂ)
      (W' : Matrix (Fin c × Fin f) (Fin b) ℂ),
      nuInfty (cpTensor V' W') ≤ nuInfty V' * nuInfty W') :
    IsOutputMajorant (cpTensor V W) (D ⊗ₖ E) := by
  obtain ⟨F,R,hRF,hFR,hDR⟩ := exists_output_filter hD
  obtain ⟨G,S,hSG,hGS,hES⟩ := exists_output_filter hE
  have h1 : IsOutputMajorant (filter F V) 1 := filter_output_le_one V hDR hFR hV
  have h2 : IsOutputMajorant (filter G W) 1 := filter_output_le_one W hES hGS hW
  have hle : nuInfty (cpTensor (filter F V) (filter G W)) ≤ 1 :=
    (hTensor _ _).trans (by
      simpa using mul_le_mul (nuInfty_le_one_of_majorant _ h1)
        (nuInfty_le_one_of_majorant _ h2) (nuInfty_nonneg _) (zero_le_one : (0 : ℝ) ≤ 1))
  have hfiltered : IsOutputMajorant (cpTensor (filter F V) (filter G W)) 1 := by
    apply output_le_one_of_pure_le_one
    intro x hx
    let M := cpTensor (filter F V) (filter G W)
    have hcap : schattenInftyNorm (cpApply M (pureProj x)) ≤ nuInfty M := by
      exact le_csSup (nuInfty_bddAbove M) ⟨x,hx,rfl⟩
    rw [schattenInftyNorm_eq_opNorm] at hcap
    exact (CStarAlgebra.norm_le_one_iff_of_nonneg _ (cpApply_psd M
      (pureProj_isDensityMatrix x hx).1).nonneg).1 (hcap.trans hle)
  rw [cpTensor_filter] at hfiltered
  apply output_le_majorant_of_filter_le_one (cpTensor V W) (R := R ⊗ₖ S) ?_ ?_ hfiltered
  · rw [hDR, hES, mul_kronecker_mul, Matrix.conjTranspose_kronecker]
  · rw [← mul_kronecker_mul, hRF, hSG, Matrix.one_kronecker_one]

end C8DD
