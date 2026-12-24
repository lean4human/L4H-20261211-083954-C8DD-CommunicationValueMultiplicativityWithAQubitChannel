import GoelMatching
import OperatorCompression
open scoped Matrix.Norms.L2Operator ComplexOrder
open Matrix WithLp
namespace QubitAdditivity

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

theorem norm_psd_fold {M : Matrix α α ℂ} (hM : M.PosSemidef) :
    ‖M‖ = Finset.univ.fold max 0 (fun i => max 0 (hermEigenvalues M i)) := by
  let U := hM.isHermitian.eigenvectorUnitary
  let d : α → ℂ := fun i => ↑(hM.isHermitian.eigenvalues i)
  have h : M = (U : Matrix α α ℂ) * diagonal d * star (U : Matrix α α ℂ) := spectral_eq hM.isHermitian
  have hm (i : α) : ‖d i‖ = max 0 (hermEigenvalues M i) := by
    rw [max_zero_hermEigenvalues hM, hermEigenvalues_eq_eigenvalues hM.isHermitian]
    simp [d, abs_of_nonneg (hM.eigenvalues_nonneg i)]
  have hn : ‖M‖ = ‖d‖ := by
    rw [h, ← Unitary.coe_star, CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul,
      Matrix.l2_opNorm_diagonal]
  rw [hn]
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg (init_le_fold_max _ _ _)).mpr
    intro i
    rw [hm]
    exact le_fold_max_of_mem (f := fun i => max 0 (hermEigenvalues M i)) (Finset.mem_univ i)
  · rw [Finset.fold_max_le]
    exact ⟨norm_nonneg _, fun i _ => (hm i).symm.trans_le (norm_le_pi_norm d i)⟩

omit [DecidableEq α] in
theorem schattenInftyNorm_eq_opNorm (T : Matrix α β ℂ) : schattenInftyNorm T = ‖T‖ := by
  rw [schattenInftyNorm, ← norm_psd_fold (Matrix.posSemidef_conjTranspose_mul_self T),
    Matrix.l2_opNorm_conjTranspose_mul_self, Real.sqrt_mul_self (norm_nonneg _)]

theorem schattenInftyNorm_sq_mul_conjTranspose (T : Matrix α β ℂ) :
    (schattenInftyNorm T)^2 = schattenInftyNorm (T*Tᴴ) := by
  rw [schattenInftyNorm_eq_opNorm, schattenInftyNorm_eq_opNorm, sq]
  simpa only [conjTranspose_conjTranspose,Matrix.l2_opNorm_conjTranspose] using
    (Matrix.l2_opNorm_conjTranspose_mul_self Tᴴ).symm

theorem schattenInftyNorm_block {I J A B : Type*} [Fintype I] [Fintype J] [Fintype A] [Fintype B]
    [DecidableEq I] [DecidableEq J] [DecidableEq A] [DecidableEq B]
    (T : Matrix (I × A) (J × B) ℂ) :
    schattenInftyNorm T ≤ schattenInftyNorm (Matrix.of fun i j =>
      (schattenInftyNorm (Matrix.of fun a b => T (i,a) (j,b) : Matrix A B ℂ) : ℂ) : Matrix I J ℂ) := by
  rw [schattenInftyNorm_eq_opNorm,schattenInftyNorm_eq_opNorm]
  simp_rw [schattenInftyNorm_eq_opNorm]
  exact C8DD.opNorm_block_compression T

omit [DecidableEq α] in
theorem schattenInftyNorm_mono {M N : Matrix α β ℝ} (h : ∀ i j, 0 ≤ M i j ∧ M i j ≤ N i j) :
    schattenInftyNorm (M.map (fun x => (x:ℂ))) ≤ schattenInftyNorm (N.map (fun x => (x:ℂ))) := by
  let A := M.map (fun x => (x:ℂ))
  let B := N.map (fun x => (x:ℂ))
  rw [schattenInftyNorm_eq_opNorm,schattenInftyNorm_eq_opNorm,Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg B) fun x => ?_
  let y : EuclideanSpace ℂ β := toLp 2 fun j => (‖x j‖ : ℂ)
  have hy : ‖y‖ = ‖x‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
    simp [y]
  rw [← hy]
  apply le_trans _ (Matrix.l2_opNorm_mulVec B y)
  change ‖toLp 2 (A *ᵥ ofLp x)‖ ≤ ‖toLp 2 (B *ᵥ ofLp y)‖
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
  refine Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  change ‖∑ j, (M i j : ℂ)*x j‖ ≤ ‖∑ j, (N i j : ℂ)*(‖x j‖ : ℂ)‖
  rw [← show ((∑ j, N i j*‖x j‖ : ℝ):ℂ) = ∑ j, (N i j : ℂ)*(‖x j‖ : ℂ) by push_cast; rfl,
    Complex.norm_real,Real.norm_of_nonneg (Finset.sum_nonneg fun j _ => mul_nonneg
      ((h i j).1.trans (h i j).2) (norm_nonneg _))]
  apply (norm_sum_le _ _).trans
  exact Finset.sum_le_sum fun j _ => by
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (h i j).1]
    exact mul_le_mul_of_nonneg_right (h i j).2 (norm_nonneg _)

end QubitAdditivity
