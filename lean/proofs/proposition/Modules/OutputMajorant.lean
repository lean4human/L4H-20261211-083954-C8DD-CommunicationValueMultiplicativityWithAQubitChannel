import StinespringBridge

open Matrix
open scoped BigOperators ComplexOrder Kronecker MatrixOrder Matrix.Norms.L2Operator

namespace C8DD
open QubitAdditivity

variable {A B E A' B' E' : Type*}
  [Fintype A] [Fintype B] [Fintype E] [Fintype A'] [Fintype B'] [Fintype E']
  [DecidableEq A] [DecidableEq B] [DecidableEq E]
  [DecidableEq A'] [DecidableEq B'] [DecidableEq E']

def IsOutputMajorant (V : Matrix (B × E) A ℂ) (D : Matrix B B ℂ) : Prop :=
  ∀ X, IsDensityMatrix X → cpApply V X ≤ D

omit [DecidableEq A] in
theorem pureProj_isDensityMatrix (x : A → ℂ) (hx : isUnitVec x) :
    IsDensityMatrix (pureProj x) := by
  constructor
  · have h : pureProj x = Matrix.vecMulVec x (star x) := rfl
    rw [h]
    exact Matrix.posSemidef_vecMulVec_self_star x
  · have htrace : (pureProj x).trace = ((∑ i, ‖x i‖ ^ 2 : ℝ) : ℂ) := by
      simp only [trace, Matrix.diag_apply, pureProj, Complex.ofReal_sum, Complex.star_def]
      refine Finset.sum_congr rfl fun i _ => ?_
      simpa only [Complex.ofReal_pow] using Complex.mul_conj' (x i)
    rw [htrace, hx, Complex.ofReal_one]

theorem density_decomp (X : Matrix A A ℂ) (hX : IsDensityMatrix X) :
    ∃ (weights : A → ℝ) (u : A → A → ℂ),
      (∀ i, 0 ≤ weights i) ∧ (∑ i, weights i) = 1 ∧ (∀ i, isUnitVec (u i)) ∧
      X = ∑ i, (weights i : ℂ) • pureProj (u i) := by
  let hH := hX.1.isHermitian
  let U := hH.eigenvectorUnitary
  refine ⟨hH.eigenvalues, fun i j => (U : Matrix A A ℂ) j i,
    hX.1.eigenvalues_nonneg, ?_, ?_, ?_⟩
  · have hm := hH.trace_eq_sum_eigenvalues
    rw [hX.2] at hm
    simpa [Complex.re_sum] using (congrArg Complex.re hm).symm
  · intro i
    have hm := congrArg (fun M : Matrix A A ℂ => (M i i).re) (Unitary.coe_star_mul_self U)
    simpa [isUnitVec, Matrix.star_eq_conjTranspose, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Complex.sq_norm, Complex.mul_conj,
      Matrix.one_apply, Complex.star_def, Complex.re_sum, mul_comm] using hm
  · conv_lhs => rw [hH.spectral_theorem]
    ext p q
    simp only [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Matrix.sum_apply,
      Matrix.smul_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, pureProj, smul_eq_mul]
    simp only [Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Function.comp_apply]
    dsimp only [U]; rw [mul_right_comm, mul_comm]; rfl

omit [Fintype B] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
theorem cpApply_smul (r : ℂ) (V : Matrix (B × E) A ℂ) (X : Matrix A A ℂ) :
    cpApply V (r • X) = r • cpApply V X := by
  simp only [cpApply_eq_sum_slices, Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum]

omit [Fintype B] [DecidableEq E] in
theorem output_le_one_of_pure_le_one (V : Matrix (B × E) A ℂ)
    (h : ∀ x, isUnitVec x → cpApply V (pureProj x) ≤ 1) :
    IsOutputMajorant V 1 := by
  intro X hX
  obtain ⟨weights, u, hpos, hsum, hu, hX'⟩ := density_decomp X hX
  have hweights : (∑ i, (weights i : ℂ)) = 1 := by exact_mod_cast hsum
  have hidentity : (∑ i, (weights i : ℂ) • (1 : Matrix B B ℂ)) = 1 := by
    rw [← Finset.sum_smul, hweights, one_smul]
  have hdifference : (1 : Matrix B B ℂ) - cpApply V X =
      ∑ i, (weights i : ℂ) • (1 - cpApply V (pureProj (u i))) := by
    simp only [smul_sub, Finset.sum_sub_distrib, hidentity, ← cpApply_smul, ← cpApply_sum, ← hX']
  rw [Matrix.le_iff, hdifference]
  exact Matrix.posSemidef_sum Finset.univ fun i _ =>
    (Matrix.le_iff.mp (h (u i) (hu i))).smul (Complex.zero_le_real.mpr (hpos i))

theorem exists_output_filter {D : Matrix B B ℂ} (hD : D.PosDef) :
    ∃ F R : Matrix B B ℂ, R * F = 1 ∧ F * R = 1 ∧ D = R * Rᴴ := by
  obtain ⟨R, hR, hD'⟩ := CStarAlgebra.isStrictlyPositive_iff_eq_mul_star_self.mp hD.isStrictlyPositive
  have hdet := (Matrix.isUnit_iff_isUnit_det R).mp hR
  exact ⟨R⁻¹, R, R.mul_nonsing_inv hdet, R.nonsing_inv_mul hdet, hD'⟩

omit [DecidableEq A] [DecidableEq E] in
theorem filter_output_le_one {D F R : Matrix B B ℂ} (V : Matrix (B × E) A ℂ)
    (hD : D = R * Rᴴ) (hFR : F * R = 1) (hV : IsOutputMajorant V D) :
    IsOutputMajorant (filter F V) 1 := by
  intro X hX
  have hp := (Matrix.le_iff.mp (hV X hX)).mul_mul_conjTranspose_same F
  have hunit : F * (R * Rᴴ) * Fᴴ = 1 := by
    rw [← Matrix.mul_assoc F R Rᴴ, Matrix.mul_assoc (F * R), ← Matrix.conjTranspose_mul,
      hFR, Matrix.conjTranspose_one, Matrix.one_mul]
  simpa only [Matrix.mul_sub, Matrix.sub_mul, hD, hunit, Matrix.le_iff, cpApply_filter] using hp

omit [DecidableEq A] [DecidableEq E] in
theorem output_le_majorant_of_filter_le_one {D F R : Matrix B B ℂ}
    (V : Matrix (B × E) A ℂ) (hD : D = R * Rᴴ) (hRF : R * F = 1)
    (hV : IsOutputMajorant (filter F V) 1) : IsOutputMajorant V D := by
  intro X hX
  have hp := (Matrix.le_iff.mp (hV X hX)).mul_mul_conjTranspose_same R
  have hcancel : R * (F * cpApply V X * Fᴴ) * Rᴴ = cpApply V X := by
    simp only [Matrix.mul_assoc, ← Matrix.conjTranspose_mul, hRF, Matrix.conjTranspose_one,
      Matrix.mul_one]
    rw [← Matrix.mul_assoc, hRF, Matrix.one_mul]
  simpa only [cpApply_filter, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
    hcancel, ← hD, Matrix.le_iff] using hp

end C8DD
