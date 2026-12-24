import Mathlib

open Matrix WithLp
open scoped Matrix.Norms.L2Operator

namespace C8DD

variable {I J A B : Type*} [Fintype I] [Fintype J] [Fintype A] [Fintype B]
  [DecidableEq J] [DecidableEq B]

/-- The operator norm of a block matrix is bounded by that of the matrix of block norms. -/
theorem opNorm_block_compression (T : Matrix (I × A) (J × B) ℂ) :
    ‖T‖ ≤ ‖((Matrix.of fun i j => (‖((Matrix.of fun a b => T (i, a) (j, b)) : Matrix A B ℂ)‖ : ℂ)) :
      Matrix I J ℂ)‖ := by
  classical
  let block : I → J → Matrix A B ℂ := fun i j => Matrix.of fun a b => T (i, a) (j, b)
  let C : Matrix I J ℂ := Matrix.of fun i j => (‖block i j‖ : ℂ)
  change ‖T‖ ≤ ‖C‖
  rw [Matrix.l2_opNorm_def T]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg C) fun x => ?_
  change ‖toLp 2 (T *ᵥ ofLp x)‖ ≤ ‖C‖ * ‖x‖
  let xj (j : J) : EuclideanSpace ℂ B := toLp 2 fun b => x (j, b)
  let u : EuclideanSpace ℂ J := toLp 2 fun j => (‖xj j‖ : ℂ)
  let yi (i : I) : EuclideanSpace ℂ A := toLp 2 fun a => (T *ᵥ ofLp x) (i, a)
  have hu : ‖u‖ = ‖x‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [EuclideanSpace.norm_sq_eq u, EuclideanSpace.norm_sq_eq x, Fintype.sum_prod_type]
    simp only [u, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    exact Finset.sum_congr rfl fun j _ => EuclideanSpace.norm_sq_eq (xj j)
  have hy (i : I) :
      yi i = ∑ j : J, (EuclideanSpace.equiv A ℂ).symm (block i j *ᵥ xj j) := by
    apply PiLp.ext
    intro a
    change _ = (EuclideanSpace.equiv A ℂ) (∑ j : J, (EuclideanSpace.equiv A ℂ).symm (block i j *ᵥ xj j)) a
    rw [map_sum, Finset.sum_apply]
    change (T *ᵥ ofLp x) (i, a) = ∑ j : J, (block i j *ᵥ ofLp (xj j)) a
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    rfl
  have hrow (i : I) :
      ‖yi i‖ ≤ ‖(C *ᵥ ofLp u) i‖ := by
    have h (j : J) :
        ‖(EuclideanSpace.equiv A ℂ).symm (block i j *ᵥ xj j)‖ ≤
          ‖block i j‖ * ‖xj j‖ := Matrix.l2_opNorm_mulVec _ _
    have hC : (C *ᵥ ofLp u) i = ((∑ j : J, ‖block i j‖ * ‖xj j‖ : ℝ) : ℂ) := by
      simp [C, u, Matrix.mulVec, dotProduct]
    rw [hy, hC, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Finset.sum_nonneg fun j _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => h j)
  have hflat : ‖toLp 2 (T *ᵥ ofLp x)‖ ≤ ‖toLp 2 (C *ᵥ ofLp u)‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← EuclideanSpace.norm_sq_eq (yi i)]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (hrow i)
  rw [← hu]; exact hflat.trans (Matrix.l2_opNorm_mulVec C u)

end C8DD
