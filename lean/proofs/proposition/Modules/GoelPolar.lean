/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see the repository root LICENSE. Modified for the operator-norm proof. -/
import GoelSpectral
namespace QubitAdditivity

open scoped BigOperators Matrix ComplexOrder
open Polynomial

section FunctionalCalculusAndUnitary

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

lemma unitary_mul_conjTranspose_eq_one {U : Matrix α α ℂ} (hU : Uᴴ * U = 1) :
    U * Uᴴ = 1 := by
  have hdet : IsUnit U.det := by
    have h1 := congrArg Matrix.det hU
    rw [Matrix.det_mul, Matrix.det_one] at h1
    exact isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul_eq_one h1)
  have hinv : Uᴴ = U⁻¹ := by
    calc Uᴴ = Uᴴ * (U * U⁻¹) := by rw [Matrix.mul_nonsing_inv U hdet, Matrix.mul_one]
      _ = (Uᴴ * U) * U⁻¹ := by rw [Matrix.mul_assoc]
      _ = U⁻¹ := by rw [hU, Matrix.one_mul]
  rw [hinv, Matrix.mul_nonsing_inv U hdet]

lemma mul_eq_one_comm_complex {A B : Matrix α α ℂ} (h : A * B = 1) : B * A = 1 := by
  have hdet : IsUnit B.det := by
    have h1 := congrArg Matrix.det h
    rw [Matrix.det_mul, Matrix.det_one] at h1
    exact isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul_eq_one h1)
  have hinv : A = B⁻¹ := by
    calc A = A * (B * B⁻¹) := by rw [Matrix.mul_nonsing_inv B hdet, Matrix.mul_one]
      _ = (A * B) * B⁻¹ := by rw [Matrix.mul_assoc]
      _ = B⁻¹ := by rw [h, Matrix.one_mul]
  rw [hinv, Matrix.mul_nonsing_inv B hdet]

private lemma complex_ofReal_nonneg {x : ℝ} (hx : 0 ≤ x) : (0 : ℂ) ≤ (x : ℂ) :=
  Complex.le_def.mpr ⟨by simpa using hx, by simp⟩

omit [DecidableEq α] in
lemma isHermitian_conj_unitary {A U : Matrix α α ℂ} (hA : A.IsHermitian) :
    (U * A * Uᴴ).IsHermitian := by
  change (U * A * Uᴴ)ᴴ = U * A * Uᴴ
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hA.eq, Matrix.mul_assoc]

omit [DecidableEq α] [DecidableEq β] in
lemma posSemidef_conj_matrix {A : Matrix α α ℂ} (hA : A.PosSemidef) (M : Matrix β α ℂ) :
    (M * A * Mᴴ).PosSemidef := by
  simpa [Matrix.mul_assoc] using hA.mul_mul_conjTranspose_same M

omit [Fintype α] [DecidableEq α] in
lemma posSemidef_sum {ι : Type*} (s : Finset ι) (A : ι → Matrix α α ℂ)
    (hA : ∀ k ∈ s, (A k).PosSemidef) :
    (∑ k ∈ s, A k).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Matrix.PosSemidef.zero]
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact (hA a (Finset.mem_insert_self a t)).add
      (ih fun k hk => hA k (Finset.mem_insert_of_mem hk))

lemma eigUnitary_star_mul_self {A : Matrix α α ℂ} (hA : A.IsHermitian) :
    (hA.eigenvectorUnitary : Matrix α α ℂ)ᴴ * (hA.eigenvectorUnitary : Matrix α α ℂ) = 1 :=
  hA.eigenvectorUnitary.2.1

lemma eigUnitary_mul_star_self {A : Matrix α α ℂ} (hA : A.IsHermitian) :
    (hA.eigenvectorUnitary : Matrix α α ℂ) * (hA.eigenvectorUnitary : Matrix α α ℂ)ᴴ = 1 :=
  hA.eigenvectorUnitary.2.2

lemma spectral_eq {A : Matrix α α ℂ} (hA : A.IsHermitian) :
    A = (hA.eigenvectorUnitary : Matrix α α ℂ) *
      Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) *
      (hA.eigenvectorUnitary : Matrix α α ℂ)ᴴ := by
  have h := hA.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at h
  have hd : Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues) =
      Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) := rfl
  rw [hd] at h
  exact h

lemma mulVec_eigUnitary_col {A : Matrix α α ℂ} (hA : A.IsHermitian) (k : α) :
    A *ᵥ (fun m => (hA.eigenvectorUnitary : Matrix α α ℂ) m k) =
      (hA.eigenvalues k : ℂ) • (fun m => (hA.eigenvectorUnitary : Matrix α α ℂ) m k) := by
  set U : Matrix α α ℂ := (hA.eigenvectorUnitary : Matrix α α ℂ)
  have hU : Uᴴ * U = 1 := eigUnitary_star_mul_self hA
  have hspec : A = U * Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) * Uᴴ := spectral_eq hA
  conv_lhs => rw [hspec]
  have hcol : Uᴴ *ᵥ (fun m => U m k) = Pi.single k 1 := by
    ext i
    have hmul : (Uᴴ * U) i k = if i = k then 1 else 0 := by rw [hU, Matrix.one_apply]
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Pi.single_apply] using hmul
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hcol]
  ext m
  simp only [Matrix.mulVec, dotProduct, Matrix.diagonal_apply, Pi.single_apply,
    Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single k]
  · simp [mul_comm]
  · intro i _ hik; simp [hik]
  · intro hk; exact absurd (Finset.mem_univ k) hk

omit [DecidableEq α] in
lemma herm_star_mulVec {A : Matrix α α ℂ} (hA : A.IsHermitian) (x : α → ℂ) :
    star (A *ᵥ x) = star x ᵥ* A := by
  ext m
  simp only [Pi.star_apply, Matrix.mulVec, Matrix.vecMul, dotProduct, star_sum, star_mul']
  refine Finset.sum_congr rfl fun r _ => ?_
  have hmr : star (A m r) = A r m := by
    have := congrFun (congrFun hA.eq r) m
    simpa [Matrix.conjTranspose_apply] using this
  rw [hmr, mul_comm]

omit [DecidableEq α] in
lemma herm_quadForm_im_zero {A : Matrix α α ℂ} (hA : A.IsHermitian) (x : α → ℂ) :
    (star x ⬝ᵥ (A *ᵥ x)).im = 0 := by
  have hsym : star (star x ⬝ᵥ (A *ᵥ x)) = star x ⬝ᵥ (A *ᵥ x) := by
    have h1 : star (star x ⬝ᵥ (A *ᵥ x)) = star (A *ᵥ x) ⬝ᵥ x := by
      simp only [dotProduct, star_sum, star_mul', Pi.star_apply, star_star]
      refine Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [h1, herm_star_mulVec hA, Matrix.dotProduct_mulVec]
  have him := congrArg Complex.im hsym
  simp only [Complex.star_def, Complex.conj_im] at him
  linarith

omit [DecidableEq α] in
lemma sum_quadForm_eq_trace_conj (U A : Matrix α α ℂ) :
    ∑ k : α, star (fun m => U m k) ⬝ᵥ (A *ᵥ fun m => U m k) = (Uᴴ * A * U).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct,
    Matrix.conjTranspose_apply, Pi.star_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma sum_quadForm_unitary_eq_trace {U : Matrix α α ℂ} (hU : Uᴴ * U = 1) (A : Matrix α α ℂ) :
    ∑ k : α, star (fun m => U m k) ⬝ᵥ (A *ᵥ fun m => U m k) = A.trace := by
  rw [sum_quadForm_eq_trace_conj, Matrix.trace_mul_cycle, unitary_mul_conjTranspose_eq_one hU,
      Matrix.one_mul]

lemma charpoly_conj_unitary {A U : Matrix α α ℂ} (hU : Uᴴ * U = 1) :
    (U * A * Uᴴ).charpoly = A.charpoly := by
  rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hU, Matrix.one_mul]

lemma psdPower_isHermitian (s : ℝ) (A : Matrix α α ℂ) : (psdPower s A).IsHermitian := by
  unfold psdPower
  split_ifs with h
  · apply isHermitian_conj_unitary
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [Matrix.conjTranspose_apply, hij, Ne.symm hij]
  · simp [Matrix.IsHermitian]

lemma psdPower_posSemidef (s : ℝ) (A : Matrix α α ℂ) : (psdPower s A).PosSemidef := by
  unfold psdPower
  split_ifs with h
  · apply posSemidef_conj_matrix
    apply Matrix.PosSemidef.diagonal
    intro i
    by_cases hi : 0 < h.eigenvalues i
    · simp only [hi, ↓reduceIte]
      exact complex_ofReal_nonneg (Real.rpow_nonneg (le_of_lt hi) s)
    · simp [hi]
  · exact Matrix.PosSemidef.zero

lemma psdPower_mul_psdPower (s t : ℝ) (A : Matrix α α ℂ) :
    psdPower s A * psdPower t A = psdPower (s + t) A := by
  unfold psdPower
  split_ifs with h
  · set U : Matrix α α ℂ := (h.eigenvectorUnitary : Matrix α α ℂ)
    have hU : Uᴴ * U = 1 := eigUnitary_star_mul_self h
    calc (U * Matrix.diagonal (fun i =>
            ((if 0 < h.eigenvalues i then h.eigenvalues i ^ s else 0 : ℝ) : ℂ)) * Uᴴ) *
         (U * Matrix.diagonal (fun i =>
            ((if 0 < h.eigenvalues i then h.eigenvalues i ^ t else 0 : ℝ) : ℂ)) * Uᴴ)
        = U * (Matrix.diagonal (fun i =>
            ((if 0 < h.eigenvalues i then h.eigenvalues i ^ s else 0 : ℝ) : ℂ)) *
          Matrix.diagonal (fun i =>
            ((if 0 < h.eigenvalues i then h.eigenvalues i ^ t else 0 : ℝ) : ℂ))) * Uᴴ := by
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc Uᴴ U, hU, Matrix.one_mul]
      _ = U * Matrix.diagonal (fun i =>
            ((if 0 < h.eigenvalues i then h.eigenvalues i ^ (s + t) else 0 : ℝ) : ℂ)) * Uᴴ := by
          congr 2
          rw [Matrix.diagonal_mul_diagonal]
          ext i j
          by_cases hij : i = j
          · subst hij
            simp only [Matrix.diagonal_apply_eq]
            by_cases hi : 0 < h.eigenvalues i
            · simp only [hi, ↓reduceIte, ← Complex.ofReal_mul, Real.rpow_add hi]
            · simp [hi]
          · simp [hij]
  · simp

lemma psdPower_one {A : Matrix α α ℂ} (hA : A.PosSemidef) : psdPower 1 A = A := by
  unfold psdPower
  split_ifs with h
  · have hdiag : Matrix.diagonal (fun i =>
        ((if 0 < h.eigenvalues i then h.eigenvalues i ^ (1 : ℝ) else 0 : ℝ) : ℂ)) =
        Matrix.diagonal (fun i => (h.eigenvalues i : ℂ)) := by
      ext i j
      by_cases hij : i = j
      · subst hij
        simp only [Matrix.diagonal_apply_eq]
        by_cases hi : 0 < h.eigenvalues i
        · simp [hi]
        · have h0 : h.eigenvalues i = 0 :=
            le_antisymm (not_lt.mp hi) (hA.eigenvalues_nonneg i)
          simp [h0]
      · simp [hij]
    rw [hdiag]
    exact (spectral_eq h).symm
  · exact absurd hA.isHermitian h

lemma psdPower_half_mul_self {A : Matrix α α ℂ} (hA : A.PosSemidef) :
    psdPower (1 / 2) A * psdPower (1 / 2) A = A := by
  rw [psdPower_mul_psdPower]
  norm_num
  exact psdPower_one hA

lemma psdPower_zero_mul {A : Matrix α α ℂ} (hA : A.PosSemidef) :
    psdPower 0 A * A = A := by
  calc psdPower 0 A * A = psdPower 0 A * psdPower 1 A := by rw [psdPower_one hA]
    _ = psdPower (0 + 1) A := psdPower_mul_psdPower 0 1 A
    _ = A := by rw [zero_add, psdPower_one hA]

lemma mul_psdPower_zero {A : Matrix α α ℂ} (hA : A.PosSemidef) :
    A * psdPower 0 A = A := by
  calc A * psdPower 0 A = psdPower 1 A * psdPower 0 A := by rw [psdPower_one hA]
    _ = psdPower (1 + 0) A := psdPower_mul_psdPower 1 0 A
    _ = A := by rw [add_zero, psdPower_one hA]

lemma psdPower_zero_idem (A : Matrix α α ℂ) : psdPower 0 A * psdPower 0 A = psdPower 0 A := by
  rw [psdPower_mul_psdPower, add_zero]

lemma proj_mul_psdPower_half_eq {P B : Matrix α α ℂ} (hB : B.PosSemidef)
    (hQB : psdPower 0 P * B = B) :
    psdPower 0 P * psdPower (1 / 2) B = psdPower (1 / 2) B := by
  set Q := psdPower 0 P
  have hQ_herm : Q.IsHermitian := psdPower_isHermitian 0 P
  set R := (1 - Q) * psdPower (1 / 2) B
  have hRR : R * Rᴴ = 0 := by
    have h1Q_herm : (1 - Q)ᴴ = 1 - Q := by
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hQ_herm.eq]
    have h1Q_B : (1 - Q) * B = 0 := by
      rw [Matrix.sub_mul, Matrix.one_mul, hQB, sub_self]
    calc R * Rᴴ
        = (1 - Q) * (psdPower (1 / 2) B * psdPower (1 / 2) B) * (1 - Q) := by
          simp only [R, Matrix.conjTranspose_mul, (psdPower_isHermitian (1 / 2) B).eq,
            h1Q_herm, Matrix.mul_assoc]
      _ = (1 - Q) * B * (1 - Q) := by rw [psdPower_half_mul_self hB]
      _ = 0 := by rw [h1Q_B, Matrix.zero_mul]
  have hR_zero : R = 0 := by
    ext i j
    have hdiag : (R * Rᴴ) i i = 0 := by rw [hRR]; rfl
    rw [Matrix.mul_apply] at hdiag
    have hre := congrArg Complex.re hdiag
    simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, Complex.re_sum, Complex.ofReal_re, Complex.zero_re] at hre
    have hsq0 : ‖R i j‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg ‖R i k‖)).mp hre j (Finset.mem_univ j)
    exact norm_eq_zero.mp (by nlinarith [norm_nonneg (R i j)])
  have hsub : psdPower (1 / 2) B - Q * psdPower (1 / 2) B = 0 := by
    simpa [R, Matrix.sub_mul, Matrix.one_mul] using hR_zero
  exact (sub_eq_zero.mp hsub).symm

end FunctionalCalculusAndUnitary
section PolarAndUnitaryDiagonalization

/-- **Polar decomposition:** For any square complex matrix `Z`, there exists a unitary matrix `W`
such that `Wᴴ * W = 1` and `W * Z = psdPower (1 / 2) (Zᴴ * Z)`. -/
theorem exists_polar_unitary {d : ℕ} (Z : Matrix (Fin d) (Fin d) ℂ) :
    ∃ W : Matrix (Fin d) (Fin d) ℂ,
      Wᴴ * W = 1 ∧ W * Z = psdPower (1 / 2) (Zᴴ * Z) := by
  have hZZ : (Zᴴ * Z).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self Z
  let VR : Matrix (Fin d) (Fin d) ℂ := (hZZ.isHermitian.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)
  have hVR : VRᴴ * VR = 1 := eigUnitary_star_mul_self hZZ.isHermitian
  have hVR' : VR * VRᴴ = 1 := eigUnitary_mul_star_self hZZ.isHermitian
  let lam : Fin d → ℝ := hZZ.isHermitian.eigenvalues
  let σ : Fin d → ℝ := fun k => Real.sqrt (lam k)
  let s : Set (Fin d) := { k | 0 < lam k }
  let uvec : Fin d → EuclideanSpace ℂ (Fin d) := fun k =>
    (WithLp.equiv 2 (Fin d → ℂ)).symm (fun m => ((σ k)⁻¹ : ℂ) * (Z *ᵥ fun r => VR r k) m)
  have hinner_Zv : ∀ j k : Fin d,
      star (Z *ᵥ fun r => VR r j) ⬝ᵥ (Z *ᵥ fun r => VR r k) =
        if j = k then (lam k : ℂ) else 0 := by
    intro j k
    have hspec : Zᴴ * Z = VR * Matrix.diagonal (fun i => (lam i : ℂ)) * VRᴴ :=
      spectral_eq hZZ.isHermitian
    have hmul : (VRᴴ * (Zᴴ * Z) * VR) j k = if j = k then (lam k : ℂ) else 0 := by
      rw [hspec]
      calc (VRᴴ * (VR * Matrix.diagonal (fun i => (lam i : ℂ)) * VRᴴ) * VR) j k
          = ((VRᴴ * VR) * Matrix.diagonal (fun i => (lam i : ℂ)) * (VRᴴ * VR)) j k := by
            simp [Matrix.mul_assoc]
        _ = Matrix.diagonal (fun i => (lam i : ℂ)) j k := by rw [hVR, Matrix.one_mul, Matrix.mul_one]
        _ = if j = k then (lam k : ℂ) else 0 := by by_cases hjk : j = k <;> simp [hjk]
    rw [← hmul]
    have hdot : star (Z *ᵥ fun r => VR r j) ⬝ᵥ (Z *ᵥ fun r => VR r k) =
        (star (fun r => VR r j) ⬝ᵥ ((Zᴴ * Z) *ᵥ fun r => VR r k)) := by
      calc star (Z *ᵥ fun r => VR r j) ⬝ᵥ (Z *ᵥ fun r => VR r k)
          = (star (fun r => VR r j) ᵥ* Zᴴ) ⬝ᵥ (Z *ᵥ fun r => VR r k) := by
            congr 1; ext m
            simp [Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply,
              star_sum, star_mul', mul_comm]
        _ = star (fun r => VR r j) ⬝ᵥ (Zᴴ *ᵥ (Z *ᵥ fun r => VR r k)) :=
            (Matrix.dotProduct_mulVec _ _ _).symm
        _ = star (fun r => VR r j) ⬝ᵥ ((Zᴴ * Z) *ᵥ fun r => VR r k) := by
            rw [Matrix.mulVec_mulVec]
    rw [hdot]
    simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, Pi.star_apply,
      Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    refine Finset.sum_congr rfl fun l _ => ?_
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Matrix.conjTranspose_apply, Matrix.conjTranspose_apply]
    ring
  have horth : Orthonormal ℂ (s.domRestrict uvec) := by
    rw [orthonormal_iff_ite]
    rintro ⟨j, hj⟩ ⟨k, hk⟩
    have hjpos : 0 < lam j := hj
    have hkpos : 0 < lam k := hk
    have hσj : 0 < σ j := Real.sqrt_pos.mpr hjpos
    have hσk : 0 < σ k := Real.sqrt_pos.mpr hkpos
    change inner ℂ (uvec j) (uvec k) = if (⟨j, hj⟩ : s) = ⟨k, hk⟩ then 1 else 0
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    have hdot' : dotProduct (uvec k).ofLp (star (uvec j).ofLp) =
        ((σ j)⁻¹ * (σ k)⁻¹ : ℂ) *
          (star (Z *ᵥ fun r => VR r j) ⬝ᵥ (Z *ᵥ fun r => VR r k)) := by
      simp only [uvec, dotProduct, Pi.star_apply, WithLp.equiv_symm_apply]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      simp
      ring
    rw [hdot', hinner_Zv j k]
    by_cases hjk : j = k
    · subst hjk
      simp only [↓reduceIte]
      have hsq : σ j * σ j = lam j := Real.mul_self_sqrt (le_of_lt hjpos)
      have hne : (σ j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hσj)
      rw [← hsq]
      push_cast
      field_simp [hne]
    · have hne : (⟨j, hj⟩ : s) ≠ ⟨k, hk⟩ := fun h => hjk (congrArg Subtype.val h)
      simp [hjk, hne]
  obtain ⟨bL, hbL⟩ := horth.exists_orthonormalBasis_extension_of_card_eq (by simp)
  let VL : Matrix (Fin d) (Fin d) ℂ := fun m k => (bL k).ofLp m
  have hVL : VLᴴ * VL = 1 := by
    ext j k
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hjk := orthonormal_iff_ite.mp bL.orthonormal j k
    rw [EuclideanSpace.inner_eq_star_dotProduct] at hjk
    calc ∑ x : Fin d, VLᴴ j x * VL x k
        = ∑ x : Fin d, (bL k).ofLp x * (starRingEnd ℂ) ((bL j).ofLp x) :=
          Finset.sum_congr rfl fun x _ => by
            change star ((bL j).ofLp x) * (bL k).ofLp x = _
            rw [mul_comm, Complex.star_def]
      _ = if j = k then 1 else 0 := by simpa [dotProduct] using hjk
  have hSVD : Z * VR = VL * Matrix.diagonal (fun k => (σ k : ℂ)) := by
    ext m k
    rw [Matrix.mul_diagonal]
    have hLHS : (Z * VR) m k = (Z *ᵥ fun r => VR r k) m := by
      simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
    rw [hLHS]
    by_cases hk : 0 < lam k
    · have hσk : 0 < σ k := Real.sqrt_pos.mpr hk
      have hne : (σ k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hσk)
      have hbk : VL m k = ((σ k)⁻¹ : ℂ) * (Z *ᵥ fun r => VR r k) m := by
        have := congrArg (fun x : EuclideanSpace ℂ (Fin d) => x.ofLp m) (hbL k hk)
        simpa [VL, uvec] using this
      rw [hbk]
      field_simp [hne]
    · have hlam0 : lam k = 0 := le_antisymm (not_lt.mp hk) (hZZ.eigenvalues_nonneg k)
      have hσ0 : σ k = 0 := by simp [σ, hlam0]
      rw [hσ0, Complex.ofReal_zero, mul_zero]
      have hnorm0 := hinner_Zv k k
      simp only [↓reduceIte, hlam0, Complex.ofReal_zero] at hnorm0
      have hre := congrArg Complex.re hnorm0
      simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul',
        ← Complex.ofReal_pow, Complex.re_sum, Complex.ofReal_re, Complex.zero_re] at hre
      have hm0 : ‖(Z *ᵥ fun r => VR r k) m‖ ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg _).mp hre m (Finset.mem_univ m)
      exact norm_eq_zero.mp (by nlinarith [norm_nonneg ((Z *ᵥ fun r => VR r k) m)])
  refine ⟨VR * VLᴴ, ?_, ?_⟩
  · rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
        ← Matrix.mul_assoc VRᴴ VR, hVR, Matrix.one_mul, unitary_mul_conjTranspose_eq_one hVL]
  · calc (VR * VLᴴ) * Z
        = VR * VLᴴ * (Z * VR) * VRᴴ := by simp only [Matrix.mul_assoc, hVR', Matrix.mul_one]
      _ = VR * (VLᴴ * VL) * Matrix.diagonal (fun k => (σ k : ℂ)) * VRᴴ := by
          rw [hSVD]; simp [Matrix.mul_assoc]
      _ = VR * Matrix.diagonal (fun k => (σ k : ℂ)) * VRᴴ := by rw [hVL, Matrix.mul_one]
      _ = psdPower (1 / 2) (Zᴴ * Z) := by
          unfold psdPower
          split_ifs with h
          · congr 2
            ext i j
            by_cases hij : i = j
            · subst hij
              simp only [Matrix.diagonal_apply_eq]
              by_cases hi : 0 < h.eigenvalues i
              · simp only [hi, ↓reduceIte, σ, lam, Real.sqrt_eq_rpow]
              · have h0 : h.eigenvalues i = 0 := le_antisymm (not_lt.mp hi) (hZZ.eigenvalues_nonneg i)
                simp [σ, lam, h0]
            · simp [hij]
          · exact absurd hZZ.isHermitian h

/-- **Cayley-transform unitary diagonalization:** Every unitary matrix `W` admits a unitary
eigenbasis `UC` with unimodular eigenvalues `e^{i θ_k}`. -/
theorem exists_unitary_eigenbasis {d : ℕ} (W : Matrix (Fin d) (Fin d) ℂ) (hW : Wᴴ * W = 1) :
    ∃ (UC : Matrix (Fin d) (Fin d) ℂ) (θ : Fin d → ℝ),
      UCᴴ * UC = 1 ∧
      ∀ k : Fin d, W *ᵥ (fun m => UC m k) =
        Complex.exp (Complex.I * (θ k : ℂ)) • (fun m => UC m k) := by
  have hex : ∃ α : ℝ, (W.charpoly).eval (Complex.exp (Complex.I * (α : ℂ))) ≠ 0 := by
    by_contra hall
    push Not at hall
    have hinf : Set.Infinite (Set.range (fun n : ℕ => Complex.exp (Complex.I * ((n : ℝ) : ℂ)))) := by
      refine Set.infinite_range_of_injective ?_
      intro m n hmn
      rw [Complex.exp_eq_exp_iff_exists_int] at hmn
      obtain ⟨k, hk⟩ := hmn
      by_cases hkeq : k = 0
      · subst hkeq
        simp only [Int.cast_zero, zero_mul, add_zero] at hk
        have h1 : ((m : ℝ) : ℂ) = ((n : ℝ) : ℂ) := mul_left_cancel₀ Complex.I_ne_zero hk
        exact_mod_cast Complex.ofReal_injective h1
      · have h1 : ((m : ℝ) : ℂ) = ((n : ℝ) : ℂ) + ((2 * Real.pi * k : ℝ) : ℂ) := by
          apply mul_left_cancel₀ Complex.I_ne_zero
          convert hk using 1
          push_cast; ring
        have hreal : (m : ℝ) = (n : ℝ) + 2 * Real.pi * (k : ℝ) := by
          exact_mod_cast h1
        have hpi : (((((m : ℤ) - (n : ℤ)) : ℚ) / (2 * (k : ℚ)) : ℚ) : ℝ) = Real.pi := by
          have hk0 : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hkeq
          push_cast
          field_simp [hk0]
          linarith
        exact absurd ⟨((m : ℤ) - (n : ℤ) : ℚ) / (2 * k : ℚ), hpi⟩ irrational_pi
    have hsub : Set.range (fun n : ℕ => Complex.exp (Complex.I * ((n : ℝ) : ℂ))) ⊆
        { z : ℂ | (W.charpoly).eval z = 0 } := by
      rintro _ ⟨n, rfl⟩
      exact hall n
    have hfin : { z : ℂ | (W.charpoly).eval z = 0 }.Finite := by
      have hne : W.charpoly ≠ 0 := W.charpoly_monic.ne_zero
      refine (W.charpoly.roots.toFinset.finite_toSet).subset ?_
      intro z hz
      simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hne,
        Polynomial.IsRoot.def]
      exact hz
    exact hinf (hfin.subset hsub)
  obtain ⟨α, hα⟩ := hex
  set c : ℂ := Complex.exp (Complex.I * (α : ℂ))
  have hc_conj : star c = c⁻¹ := by
    simp only [c, Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I,
      Complex.conj_ofReal, neg_mul, Complex.exp_neg]
  have hc_ne : c ≠ 0 := Complex.exp_ne_zero _
  set W0 : Matrix (Fin d) (Fin d) ℂ := c⁻¹ • W
  have hW0_unit : W0ᴴ * W0 = 1 := by
    simp only [W0, Matrix.conjTranspose_smul, star_inv₀, hc_conj, inv_inv,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hc_ne, one_smul, hW]
  have hW0_unit' : W0 * W0ᴴ = 1 := unitary_mul_conjTranspose_eq_one hW0_unit
  have hdet_ne : (1 - W0).det ≠ 0 := by
    have hev : (W.charpoly).eval c = (c • (1 : Matrix (Fin d) (Fin d) ℂ) - W).det := by
      rw [Matrix.charpoly]
      change (Polynomial.evalRingHom c) (Matrix.det (Matrix.charmatrix W)) = _
      rw [RingHom.map_det]
      congr 1
      ext i j
      by_cases hij : i = j
      · subst hij; simp [Matrix.charmatrix]
      · simp [Matrix.charmatrix, hij]
    rw [hev] at hα
    have hfac : c • (1 - W0) = c • (1 : Matrix (Fin d) (Fin d) ℂ) - W := by
      simp [W0, smul_sub, smul_smul, mul_inv_cancel₀ hc_ne]
    intro h0
    have hdet0 : (c • (1 - W0)).det = 0 := by rw [Matrix.det_smul, h0, mul_zero]
    rw [hfac] at hdet0
    exact hα hdet0
  set Inv : Matrix (Fin d) (Fin d) ℂ := (1 - W0)⁻¹
  have hInvL : Inv * (1 - W0) = 1 := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet_ne)
  have hInvR : (1 - W0) * Inv = 1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet_ne)
  have hcomm : (1 + W0) * Inv = Inv * (1 + W0) := by
    have h1 : (1 - W0) * (1 + W0) = (1 + W0) * (1 - W0) := by
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add,
        Matrix.one_mul, Matrix.mul_one]
      abel
    calc (1 + W0) * Inv
        = Inv * (1 - W0) * (1 + W0) * Inv := by rw [hInvL, Matrix.one_mul]
      _ = Inv * ((1 - W0) * (1 + W0)) * Inv := by simp [Matrix.mul_assoc]
      _ = Inv * ((1 + W0) * (1 - W0)) * Inv := by rw [h1]
      _ = Inv * (1 + W0) * ((1 - W0) * Inv) := by simp [Matrix.mul_assoc]
      _ = Inv * (1 + W0) := by rw [hInvR, Matrix.mul_one]
  set H : Matrix (Fin d) (Fin d) ℂ := Complex.I • ((1 + W0) * Inv)
  have hH_herm : H.IsHermitian := by
    change Hᴴ = H
    have h1mW0_H : (1 - W0)ᴴ = - W0ᴴ * (1 - W0) := by
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.neg_mul, Matrix.mul_sub,
          Matrix.mul_one, hW0_unit]
      abel
    have h1pW0_H : (1 + W0)ᴴ = W0ᴴ * (1 + W0) := by
      rw [Matrix.conjTranspose_add, Matrix.conjTranspose_one, Matrix.mul_add, Matrix.mul_one, hW0_unit]
      abel
    have hInvH : Invᴴ = - Inv * W0 := by
      have hmul : (1 - W0)ᴴ * (- Inv * W0) = 1 := by
        have hneg : - Inv * W0 = -(Inv * W0) := Matrix.neg_mul Inv W0
        rw [h1mW0_H, hneg, Matrix.mul_neg, Matrix.neg_mul, Matrix.neg_mul, neg_neg,
            Matrix.mul_assoc, ← Matrix.mul_assoc (1 - W0) Inv, hInvR, Matrix.one_mul, hW0_unit]
      have hmul2 : (1 - W0)ᴴ * Invᴴ = 1 := by
        rw [← Matrix.conjTranspose_mul, hInvL, Matrix.conjTranspose_one]
      have hmul_comm : (- Inv * W0) * (1 - W0)ᴴ = 1 := mul_eq_one_comm_complex hmul
      calc Invᴴ = ((- Inv * W0) * (1 - W0)ᴴ) * Invᴴ := by rw [hmul_comm, Matrix.one_mul]
        _ = (- Inv * W0) * ((1 - W0)ᴴ * Invᴴ) := by simp [Matrix.mul_assoc]
        _ = - Inv * W0 := by rw [hmul2, Matrix.mul_one]
    calc Hᴴ = (-Complex.I) • (Invᴴ * (1 + W0)ᴴ) := by
          simp [H, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul]
      _ = (-Complex.I) • ((- Inv * W0) * (W0ᴴ * (1 + W0))) := by rw [hInvH, h1pW0_H]
      _ = Complex.I • (Inv * (W0 * W0ᴴ) * (1 + W0)) := by
          simp [Matrix.mul_assoc, smul_neg, neg_smul]
      _ = Complex.I • (Inv * (1 + W0)) := by rw [hW0_unit', Matrix.mul_one]
      _ = H := by rw [← hcomm]
  have hCayley : (H + Complex.I • (1 : Matrix (Fin d) (Fin d) ℂ)) * W0 =
      H - Complex.I • (1 : Matrix (Fin d) (Fin d) ℂ) := by
    have h1 : H * (1 - W0) = Complex.I • (1 + W0) := by
      calc H * (1 - W0) = Complex.I • ((1 + W0) * (Inv * (1 - W0))) := by
            simp only [H, Matrix.smul_mul, Matrix.mul_assoc]
        _ = Complex.I • (1 + W0) := by rw [hInvL, Matrix.mul_one]
    rw [Matrix.mul_sub, Matrix.mul_one] at h1
    have hI1 : (Complex.I • (1 : Matrix (Fin d) (Fin d) ℂ)) * W0 = Complex.I • W0 := by
      rw [Matrix.smul_mul, Matrix.one_mul]
    rw [Matrix.add_mul, hI1]
    have h2 : H - H * W0 = Complex.I • (1 : Matrix (Fin d) (Fin d) ℂ) + Complex.I • W0 := by
      simpa [smul_add] using h1
    rw [eq_sub_iff_add_eq]
    calc (H * W0 + Complex.I • W0) + Complex.I • (1 : Matrix (Fin d) (Fin d) ℂ)
        = H * W0 + (Complex.I • (1 : Matrix (Fin d) (Fin d) ℂ) + Complex.I • W0) := by abel
      _ = H * W0 + (H - H * W0) := by rw [← h2]
      _ = H := by abel
  let UC : Matrix (Fin d) (Fin d) ℂ := (hH_herm.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)
  have hUC : UCᴴ * UC = 1 := eigUnitary_star_mul_self hH_herm
  let μ : Fin d → ℂ := fun k =>
    c * (((hH_herm.eigenvalues k : ℂ) - Complex.I) / ((hH_herm.eigenvalues k : ℂ) + Complex.I))
  have hμ_norm : ∀ k : Fin d, ‖μ k‖ = 1 := by
    intro k
    have hc1 : ‖c‖ = 1 := by
      have : Complex.I * (α : ℂ) = (α : ℂ) * Complex.I := mul_comm _ _
      rw [show c = Complex.exp ((α : ℂ) * Complex.I) by simp [c, this]]
      exact Complex.norm_exp_ofReal_mul_I α
    have hnum_den : ‖((hH_herm.eigenvalues k : ℂ) - Complex.I)‖ =
        ‖((hH_herm.eigenvalues k : ℂ) + Complex.I)‖ := by
      have hconj : star ((hH_herm.eigenvalues k : ℂ) + Complex.I) =
          (hH_herm.eigenvalues k : ℂ) - Complex.I := by
        simp [sub_eq_add_neg]
      rw [← hconj, norm_star]
    have hden_ne : ‖((hH_herm.eigenvalues k : ℂ) + Complex.I)‖ ≠ 0 := by
      rw [norm_ne_zero_iff]
      intro h0
      have him := congrArg Complex.im h0
      simp at him
    simp only [μ, norm_mul, norm_div, hc1, one_mul, hnum_den, div_self hden_ne]
  let θ : Fin d → ℝ := fun k => Complex.arg (μ k)
  refine ⟨UC, θ, hUC, fun k => ?_⟩
  have hμ_eq : Complex.exp (Complex.I * (θ k : ℂ)) = μ k := by
    have h := Complex.norm_mul_exp_arg_mul_I (μ k)
    rw [hμ_norm k, Complex.ofReal_one, one_mul, mul_comm] at h
    exact h
  rw [hμ_eq]
  have hHeig : H *ᵥ (fun m => UC m k) = (hH_herm.eigenvalues k : ℂ) • (fun m => UC m k) :=
    mulVec_eigUnitary_col hH_herm k
  have hrel := congrArg (fun M => M *ᵥ (fun m => UC m k)) hCayley
  simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at hrel
  have hleft : (H + Complex.I • (1 : Matrix (Fin d) (Fin d) ℂ)) *ᵥ (W0 *ᵥ fun m => UC m k) =
      ((hH_herm.eigenvalues k : ℂ) - Complex.I) • (fun m => UC m k) := by
    rw [hHeig, ← sub_smul] at hrel
    simpa [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] using hrel
  have hHW0 : H * W0 = W0 * H := by
    have h1 : W0 * (1 + W0) = (1 + W0) * W0 := by simp [Matrix.mul_add, Matrix.add_mul]
    have h2 : W0 * Inv = Inv * W0 := by
      have h3 : (1 - W0) * W0 = W0 * (1 - W0) := by simp [Matrix.sub_mul, Matrix.mul_sub]
      calc W0 * Inv = Inv * (1 - W0) * W0 * Inv := by rw [hInvL, Matrix.one_mul]
        _ = Inv * ((1 - W0) * W0) * Inv := by simp [Matrix.mul_assoc]
        _ = Inv * (W0 * (1 - W0)) * Inv := by rw [h3]
        _ = Inv * W0 * ((1 - W0) * Inv) := by simp [Matrix.mul_assoc]
        _ = Inv * W0 := by rw [hInvR, Matrix.mul_one]
    simp only [H, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc, h2, ← Matrix.mul_assoc W0, h1]
  have hHeigW0 : H *ᵥ (W0 *ᵥ fun m => UC m k) =
      (hH_herm.eigenvalues k : ℂ) • (W0 *ᵥ fun m => UC m k) := by
    rw [Matrix.mulVec_mulVec, hHW0, ← Matrix.mulVec_mulVec, hHeig, Matrix.mulVec_smul]
  have hI1v : (Complex.I • (1 : Matrix (Fin d) (Fin d) ℂ)) *ᵥ (W0 *ᵥ fun m => UC m k) =
      Complex.I • (W0 *ᵥ fun m => UC m k) := by
    rw [Matrix.smul_mulVec, Matrix.one_mulVec]
  rw [Matrix.add_mulVec, hHeigW0, hI1v, ← add_smul] at hleft
  have hden_ne : (hH_herm.eigenvalues k : ℂ) + Complex.I ≠ 0 := by
    intro h0; have him := congrArg Complex.im h0; simp at him
  have hW0eig : W0 *ᵥ (fun m => UC m k) =
      (((hH_herm.eigenvalues k : ℂ) - Complex.I) / ((hH_herm.eigenvalues k : ℂ) + Complex.I)) •
        (fun m => UC m k) := by
    have h := congrArg (fun v => (((hH_herm.eigenvalues k : ℂ) + Complex.I)⁻¹) • v) hleft
    simp only [smul_smul, inv_mul_cancel₀ hden_ne, one_smul] at h
    rw [div_eq_inv_mul, h]
  have hW_eq : W = c • W0 := by simp [W0, smul_smul, mul_inv_cancel₀ hc_ne]
  rw [hW_eq, Matrix.smul_mulVec, hW0eig, smul_smul]

end PolarAndUnitaryDiagonalization
end QubitAdditivity
