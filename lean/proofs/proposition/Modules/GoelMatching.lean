/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see the repository root LICENSE. Modified for the operator-norm proof. -/
import GoelPolar
namespace QubitAdditivity

open scoped BigOperators Matrix ComplexOrder
open Polynomial

section Section3MainProofs

private lemma ptraceR_pureProj_posSemidef {α β : Type*} [Fintype α] [Fintype β]
    (ψ : α × β → ℂ) : (ptraceR (pureProj ψ)).PosSemidef := by
  let col : β → Matrix α (Fin 1) ℂ := fun b i _ => ψ (i, b)
  have hsum_b : ptraceR (pureProj ψ) = ∑ b : β, col b * (col b)ᴴ := by
    ext i j
    rw [Matrix.sum_apply]
    change ∑ b : β, ψ (i, b) * star (ψ (j, b)) = ∑ b : β, (col b * (col b)ᴴ) i j
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Matrix.mul_apply, Fin.sum_univ_one]
    rfl
  rw [hsum_b]
  exact posSemidef_sum Finset.univ _ fun b _ => Matrix.posSemidef_self_mul_conjTranspose _

theorem sec3_fuchs_caves_and_polar_matching :
    ∀ (dB dC : ℕ) (U0 U1 : Matrix (Fin dB) (Fin dC) ℂ),
      let P0 := U0 * U0ᴴ
      let P1 := U1 * U1ᴴ
      let G := gramMatrixG U0 U1
      let ρAB := reducedRhoAB U0 U1
      schattenNorm 1 (U0ᴴ * U1) =
        schattenNorm 1 (psdPower (1 / 2) P0 * psdPower (1 / 2) P1) ∧
      G.PosSemidef ∧
      G.trace = P0.trace + P1.trace ∧
      (∃ UB : Matrix (Fin dB) (Fin dB) ℂ,
        UBᴴ * UB = 1 ∧
        let X : Matrix (Fin 2) (Fin dB) ℂ := fun i j =>
          let b : Fin dB → ℂ := fun m => UB m j
          let Pi := if i.val = 0 then P0 else P1
          (Real.sqrt (star b ⬝ᵥ (Pi *ᵥ b)).re : ℂ)
        X * Xᴴ = G) ∧
      (∃ (UC : Matrix (Fin dC) (Fin dC) ℂ) (φ : Fin dC → ℝ),
        UCᴴ * UC = 1 ∧
        let z : Fin dC → Fin 2 × Fin dB → ℂ := fun k p =>
          let v : Fin dC → ℂ := fun m => UC m k
          if p.1.val = 0 then (U0 *ᵥ v) p.2 else (U1 *ᵥ v) p.2
        let D : Fin dC → Matrix (Fin 2) (Fin 2) ℂ := fun k =>
          !![1, 0; 0, Complex.exp (Complex.I * (φ k : ℂ))]
        (∑ k : Fin dC, pureProj (z k) = ρAB) ∧
        (∑ k : Fin dC, D k * ptraceR (pureProj (z k)) * (D k)ᴴ = G) ∧
        (∀ k, (D k)ᴴ * D k = 1)) := by
  intro dB dC U0 U1
  dsimp only
  set P0 := U0 * U0ᴴ
  set P1 := U1 * U1ᴴ
  set G := gramMatrixG U0 U1
  set ρAB := reducedRhoAB U0 U1
  have hP0_psd : P0.PosSemidef := Matrix.posSemidef_self_mul_conjTranspose U0
  have hP1_psd : P1.PosSemidef := Matrix.posSemidef_self_mul_conjTranspose U1
  set sP0 := psdPower (1 / 2) P0
  set sP1 := psdPower (1 / 2) P1
  have hsP0_h : sP0.IsHermitian := psdPower_isHermitian (1 / 2) P0
  have hsP1_h : sP1.IsHermitian := psdPower_isHermitian (1 / 2) P1
  -- (1a) Lemma 3.1 trace-norm identity
  have hf_eq : schattenNorm 1 (U0ᴴ * U1) = schattenNorm 1 (sP0 * sP1) := by
    unfold schattenNorm
    simp only [one_div, inv_one, Real.rpow_one]
    have hZ1 : ((U0ᴴ * U1)ᴴ * (U0ᴴ * U1)).PosSemidef :=
      Matrix.posSemidef_conjTranspose_mul_self (U0ᴴ * U1)
    have hZ2 : ((sP0 * sP1)ᴴ * (sP0 * sP1)).PosSemidef :=
      Matrix.posSemidef_conjTranspose_mul_self (sP0 * sP1)
    have hM : (sP0 * P1 * sP0).PosSemidef := by
      simpa [hsP0_h.eq, Matrix.mul_assoc] using posSemidef_conj_matrix hP1_psd sP0
    have hL : ∑ j : Fin dC, (max 0 (hermEigenvalues ((U0ᴴ * U1)ᴴ * (U0ᴴ * U1)) j)) ^ ((2 : ℝ)⁻¹) =
        ∑ i : Fin dB, (hermEigenvalues (sP0 * P1 * sP0) i) ^ ((2 : ℝ)⁻¹) := by
      have hmax : ∑ j : Fin dC, (max 0 (hermEigenvalues ((U0ᴴ * U1)ᴴ * (U0ᴴ * U1)) j)) ^ ((2 : ℝ)⁻¹) =
          ∑ j : Fin dC, (hermEigenvalues ((U0ᴴ * U1)ᴴ * (U0ᴴ * U1)) j) ^ ((2 : ℝ)⁻¹) :=
        Finset.sum_congr rfl fun j _ => by rw [max_zero_hermEigenvalues hZ1]
      rw [hmax]
      have hfac1 : (U0ᴴ * U1)ᴴ * (U0ᴴ * U1) = (U1ᴴ * sP0) * (sP0 * U1) := by
        calc (U0ᴴ * U1)ᴴ * (U0ᴴ * U1)
            = U1ᴴ * P0 * U1 := by
              rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
              simp [P0, Matrix.mul_assoc]
          _ = U1ᴴ * (sP0 * sP0) * U1 := by rw [psdPower_half_mul_self hP0_psd]
          _ = (U1ᴴ * sP0) * (sP0 * U1) := by simp [Matrix.mul_assoc]
      have hfac2 : (sP0 * U1) * (U1ᴴ * sP0) = sP0 * P1 * sP0 := by simp [P1, Matrix.mul_assoc]
      rw [hfac1]
      have hcomm := sum_hermEigenvalues_mul_comm (A := U1ᴴ * sP0) (B := sP0 * U1)
        (hfac1 ▸ hZ1.isHermitian) (hfac2 ▸ hM.isHermitian)
        (fun x => x ^ ((2 : ℝ)⁻¹)) (Real.zero_rpow (by norm_num))
      rw [hfac2] at hcomm
      exact hcomm
    have hR : ∑ j : Fin dB, (max 0 (hermEigenvalues ((sP0 * sP1)ᴴ * (sP0 * sP1)) j)) ^ ((2 : ℝ)⁻¹) =
        ∑ i : Fin dB, (hermEigenvalues (sP0 * P1 * sP0) i) ^ ((2 : ℝ)⁻¹) := by
      have hmax : ∑ j : Fin dB, (max 0 (hermEigenvalues ((sP0 * sP1)ᴴ * (sP0 * sP1)) j)) ^ ((2 : ℝ)⁻¹) =
          ∑ j : Fin dB, (hermEigenvalues ((sP0 * sP1)ᴴ * (sP0 * sP1)) j) ^ ((2 : ℝ)⁻¹) :=
        Finset.sum_congr rfl fun j _ => by rw [max_zero_hermEigenvalues hZ2]
      rw [hmax]
      have hfac2 : (sP0 * sP1) * (sP0 * sP1)ᴴ = sP0 * P1 * sP0 := by
        rw [Matrix.conjTranspose_mul, hsP0_h.eq, hsP1_h.eq, Matrix.mul_assoc,
            ← Matrix.mul_assoc sP1 sP1, psdPower_half_mul_self hP1_psd]
        simp [Matrix.mul_assoc]
      have hcomm := sum_hermEigenvalues_mul_comm (A := (sP0 * sP1)ᴴ) (B := sP0 * sP1)
        hZ2.isHermitian (hfac2 ▸ hM.isHermitian)
        (fun x => x ^ ((2 : ℝ)⁻¹)) (Real.zero_rpow (by norm_num))
      rw [hfac2] at hcomm
      exact hcomm
    rw [hL, hR]
  -- (3) Build Lemma 3.3 polar-unitary ensemble
  set Z := U0ᴴ * U1
  obtain ⟨W, hW_unit, hWZ⟩ := exists_polar_unitary Z
  obtain ⟨UC, θ, hUC_unit, hW_eig⟩ := exists_unitary_eigenbasis W hW_unit
  have hUC_unit' : UC * UCᴴ = 1 := unitary_mul_conjTranspose_eq_one hUC_unit
  let vcol : Fin dC → Fin dC → ℂ := fun k m => UC m k
  let cZ : Fin dC → ℂ := fun k => star (vcol k) ⬝ᵥ (Z *ᵥ vcol k)
  let φ : Fin dC → ℝ := fun k => -(Complex.arg (cZ k))
  let z : Fin dC → Fin 2 × Fin dB → ℂ := fun k p =>
    if p.1.val = 0 then (U0 *ᵥ vcol k) p.2 else (U1 *ᵥ vcol k) p.2
  let D : Fin dC → Matrix (Fin 2) (Fin 2) ℂ := fun k =>
    !![1, 0; 0, Complex.exp (Complex.I * (φ k : ℂ))]
  have hD_unit : ∀ k, (D k)ᴴ * D k = 1 := by
    intro k
    ext i j
    fin_cases i <;> fin_cases j <;> simp [D, Matrix.mul_apply,
      ← Complex.exp_conj, ← Complex.exp_add]
  have hsum_cZ : ∑ k : Fin dC, ‖cZ k‖ = schattenNorm 1 (sP0 * sP1) := by
    rw [← hf_eq]
    have hZZ : (Zᴴ * Z).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self Z
    have habsZ_psd : (psdPower (1 / 2) (Zᴴ * Z)).PosSemidef := psdPower_posSemidef (1 / 2) (Zᴴ * Z)
    have hterm : ∀ k : Fin dC,
        (‖cZ k‖ : ℂ) = star (vcol k) ⬝ᵥ (psdPower (1 / 2) (Zᴴ * Z) *ᵥ vcol k) := by
      intro k
      have hWeig_star : Wᴴ *ᵥ vcol k = Complex.exp (-(Complex.I * (θ k : ℂ))) • vcol k := by
        have h1 := congrArg (fun v => Wᴴ *ᵥ v) (hW_eig k)
        rw [Matrix.mulVec_mulVec, hW_unit, Matrix.one_mulVec, Matrix.mulVec_smul] at h1
        have h2 := congrArg (fun v => Complex.exp (-(Complex.I * (θ k : ℂ))) • v) h1
        simp only [smul_smul, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_smul] at h2
        exact h2.symm
      have hval : star (vcol k) ⬝ᵥ (psdPower (1 / 2) (Zᴴ * Z) *ᵥ vcol k) =
          Complex.exp (Complex.I * (θ k : ℂ)) * cZ k := by
        rw [← hWZ, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
        have hleft : star (vcol k) ᵥ* W = star (Wᴴ *ᵥ vcol k) := by
          ext m
          simp [Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply,
            star_sum, star_mul', mul_comm]
        rw [hleft, hWeig_star]
        have hst : star (Complex.exp (-(Complex.I * (θ k : ℂ))) • vcol k) =
            Complex.exp (Complex.I * (θ k : ℂ)) • star (vcol k) := by
          ext m
          simp [← Complex.exp_conj]
        rw [hst, smul_dotProduct, smul_eq_mul]
      have hre_nn : 0 ≤ (star (vcol k) ⬝ᵥ (psdPower (1 / 2) (Zᴴ * Z) *ᵥ vcol k)).re := by
        simpa [RCLike.re_to_complex] using habsZ_psd.re_dotProduct_nonneg (vcol k)
      have him_0 : (star (vcol k) ⬝ᵥ (psdPower (1 / 2) (Zᴴ * Z) *ᵥ vcol k)).im = 0 :=
        herm_quadForm_im_zero (psdPower_isHermitian (1 / 2) (Zᴴ * Z)) (vcol k)
      have hreal : star (vcol k) ⬝ᵥ (psdPower (1 / 2) (Zᴴ * Z) *ᵥ vcol k) =
          ((star (vcol k) ⬝ᵥ (psdPower (1 / 2) (Zᴴ * Z) *ᵥ vcol k)).re : ℂ) :=
        Complex.ext rfl (by simpa using him_0)
      have hnorm_eq : ‖star (vcol k) ⬝ᵥ (psdPower (1 / 2) (Zᴴ * Z) *ᵥ vcol k)‖ = ‖cZ k‖ := by
        rw [hval, norm_mul]
        have h1 : ‖Complex.exp (Complex.I * (θ k : ℂ))‖ = 1 := by
          rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I (θ k)
        rw [h1, one_mul]
      rw [hreal, Complex.norm_real, Real.norm_of_nonneg hre_nn] at hnorm_eq
      rw [hreal, hnorm_eq]
    have htr_abs : (psdPower (1 / 2) (Zᴴ * Z)).trace = (schattenNorm 1 Z : ℂ) := by
      unfold psdPower
      split_ifs with h
      · rw [Matrix.trace_mul_cycle]
        change (((h.eigenvectorUnitary : Matrix (Fin dC) (Fin dC) ℂ)ᴴ *
            (h.eigenvectorUnitary : Matrix (Fin dC) (Fin dC) ℂ)) * _).trace = _
        rw [eigUnitary_star_mul_self h, Matrix.one_mul, Matrix.trace_diagonal]
        unfold schattenNorm
        simp only [one_div, inv_one, Real.rpow_one, Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hermEigenvalues_eq_eigenvalues h, max_eq_right (hZZ.eigenvalues_nonneg j)]
        by_cases hj : 0 < h.eigenvalues j
        · simp [hj]
        · have h0 : h.eigenvalues j = 0 := le_antisymm (not_lt.mp hj) (hZZ.eigenvalues_nonneg j)
          simp [h0, Real.zero_rpow (by norm_num : (2 : ℝ)⁻¹ ≠ 0)]
      · exact absurd hZZ.isHermitian h
    have hsum_C : ((∑ k : Fin dC, ‖cZ k‖ : ℝ) : ℂ) = (schattenNorm 1 Z : ℂ) := by
      rw [Complex.ofReal_sum, ← htr_abs]
      calc ∑ k : Fin dC, (‖cZ k‖ : ℂ)
          = ∑ k : Fin dC, star (vcol k) ⬝ᵥ (psdPower (1 / 2) (Zᴴ * Z) *ᵥ vcol k) :=
            Finset.sum_congr rfl fun k _ => hterm k
        _ = (psdPower (1 / 2) (Zᴴ * Z)).trace :=
            sum_quadForm_unitary_eq_trace hUC_unit (psdPower (1 / 2) (Zᴴ * Z))
    exact Complex.ofReal_injective hsum_C
  have hsum_z : ∑ k : Fin dC, pureProj (z k) = ρAB := by
    ext p q
    simp only [Matrix.sum_apply, pureProj, z, ρAB, reducedRhoAB]
    rcases p with ⟨i, b1⟩
    rcases q with ⟨j, b2⟩
    have hblock : ∀ (A B : Matrix (Fin dB) (Fin dC) ℂ),
        ∑ k : Fin dC, (A *ᵥ vcol k) b1 * star ((B *ᵥ vcol k) b2) = (A * Bᴴ) b1 b2 := by
      intro A B
      have h1 : ∑ k : Fin dC, (A *ᵥ vcol k) b1 * star ((B *ᵥ vcol k) b2) =
          ((A * UC) * (B * UC)ᴴ) b1 b2 := by
        rw [Matrix.mul_apply]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, vcol, Matrix.conjTranspose_apply]
      rw [h1, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc UC UCᴴ,
          hUC_unit', Matrix.one_mul]
    fin_cases i <;> fin_cases j
    · simpa using hblock U0 U0
    · simpa using hblock U0 U1
    · simpa using hblock U1 U0
    · simpa using hblock U1 U1
  have hsum_D : ∑ k : Fin dC, D k * ptraceR (pureProj (z k)) * (D k)ᴴ = G := by
    have hdiag_entry : ∀ k : Fin dC,
        let τ := D k * ptraceR (pureProj (z k)) * (D k)ᴴ
        τ 0 0 = star (vcol k) ⬝ᵥ ((U0ᴴ * U0) *ᵥ vcol k) ∧
        τ 1 1 = star (vcol k) ⬝ᵥ ((U1ᴴ * U1) *ᵥ vcol k) ∧
        τ 0 1 = (‖cZ k‖ : ℂ) ∧
        τ 1 0 = (‖cZ k‖ : ℂ) := by
      intro k
      have hphase : Complex.exp (-(Complex.I * (φ k : ℂ))) * star (cZ k) = (‖cZ k‖ : ℂ) := by
        have h1 := Complex.norm_mul_exp_arg_mul_I (cZ k)
        have h2 := congrArg star h1
        simp only [Complex.star_def, map_mul, Complex.conj_ofReal, ← Complex.exp_conj,
          Complex.conj_I] at h2
        have h3 := congrArg (fun w => Complex.exp (Complex.I * (Complex.arg (cZ k) : ℂ)) * w) h2
        have hexp : Complex.exp (Complex.I * (Complex.arg (cZ k) : ℂ)) *
            Complex.exp ((Complex.arg (cZ k) : ℂ) * -Complex.I) = 1 := by
          rw [← Complex.exp_add]
          have : Complex.I * (Complex.arg (cZ k) : ℂ) + (Complex.arg (cZ k) : ℂ) * -Complex.I = 0 := by ring
          rw [this, Complex.exp_zero]
        have h4 : Complex.exp (-(Complex.I * (φ k : ℂ))) * star (cZ k) =
            Complex.exp (Complex.I * (Complex.arg (cZ k) : ℂ)) * star (cZ k) := by simp [φ]
        rw [h4]
        calc Complex.exp (Complex.I * (Complex.arg (cZ k) : ℂ)) * star (cZ k)
            = Complex.exp (Complex.I * (Complex.arg (cZ k) : ℂ)) *
              ((‖cZ k‖ : ℂ) * Complex.exp ((Complex.arg (cZ k) : ℂ) * -Complex.I)) := by
              simpa [Complex.star_def] using h3.symm
          _ = (‖cZ k‖ : ℂ) * (Complex.exp (Complex.I * (Complex.arg (cZ k) : ℂ)) *
              Complex.exp ((Complex.arg (cZ k) : ℂ) * -Complex.I)) := by ring
          _ = (‖cZ k‖ : ℂ) := by rw [hexp, mul_one]
      have hphase' : Complex.exp (Complex.I * (φ k : ℂ)) * cZ k = (‖cZ k‖ : ℂ) := by
        have h := congrArg star hphase
        simpa [Complex.star_def, ← Complex.exp_conj, mul_comm] using h
      have hpt_gen : ∀ (A B : Matrix (Fin dB) (Fin dC) ℂ),
          ∑ b : Fin dB, (A *ᵥ vcol k) b * star ((B *ᵥ vcol k) b) =
            star (vcol k) ⬝ᵥ ((Bᴴ * A) *ᵥ vcol k) := by
        intro A B
        simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.conjTranspose_apply,
          Pi.star_apply, star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun l _ => by ring
      have hpt00 : ptraceR (pureProj (z k)) 0 0 = star (vcol k) ⬝ᵥ ((U0ᴴ * U0) *ᵥ vcol k) := by
        simpa [ptraceR, pureProj, z] using hpt_gen U0 U0
      have hpt11 : ptraceR (pureProj (z k)) 1 1 = star (vcol k) ⬝ᵥ ((U1ᴴ * U1) *ᵥ vcol k) := by
        simpa [ptraceR, pureProj, z] using hpt_gen U1 U1
      have hpt10 : ptraceR (pureProj (z k)) 1 0 = cZ k := by
        simpa [ptraceR, pureProj, z, cZ, Z] using hpt_gen U1 U0
      have hpt01 : ptraceR (pureProj (z k)) 0 1 = star (cZ k) := by
        rw [← hpt10]; simp [ptraceR, pureProj, mul_comm]
      have hconj_exp : star (Complex.exp (Complex.I * (φ k : ℂ))) =
          Complex.exp (-(Complex.I * (φ k : ℂ))) := by
        simp [← Complex.exp_conj]
      have hexp_mul : Complex.exp (Complex.I * (φ k : ℂ)) *
          Complex.exp (-(Complex.I * (φ k : ℂ))) = 1 := by
        rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp [D, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct, hpt00]
      · simp only [D, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
          Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
          star_zero, zero_mul, zero_add, mul_zero, hconj_exp, hpt11]
        calc Complex.exp (Complex.I * (φ k : ℂ)) * (star (vcol k) ⬝ᵥ (U1ᴴ * U1) *ᵥ vcol k) *
              Complex.exp (-(Complex.I * (φ k : ℂ)))
            = (Complex.exp (Complex.I * (φ k : ℂ)) * Complex.exp (-(Complex.I * (φ k : ℂ)))) *
              (star (vcol k) ⬝ᵥ (U1ᴴ * U1) *ᵥ vcol k) := by ring
          _ = star (vcol k) ⬝ᵥ (U1ᴴ * U1) *ᵥ vcol k := by rw [hexp_mul, one_mul]
      · simp only [D, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
          Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
          star_zero, zero_mul, zero_add, mul_zero, add_zero, one_mul, hconj_exp, hpt01]
        rw [mul_comm]
        exact hphase
      · simp only [D, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
          Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
          star_zero, star_one, zero_mul, zero_add, mul_zero, add_zero, mul_one, hpt10]
        exact hphase'
    have htr_U : ∀ (U : Matrix (Fin dB) (Fin dC) ℂ),
        ∑ k : Fin dC, star (vcol k) ⬝ᵥ ((Uᴴ * U) *ᵥ vcol k) = (U * Uᴴ).trace := by
      intro U
      rw [sum_quadForm_unitary_eq_trace hUC_unit (Uᴴ * U), Matrix.trace_mul_comm]
    ext i j
    fin_cases i <;> fin_cases j
    · simp only [Matrix.sum_apply, Fin.zero_eta, G, gramMatrixG, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero]
      rw [Finset.sum_congr rfl fun k _ => (hdiag_entry k).1]
      exact htr_U U0
    · simp only [Matrix.sum_apply, Fin.zero_eta, Fin.mk_one, G, gramMatrixG, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [Finset.sum_congr rfl fun k _ => (hdiag_entry k).2.2.1, ← Complex.ofReal_sum, hsum_cZ]
    · simp only [Matrix.sum_apply, Fin.zero_eta, Fin.mk_one, G, gramMatrixG, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [Finset.sum_congr rfl fun k _ => (hdiag_entry k).2.2.2, ← Complex.ofReal_sum, hsum_cZ]
    · simp only [Matrix.sum_apply, Fin.mk_one, G, gramMatrixG, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_one]
      rw [Finset.sum_congr rfl fun k _ => (hdiag_entry k).2.1]
      exact htr_U U1
  have htau_psd : ∀ k : Fin dC, (ptraceR (pureProj (z k))).PosSemidef :=
    fun k => ptraceR_pureProj_posSemidef (z k)
  have hG_psd : G.PosSemidef := by
    rw [← hsum_D]
    exact posSemidef_sum Finset.univ _ fun k _ => posSemidef_conj_matrix (htau_psd k) (D k)
  have hG_tr : G.trace = P0.trace + P1.trace := by
    simp [G, gramMatrixG, Matrix.trace, Fin.sum_univ_two, P0, P1]
  -- (2) Lemma 3.2: Fuchs--Caves orthonormal basis UB via H_tilde = H - (1 - Q)
  have hFC : ∃ UB : Matrix (Fin dB) (Fin dB) ℂ,
      UBᴴ * UB = 1 ∧
      let X : Matrix (Fin 2) (Fin dB) ℂ := fun i j =>
        let b : Fin dB → ℂ := fun m => UB m j
        let Pi := if i.val = 0 then P0 else P1
        (Real.sqrt (star b ⬝ᵥ (Pi *ᵥ b)).re : ℂ)
      X * Xᴴ = G := by
    set Q := psdPower 0 P0
    set invsP0 := psdPower (-(1 / 2 : ℝ)) P0
    set M := sP0 * P1 * sP0
    have hM_psd : M.PosSemidef := by
      have h := posSemidef_conj_matrix hP1_psd sP0
      rw [hsP0_h.eq] at h
      exact h
    set sM := psdPower (1 / 2) M
    set H := invsP0 * sM * invsP0
    have hH_psd : H.PosSemidef := by
      have h := posSemidef_conj_matrix (psdPower_posSemidef (1 / 2) M) invsP0
      rw [(psdPower_isHermitian (-(1 / 2 : ℝ)) P0).eq] at h
      exact h
    have hQ_herm : Q.IsHermitian := psdPower_isHermitian 0 P0
    have hQ_idem : Q * Q = Q := psdPower_zero_idem P0
    have hQH : Q * H = H := by
      have h1 : Q * invsP0 = invsP0 := by simp only [Q, invsP0, psdPower_mul_psdPower, zero_add]
      simp only [H, ← Matrix.mul_assoc, h1]
    have hHQ : H * Q = H := by
      have h1 : invsP0 * Q = invsP0 := by simp only [Q, invsP0, psdPower_mul_psdPower, add_zero]
      simp only [H, Matrix.mul_assoc, h1]
    have hQM : Q * M = M := by
      have h1 : Q * sP0 = sP0 := by simp only [Q, sP0, psdPower_mul_psdPower, zero_add]
      simp only [M, ← Matrix.mul_assoc, h1]
    have hQsM : Q * sM = sM := proj_mul_psdPower_half_eq hM_psd hQM
    have hHPH : H * P0 * H = Q * P1 * Q := by
      have hinvs : invsP0 * sP0 = Q := by
        simp only [invsP0, sP0, Q, psdPower_mul_psdPower, neg_add_cancel]
      have hsinv : sP0 * invsP0 = Q := by
        simp only [invsP0, sP0, Q, psdPower_mul_psdPower, add_neg_cancel]
      have hsMQ : sM * Q = sM := by
        have h := congrArg Matrix.conjTranspose hQsM
        rw [Matrix.conjTranspose_mul, (psdPower_isHermitian (1 / 2) M).eq, hQ_herm.eq] at h
        exact h
      calc H * P0 * H
          = invsP0 * sM * (invsP0 * sP0) * (sP0 * invsP0) * sM * invsP0 := by
            conv_lhs => rw [← psdPower_half_mul_self hP0_psd]
            simp only [H, sP0, Matrix.mul_assoc]
        _ = invsP0 * (sM * Q) * (Q * sM) * invsP0 := by rw [hinvs, hsinv]; simp [Matrix.mul_assoc]
        _ = invsP0 * (sM * sM) * invsP0 := by rw [hsMQ, hQsM]; simp [Matrix.mul_assoc]
        _ = invsP0 * (sP0 * P1 * sP0) * invsP0 := by rw [psdPower_half_mul_self hM_psd]
        _ = (invsP0 * sP0) * P1 * (sP0 * invsP0) := by simp [Matrix.mul_assoc]
        _ = Q * P1 * Q := by rw [hinvs, hsinv]
    set Htilde : Matrix (Fin dB) (Fin dB) ℂ := H - (1 - Q)
    have hHt_herm : Htilde.IsHermitian := by
      change (H - (1 - Q))ᴴ = H - (1 - Q)
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
          hH_psd.isHermitian.eq, hQ_herm.eq]
    let UB : Matrix (Fin dB) (Fin dB) ℂ := (hHt_herm.eigenvectorUnitary : Matrix (Fin dB) (Fin dB) ℂ)
    have hUB : UBᴴ * UB = 1 := eigUnitary_star_mul_self hHt_herm
    refine ⟨UB, hUB, ?_⟩
    dsimp only
    let bcol : Fin dB → Fin dB → ℂ := fun j m => UB m j
    have hdiag_X : ∀ (P : Matrix (Fin dB) (Fin dB) ℂ), P.PosSemidef →
        ∑ j : Fin dB,
          ((Real.sqrt (star (bcol j) ⬝ᵥ (P *ᵥ bcol j)).re : ℂ) *
           star (Real.sqrt (star (bcol j) ⬝ᵥ (P *ᵥ bcol j)).re : ℂ)) = P.trace := by
      intro P hP
      have hterm : ∀ j : Fin dB,
          (Real.sqrt (star (bcol j) ⬝ᵥ (P *ᵥ bcol j)).re : ℂ) *
            star (Real.sqrt (star (bcol j) ⬝ᵥ (P *ᵥ bcol j)).re : ℂ) =
            star (bcol j) ⬝ᵥ (P *ᵥ bcol j) := by
        intro j
        have hnn : 0 ≤ (star (bcol j) ⬝ᵥ (P *ᵥ bcol j)).re := by
          simpa [RCLike.re_to_complex] using hP.re_dotProduct_nonneg (bcol j)
        have him0 := herm_quadForm_im_zero hP.isHermitian (bcol j)
        rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt hnn]
        exact Complex.ext rfl (by simp [him0])
      rw [Finset.sum_congr rfl fun j _ => hterm j]
      exact sum_quadForm_unitary_eq_trace hUB P
    have hoff_X : ∑ j : Fin dB,
        Real.sqrt (star (bcol j) ⬝ᵥ (P0 *ᵥ bcol j)).re *
          Real.sqrt (star (bcol j) ⬝ᵥ (P1 *ᵥ bcol j)).re =
        schattenNorm 1 (sP0 * sP1) := by
      have hterm_j : ∀ j : Fin dB,
          ((Real.sqrt (star (bcol j) ⬝ᵥ (P0 *ᵥ bcol j)).re *
            Real.sqrt (star (bcol j) ⬝ᵥ (P1 *ᵥ bcol j)).re : ℝ) : ℂ) =
            star (bcol j) ⬝ᵥ ((H * P0) *ᵥ bcol j) := by
        intro j
        set hj := hHt_herm.eigenvalues j
        have heig : Htilde *ᵥ bcol j = (hj : ℂ) • bcol j :=
          mulVec_eigUnitary_col hHt_herm j
        have h1Q_Ht : (1 - Q) * Htilde = -(1 - Q) := by
          simp only [Htilde, Matrix.mul_sub, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_one,
            hQH, hQ_idem]; abel
        have hQ_Ht : Q * Htilde = H := by
          simp only [Htilde, Matrix.mul_sub, Matrix.mul_one, hQH, hQ_idem, sub_self, sub_zero]
        by_cases hsign : 0 ≤ hj
        · have h1Qb : (1 - Q) *ᵥ bcol j = 0 := by
            have h1 : (1 - Q) *ᵥ (Htilde *ᵥ bcol j) = (hj : ℂ) • ((1 - Q) *ᵥ bcol j) := by
              rw [heig, Matrix.mulVec_smul]
            rw [Matrix.mulVec_mulVec, h1Q_Ht, Matrix.neg_mulVec] at h1
            have h2 : ((hj + 1 : ℝ) : ℂ) • ((1 - Q) *ᵥ bcol j) = 0 := by
              push_cast; rw [add_smul, one_smul, ← h1]; abel
            exact (smul_eq_zero.mp h2).resolve_left (Complex.ofReal_ne_zero.mpr (by linarith))
          have hQb : Q *ᵥ bcol j = bcol j := by
            have h1 : bcol j - Q *ᵥ bcol j = 0 := by
              simpa [Matrix.sub_mulVec, Matrix.one_mulVec] using h1Qb
            exact (sub_eq_zero.mp h1).symm
          have hHb : H *ᵥ bcol j = (hj : ℂ) • bcol j := by
            have h1 := congrArg (fun v => Q *ᵥ v) heig
            rw [Matrix.mulVec_mulVec, hQ_Ht, Matrix.mulVec_smul, hQb] at h1
            exact h1
          have hleftH : star (bcol j) ᵥ* H = (hj : ℂ) • star (bcol j) := by
            rw [← herm_star_mulVec hH_psd.isHermitian, hHb]
            ext m; simp
          have hleftQ : star (bcol j) ᵥ* Q = star (bcol j) := by
            rw [← herm_star_mulVec hQ_herm, hQb]
          have hX1sq : (star (bcol j) ⬝ᵥ (P1 *ᵥ bcol j)).re =
              hj ^ 2 * (star (bcol j) ⬝ᵥ (P0 *ᵥ bcol j)).re := by
            have h1 : star (bcol j) ⬝ᵥ (P1 *ᵥ bcol j) =
                star (bcol j) ⬝ᵥ ((H * P0 * H) *ᵥ bcol j) := by
              rw [hHPH]
              calc star (bcol j) ⬝ᵥ (P1 *ᵥ bcol j)
                  = (star (bcol j) ᵥ* Q) ⬝ᵥ (P1 *ᵥ (Q *ᵥ bcol j)) := by rw [hleftQ, hQb]
                _ = star (bcol j) ⬝ᵥ (Q *ᵥ (P1 *ᵥ (Q *ᵥ bcol j))) :=
                    (Matrix.dotProduct_mulVec _ _ _).symm
                _ = star (bcol j) ⬝ᵥ ((Q * P1 * Q) *ᵥ bcol j) := by
                    simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
            have h2 : star (bcol j) ⬝ᵥ ((H * P0 * H) *ᵥ bcol j) =
                ((hj ^ 2 : ℝ) : ℂ) * (star (bcol j) ⬝ᵥ (P0 *ᵥ bcol j)) := by
              calc star (bcol j) ⬝ᵥ ((H * P0 * H) *ᵥ bcol j)
                  = star (bcol j) ⬝ᵥ (H *ᵥ (P0 *ᵥ (H *ᵥ bcol j))) := by
                    simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
                _ = (star (bcol j) ᵥ* H) ⬝ᵥ (P0 *ᵥ ((hj : ℂ) • bcol j)) := by
                    rw [hHb, Matrix.dotProduct_mulVec]
                _ = ((hj ^ 2 : ℝ) : ℂ) * (star (bcol j) ⬝ᵥ (P0 *ᵥ bcol j)) := by
                    rw [hleftH, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct,
                        smul_eq_mul, smul_eq_mul]
                    push_cast; ring
            rw [h1, h2]
            simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
          have hP0_nn : 0 ≤ (star (bcol j) ⬝ᵥ (P0 *ᵥ bcol j)).re := by
            simpa [RCLike.re_to_complex] using hP0_psd.re_dotProduct_nonneg (bcol j)
          have hP0_im := herm_quadForm_im_zero hP0_psd.isHermitian (bcol j)
          have hprod : Real.sqrt (star (bcol j) ⬝ᵥ (P0 *ᵥ bcol j)).re *
              Real.sqrt (star (bcol j) ⬝ᵥ (P1 *ᵥ bcol j)).re =
              hj * (star (bcol j) ⬝ᵥ (P0 *ᵥ bcol j)).re := by
            rw [hX1sq, Real.sqrt_mul (sq_nonneg hj), Real.sqrt_sq hsign]
            calc Real.sqrt (star (bcol j) ⬝ᵥ (P0 *ᵥ bcol j)).re *
                  (hj * Real.sqrt (star (bcol j) ⬝ᵥ (P0 *ᵥ bcol j)).re)
                = hj * (Real.sqrt (star (bcol j) ⬝ᵥ (P0 *ᵥ bcol j)).re *
                    Real.sqrt (star (bcol j) ⬝ᵥ (P0 *ᵥ bcol j)).re) := by ring
              _ = hj * (star (bcol j) ⬝ᵥ (P0 *ᵥ bcol j)).re := by rw [Real.mul_self_sqrt hP0_nn]
          rw [hprod]
          have hRHS : star (bcol j) ⬝ᵥ ((H * P0) *ᵥ bcol j) =
              (hj : ℂ) * (star (bcol j) ⬝ᵥ (P0 *ᵥ bcol j)) := by
            rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, hleftH, smul_dotProduct, smul_eq_mul]
          rw [hRHS]
          have hreal : star (bcol j) ⬝ᵥ (P0 *ᵥ bcol j) =
              ((star (bcol j) ⬝ᵥ (P0 *ᵥ bcol j)).re : ℂ) :=
            Complex.ext rfl (by simp [hP0_im])
          conv_rhs => rw [hreal]
          rw [← Complex.ofReal_mul]
        · have hneg : hj < 0 := not_le.mp hsign
          have hQb : Q *ᵥ bcol j = 0 := by
            have h1 := congrArg (fun v => Q *ᵥ v) heig
            rw [Matrix.mulVec_mulVec, hQ_Ht, Matrix.mulVec_smul] at h1
            have hHq : star (Q *ᵥ bcol j) ⬝ᵥ (H *ᵥ (Q *ᵥ bcol j)) =
                (hj : ℂ) * (star (Q *ᵥ bcol j) ⬝ᵥ (Q *ᵥ bcol j)) := by
              rw [Matrix.mulVec_mulVec, hHQ, h1, dotProduct_smul, smul_eq_mul]
            have hre := congrArg Complex.re hHq
            simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hre
            have hnn1 : 0 ≤ (star (Q *ᵥ bcol j) ⬝ᵥ (H *ᵥ (Q *ᵥ bcol j))).re := by
              simpa [RCLike.re_to_complex] using hH_psd.re_dotProduct_nonneg (Q *ᵥ bcol j)
            have hnn2 : 0 ≤ (star (Q *ᵥ bcol j) ⬝ᵥ (Q *ᵥ bcol j)).re := by
              simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul',
                ← Complex.ofReal_pow, Complex.re_sum, Complex.ofReal_re]
              exact Finset.sum_nonneg fun m _ => sq_nonneg _
            have h0 : (star (Q *ᵥ bcol j) ⬝ᵥ (Q *ᵥ bcol j)).re = 0 := by nlinarith
            simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul',
              ← Complex.ofReal_pow, Complex.re_sum, Complex.ofReal_re] at h0
            ext m
            have hm0 : ‖(Q *ᵥ bcol j) m‖ ^ 2 = 0 :=
              (Finset.sum_eq_zero_iff_of_nonneg fun r _ => sq_nonneg _).mp h0 m (Finset.mem_univ m)
            exact norm_eq_zero.mp (by nlinarith [norm_nonneg ((Q *ᵥ bcol j) m)])
          have hP0b : P0 *ᵥ bcol j = 0 := by
            rw [← mul_psdPower_zero hP0_psd, ← Matrix.mulVec_mulVec, hQb, Matrix.mulVec_zero]
          simp [hP0b, ← Matrix.mulVec_mulVec]
      have hsum_C : ((∑ j : Fin dB,
          Real.sqrt (star (bcol j) ⬝ᵥ (P0 *ᵥ bcol j)).re *
            Real.sqrt (star (bcol j) ⬝ᵥ (P1 *ᵥ bcol j)).re : ℝ) : ℂ) =
          (schattenNorm 1 (sP0 * sP1) : ℂ) := by
        rw [Complex.ofReal_sum, Finset.sum_congr rfl fun j _ => hterm_j j,
            sum_quadForm_unitary_eq_trace hUB (H * P0)]
        have hinvs : invsP0 * sP0 = Q := by
          simp only [invsP0, sP0, Q, psdPower_mul_psdPower, neg_add_cancel]
        have hsinv : sP0 * invsP0 = Q := by
          simp only [invsP0, sP0, Q, psdPower_mul_psdPower, add_neg_cancel]
        have htr_sM : (H * P0).trace = sM.trace := by
          calc (H * P0).trace
              = (invsP0 * sM * invsP0 * (sP0 * sP0)).trace := by
                rw [psdPower_half_mul_self hP0_psd]
            _ = (sP0 * (invsP0 * sM * invsP0 * sP0)).trace := by
                rw [← Matrix.mul_assoc (invsP0 * sM * invsP0) sP0 sP0, Matrix.trace_mul_comm]
            _ = ((sP0 * invsP0) * sM * (invsP0 * sP0)).trace := by simp [Matrix.mul_assoc]
            _ = (Q * sM * Q).trace := by rw [hsinv, hinvs]
            _ = (sM * Q).trace := by rw [hQsM]
            _ = (Q * sM).trace := Matrix.trace_mul_comm sM Q
            _ = sM.trace := by rw [hQsM]
        rw [htr_sM]
        unfold sM psdPower
        split_ifs with h
        · rw [Matrix.trace_mul_cycle]
          change (((h.eigenvectorUnitary : Matrix (Fin dB) (Fin dB) ℂ)ᴴ *
              (h.eigenvectorUnitary : Matrix (Fin dB) (Fin dB) ℂ)) * _).trace = _
          rw [eigUnitary_star_mul_self h, Matrix.one_mul, Matrix.trace_diagonal]
          have hM_eq : (sP0 * sP1) * (sP0 * sP1)ᴴ = M := by
            rw [Matrix.conjTranspose_mul, hsP0_h.eq, hsP1_h.eq, Matrix.mul_assoc,
                ← Matrix.mul_assoc sP1 sP1, psdPower_half_mul_self hP1_psd]
            simp [M, Matrix.mul_assoc]
          have hZ2 : ((sP0 * sP1)ᴴ * (sP0 * sP1)).PosSemidef :=
            Matrix.posSemidef_conjTranspose_mul_self (sP0 * sP1)
          have hcomm := sum_hermEigenvalues_mul_comm (A := (sP0 * sP1)ᴴ) (B := sP0 * sP1)
            hZ2.isHermitian (hM_eq ▸ h)
            (fun x => x ^ ((2 : ℝ)⁻¹)) (Real.zero_rpow (by norm_num))
          rw [hM_eq] at hcomm
          unfold schattenNorm
          simp only [one_div, inv_one, Real.rpow_one]
          have hmax : ∑ j : Fin dB, (max 0 (hermEigenvalues ((sP0 * sP1)ᴴ * (sP0 * sP1)) j)) ^ ((2 : ℝ)⁻¹) =
              ∑ j : Fin dB, (hermEigenvalues ((sP0 * sP1)ᴴ * (sP0 * sP1)) j) ^ ((2 : ℝ)⁻¹) :=
            Finset.sum_congr rfl fun j _ => by rw [max_zero_hermEigenvalues hZ2]
          rw [hmax, hcomm, Complex.ofReal_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hermEigenvalues_eq_eigenvalues h]
          by_cases hi : 0 < h.eigenvalues i
          · simp [hi]
          · have h0 : h.eigenvalues i = 0 := le_antisymm (not_lt.mp hi) (hM_psd.eigenvalues_nonneg i)
            simp [h0, Real.zero_rpow (by norm_num : (2 : ℝ)⁻¹ ≠ 0)]
        · exact absurd hM_psd.isHermitian h
      exact Complex.ofReal_injective hsum_C
    ext i j
    fin_cases i <;> fin_cases j
    · change ∑ x : Fin dB,
          (Real.sqrt (star (bcol x) ⬝ᵥ (P0 *ᵥ bcol x)).re : ℂ) *
            star (Real.sqrt (star (bcol x) ⬝ᵥ (P0 *ᵥ bcol x)).re : ℂ) = P0.trace
      exact hdiag_X P0 hP0_psd
    · change ∑ x : Fin dB,
          (Real.sqrt (star (bcol x) ⬝ᵥ (P0 *ᵥ bcol x)).re : ℂ) *
            star (Real.sqrt (star (bcol x) ⬝ᵥ (P1 *ᵥ bcol x)).re : ℂ) =
          (schattenNorm 1 (sP0 * sP1) : ℂ)
      simp only [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_sum]
      exact congrArg Complex.ofReal hoff_X
    · change ∑ x : Fin dB,
          (Real.sqrt (star (bcol x) ⬝ᵥ (P1 *ᵥ bcol x)).re : ℂ) *
            star (Real.sqrt (star (bcol x) ⬝ᵥ (P0 *ᵥ bcol x)).re : ℂ) =
          (schattenNorm 1 (sP0 * sP1) : ℂ)
      simp only [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_sum]
      have hcomm : ∑ x : Fin dB,
          Real.sqrt (star (bcol x) ⬝ᵥ (P1 *ᵥ bcol x)).re *
            Real.sqrt (star (bcol x) ⬝ᵥ (P0 *ᵥ bcol x)).re =
          ∑ x : Fin dB,
          Real.sqrt (star (bcol x) ⬝ᵥ (P0 *ᵥ bcol x)).re *
            Real.sqrt (star (bcol x) ⬝ᵥ (P1 *ᵥ bcol x)).re :=
        Finset.sum_congr rfl fun x _ => mul_comm _ _
      rw [hcomm]
      exact congrArg Complex.ofReal hoff_X
    · change ∑ x : Fin dB,
          (Real.sqrt (star (bcol x) ⬝ᵥ (P1 *ᵥ bcol x)).re : ℂ) *
            star (Real.sqrt (star (bcol x) ⬝ᵥ (P1 *ᵥ bcol x)).re : ℂ) = P1.trace
      exact hdiag_X P1 hP1_psd
  exact ⟨hf_eq, hG_psd, hG_tr, hFC, UC, φ, hUC_unit, hsum_z, hsum_D, hD_unit⟩
end Section3MainProofs
end QubitAdditivity
