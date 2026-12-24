/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see the repository root LICENSE. Modified for the operator-norm proof. -/
import GoelCP
namespace QubitAdditivity
open scoped BigOperators Matrix ComplexOrder Matrix.Norms.L2Operator
private lemma sum_conj_unitary_mul' {d : ℕ} {U : Matrix (Fin d) (Fin d) ℂ}
    (hU : U * Uᴴ = 1) (f g : Fin d → ℂ) :
    ∑ j : Fin d, (∑ m1 : Fin d, star (U m1 j) * f m1) *
      (∑ m2 : Fin d, star (g m2) * U m2 j) =
    ∑ m : Fin d, f m * star (g m) := by
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m1 _ => ?_
  rw [Finset.sum_comm]
  rw [Finset.sum_eq_single m1]
  · have h1 : ∑ j : Fin d, U m1 j * star (U m1 j) = 1 := by
      have h := congrFun (congrFun hU m1) m1
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using h
    calc ∑ j : Fin d, star (U m1 j) * f m1 * (star (g m1) * U m1 j)
        = (∑ j : Fin d, U m1 j * star (U m1 j)) * (f m1 * star (g m1)) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => by ring
      _ = f m1 * star (g m1) := by rw [h1, one_mul]
  · intro m2 _ hm2
    have h0 : ∑ j : Fin d, U m2 j * star (U m1 j) = 0 := by
      have h := congrFun (congrFun hU m2) m1
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, hm2] using h
    calc ∑ j : Fin d, star (U m1 j) * f m1 * (star (g m2) * U m2 j)
        = (∑ j : Fin d, U m2 j * star (U m1 j)) * (f m1 * star (g m2)) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => by ring
      _ = 0 := by rw [h0, zero_mul]
  · intro hm1; exact absurd (Finset.mem_univ m1) hm1

private lemma quadForm_mul_conjTranspose' {dB dC : ℕ}
    (U : Matrix (Fin dB) (Fin dC) ℂ) (b : Fin dB → ℂ) :
    (star b ⬝ᵥ ((U * Uᴴ) *ᵥ b)).re = ∑ c : Fin dC, ‖(Uᴴ *ᵥ b) c‖ ^ 2 := by
  have h1 : star b ⬝ᵥ ((U * Uᴴ) *ᵥ b) = star (Uᴴ *ᵥ b) ⬝ᵥ (Uᴴ *ᵥ b) := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
    congr 1
    ext c
    simp [Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, mul_comm]
  rw [h1]
  simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul',
    ← Complex.ofReal_pow, Complex.re_sum, Complex.ofReal_re]

theorem nuInfty_cpTensor_le_mul_of_two
    {dIn dE dIn' dOut' dE' : ℕ}
    (V : Matrix (Fin 2 × Fin dE) (Fin dIn) ℂ)
    (W : Matrix (Fin dOut' × Fin dE') (Fin dIn') ℂ) :
    nuInfty (cpTensor V W) ≤ nuInfty V * nuInfty W := by
  have hpt : ∀ (ψ : Fin dIn × Fin dIn' → ℂ), isUnitVec ψ →
      schattenInftyNorm (cpApply (cpTensor V W) (pureProj ψ)) ≤ nuInfty V * nuInfty W := by
      intro ψ hψ
      let U0 : Matrix (Fin dE) (Fin dIn') ℂ := fun e a' => ∑ a : Fin dIn, V (0, e) a * ψ (a, a')
      let U1 : Matrix (Fin dE) (Fin dIn') ℂ := fun e a' => ∑ a : Fin dIn, V (1, e) a * ψ (a, a')
      let P0 := U0 * U0ᴴ
      let P1 := U1 * U1ᴴ
      let G := gramMatrixG U0 U1
      have hsec3 := sec3_fuchs_caves_and_polar_matching dE dIn' U0 U1
      have hG_psd : G.PosSemidef := hsec3.2.1
      obtain ⟨UB, hUB, hX_eq⟩ := hsec3.2.2.2.1
      obtain ⟨UC, φ, hUC, _, hsum_D, hD_unit⟩ := hsec3.2.2.2.2
      have hUB_mul : UB * UBᴴ = 1 := unitary_mul_conjTranspose_eq_one hUB
      have hUC_mul : UC * UCᴴ = 1 := unitary_mul_conjTranspose_eq_one hUC
      let Xreal : Matrix (Fin 2) (Fin dE) ℝ := fun i j =>
        let b : Fin dE → ℂ := fun m => UB m j
        let Pi := if i.val = 0 then P0 else P1
        Real.sqrt (star b ⬝ᵥ (Pi *ᵥ b)).re
      let X : Matrix (Fin 2) (Fin dE) ℂ := Xreal.map (fun x => (x : ℂ))
      have hXX : X * Xᴴ = G := hX_eq
      -- Polar-unitary bound on G: ‖G‖_r ≤ ν_r(V) and ‖G‖_∞ ≤ ν_∞(V)
      let xk : Fin dIn' → Fin dIn → ℂ := fun k a => ∑ a' : Fin dIn', ψ (a, a') * UC a' k
      have hzk_eq : ∀ k : Fin dIn',
          (fun p : Fin 2 × Fin dE =>
            let v : Fin dIn' → ℂ := fun m => UC m k
            if p.1.val = 0 then (U0 *ᵥ v) p.2 else (U1 *ᵥ v) p.2) =
          V *ᵥ xk k := by
        intro k
        ext ⟨i, e⟩
        fin_cases i
        · change ∑ a' : Fin dIn', (∑ a : Fin dIn, V (0, e) a * ψ (a, a')) * UC a' k =
              ∑ a : Fin dIn, V (0, e) a * ∑ a' : Fin dIn', ψ (a, a') * UC a' k
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a' _ => by ring
        · change ∑ a' : Fin dIn', (∑ a : Fin dIn, V (1, e) a * ψ (a, a')) * UC a' k =
              ∑ a : Fin dIn, V (1, e) a * ∑ a' : Fin dIn', ψ (a, a') * UC a' k
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a' _ => by ring
      have hxk_sum : ∑ k : Fin dIn', ∑ a : Fin dIn, ‖xk k a‖ ^ 2 = 1 := by
        have h1 : ((∑ k : Fin dIn', ∑ a : Fin dIn, ‖xk k a‖ ^ 2 : ℝ) : ℂ) = 1 := by
          simp only [Complex.ofReal_sum]
          rw [Finset.sum_comm]
          have hinner : ∀ a : Fin dIn,
              ∑ k : Fin dIn', ((‖xk k a‖ ^ 2 : ℝ) : ℂ) =
                ∑ a' : Fin dIn', ((‖ψ (a, a')‖ ^ 2 : ℝ) : ℂ) := by
            intro a
            have hstep : ∀ k : Fin dIn',
                ((‖xk k a‖ ^ 2 : ℝ) : ℂ) =
                  (∑ a1 : Fin dIn', star (UCᴴ k a1) * ψ (a, a1)) *
                    (∑ a2 : Fin dIn', star (ψ (a, a2)) * UCᴴ k a2) := by
              intro k
              rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, ← Complex.star_def]
              simp only [xk, star_sum, star_mul', Matrix.conjTranspose_apply, star_star]
              congr 1
              refine Finset.sum_congr rfl fun a1 _ => mul_comm _ _
            simp_rw [hstep]
            have hdirect : ∑ k : Fin dIn',
                (∑ a1 : Fin dIn', ψ (a, a1) * UC a1 k) *
                  (∑ a2 : Fin dIn', star (UC a2 k) * star (ψ (a, a2))) =
                ∑ a' : Fin dIn', ψ (a, a') * star (ψ (a, a')) := by
              simp_rw [Finset.sum_mul, Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun a1 _ => ?_
              rw [Finset.sum_comm]
              rw [Finset.sum_eq_single a1]
              · have h1 : ∑ k : Fin dIn', UC a1 k * star (UC a1 k) = 1 := by
                  have h := congrFun (congrFun hUC_mul a1) a1
                  simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using h
                calc ∑ k : Fin dIn', ψ (a, a1) * UC a1 k * (star (UC a1 k) * star (ψ (a, a1)))
                    = (∑ k : Fin dIn', UC a1 k * star (UC a1 k)) *
                        (ψ (a, a1) * star (ψ (a, a1))) := by
                      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => by ring
                  _ = ψ (a, a1) * star (ψ (a, a1)) := by rw [h1, one_mul]
              · intro a2 _ ha2
                have h0 : ∑ k : Fin dIn', UC a1 k * star (UC a2 k) = 0 := by
                  have h := congrFun (congrFun hUC_mul a1) a2
                  simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Ne.symm ha2] using h
                calc ∑ k : Fin dIn', ψ (a, a1) * UC a1 k * (star (UC a2 k) * star (ψ (a, a2)))
                    = (∑ k : Fin dIn', UC a1 k * star (UC a2 k)) *
                        (ψ (a, a1) * star (ψ (a, a2))) := by
                      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => by ring
                  _ = 0 := by rw [h0, zero_mul]
              · intro ha1; exact absurd (Finset.mem_univ a1) ha1
            have hconv : ∀ k : Fin dIn',
                (∑ a1 : Fin dIn', star (UCᴴ k a1) * ψ (a, a1)) *
                  (∑ a2 : Fin dIn', star (ψ (a, a2)) * UCᴴ k a2) =
                (∑ a1 : Fin dIn', ψ (a, a1) * UC a1 k) *
                  (∑ a2 : Fin dIn', star (UC a2 k) * star (ψ (a, a2))) := by
              intro k
              congr 1
              · refine Finset.sum_congr rfl fun a1 _ => by
                  simp [Matrix.conjTranspose_apply, mul_comm]
              · refine Finset.sum_congr rfl fun a2 _ => by
                  simp [Matrix.conjTranspose_apply, mul_comm]
            simp_rw [hconv]
            rw [hdirect]
            refine Finset.sum_congr rfl fun a' _ => ?_
            rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
          rw [Finset.sum_congr rfl fun a _ => hinner a]
          have h2 : ∑ a : Fin dIn, ∑ a' : Fin dIn', ‖ψ (a, a')‖ ^ 2 = 1 := by
            rw [← Fintype.sum_prod_type (f := fun p : Fin dIn × Fin dIn' => ‖ψ p‖ ^ 2)]; exact hψ
          simp_rw [← Complex.ofReal_sum]
          rw [h2, Complex.ofReal_one]
        exact Complex.ofReal_injective h1
      let D : Fin dIn' → Matrix (Fin 2) (Fin 2) ℂ := fun k => !![1, 0; 0, Complex.exp (Complex.I * (φ k : ℂ))]
      have hG_inf_le : schattenInftyNorm G ≤ nuInfty V := by
        unfold G; rw [← hsum_D, schattenInftyNorm_eq_opNorm]
        apply (norm_sum_le _ _).trans
        calc _ ≤ ∑ k : Fin dIn', schattenInftyNorm (ptraceR (pureProj (V *ᵥ xk k))) := by
              refine Finset.sum_le_sum fun k _ => ?_
              rw [schattenInftyNorm_eq_opNorm]
              let U : Matrix.unitaryGroup (Fin 2) ℂ := ⟨D k, hD_unit k, unitary_mul_conjTranspose_eq_one (hD_unit k)⟩
              rw [← hzk_eq k]
              change ‖(U:Matrix (Fin 2) (Fin 2) ℂ) * _ * star (U:Matrix (Fin 2) (Fin 2) ℂ)‖ ≤ _
              rw [← Unitary.coe_star,CStarRing.norm_mul_coe_unitary,CStarRing.norm_coe_unitary_mul]
          _ = ∑ k : Fin dIn', schattenInftyNorm (cpApply V (pureProj (xk k))) :=
              Finset.sum_congr rfl fun k _ => by rw [cpApply_pureProj]
          _ ≤ ∑ k : Fin dIn', (∑ a : Fin dIn, ‖xk k a‖ ^ 2) * nuInfty V :=
              Finset.sum_le_sum fun k _ => schattenInftyNorm_cpApply_pureProj_le_nuInfty V (xk k)
          _ = nuInfty V := by rw [← Finset.sum_mul, hxk_sum, one_mul]
      -- Block matrix T across (2 × dOut') | (dE × dE')
      let wij : Fin 2 → Fin dE → Fin dIn' → ℂ := fun i j a' =>
        ∑ e : Fin dE, star (UB e j) * (if i.val = 0 then U0 e a' else U1 e a')
      have hwij_norm : ∀ i j, ∑ a' : Fin dIn', ‖wij i j a'‖ ^ 2 = (Xreal i j) ^ 2 := by
        intro i j
        let b : Fin dE → ℂ := fun m => UB m j
        let Ui : Matrix (Fin dE) (Fin dIn') ℂ := if i.val = 0 then U0 else U1
        have hPi : (if i.val = 0 then P0 else P1) = Ui * Uiᴴ := by fin_cases i <;> rfl
        have hnn : 0 ≤ (star b ⬝ᵥ ((if i.val = 0 then P0 else P1) *ᵥ b)).re := by
          rw [hPi]
          simpa [RCLike.re_to_complex] using
            (Matrix.posSemidef_self_mul_conjTranspose Ui).re_dotProduct_nonneg b
        dsimp only [Xreal]
        rw [Real.sq_sqrt hnn, hPi, quadForm_mul_conjTranspose' Ui b]
        refine Finset.sum_congr rfl fun a' _ => ?_
        have hconj : star (wij i j a') = (Uiᴴ *ᵥ b) a' := by
          fin_cases i
          · change star (∑ e : Fin dE, star (UB e j) * U0 e a') = ∑ e : Fin dE, star (U0 e a') * UB e j
            rw [star_sum]; refine Finset.sum_congr rfl fun e _ => by rw [star_mul', star_star, mul_comm]
          · change star (∑ e : Fin dE, star (UB e j) * U1 e a') = ∑ e : Fin dE, star (U1 e a') * UB e j
            rw [star_sum]; refine Finset.sum_congr rfl fun e _ => by rw [star_mul', star_star, mul_comm]
        rw [← norm_star, hconj]
      let T : Matrix (Fin 2 × Fin dOut') (Fin dE × Fin dE') ℂ := fun p q =>
        ∑ a' : Fin dIn', W (p.2, q.2) a' * wij p.1 q.1 a'
      let Tij : Fin 2 → Fin dE → Matrix (Fin dOut') (Fin dE') ℂ := fun i j b' e' =>
        T (i, b') (j, e')
      have hTij_mul : ∀ i j, Tij i j * (Tij i j)ᴴ = cpApply W (pureProj (wij i j)) := by
        intro i j
        rw [cpApply_pureProj]
        ext b1' b2'
        rw [Matrix.mul_apply]
        simp_rw [Matrix.conjTranspose_apply]
        rfl
      have hTT : T * Tᴴ = cpApply (cpTensor V W) (pureProj ψ) := by
        rw [cpApply_pureProj]
        ext ⟨i1, b1'⟩ ⟨i2, b2'⟩
        rw [Matrix.mul_apply]
        simp_rw [Matrix.conjTranspose_apply]
        have hT_eq : ∀ (i : Fin 2) (b' : Fin dOut') (j : Fin dE) (e' : Fin dE'),
            T (i, b') (j, e') =
              ∑ e : Fin dE, star (UB e j) * (cpTensor V W *ᵥ ψ) ((i, b'), (e, e')) := by
          intro i b' j e'
          dsimp only [T, wij]
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun e _ => ?_
          fin_cases i
          · change ∑ a' : Fin dIn', W (b', e') a' * (star (UB e j) * ∑ a : Fin dIn, V (0, e) a * ψ (a, a')) =
                star (UB e j) * ∑ x : Fin dIn × Fin dIn', (V (0, e) x.1 * W (b', e') x.2) * ψ x
            have hR : star (UB e j) * ∑ x : Fin dIn × Fin dIn', (V (0, e) x.1 * W (b', e') x.2) * ψ x =
                ∑ a' : Fin dIn', ∑ a : Fin dIn, star (UB e j) * ((V (0, e) a * W (b', e') a') * ψ (a, a')) := by
              rw [Fintype.sum_prod_type, Finset.mul_sum]
              simp_rw [Finset.mul_sum]
              exact Finset.sum_comm
            rw [hR]
            refine Finset.sum_congr rfl fun a' _ => ?_
            simp_rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ => by ring
          · change ∑ a' : Fin dIn', W (b', e') a' * (star (UB e j) * ∑ a : Fin dIn, V (1, e) a * ψ (a, a')) =
                star (UB e j) * ∑ x : Fin dIn × Fin dIn', (V (1, e) x.1 * W (b', e') x.2) * ψ x
            have hR : star (UB e j) * ∑ x : Fin dIn × Fin dIn', (V (1, e) x.1 * W (b', e') x.2) * ψ x =
                ∑ a' : Fin dIn', ∑ a : Fin dIn, star (UB e j) * ((V (1, e) a * W (b', e') a') * ψ (a, a')) := by
              rw [Fintype.sum_prod_type, Finset.mul_sum]
              simp_rw [Finset.mul_sum]
              exact Finset.sum_comm
            rw [hR]
            refine Finset.sum_congr rfl fun a' _ => ?_
            simp_rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ => by ring
        simp only [ptraceR, pureProj, Fintype.sum_prod_type]
        rw [Finset.sum_comm]
        calc ∑ e' : Fin dE', ∑ j : Fin dE, T (i1, b1') (j, e') * star (T (i2, b2') (j, e'))
            = ∑ e' : Fin dE', ∑ j : Fin dE,
                (∑ e1 : Fin dE, star (UB e1 j) * (cpTensor V W *ᵥ ψ) ((i1, b1'), (e1, e'))) *
                (∑ e2 : Fin dE, star ((cpTensor V W *ᵥ ψ) ((i2, b2'), (e2, e'))) * UB e2 j) := by
              refine Finset.sum_congr rfl fun e' _ => Finset.sum_congr rfl fun j _ => ?_
              rw [hT_eq i1 b1' j e', hT_eq i2 b2' j e', star_sum]
              congr 1
              refine Finset.sum_congr rfl fun e2 _ => by rw [star_mul', star_star, mul_comm]
          _ = ∑ e' : Fin dE', ∑ e : Fin dE,
                (cpTensor V W *ᵥ ψ) ((i1, b1'), (e, e')) *
                  star ((cpTensor V W *ᵥ ψ) ((i2, b2'), (e, e'))) :=
              Finset.sum_congr rfl fun e' _ =>
                sum_conj_unitary_mul' hUB_mul
                  (fun e => (cpTensor V W *ᵥ ψ) ((i1, b1'), (e, e')))
                  (fun e => (cpTensor V W *ᵥ ψ) ((i2, b2'), (e, e')))
          _ = ∑ e : Fin dE, ∑ e' : Fin dE',
                (cpTensor V W *ᵥ ψ) ((i1, b1'), (e, e')) *
                  star ((cpTensor V W *ᵥ ψ) ((i2, b2'), (e, e'))) := Finset.sum_comm
      let A : Matrix (Fin 2) (Fin dE) ℝ := fun i j => schattenInftyNorm (Tij i j)
      let B : Matrix (Fin 2) (Fin dE) ℝ := fun i j => Real.sqrt (nuInfty W) * Xreal i j
      have hAB : ∀ i j, 0 ≤ A i j ∧ A i j ≤ B i j := by
        intro i j
        refine ⟨schattenInftyNorm_nonneg (Tij i j), ?_⟩
        have hsq : (A i j) ^ 2 ≤ (B i j) ^ 2 := by
          dsimp only [A, B]
          rw [schattenInftyNorm_sq_mul_conjTranspose (Tij i j), hTij_mul i j,
              mul_pow, Real.sq_sqrt (nuInfty_nonneg W), ← hwij_norm i j, mul_comm]
          exact schattenInftyNorm_cpApply_pureProj_le_nuInfty W (wij i j)
        have hB_nn : 0 ≤ B i j := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        have hA_nn : 0 ≤ A i j := schattenInftyNorm_nonneg (Tij i j)
        nlinarith [sq_nonneg (A i j - B i j)]
      have hV2 := schattenInftyNorm_block T
      have hL51 := schattenInftyNorm_mono hAB
      have hsq_le : (schattenInftyNorm T) ^ 2 ≤
          (schattenInftyNorm (B.map (fun x => (x : ℂ)))) ^ 2 :=
        pow_le_pow_left₀ (schattenInftyNorm_nonneg _) (le_trans hV2 hL51) 2
      rw [schattenInftyNorm_sq_mul_conjTranspose T, hTT] at hsq_le
      have hBB : B.map (fun x => (x : ℂ)) * (B.map (fun x => (x : ℂ)))ᴴ = (nuInfty W : ℂ) • G := by
        rw [← hXX]
        ext i1 i2
        rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.mul_apply]
        simp_rw [Matrix.conjTranspose_apply, Matrix.map_apply, B, X, Matrix.map_apply,
          Complex.ofReal_mul, Complex.star_def, map_mul, Complex.conj_ofReal, smul_eq_mul,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hsq : ((Real.sqrt (nuInfty W) : ℂ) * (Real.sqrt (nuInfty W) : ℂ)) = (nuInfty W : ℂ) := by
          rw [← Complex.ofReal_mul, Real.mul_self_sqrt (nuInfty_nonneg W)]
        calc (Real.sqrt (nuInfty W) : ℂ) * (Xreal i1 j : ℂ) *
              ((Real.sqrt (nuInfty W) : ℂ) * (Xreal i2 j : ℂ))
            = ((Real.sqrt (nuInfty W) : ℂ) * (Real.sqrt (nuInfty W) : ℂ)) *
                ((Xreal i1 j : ℂ) * (Xreal i2 j : ℂ)) := by ring
          _ = (nuInfty W : ℂ) * ((Xreal i1 j : ℂ) * (Xreal i2 j : ℂ)) := by rw [hsq]
      rw [schattenInftyNorm_sq_mul_conjTranspose _, hBB,
          schattenInftyNorm_smul_nonneg_psd hG_psd (nuInfty_nonneg W)] at hsq_le
      calc schattenInftyNorm (cpApply (cpTensor V W) (pureProj ψ))
          ≤ nuInfty W * schattenInftyNorm G := hsq_le
        _ ≤ nuInfty W * nuInfty V := mul_le_mul_of_nonneg_left hG_inf_le (nuInfty_nonneg W)
        _ = nuInfty V * nuInfty W := mul_comm _ _
  unfold nuInfty
  by_cases hne : { u : ℝ | ∃ ψ : Fin dIn × Fin dIn' → ℂ, isUnitVec ψ ∧
      u = schattenInftyNorm (cpApply (cpTensor V W) (pureProj ψ)) }.Nonempty
  · refine csSup_le hne ?_
    rintro u ⟨ψ, hψ, rfl⟩
    exact hpt ψ hψ
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
    exact mul_nonneg (nuInfty_nonneg V) (nuInfty_nonneg W)
end QubitAdditivity
