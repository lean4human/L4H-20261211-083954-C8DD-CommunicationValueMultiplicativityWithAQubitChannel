/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see the repository root LICENSE. Modified for the operator-norm proof. -/
import NormBridge
namespace QubitAdditivity
open scoped BigOperators Matrix ComplexOrder Matrix.Norms.L2Operator
lemma cpApply_pureProj {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (V : Matrix (β × γ) α ℂ) (ψ : α → ℂ) :
    cpApply V (pureProj ψ) = ptraceR (pureProj (V *ᵥ ψ)) := by
  ext b1 b2
  simp only [cpApply, ptraceR, pureProj, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [star_sum, Finset.sum_mul]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a1 _ => Finset.sum_congr rfl fun a2 _ => by
    simp only [star_mul']; ring

lemma cpApply_smul {α β γ : Type*} [Fintype α] [Fintype γ]
    (V : Matrix (β × γ) α ℂ) (c : ℂ) (X : Matrix α α ℂ) :
    cpApply V (c • X) = c • cpApply V X := by
  ext b1 b2
  simp [cpApply, ptraceR, Matrix.mul_smul, Matrix.smul_mul, Finset.mul_sum]

lemma cpApply_sum_smul {α β γ ι : Type*} [Fintype α] [Fintype γ]
    (V : Matrix (β × γ) α ℂ) (s : Finset ι) (c : ι → ℂ) (X : ι → Matrix α α ℂ) :
    cpApply V (∑ k ∈ s, c k • X k) = ∑ k ∈ s, c k • cpApply V (X k) := by
  unfold cpApply
  rw [Matrix.mul_sum, Matrix.sum_mul]
  have h1 : ∑ k ∈ s, V * (c k • X k) * Vᴴ = ∑ k ∈ s, c k • (V * X k * Vᴴ) :=
    Finset.sum_congr rfl fun k _ => by simp [Matrix.mul_smul, Matrix.smul_mul]
  rw [h1]; ext i j; simp [ptraceR, Matrix.sum_apply, Finset.mul_sum]; exact Finset.sum_comm

lemma schattenInftyNorm_nonneg {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (X : Matrix α β ℂ) : 0 ≤ schattenInftyNorm X :=
  Real.sqrt_nonneg _

lemma pureProj_trace {α : Type*} [Fintype α] (ψ : α → ℂ) :
    (pureProj ψ).trace = ↑(∑ i, ‖ψ i‖ ^ 2) := by
  simp [Matrix.trace,pureProj,Complex.mul_conj,Complex.normSq_eq_norm_sq]

lemma ptraceR_trace {α β : Type*} [Fintype α] [Fintype β] (M : Matrix (α × β) (α × β) ℂ) :
    (ptraceR M).trace = M.trace := by
  simp [Matrix.trace,ptraceR,Fintype.sum_prod_type]

lemma pureProj_smul {α : Type*} (c : ℂ) (w : α → ℂ) :
    pureProj (c • w) = ((‖c‖^2 : ℝ):ℂ) • pureProj w := by
  ext i j
  simp [pureProj,star_mul',← Complex.normSq_eq_norm_sq,← Complex.mul_conj]
  ring

lemma schattenInftyNorm_le_trace_re {α : Type*} [Fintype α] [DecidableEq α]
    {A : Matrix α α ℂ} (hA : A.PosSemidef) : schattenInftyNorm A ≤ A.trace.re := by
  rw [schattenInftyNorm_eq_opNorm,norm_psd_fold hA,Finset.fold_max_le]
  have ht : 0 ≤ A.trace.re := by
    rw [trace_re_eq_sum_hermEigenvalues hA.isHermitian]
    exact Finset.sum_nonneg fun i _ => hermEigenvalues_nonneg hA i
  exact ⟨ht,fun i _ => max_le ht (hermEigenvalues_le_trace_re hA i)⟩

lemma schattenInftyNorm_zero {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β] :
    schattenInftyNorm (0 : Matrix α β ℂ) = 0 := by rw [schattenInftyNorm_eq_opNorm,norm_zero]

lemma schattenInftyNorm_smul_nonneg_psd {α : Type*} [Fintype α] [DecidableEq α]
    {A : Matrix α α ℂ} (_hA : A.PosSemidef) {c : ℝ} (hc : 0 ≤ c) :
    schattenInftyNorm ((c:ℂ) • A) = c * schattenInftyNorm A := by
  rw [schattenInftyNorm_eq_opNorm,schattenInftyNorm_eq_opNorm,norm_smul,Complex.norm_real,Real.norm_of_nonneg hc]

lemma cpApply_pure_psd {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (V : Matrix (β × γ) α ℂ) (ψ : α → ℂ) : (cpApply V (pureProj ψ)).PosSemidef := by
  rw [cpApply_pureProj]
  let col : γ → Matrix β (Fin 1) ℂ := fun i j _ => (V *ᵥ ψ) (j,i)
  have h : ptraceR (pureProj (V *ᵥ ψ)) = ∑ i, col i * (col i)ᴴ := by
    ext i j
    rw [Matrix.sum_apply]; refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.mul_apply, Fin.sum_univ_one]; rfl
  rw [h]
  exact posSemidef_sum Finset.univ _ fun i _ => Matrix.posSemidef_self_mul_conjTranspose _
private lemma cpApply_pureProj_trace_le_frob {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (V : Matrix (β × γ) α ℂ) {ψ : α → ℂ} (hψ : isUnitVec ψ) :
    (cpApply V (pureProj ψ)).trace.re ≤ ∑ p : β × γ, ∑ a : α, ‖V p a‖ ^ 2 := by
  rw [cpApply_pureProj, ptraceR_trace, pureProj_trace]
  simp only [Complex.ofReal_re]
  refine Finset.sum_le_sum fun p _ => ?_
  have hcs : ‖(V *ᵥ ψ) p‖ ^ 2 ≤ (∑ a : α, ‖V p a‖ ^ 2) * (∑ a : α, ‖ψ a‖ ^ 2) := by
    calc ‖(V *ᵥ ψ) p‖ ^ 2
        = ‖∑ a : α, V p a * ψ a‖ ^ 2 := rfl
      _ ≤ (∑ a : α, ‖V p a * ψ a‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
      _ = (∑ a : α, ‖V p a‖ * ‖ψ a‖) ^ 2 := by simp_rw [norm_mul]
      _ ≤ (∑ a : α, ‖V p a‖ ^ 2) * (∑ a : α, ‖ψ a‖ ^ 2) :=
          Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun a => ‖V p a‖) (fun a => ‖ψ a‖)
  rw [hψ, mul_one] at hcs
  exact hcs

lemma nuInfty_bddAbove {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq β] [DecidableEq γ]
    (V : Matrix (β × γ) α ℂ) :
    BddAbove { u : ℝ | ∃ ψ : α → ℂ, isUnitVec ψ ∧ u = schattenInftyNorm (cpApply V (pureProj ψ)) } := by
  refine ⟨∑ p : β × γ, ∑ a : α, ‖V p a‖ ^ 2, ?_⟩
  rintro u ⟨ψ, hψ, rfl⟩
  exact le_trans (schattenInftyNorm_le_trace_re (cpApply_pure_psd V ψ))
    (cpApply_pureProj_trace_le_frob V hψ)

lemma nuInfty_nonneg {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq β] [DecidableEq γ] (V : Matrix (β × γ) α ℂ) : 0 ≤ nuInfty V := by
  unfold nuInfty
  by_cases hne : { u : ℝ | ∃ ψ : α → ℂ, isUnitVec ψ ∧ u = schattenInftyNorm (cpApply V (pureProj ψ)) }.Nonempty
  · obtain ⟨u, ⟨ψ, hψ, rfl⟩⟩ := hne
    exact le_trans (schattenInftyNorm_nonneg _)
      (le_csSup (nuInfty_bddAbove V) ⟨ψ, hψ, rfl⟩)
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]

lemma schattenInftyNorm_cpApply_pureProj_le_nuInfty {α β γ : Type*}
    [Fintype α] [Fintype β] [Fintype γ] [DecidableEq β] [DecidableEq γ]
    (V : Matrix (β × γ) α ℂ) (w : α → ℂ) :
    schattenInftyNorm (cpApply V (pureProj w)) ≤ (∑ a : α, ‖w a‖ ^ 2) * nuInfty V := by
  set c := ∑ a : α, ‖w a‖ ^ 2
  have hc_nn : 0 ≤ c := Finset.sum_nonneg fun a _ => sq_nonneg _
  by_cases hc0 : c = 0
  · have hw0 : w = 0 := by
      ext a
      have ha0 : ‖w a‖ ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun k _ => sq_nonneg _).mp hc0 a (Finset.mem_univ a)
      exact norm_eq_zero.mp (by nlinarith [norm_nonneg (w a)])
    have hcp0 : cpApply V (pureProj w) = 0 := by
      have hp0 : pureProj w = 0 := by ext a b; simp [hw0, pureProj]
      rw [hp0]; ext i j; simp [cpApply, ptraceR]
    rw [hcp0, hc0, zero_mul, schattenInftyNorm_zero]
  · have hcpos : 0 < c := lt_of_le_of_ne hc_nn (Ne.symm hc0)
    let what : α → ℂ := ((Real.sqrt c)⁻¹ : ℂ) • w
    have hwhat : isUnitVec what := by
      unfold isUnitVec what
      simp only [Pi.smul_apply, smul_eq_mul, norm_mul, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, ← Finset.mul_sum]
      rw [inv_pow, Real.sq_sqrt hc_nn, inv_mul_cancel₀ (ne_of_gt hcpos)]
    have hproj : (c : ℂ) • pureProj what = pureProj w := by
      simp only [what, pureProj_smul, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt hc_nn, smul_smul,
        ← Complex.ofReal_mul, mul_inv_cancel₀ (ne_of_gt hcpos), Complex.ofReal_one, one_smul]
    rw [← hproj, cpApply_smul, schattenInftyNorm_smul_nonneg_psd
      (cpApply_pure_psd V what) hc_nn]
    exact mul_le_mul_of_nonneg_left
      (le_csSup (nuInfty_bddAbove V) ⟨what, hwhat, rfl⟩) hc_nn

end QubitAdditivity
