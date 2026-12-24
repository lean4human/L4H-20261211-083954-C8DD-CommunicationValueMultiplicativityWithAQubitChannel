import C8DDValue

open scoped BigOperators ComplexOrder MatrixOrder Matrix Kronecker

namespace C8DD

variable {A B C D : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]

theorem applyChoi_psd {J : Sq (A × B)} (hJ : J.PosSemidef)
    {ρ : Sq A} (hρ : ρ.PosSemidef) : (applyChoi J ρ).PosSemidef := by
  obtain ⟨T, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hJ.nonneg
  let L (r : A × B) : Matrix A B ℂ := fun i k => T r (i, k)
  have hEq : applyChoi (star T * T) ρ = ∑ r : A × B, (L r)ᴴ * ρ * L r := by
    apply Matrix.ext
    intro k l
    simp only [applyChoi, Matrix.star_eq_conjTranspose, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Matrix.sum_apply, Finset.mul_sum, Finset.sum_mul]
    let p := fun (i j : A) (r : A × B) => ρ i j * (star (T r (i, k)) * T r (j, l))
    calc
      _ = ∑ i, ∑ j, ∑ r, p i j r := rfl
      _ = ∑ j, ∑ i, ∑ r, p i j r := Finset.sum_comm
      _ = ∑ j, ∑ r, ∑ i, p i j r :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ r, ∑ j, ∑ i, p i j r := Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro r _
        apply Finset.sum_congr rfl
        intro j _
        apply Finset.sum_congr rfl
        intro i _
        change ρ i j * (star (T r (i, k)) * T r (j, l)) =
          (star (T r (i, k)) * ρ i j) * T r (j, l)
        ring
  rw [hEq]
  exact Matrix.posSemidef_sum Finset.univ fun r _ => hρ.conjTranspose_mul_mul_same (L r)

omit [DecidableEq B] in
theorem applyChoi_trace {J : Sq (A × B)} (hJ : IsChannel J) (ρ : Sq A) :
    (applyChoi J ρ).trace = ρ.trace := by
  classical
  simp only [Matrix.trace, Matrix.diag, applyChoi]
  calc
    _ = ∑ i : A, ∑ k : B, ∑ j : A, ρ i j * J (i, k) (j, k) := Finset.sum_comm
    _ = ∑ i : A, ∑ j : A, ∑ k : B, ρ i j * J (i, k) (j, k) :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ i : A, ∑ j : A, ρ i j * (1 : Sq A) i j := by
      simp only [← Finset.mul_sum, hJ.2]
    _ = _ := by
      simp [Matrix.one_apply]

theorem applyChoi_density {J : Sq (A × B)} (hJ : IsChannel J)
    {ρ : Sq A} (hρ : Density ρ) : Density (applyChoi J ρ) :=
  ⟨applyChoi_psd hJ.1 hρ.1, (applyChoi_trace hJ ρ).trans hρ.2⟩

omit [DecidableEq B] [DecidableEq D] in
theorem productChannel {J : Sq (A × B)} {K : Sq (C × D)}
    (hJ : IsChannel J) (hK : IsChannel K) : IsChannel (productChoi J K) := by
  refine ⟨?_, ?_⟩
  · exact (hJ.1.kronecker hK.1).submatrix (Equiv.prodProdProdComm A C B D)
  · intro i j
    calc
      _ = (∑ u : B, J (i.1, u) (j.1, u)) * (∑ v : D, K (i.2, v) (j.2, v)) := by
        simp only [productChoi, Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_comm
      _ = _ := by
        rw [hJ.2, hK.2]
        exact congrArg (fun M : Sq (A × C) => M i j) Matrix.one_kronecker_one

theorem density_le_one {W : Sq B} (hW : Density W) : (1 - W).PosSemidef := by
  classical
  let hH := hW.1.isHermitian
  let d := hH.eigenvalues
  let V : Sq B := hH.eigenvectorUnitary
  let E : Sq B := Matrix.diagonal fun i => (d i : ℂ)
  have htrace := congrArg Complex.reCLM hH.trace_eq_sum_eigenvalues
  have hsum : ∑ i, d i = 1 := by
    rw [hW.2, map_sum] at htrace
    simpa [d] using htrace.symm
  have hnonneg (i : B) : 0 ≤ d i := hW.1.eigenvalues_nonneg i
  have hdi (i : B) : d i ≤ 1 := by
    rw [← hsum]
    exact Finset.single_le_sum (fun j _ => hnonneg j) (Finset.mem_univ i)
  have hDiag : (1 - E).PosSemidef := by
    change ((1 : Sq B) - Matrix.diagonal (fun i => (d i : ℂ))).PosSemidef
    rw [← Matrix.diagonal_one, Matrix.diagonal_sub, Matrix.posSemidef_diagonal_iff]
    intro i
    change 0 ≤ (1 : ℂ) - (d i : ℂ)
    exact sub_nonneg.mpr (Complex.le_def.mpr ⟨by simpa using hdi i, by simp⟩)
  have hWeq : W = V * E * Vᴴ := by
    exact hH.spectral_theorem
  have hId : V * 1 * Vᴴ = 1 := by
    rw [Matrix.mul_one]
    exact
      Unitary.coe_mul_star_self hH.eigenvectorUnitary
  have h := hDiag.mul_mul_conjTranspose_same V
  rwa [Matrix.mul_sub, Matrix.sub_mul, hId, ← hWeq] at h

theorem channel_envelope_one {J : Sq (A × B)} (hJ : IsChannel J) :
    Envelope (applyChoi J) 1 := fun _ hρ => density_le_one (applyChoi_density hJ hρ)

end C8DD
