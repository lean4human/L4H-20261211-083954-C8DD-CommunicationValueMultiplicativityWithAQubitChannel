import Target
import FrozenConsumer

open Matrix C8DD QubitAdditivity
open scoped BigOperators ComplexOrder Kronecker MatrixOrder Topology

theorem wishpool_solution : wishpool_target_prop := by
  classical
  change ∀ (a b : ℕ), 0 < a → 0 < b →
    ∀ (J : Sq (Fin 2 × Fin 2)) (K : Sq (Fin a × Fin b)),
      IsChannel J → IsChannel K → cvChoi (productChoi J K) = cvChoi J * cvChoi K
  intro a b ha hb J K hJ hK
  have : Nonempty (Fin a) := ⟨⟨0,ha⟩⟩
  have : Nonempty (Fin b) := ⟨⟨0,hb⟩⟩
  have hJK := productChannel hJ hK
  have hJub := bddAbove_scores_of_envelope (channel_envelope_one hJ)
  have hJKub := bddAbove_scores_of_envelope (channel_envelope_one hJK)
  have hlo := cvChoi_product_lower J K
    (fun _ h => (applyChoi_density hJ h).1)
    (fun _ h => (applyChoi_density hK h).1) hJub hJKub
  apply le_antisymm _ hlo
  let p := cvChoi J
  let q := cvChoi K
  have hpε (ε : ℝ) (hε : 0 < ε) :
      cvChoi (productChoi J K) ≤ (p+ε)*(q+ε) := by
    obtain ⟨D,hD,hDJ,hDt⟩ := strictApproximateMajorant hJ hε
    obtain ⟨E,hE,hEK,hEt⟩ := strictApproximateMajorant hK hε
    let i := Fintype.card (Fin 2 × Fin 2)
    let j := Fintype.card (Fin a × Fin b)
    obtain ⟨V, hV⟩ := exists_stinespring hJ.1 ((Fintype.equivFin (Fin 2 × Fin 2)).symm :
      Fin i ≃ Fin 2 × Fin 2)
    obtain ⟨W, hW⟩ := exists_stinespring hK.1 ((Fintype.equivFin (Fin a × Fin b)).symm :
      Fin j ≃ Fin a × Fin b)
    have hφ : cpApply V = applyChoi J := by rw [← hV]; funext r; exact (choiAction_choiMatrix V r).symm
    have hψ : cpApply W = applyChoi K := by rw [← hW]; funext r; exact (choiAction_choiMatrix W r).symm
    have hχ : cpApply (cpTensor V W) = applyChoi (productChoi J K) := by
      have hp : choiMatrix (cpTensor V W) = productChoi J K := by
        rw [choiMatrix_cpTensor, hV, hW]
        rfl
      rw [← hp]
      funext r
      exact (choiAction_choiMatrix (cpTensor V W) r).symm
    have hh : IsOutputMajorant (cpTensor V W) (D ⊗ₖ E) :=
      tensor_majorant V W D E hD hE
        (fun r hr => by rw [hφ]; exact Matrix.le_iff.mpr (hDJ r hr))
        (fun r hr => by rw [hψ]; exact Matrix.le_iff.mpr (hEK r hr)) (fun U T => QubitAdditivity.nuInfty_cpTensor_le_mul_of_two U T)
    have hfeasible : Envelope (applyChoi (productChoi J K)) (D ⊗ₖ E) :=
      fun r hr => Matrix.le_iff.mp (by simpa only [hχ] using hh r hr)
    have hc := cv_le_trace_of_envelope hfeasible
    rw [trace_re_kronecker D E hD.posSemidef] at hc
    have hd0 : 0 ≤ D.trace.re := (Complex.nonneg_iff.mp hD.posSemidef.trace_nonneg).1
    have he0 : 0 ≤ E.trace.re := (Complex.nonneg_iff.mp hE.posSemidef.trace_nonneg).1
    exact hc.trans (mul_le_mul hDt.le hEt.le he0 (hd0.trans hDt.le))
  have hlim : Filter.Tendsto (fun ε : ℝ => (p+ε)*(q+ε)) (𝓝[Set.Ioi 0] 0) (𝓝 (p*q)) := by
    have hc : Continuous (fun ε : ℝ => (p+ε)*(q+ε)) := by fun_prop
    simpa only [add_zero] using (hc.continuousWithinAt (s := Set.Ioi (0:ℝ)) (x := 0)).tendsto
  apply le_of_tendsto_of_tendsto tendsto_const_nhds hlim
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact hpε ε hε
