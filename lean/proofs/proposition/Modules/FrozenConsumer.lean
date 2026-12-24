import C8DDChoi
import TensorMajorant
import Infinity
import C8DDSeparation

open Matrix
open scoped BigOperators ComplexOrder Kronecker MatrixOrder Topology

namespace C8DD
open QubitAdditivity

variable {A B : Type*} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
  [DecidableEq A] [DecidableEq B]

theorem strictApproximateMajorant {J : Sq (A × B)} (hJ : IsChannel J)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ D : Sq B, D.PosDef ∧ Envelope (applyChoi J) D ∧ D.trace.re < cvChoi J + ε := by
  classical
  have hb := bddAbove_scores_of_envelope (channel_envelope_one hJ)
  obtain ⟨Y, hY, hy⟩ := cv_approximateDual hb (fun _ h => applyChoi_density hJ h)
    (ε / 2) (by positivity)
  obtain ⟨ρ,hρ⟩ := density_exists (A := A)
  have hYn : Y.PosSemidef := by
    have hp := (hY ρ hρ).add (applyChoi_density hJ hρ).1
    simpa using hp
  let t : ℝ := ε / (2 * (Fintype.card B : ℝ))
  have hcard : 0 < (Fintype.card B : ℝ) := by exact_mod_cast Fintype.card_pos (α := B)
  have ht : 0 < t := div_pos hε (by positivity)
  let L : Sq B := (t : ℂ) • 1
  have hL : L.PosDef := by
    simpa [L, Algebra.algebraMap_eq_smul_one] using
      (isStrictlyPositive_algebraMap (A := Sq B) ht).posDef
  refine ⟨Y + L, Matrix.PosDef.posSemidef_add hYn hL, ?_, ?_⟩
  · intro X hX
    convert (hY X hX).add hL.posSemidef using 1
    abel
  · have htrace : L.trace.re = ε / 2 := by
      simp only [L, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, Complex.natCast_re, zero_mul, sub_zero]
      dsimp [t]
      field_simp
    simp only [Matrix.trace_add, Complex.add_re, htrace]
    change Y.trace.re < cvChoi J + ε / 2 at hy
    linarith

theorem trace_re_kronecker {B B' : Type*} [Fintype B] [Fintype B']
    (D : Sq B) (E : Sq B') (hD : D.PosSemidef) :
    (D ⊗ₖ E).trace.re = D.trace.re * E.trace.re := by
  have hi : D.trace.im = 0 := by
    have h := D.trace_conjTranspose
    rw [hD.isHermitian.eq] at h
    have hh := congrArg Complex.im h
    simp only [Complex.star_def, Complex.conj_im] at hh
    linarith
  rw [Matrix.trace_kronecker, Complex.mul_re, hi, zero_mul, sub_zero]


end C8DD
