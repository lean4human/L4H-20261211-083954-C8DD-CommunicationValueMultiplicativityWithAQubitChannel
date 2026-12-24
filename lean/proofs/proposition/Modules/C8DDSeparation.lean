import C8DDValue

open scoped BigOperators ComplexOrder MatrixOrder Matrix Matrix.Norms.L2Operator

namespace C8DD

section Separation

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Strict separation with zero threshold for a cone containing the origin. -/
theorem cone_separator (K : ConvexCone ℝ (V × ℝ)) (hzero : (0 : V × ℝ) ∈ K)
    {p : V × ℝ} (hp : p ∉ closure (K : Set (V × ℝ))) :
    ∃ f : StrongDual ℝ (V × ℝ), f p < 0 ∧ ∀ q ∈ K, 0 ≤ f q := by
  obtain ⟨f, u, hpu, hu⟩ := geometric_hahn_banach_point_closed
    K.convex.closure isClosed_closure hp
  have hu0 : u < 0 := by
    simpa using hu 0 (subset_closure hzero)
  refine ⟨f, hpu.trans hu0, ?_⟩
  intro q hq
  by_contra! hneg
  have ht : 0 < -f q := neg_pos.mpr hneg
  let r : ℝ := (|u| + 1) / (-f q)
  have hr : 0 < r := div_pos (by positivity) ht
  have hlt := hu (r • q) (subset_closure (K.smul_mem hr hq))
  have hmul : r * (-f q) = |u| + 1 := div_mul_cancel₀ _ ht.ne'
  rw [map_smul, smul_eq_mul] at hlt
  nlinarith [neg_abs_le u]

/-- Only the continuous bound near the identity slice is needed for separation. -/
theorem approximate_cone_separator (K : ConvexCone ℝ (V × ℝ)) (e : V) (c ε : ℝ)
    (hε : 0 < ε) (hzero : (0 : V × ℝ) ∈ K)
    (hdown : ((0 : V), (-1 : ℝ)) ∈ K) (hbase : (e, (1 : ℝ)) ∈ K)
    (hbound : ∀ q ∈ K, q.2 ≤ (1 + ‖q.1 - e‖) * c) :
    ∃ (f : StrongDual ℝ (V × ℝ)) (coefficient : ℝ), 0 < coefficient ∧
      f (e, 0) < coefficient * (c + ε) ∧ ∀ q ∈ K, coefficient * q.2 ≤ f (q.1, 0) := by
  let S : Set (V × ℝ) := {q | q.2 ≤ (1 + ‖q.1 - e‖) * c}
  have hc : IsClosed S := isClosed_le (by fun_prop) (by fun_prop)
  have hout : (e, c + ε) ∉ closure (K : Set (V × ℝ)) := by
    intro h
    have hh := closure_minimal hbound hc h
    change c + ε ≤ (1 + ‖e - e‖) * c at hh
    have hbad : c + ε ≤ c := by simpa using hh
    linarith
  obtain ⟨f, hf, hfk⟩ := cone_separator K hzero hout
  let coefficient := -f (0, 1)
  have hsplit (q : V × ℝ) : f q = f (q.1, 0) - coefficient * q.2 := by
    have hq : q = (q.1, 0) + q.2 • ((0 : V), (1 : ℝ)) := by
      ext <;> simp
    conv_lhs => rw [hq]
    simp only [map_add, map_smul, smul_eq_mul, coefficient]
    ring
  have h0 : 0 ≤ coefficient := by
    have h := hfk _ hdown
    rw [hsplit] at h
    change 0 ≤ f 0 - coefficient * (-1) at h
    simpa using h
  have hcoefficient : 0 < coefficient := by
    by_contra! h
    have heq : coefficient = 0 := le_antisymm h h0
    have hb := hfk _ hbase
    rw [hsplit, heq] at hf hb
    linarith
  refine ⟨f, coefficient, hcoefficient, ?_, ?_⟩
  · rw [hsplit] at hf
    exact sub_neg.mp hf
  · intro q hq
    have h := hfk q hq
    rw [hsplit] at h
    exact sub_nonneg.mp h

end Separation

section Interfaces

variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq B]

/-- The only coefficient representation needed, restricted to Hermitian arguments. -/
def HasTraceRepresenter (f : StrongDual ℝ (Sq B × ℝ)) : Prop :=
  ∃ Y : Sq B, Y.IsHermitian ∧ ∀ E : Sq B, E.IsHermitian →
    f (E, 0) = (E * Y).trace.re

/-- A concrete output-side consumer for the separator. -/
def PsdTestsDetect (B : Type*) [Fintype B] : Prop :=
  ∀ H : Sq B, H.IsHermitian →
    (∀ E : Sq B, E.PosSemidef → 0 ≤ born E H) → H.PosSemidef

def approximateDual (Φ : Sq A → Sq B) : Prop :=
  ∀ ε > 0, ∃ Y : Sq B, Envelope Φ Y ∧ Y.trace.re < cv Φ + ε

/-- The normalization bound is stated on the actual Loewner-order cone. -/
def scoredEffects (Φ : Sq A → Sq B) : Set (Sq B × ℝ) :=
  {p | ∃ (ι : Type) (_ : Fintype ι) (E : ι → Sq B) (ρ : ι → Sq A),
    (∀ i, (E i).PosSemidef) ∧ (∀ i, Density (ρ i)) ∧
      (∑ i, E i) = p.1 ∧ p.2 ≤ ∑ i, born (E i) (Φ (ρ i))}

end Interfaces

end C8DD

namespace C8DD

variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq B]

theorem born_smul_left (r : ℝ) (E W : Sq B) :
    born (r • E) W = r * born E W := by
  change Complex.reCLM (Matrix.trace ((r • E) * W)) =
    r • Complex.reCLM (Matrix.trace (E * W))
  rw [smul_mul_assoc, Matrix.trace_smul, map_smul]

theorem born_smul_right (r : ℝ) (E W : Sq B) :
    born E (r • W) = r * born E W := by
  change Complex.reCLM (Matrix.trace (E * (r • W))) =
    r • Complex.reCLM (Matrix.trace (E * W))
  rw [mul_smul_comm, Matrix.trace_smul, map_smul]

def effectCone (Φ : Sq A → Sq B) : ConvexCone ℝ (Sq B × ℝ) where
  carrier := scoredEffects Φ
  smul_mem' := by
    intro r hr p hp
    rcases hp with ⟨ι, hι, E, ρ, hE, hρ, hsum, hscore⟩
    refine ⟨ι, hι, fun i => r • E i, ρ, fun i => (hE i).smul hr.le, hρ, ?_, ?_⟩
    · change (∑ i, r • E i) = r • p.1
      rw [← Finset.smul_sum, hsum]
    · change r * p.2 ≤ _
      simpa only [born_smul_left, Finset.mul_sum] using
        mul_le_mul_of_nonneg_left hscore hr.le
  add_mem' := by
    intro p hp q hq
    rcases hp with ⟨ι, hι, E, ρ, hE, hρ, hsum, hscore⟩
    rcases hq with ⟨κ, hκ, F, σ, hF, hσ, hsum', hscore'⟩
    refine ⟨ι ⊕ κ, inferInstance, Sum.elim E F, Sum.elim ρ σ,
      Sum.rec hE hF, Sum.rec hρ hσ, ?_, ?_⟩
    · change (∑ i, Sum.elim E F i) = p.1 + q.1
      simpa [Fintype.sum_sum_type] using congrArg₂ (· + ·) hsum hsum'
    · change p.2 + q.2 ≤ _
      simpa [Fintype.sum_sum_type] using add_le_add hscore hscore'

theorem zero_budget_mem (Φ : Sq A → Sq B) {t : ℝ} (ht : t ≤ 0) :
    ((0 : Sq B), t) ∈ effectCone Φ := by
  refine ⟨Empty, inferInstance, (fun x => nomatch x), (fun x => nomatch x), (fun x => nomatch x), (fun x => nomatch x), ?_, ?_⟩
  · simp
  · simpa using ht

theorem single_effect_mem (Φ : Sq A → Sq B) {E : Sq B} {ρ : Sq A}
    (hE : E.PosSemidef) (hρ : Density ρ) :
    (E, born E (Φ ρ)) ∈ effectCone Φ := by
  refine ⟨Unit, inferInstance, fun _ => E, fun _ => ρ, fun _ => hE, fun _ => hρ, ?_, ?_⟩
  · simp
  · simp

theorem effectCone_bound [Nonempty A] {Φ : Sq A → Sq B}
    (hb : BddAbove (scores Φ)) (hΦ : ∀ ρ, Density ρ → Density (Φ ρ)) :
    ∀ p ∈ effectCone Φ, p.2 ≤ (1 + ‖p.1 - 1‖) * cv Φ := by
  classical
  intro p hp
  rcases hp with ⟨ι, hι, E, ρ, hE, hρ, hsum, hscore⟩
  let r : ℝ := 1 + ‖p.1 - (1 : Sq B)‖
  have hr : 0 < r := by dsimp [r]; positivity
  have hpB : p.1.PosSemidef :=
    hsum ▸ Matrix.posSemidef_sum Finset.univ (fun i _ => hE i)
  have hnorm := IsSelfAdjoint.le_algebraMap_norm_self (p.1 - (1 : Sq B))
    (hpB.isHermitian.sub Matrix.isHermitian_one).isSelfAdjoint
  have hrB : (r • (1 : Sq B) - p.1).PosSemidef := by
    have h := Matrix.le_iff.mp hnorm
    rw [Algebra.algebraMap_eq_smul_one] at h
    convert h using 1
    simp only [r, add_smul, one_smul]
    abel
  obtain ⟨ρ₀, hρ₀⟩ := density_exists (A := A)
  let F₀ : Sq B := 1 - r⁻¹ • p.1
  have hF₀ : F₀.PosSemidef := by
    have h := hrB.smul (inv_nonneg.mpr hr.le)
    rwa [smul_sub, smul_smul, inv_mul_cancel₀ hr.ne', one_smul] at h
  let F := fun i : Option ι => i.elim F₀ (fun j => r⁻¹ • E j)
  let σ := fun i : Option ι => i.elim ρ₀ ρ
  have hF (i) : (F i).PosSemidef := by
    cases i with
    | none => exact hF₀
    | some i => exact (hE i).smul (inv_nonneg.mpr hr.le)
  have hσ (i) : Density (σ i) := by
    cases i with
    | none => exact hρ₀
    | some i => exact hρ i
  have hsumF : ∑ i, F i = 1 := by
    rw [Fintype.sum_option]
    change F₀ + (∑ i, r⁻¹ • E i) = 1
    rw [← Finset.smul_sum, hsum]
    simp [F₀]
  have hscoreF := chosenScore_le_cv hb σ F hσ hF hsumF
  rw [Fintype.sum_option] at hscoreF
  change born F₀ (Φ ρ₀) + (∑ i, born (r⁻¹ • E i) (Φ (ρ i))) ≤ cv Φ at hscoreF
  simp only [born_smul_left, ← Finset.mul_sum] at hscoreF
  have hnonneg := born_nonneg hF₀ (hΦ ρ₀ hρ₀).1
  have hscaled : r⁻¹ * p.2 ≤ cv Φ :=
    (mul_le_mul_of_nonneg_left hscore (inv_nonneg.mpr hr.le)).trans
      ((le_add_of_nonneg_left hnonneg).trans hscoreF)
  have hh : p.2 ≤ cv Φ * r := (div_le_iff₀ hr).mp
    (by simpa only [div_eq_mul_inv, mul_comm] using hscaled)
  simpa only [r, mul_comm] using hh

theorem psdTestsDetect (B : Type*) [Fintype B] : PsdTestsDetect B := by
  intro H hH hTest
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hH
  intro x
  have h := hTest (Matrix.vecMulVec x (star x)) (Matrix.posSemidef_vecMulVec_self_star x)
  have hre : 0 ≤ (star x ⬝ᵥ (H *ᵥ x)).re := by
    simpa only [born, Matrix.trace_mul_comm (Matrix.vecMulVec x (star x)) H,
      Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, dotProduct_comm] using h
  have him := congrArg Complex.im (hH.star_dotProduct_mulVec_comm x x)
  simp only [Complex.star_def, Complex.conj_im] at him
  exact Complex.nonneg_iff.mpr ⟨hre, by linarith⟩

/-- Supply only the finite-coordinate trace representation of a linear functional. -/
theorem approximateDual_of_traceRepresenter [Nonempty A] {Φ : Sq A → Sq B}
    (hb : BddAbove (scores Φ)) (hΦ : ∀ ρ, Density ρ → Density (Φ ρ))
    (hrep : ∀ f : StrongDual ℝ (Sq B × ℝ), HasTraceRepresenter f) :
    approximateDual Φ := by
  classical
  let : NormedSpace ℝ (Sq B) := NormedSpace.restrictScalars ℝ ℂ (Sq B)
  intro ε hε
  obtain ⟨ρ₀, hρ₀⟩ := density_exists (A := A)
  have hbase : ((1 : Sq B), (1 : ℝ)) ∈ effectCone Φ := by
    have h := single_effect_mem Φ (E := (1 : Sq B)) Matrix.PosSemidef.one hρ₀
    simpa only [born, one_mul, (hΦ ρ₀ hρ₀).2, Complex.one_re] using h
  obtain ⟨f, coefficient, hcoefficient, hlt, hsep⟩ := approximate_cone_separator
    (effectCone Φ) 1 (cv Φ) ε hε (zero_budget_mem Φ le_rfl)
    (zero_budget_mem Φ (by norm_num)) hbase (effectCone_bound hb hΦ)
  obtain ⟨Y, hY, hPair⟩ := hrep f
  refine ⟨coefficient⁻¹ • Y, ?_, ?_⟩
  · intro ρ hρ
    have hHerm : (coefficient⁻¹ • Y).IsHermitian :=
      hY.smul (.of_nonneg (inv_nonneg.mpr hcoefficient.le))
    apply psdTestsDetect B _ (hHerm.sub (hΦ ρ hρ).1.isHermitian)
    intro E hE
    have h := hsep _ (single_effect_mem Φ hE hρ)
    change coefficient * born E (Φ ρ) ≤ f (E, 0) at h
    rw [hPair E hE.isHermitian] at h
    rw [born_sub_right, born_smul_right]
    have hh : born E (Φ ρ) ≤ born E Y / coefficient :=
      (le_div_iff₀ hcoefficient).mpr (by simpa only [born, mul_comm] using h)
    exact sub_nonneg.mpr (by simpa only [div_eq_mul_inv, mul_comm] using hh)
  · rw [hPair 1 Matrix.isHermitian_one, one_mul] at hlt
    have hh : Y.trace.re / coefficient < cv Φ + ε := (div_lt_iff₀ hcoefficient).mpr (by simpa only [mul_comm] using hlt)
    change Complex.reCLM (Matrix.trace (coefficient⁻¹ • Y)) < _
    rw [Matrix.trace_smul, map_smul]
    simpa only [Complex.reCLM_apply, smul_eq_mul, div_eq_mul_inv, mul_comm] using hh

end C8DD

namespace C8DD

variable {B : Type*} [Fintype B] [DecidableEq B]

/-- The matrix units with coefficients 1 and i represent any real functional. -/
theorem traceRepresenter (f : StrongDual ℝ (Sq B × ℝ)) : HasTraceRepresenter f := by
  classical
  let g : Sq B →ₗ[ℝ] ℝ := f.toLinearMap.comp (LinearMap.inl ℝ (Sq B) ℝ)
  let R : Sq B := fun i j =>
    ⟨g (Matrix.single j i 1), -g (Matrix.single j i Complex.I)⟩
  let h : Sq B →ₗ[ℝ] ℝ :=
    { toFun := fun E => born E R
      map_add' := fun E F => by simp only [born, Matrix.add_mul, Matrix.trace_add, Complex.add_re]
      map_smul' := fun r E => born_smul_left r E R }
  have hg : g = h := by
    apply Matrix.ext_linearMap
    intro i j
    ext z
    let L := Matrix.singleLinearMap ℝ i j (α := ℂ)
    change g (L z) = born (Matrix.single i j z) R
    have hz : z.re • (1 : ℂ) + z.im • Complex.I = z := by
      change (z.re : ℂ) * 1 + (z.im : ℂ) * Complex.I = z
      rw [mul_one, Complex.re_add_im]
    calc
      _ = z.re * g (L 1) + z.im * g (L Complex.I) := by
        conv_lhs => rw [← hz]
        simp only [map_add, map_smul, smul_eq_mul]
      _ = _ := by
        change z.re * g (Matrix.single i j 1) + z.im * g (Matrix.single i j Complex.I) = _
        unfold born
        rw [Matrix.trace_single_mul, smul_eq_mul, Complex.mul_re]
        change _ = z.re * g (Matrix.single i j 1) - z.im * (-g (Matrix.single i j Complex.I))
        ring
  let Y : Sq B := (1 / 2 : ℝ) • (R + Rᴴ)
  refine ⟨Y, (Matrix.isHermitian_add_transpose_self R).smul (.of_nonneg (by norm_num)), ?_⟩
  intro E hE
  change g E = born E Y
  have hconj : born E Rᴴ = born E R := by
    have ht : (E * Rᴴ).trace = star ((E * R).trace) := by
      rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hE.eq, Matrix.trace_mul_comm]
    simp [born, ht]
  have hadd : born E (R + Rᴴ) = born E R + born E Rᴴ := by
    simp only [born, Matrix.mul_add, Matrix.trace_add, Complex.add_re]
  change g E = born E ((1 / 2 : ℝ) • (R + Rᴴ))
  rw [born_smul_right, hadd, hconj, hg]
  change born E R = (1 / 2 : ℝ) * (born E R + born E R)
  ring

theorem cv_approximateDual {A : Type*} [Fintype A] [Nonempty A]
    {Φ : Sq A → Sq B} (hb : BddAbove (scores Φ))
    (hΦ : ∀ ρ, Density ρ → Density (Φ ρ)) :
    approximateDual Φ :=
  approximateDual_of_traceRepresenter hb hΦ traceRepresenter

end C8DD
