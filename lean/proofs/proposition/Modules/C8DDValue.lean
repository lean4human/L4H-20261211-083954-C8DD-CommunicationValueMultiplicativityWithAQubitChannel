import Mathlib

open scoped BigOperators ComplexOrder MatrixOrder Matrix Kronecker Pointwise

namespace C8DD

abbrev Sq (A : Type*) := Matrix A A ℂ

variable {A B C D : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [DecidableEq B] [DecidableEq D]

def Density (ρ : Sq A) : Prop := ρ.PosSemidef ∧ ρ.trace = 1

def IsChannel [DecidableEq A] (J : Sq (A × B)) : Prop :=
  J.PosSemidef ∧ ∀ i j : A, (∑ k : B, J (i, k) (j, k)) = (1 : Sq A) i j

def applyChoi (J : Sq (A × B)) (ρ : Sq A) : Sq B :=
  fun k l => ∑ i : A, ∑ j : A, ρ i j * J (i, k) (j, l)

def productChoi (J : Sq (A × B)) (K : Sq (C × D)) :
    Sq ((A × C) × (B × D)) :=
  fun u v => J (u.1.1, u.2.1) (v.1.1, v.2.1) * K (u.1.2, u.2.2) (v.1.2, v.2.2)

def born (E W : Sq B) : ℝ := (E * W).trace.re

def scores (Φ : Sq A → Sq B) : Set ℝ :=
  {v : ℝ | ∃ m n : ℕ, 0 < m ∧ 0 < n ∧
    ∃ (states : Fin m → Sq A) (effects : Fin n → Sq B),
      (∀ x, Density (states x)) ∧ (∀ y, (effects y).PosSemidef) ∧
      (∑ y, effects y) = 1 ∧
      v = ∑ y : Fin n, sSup (Set.range (fun x : Fin m => born (effects y) (Φ (states x))))}

noncomputable def cv (Φ : Sq A → Sq B) : ℝ := sSup (scores Φ)

def Envelope (Φ : Sq A → Sq B) (Y : Sq B) : Prop :=
  ∀ ρ, Density ρ → (Y - Φ ρ).PosSemidef

noncomputable def cvChoi (J : Sq (A × B)) : ℝ := cv (applyChoi J)

omit [DecidableEq B] in
theorem born_sum_left {ι : Type*} [Fintype ι] (E : ι → Sq B) (W : Sq B) :
    born (∑ i, E i) W = ∑ i, born (E i) W := by
  change Complex.reCLM (Matrix.trace ((∑ i, E i) * W)) =
    ∑ i, Complex.reCLM (Matrix.trace (E i * W))
  rw [Matrix.sum_mul, Matrix.trace_sum, map_sum]

omit [DecidableEq B] in
theorem born_sub_right (E V W : Sq B) :
    born E (V - W) = born E V - born E W := by
  change Complex.reCLM (Matrix.trace (E * (V - W))) =
    Complex.reCLM (Matrix.trace (E * V)) - Complex.reCLM (Matrix.trace (E * W))
  rw [Matrix.mul_sub, Matrix.trace_sub, map_sub]

theorem born_nonneg {E W : Sq B} (hE : E.PosSemidef) (hW : W.PosSemidef) :
    0 ≤ born E W := by
  obtain ⟨T, hT⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hE.nonneg
  have h := (hW.mul_mul_conjTranspose_same T).trace_nonneg
  have htrace : Matrix.trace (E * W) = Matrix.trace (T * W * Tᴴ) := by
    rw [hT, Matrix.trace_mul_cycle T W Tᴴ, Matrix.star_eq_conjTranspose]
  change 0 ≤ (E * W).trace.re
  rw [htrace]
  exact (Complex.nonneg_iff.mp h).1

theorem density_exists [Nonempty A] : ∃ ρ : Sq A, Density ρ := by
  classical
  let i : A := Classical.choice (inferInstance : Nonempty A)
  let v : A → ℂ := Pi.single i 1
  refine ⟨Matrix.vecMulVec v (star v), Matrix.posSemidef_vecMulVec_self_star v, ?_⟩
  simp [Matrix.trace_vecMulVec, dotProduct, v, Pi.single_apply]

theorem singleton_score (Φ : Sq A → Sq B) {ρ : Sq A} (hρ : Density ρ) :
    (Φ ρ).trace.re ∈ scores Φ := by
  refine ⟨1, 1, by decide, by decide, fun _ => ρ, fun _ => 1,
    fun _ => hρ, fun _ => Matrix.PosSemidef.one, by simp, ?_⟩
  simp [born]

theorem scores_nonempty [Nonempty A] (Φ : Sq A → Sq B) : (scores Φ).Nonempty := by
  obtain ⟨ρ, hρ⟩ := density_exists (A := A)
  exact ⟨_, singleton_score Φ hρ⟩

private theorem score_le_trace {Φ : Sq A → Sq B} {Y : Sq B} (hY : Envelope Φ Y)
    {s : ℝ} (hs : s ∈ scores Φ) : s ≤ Y.trace.re := by
  rcases hs with ⟨m, n, hm, _, ρ, E, hρ, hE, hsum, rfl⟩
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  calc
    _ ≤ ∑ y, born (E y) Y := by
      apply Finset.sum_le_sum
      intro y _
      apply csSup_le (Set.range_nonempty _)
      rintro _ ⟨x, rfl⟩
      have h := born_nonneg (hE y) (hY (ρ x) (hρ x))
      rw [born_sub_right] at h
      exact sub_nonneg.mp h
    _ = born 1 Y := by rw [← born_sum_left, hsum]
    _ = Y.trace.re := by simp [born]

theorem bddAbove_scores_of_envelope {Φ : Sq A → Sq B} {Y : Sq B}
    (hY : Envelope Φ Y) : BddAbove (scores Φ) :=
  ⟨Y.trace.re, fun _ hs => score_le_trace hY hs⟩

theorem cv_le_trace_of_envelope [Nonempty A] {Φ : Sq A → Sq B} {Y : Sq B}
    (hY : Envelope Φ Y) : cv Φ ≤ Y.trace.re :=
  csSup_le (scores_nonempty Φ) fun _ hs => score_le_trace hY hs

/-- A common outcome alphabet suffices for selected messages. -/
theorem chosenScore_le_cv {Φ : Sq A → Sq B} (hb : BddAbove (scores Φ))
    {ι : Type*} [Fintype ι] [Nonempty ι] (ρ : ι → Sq A) (E : ι → Sq B)
    (hρ : ∀ i, Density (ρ i)) (hE : ∀ i, (E i).PosSemidef)
    (hsum : ∑ i, E i = 1) : (∑ i, born (E i) (Φ (ρ i))) ≤ cv Φ := by
  classical
  let n := Fintype.card ι
  let e : Fin n ≃ ι := (Fintype.equivFin ι).symm
  have hn : 0 < n := Fintype.card_pos
  have hsum' : ∑ i, E (e i) = 1 := (e.sum_comp E).trans hsum
  have hmem : (∑ i : Fin n, sSup (Set.range fun j : Fin n =>
      born (E (e i)) (Φ (ρ (e j))))) ∈ scores Φ :=
    ⟨n, n, hn, hn, ρ ∘ e, E ∘ e, fun i => hρ _, fun i => hE _, hsum', rfl⟩
  rw [← e.sum_comp (fun i => born (E i) (Φ (ρ i)))]
  apply le_trans ?_ (le_csSup hb hmem)
  exact Finset.sum_le_sum fun i _ =>
    le_csSup (Set.finite_range _).bddAbove ⟨i, rfl⟩

omit [DecidableEq B] in
theorem trace_mul_im_eq_zero {E W : Sq B} (hE : E.IsHermitian) (hW : W.IsHermitian) :
    (Matrix.trace (E * W)).im = 0 := by
  have h : star (Matrix.trace (E * W)) = Matrix.trace (E * W) := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hE.eq, hW.eq,
      Matrix.trace_mul_comm]
  have hi := congrArg Complex.im h
  simp only [Complex.star_def, Complex.conj_im] at hi
  linarith

omit [DecidableEq B] [DecidableEq D] in
theorem born_kronecker {E V : Sq B} {F W : Sq D}
    (hE : E.IsHermitian) (hV : V.IsHermitian) :
    born (E ⊗ₖ F) (V ⊗ₖ W) = born E V * born F W := by
  rw [born, ← Matrix.mul_kronecker_mul, Matrix.trace_kronecker, Complex.mul_re,
    trace_mul_im_eq_zero hE hV, zero_mul, sub_zero]
  rfl

omit [Fintype B] [Fintype D] [DecidableEq B] [DecidableEq D] in
theorem applyChoi_product_state (J : Sq (A × B)) (K : Sq (C × D))
    (ρ : Sq A) (σ : Sq C) :
    applyChoi (productChoi J K) (ρ ⊗ₖ σ) =
      applyChoi J ρ ⊗ₖ applyChoi K σ := by
  classical
  apply Matrix.ext
  intro u v
  simp only [applyChoi, productChoi, Matrix.kronecker_apply, Fintype.sum_prod_type]
  let f := fun (i j : A) => ρ i j * J (i, u.1) (j, v.1)
  let g := fun (i j : C) => σ i j * K (i, u.2) (j, v.2)
  calc
    _ = ∑ i : A, ∑ k : C, ∑ j : A, ∑ l : C, f i j * g k l := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro l _
      dsimp [f, g]
      ring
    _ = ∑ i : A, ∑ k : C, (∑ j : A, f i j) * (∑ l : C, g k l) :=
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
    _ = (∑ i : A, ∑ j : A, f i j) * (∑ k : C, ∑ l : C, g k l) := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
    _ = _ := rfl

theorem product_of_scores_le {Φ : Sq A → Sq B} {Ψ : Sq C → Sq D}
    {Θ : Sq (A × C) → Sq (B × D)}
    (hb : BddAbove (scores Θ))
    (hΦ : ∀ ρ, Density ρ → (Φ ρ).IsHermitian)
    (hΘ : ∀ ρ σ, Θ (ρ ⊗ₖ σ) = Φ ρ ⊗ₖ Ψ σ)
    {a b : ℝ} (ha : a ∈ scores Φ) (hc : b ∈ scores Ψ) :
    a * b ≤ cv Θ := by
  classical
  rcases ha with ⟨m, n, hm, hn, ρ, E, hρ, hE, hsumE, rfl⟩
  rcases hc with ⟨m', n', hm', hn', σ, F, hσ, hF, hsumF, rfl⟩
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have : Nonempty (Fin m') := ⟨⟨0, hm'⟩⟩
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have : Nonempty (Fin n') := ⟨⟨0, hn'⟩⟩
  have hmax (y : Fin n) : ∃ x : Fin m, born (E y) (Φ (ρ x)) =
      sSup (Set.range (fun x : Fin m => born (E y) (Φ (ρ x)))) :=
    (Set.range_nonempty _).csSup_mem (Set.finite_range _)
  have hmax' (y : Fin n') : ∃ x : Fin m', born (F y) (Ψ (σ x)) =
      sSup (Set.range (fun x : Fin m' => born (F y) (Ψ (σ x)))) :=
    (Set.range_nonempty _).csSup_mem (Set.finite_range _)
  choose x hx using hmax
  choose x' hx' using hmax'
  let R := fun y : Fin n × Fin n' => ρ (x y.1) ⊗ₖ σ (x' y.2)
  let H := fun y : Fin n × Fin n' => E y.1 ⊗ₖ F y.2
  have hR (y) : Density (R y) :=
    ⟨(hρ _).1.kronecker (hσ _).1, by simp [R, Matrix.trace_kronecker, (hρ _).2, (hσ _).2]⟩
  have hH (y) : (H y).PosSemidef := (hE _).kronecker (hF _)
  have hsum : (∑ y, H y) = 1 := by
    rw [← Matrix.one_kronecker_one (m := B) (n := D) (α := ℂ), ← hsumE, ← hsumF]
    apply Matrix.ext
    intro i j
    simp only [H, Fintype.sum_prod_type, Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_comm
  calc
    _ = ∑ y, born (H y) (Θ (R y)) := by
      simp only [R, H, Fintype.sum_prod_type, hΘ]
      have hcross (y : Fin n) (z : Fin n') :
          born (E y ⊗ₖ F z) (Φ (ρ (x y)) ⊗ₖ Ψ (σ (x' z))) =
            born (E y) (Φ (ρ (x y))) * born (F z) (Ψ (σ (x' z))) :=
        born_kronecker (hE y).isHermitian (hΦ _ (hρ _))
      simp_rw [hcross, hx, hx', Finset.sum_mul, Finset.mul_sum]
    _ ≤ cv Θ := chosenScore_le_cv hb R H hR hH hsum

end C8DD

namespace C8DD

variable {A B C D : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [DecidableEq B] [DecidableEq D]

theorem score_nonnegative {Φ : Sq A → Sq B}
    (hΦ : ∀ ρ, Density ρ → (Φ ρ).PosSemidef)
    {a : ℝ} (ha : a ∈ scores Φ) : 0 ≤ a := by
  rcases ha with ⟨m, n, hm, _, ρ, E, hρ, hE, _, rfl⟩
  let i : Fin m := ⟨0, hm⟩
  exact Finset.sum_nonneg fun y _ =>
    (born_nonneg (hE y) (hΦ _ (hρ i))).trans
      (le_csSup (Set.finite_range _).bddAbove ⟨i, rfl⟩)

private theorem sup_mul_le_of_forall {S : Set ℝ} {b c : ℝ}
    (hS : S.Nonempty) (hb : 0 ≤ b) (h : ∀ x ∈ S, x * b ≤ c) :
    sSup S * b ≤ c := by
  have heq : sSup (b • S) = sSup S * b := by
    simpa only [smul_eq_mul, mul_comm] using Real.sSup_smul_of_nonneg hb S
  rw [← heq]
  apply csSup_le (hS.image (fun x => b • x))
  intro z hz
  obtain ⟨x, hx, rfl⟩ := Set.mem_smul_set.mp hz
  simpa only [smul_eq_mul, mul_comm] using h x hx

theorem cv_mul_le_of_product [Nonempty A] [Nonempty C]
    {Φ : Sq A → Sq B} {Ψ : Sq C → Sq D} {Θ : Sq (A × C) → Sq (B × D)}
    (hb : BddAbove (scores Θ))
    (hΦ : ∀ ρ, Density ρ → (Φ ρ).PosSemidef)
    (hΨ : ∀ σ, Density σ → (Ψ σ).PosSemidef)
    (hΦb : BddAbove (scores Φ))
    (hΘ : ∀ ρ σ, Θ (ρ ⊗ₖ σ) = Φ ρ ⊗ₖ Ψ σ) :
    cv Φ * cv Ψ ≤ cv Θ := by
  have hne := scores_nonempty Φ
  obtain ⟨a, ha⟩ := scores_nonempty Φ
  have h0 : 0 ≤ cv Φ := (score_nonnegative hΦ ha).trans (le_csSup hΦb ha)
  have hfixed (b : ℝ) (hc : b ∈ scores Ψ) : cv Φ * b ≤ cv Θ :=
    sup_mul_le_of_forall hne (score_nonnegative hΨ hc) fun _ h =>
      product_of_scores_le hb (fun ρ hρ => (hΦ ρ hρ).isHermitian) hΘ h hc
  rw [mul_comm]
  exact sup_mul_le_of_forall (scores_nonempty Ψ) h0
    (fun b h => by simpa only [mul_comm] using hfixed b h)

theorem cvChoi_product_lower [Nonempty A] [Nonempty C]
    (J : Sq (A × B)) (K : Sq (C × D))
    (hJ : ∀ ρ, Density ρ → (applyChoi J ρ).PosSemidef)
    (hK : ∀ ρ, Density ρ → (applyChoi K ρ).PosSemidef)
    (hbJ : BddAbove (scores (applyChoi J)))
    (hbJK : BddAbove (scores (applyChoi (productChoi J K)))) :
    cvChoi J * cvChoi K ≤ cvChoi (productChoi J K) :=
  cv_mul_le_of_product hbJK hJ hK hbJ (applyChoi_product_state J K)

end C8DD
