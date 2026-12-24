import GoelCore

open Matrix
open scoped BigOperators ComplexOrder Kronecker MatrixOrder

namespace C8DD
open QubitAdditivity

variable {A B E A' B' E' : Type*}
  [Fintype A] [Fintype B] [Fintype E] [Fintype A'] [Fintype B'] [Fintype E']

def choiAction (J : Matrix (A × B) (A × B) ℂ) (X : Matrix A A ℂ) : Matrix B B ℂ :=
  fun k l => ∑ i : A, ∑ j : A, X i j * J (i, k) (j, l)

def slice (V : Matrix (B × E) A ℂ) (e : E) : Matrix B A ℂ :=
  fun b a => V (b, e) a

omit [Fintype B] in
theorem cpApply_eq_sum_slices (V : Matrix (B × E) A ℂ) (X : Matrix A A ℂ) :
    cpApply V X = ∑ e : E, slice V e * X * (slice V e)ᴴ := by
  ext b c
  simp only [cpApply, ptraceR, Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, slice]

theorem cpApply_psd (V : Matrix (B × E) A ℂ) {X : Matrix A A ℂ}
    (hX : X.PosSemidef) : (cpApply V X).PosSemidef := by
  rw [cpApply_eq_sum_slices]
  exact Matrix.posSemidef_sum Finset.univ fun e _ => hX.mul_mul_conjTranspose_same (slice V e)

omit [Fintype B] in
theorem cpApply_sum {I : Type*} [Fintype I] (V : Matrix (B × E) A ℂ)
    (X : I → Matrix A A ℂ) : cpApply V (∑ i, X i) = ∑ i, cpApply V (X i) := by
  simp only [cpApply_eq_sum_slices, Matrix.mul_sum, Matrix.sum_mul]
  exact Finset.sum_comm

def filter (F : Matrix B B ℂ) (V : Matrix (B × E) A ℂ) : Matrix (B × E) A ℂ :=
  fun p a => (F * slice V p.2) p.1 a

omit [Fintype A] [Fintype E] in
@[simp] theorem slice_filter (F : Matrix B B ℂ) (V : Matrix (B × E) A ℂ) (e : E) :
    slice (filter F V) e = F * slice V e := rfl

theorem cpApply_filter (F : Matrix B B ℂ) (V : Matrix (B × E) A ℂ)
    (X : Matrix A A ℂ) : cpApply (filter F V) X = F * cpApply V X * Fᴴ := by
  simp only [cpApply_eq_sum_slices, slice_filter, Matrix.conjTranspose_mul,
    Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_assoc]

omit [Fintype A] [Fintype B] [Fintype E] [Fintype A'] [Fintype B'] [Fintype E'] in
@[simp] theorem slice_cpTensor (V : Matrix (B × E) A ℂ) (W : Matrix (B' × E') A' ℂ)
    (e : E × E') : slice (cpTensor V W) e = slice V e.1 ⊗ₖ slice W e.2 := rfl

omit [Fintype A] [Fintype E] [Fintype A'] [Fintype E'] in
theorem cpTensor_filter (F : Matrix B B ℂ) (G : Matrix B' B' ℂ)
    (V : Matrix (B × E) A ℂ) (W : Matrix (B' × E') A' ℂ) :
    cpTensor (filter F V) (filter G W) = filter (F ⊗ₖ G) (cpTensor V W) := by
  ext ⟨b, e⟩ a
  change slice (cpTensor (filter F V) (filter G W)) e b a =
    slice (filter (F ⊗ₖ G) (cpTensor V W)) e b a
  rw [slice_cpTensor, slice_filter, slice_filter, slice_filter, slice_cpTensor, mul_kronecker_mul]

def choiMatrix (V : Matrix (B × E) A ℂ) : Matrix (A × B) (A × B) ℂ :=
  fun p q => ∑ e : E, V (p.2, e) p.1 * star (V (q.2, e) q.1)

omit [Fintype B] in
theorem choiAction_choiMatrix (V : Matrix (B × E) A ℂ) (X : Matrix A A ℂ) :
    choiAction (choiMatrix V) X = cpApply V X := by
  ext b c
  simp only [choiAction, choiMatrix, cpApply, ptraceR, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Finset.mul_sum, Finset.sum_mul]
  calc
    _ = ∑ e : E, ∑ i : A, ∑ j : A, X i j * (V (b, e) i * star (V (c, e) j)) := by
      simp_rw [Finset.sum_comm (s := Finset.univ (α := A)) (t := Finset.univ (α := E))]
    _ = _ := by
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
      ring

omit [Fintype A] [Fintype B] [Fintype A'] [Fintype B'] in
theorem choiMatrix_cpTensor (V : Matrix (B × E) A ℂ) (W : Matrix (B' × E') A' ℂ) :
    choiMatrix (cpTensor V W) = fun u v =>
      (choiMatrix V) (u.1.1,u.2.1) (v.1.1,v.2.1) *
      (choiMatrix W) (u.1.2,u.2.2) (v.1.2,v.2.2) := by
  ext u v
  simp only [choiMatrix, cpTensor, Fintype.sum_prod_type, star_mul',
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ (α := E')) (t := Finset.univ (α := E))]
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun f _ => ?_
  ring

variable [DecidableEq A] [DecidableEq B]
theorem exists_stinespring {J : Matrix (A × B) (A × B) ℂ}
    (hJ : J.PosSemidef) (q : E ≃ A × B) :
    ∃ V : Matrix (B × E) A ℂ, choiMatrix V = J := by
  obtain ⟨S, hS⟩ := CStarAlgebra.nonneg_iff_eq_mul_star_self.mp hJ.nonneg
  refine ⟨fun p i => S (i,p.1) (q p.2), ?_⟩
  ext u v
  rw [hS, Matrix.star_eq_conjTranspose, Matrix.mul_apply]
  simp only [choiMatrix, Matrix.conjTranspose_apply, ← Equiv.sum_comp q]

end C8DD
