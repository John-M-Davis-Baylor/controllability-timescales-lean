/-
Copyright (c) 2026 John M. Davis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John M. Davis
-/
import Mathlib

/-!
# Controllability and observability matrices: linear algebra

Everything here is about constant matrices over a field; no time scale is involved.

## Main definitions

* `Controllability.ctrlMatrix A B = [B, AB, …, A^{n-1}B]`.
* `Controllability.obsMatrix C A`, with block rows `C, CA, …, CA^{n-1}`.

## Main statements

* `Controllability.rank_ctrlMatrix_iff`, `Controllability.rank_obsMatrix_iff`: full rank in terms of
  annihilated vectors, for all powers of `A`.
* `Controllability.eigenvector_test`, `Controllability.pencil_test`: the algebra of Theorems 2.10,
  2.11, 3.8 and 3.9.


-/

open Matrix Module

namespace Controllability

variable {K : Type*} [Field K]
variable {n m p : Type*} [Fintype n] [DecidableEq n] [Fintype m] [Fintype p]

/-- The controllability matrix with `N` blocks, `[B, AB, …, A^{N-1}B]`. -/
def ctrlBlocks (N : ℕ) (A : Matrix n n K) (B : Matrix n m K) : Matrix n (Fin N × m) K :=
  Matrix.of fun i kj ↦ (A ^ (kj.1 : ℕ) * B) i kj.2

/-- The controllability matrix `[B, AB, …, A^{n-1}B]`. -/
abbrev ctrlMatrix (A : Matrix n n K) (B : Matrix n m K) : Matrix n (Fin (Fintype.card n) × m) K :=
  ctrlBlocks (Fintype.card n) A B

/-- The observability matrix with block rows `C, CA, …, CA^{N-1}`. -/
def obsBlocks (N : ℕ) (C : Matrix p n K) (A : Matrix n n K) : Matrix (Fin N × p) n K :=
  Matrix.of fun ki j ↦ (C * A ^ (ki.1 : ℕ)) ki.2 j

/-- The observability matrix with block rows `C, CA, …, CA^{n-1}`. -/
abbrev obsMatrix (C : Matrix p n K) (A : Matrix n n K) : Matrix (Fin (Fintype.card n) × p) n K :=
  obsBlocks (Fintype.card n) C A

theorem obsBlocks_eq_transpose (N : ℕ) (C : Matrix p n K) (A : Matrix n n K) :
    obsBlocks N C A = (ctrlBlocks N Aᵀ Cᵀ)ᵀ := by
  ext ⟨k, i⟩ j
  simp only [obsBlocks, ctrlBlocks, Matrix.of_apply, Matrix.transpose_apply]
  rw [← Matrix.transpose_pow, ← Matrix.transpose_mul, Matrix.transpose_apply]

/-- A matrix has full row rank iff no nonzero vector annihilates it from the left. -/
theorem rank_eq_card_iff {ι : Type*} [Fintype ι] (M : Matrix n ι K) :
    M.rank = Fintype.card n ↔ ∀ x, x ᵥ* M = 0 → x = 0 := by
  rw [← Matrix.rank_transpose, Matrix.rank]
  have h := LinearMap.finrank_range_add_finrank_ker (Mᵀ.mulVecLin)
  rw [Module.finrank_pi] at h
  have h2 : (∀ x, x ᵥ* M = 0 → x = 0) ↔ LinearMap.ker (Mᵀ.mulVecLin) = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    simp
  rw [h2, ← Submodule.finrank_eq_zero (R := K)]
  omega

theorem vecMul_ctrlBlocks_eq_zero_iff {N : ℕ} {A : Matrix n n K} {B : Matrix n m K} {x : n → K} :
    x ᵥ* ctrlBlocks N A B = 0 ↔ ∀ k < N, x ᵥ* (A ^ k * B) = 0 := by
  constructor
  · intro h k hk
    ext j
    exact congrFun h (⟨k, hk⟩, j)
  · intro h
    ext ⟨k, j⟩
    exact congrFun (h k k.2) j

/-- **Cayley–Hamilton.** If `x A^k B = 0` for `k < n`, then for all `k`. -/
theorem vecMul_pow_mul_eq_zero {A : Matrix n n K} {B : Matrix n m K} {x : n → K}
    (h : ∀ k < Fintype.card n, x ᵥ* (A ^ k * B) = 0) (k : ℕ) : x ᵥ* (A ^ k * B) = 0 := by
  have hr : A ^ k = Polynomial.aeval A ((Polynomial.X ^ k) %ₘ A.charpoly) :=
    Matrix.pow_eq_aeval_mod_charpoly A k
  have hdeg : ((Polynomial.X ^ k : Polynomial K) %ₘ A.charpoly).degree < (Fintype.card n : ℕ) := by
    rw [← Matrix.charpoly_degree_eq_dim A]
    exact Polynomial.degree_modByMonic_lt _ (Matrix.charpoly_monic A)
  rcases eq_or_ne ((Polynomial.X ^ k : Polynomial K) %ₘ A.charpoly) 0 with h0 | h0
  · rw [hr, h0, map_zero, Matrix.zero_mul, Matrix.vecMul_zero]
  rw [hr, Polynomial.aeval_eq_sum_range' ((Polynomial.natDegree_lt_iff_degree_lt h0).2 hdeg),
    Matrix.sum_mul, Matrix.vecMul_sum]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  rw [Matrix.smul_mul, Matrix.vecMul_smul, h i (Finset.mem_range.1 hi), smul_zero]

/-- The controllability matrix has rank `n` iff no nonzero `x` satisfies `x A^k B = 0` for all
`k`. -/
theorem rank_ctrlMatrix_iff {A : Matrix n n K} {B : Matrix n m K} :
    (ctrlMatrix A B).rank = Fintype.card n ↔ ∀ x, (∀ k, x ᵥ* (A ^ k * B) = 0) → x = 0 := by
  rw [rank_eq_card_iff]
  refine forall_congr' fun x ↦ ?_
  rw [vecMul_ctrlBlocks_eq_zero_iff]
  exact ⟨fun h h2 ↦ h fun k _ ↦ h2 k, fun h h2 ↦ h (vecMul_pow_mul_eq_zero h2)⟩

theorem rank_obsMatrix_eq (C : Matrix p n K) (A : Matrix n n K) :
    (obsMatrix C A).rank = (ctrlMatrix Aᵀ Cᵀ).rank := by
  rw [obsMatrix, obsBlocks_eq_transpose, Matrix.rank_transpose]

/-- The observability matrix has rank `n` iff no nonzero `x` satisfies `C A^k x = 0` for all `k`. -/
theorem rank_obsMatrix_iff {C : Matrix p n K} {A : Matrix n n K} :
    (obsMatrix C A).rank = Fintype.card n ↔ ∀ x, (∀ k, (C * A ^ k) *ᵥ x = 0) → x = 0 := by
  rw [rank_obsMatrix_eq, rank_ctrlMatrix_iff]
  refine forall_congr' fun x ↦ imp_congr_left (forall_congr' fun k ↦ ?_)
  rw [← Matrix.transpose_pow, ← Matrix.transpose_mul, Matrix.vecMul_transpose]

/-! ### Eigenvector tests -/

/-- Over an algebraically closed field, `[B, AB, …]` has rank `n` iff no left eigenvector of `A`
annihilates `B`. -/
theorem eigenvector_test [IsAlgClosed K] {A : Matrix n n K} {B : Matrix n m K} :
    (ctrlMatrix A B).rank = Fintype.card n ↔
      ∀ (l : K) (x : n → K), x ᵥ* A = l • x → x ᵥ* B = 0 → x = 0 := by
  rw [rank_ctrlMatrix_iff]
  constructor
  · intro h l x h1 h2
    refine h x fun k ↦ ?_
    have : x ᵥ* A ^ k = l ^ k • x := by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ, ← Matrix.vecMul_vecMul, ih, Matrix.smul_vecMul, h1, smul_smul,
          pow_succ]
    rw [← Matrix.vecMul_vecMul, this, Matrix.smul_vecMul, h2, smul_zero]
  · intro h
    let V : Submodule K (n → K) :=
      { carrier := {x | ∀ k, x ᵥ* (A ^ k * B) = 0}
        add_mem' := fun {x y} hx hy k ↦ by
          rw [Matrix.add_vecMul, hx k, hy k, add_zero]
        zero_mem' := fun k ↦ Matrix.zero_vecMul _
        smul_mem' := fun c x hx k ↦ by rw [Matrix.smul_vecMul, hx k, smul_zero] }
    have hV : ∀ x ∈ V, A.vecMulLinear x ∈ V := fun x hx k ↦ by
      have := hx (k + 1)
      rwa [pow_succ', Matrix.mul_assoc, ← Matrix.vecMul_vecMul] at this
    by_contra hne
    push Not at hne
    obtain ⟨x, hx, hx0⟩ := hne
    have : Nontrivial V := ⟨⟨⟨x, hx⟩, 0, fun h ↦ hx0 (congrArg Subtype.val h)⟩⟩
    obtain ⟨l, hl⟩ := Module.End.exists_eigenvalue ((A.vecMulLinear).restrict hV)
    obtain ⟨v, hv⟩ := hl.exists_hasEigenvector
    have h1 := congrArg Subtype.val hv.apply_eq_smul
    exact hv.2 (Subtype.ext (h l v h1 (by simpa using v.2 0)))

/-- The pencil `[zI - A, B]`. -/
def ctrlPencil (A : Matrix n n K) (B : Matrix n m K) (z : K) : Matrix n (n ⊕ m) K :=
  Matrix.fromCols (z • (1 : Matrix n n K) - A) B

/-- The pencil with block rows `C` and `zI - A`. -/
def obsPencil (C : Matrix p n K) (A : Matrix n n K) (z : K) : Matrix (p ⊕ n) n K :=
  Matrix.fromRows C (z • (1 : Matrix n n K) - A)

theorem rank_ctrlPencil_iff {A : Matrix n n K} {B : Matrix n m K} {z : K} :
    (ctrlPencil A B z).rank = Fintype.card n ↔ ∀ x, x ᵥ* A = z • x → x ᵥ* B = 0 → x = 0 := by
  rw [rank_eq_card_iff]
  refine forall_congr' fun x ↦ ?_
  rw [← and_imp]
  refine imp_congr_left ?_
  have h1 : x ᵥ* ctrlPencil A B z = Sum.elim (z • x - x ᵥ* A) (x ᵥ* B) := by
    rw [ctrlPencil, Matrix.vecMul_fromCols, Matrix.vecMul_sub, Matrix.vecMul_smul,
      Matrix.vecMul_one]
  rw [h1]
  constructor
  · intro h
    have h2 : z • x - x ᵥ* A = 0 := funext fun i ↦ congrFun h (Sum.inl i)
    exact ⟨(sub_eq_zero.1 h2).symm, funext fun i ↦ congrFun h (Sum.inr i)⟩
  · rintro ⟨h2, h3⟩
    ext (i | i) <;> simp [h2, h3]

/-- `[B, AB, …]` has rank `n` iff `[zI - A, B]` has rank `n` for every `z`. -/
theorem pencil_test [IsAlgClosed K] {A : Matrix n n K} {B : Matrix n m K} :
    (ctrlMatrix A B).rank = Fintype.card n ↔ ∀ z, (ctrlPencil A B z).rank = Fintype.card n := by
  rw [eigenvector_test]
  exact forall_congr' fun z ↦ rank_ctrlPencil_iff.symm

theorem obsPencil_eq_transpose (C : Matrix p n K) (A : Matrix n n K) (z : K) :
    (obsPencil C A z).rank = (ctrlPencil Aᵀ Cᵀ z).rank := by
  rw [← Matrix.rank_transpose]
  have : (obsPencil C A z)ᵀ = (ctrlPencil Aᵀ Cᵀ z).submatrix id (Equiv.sumComm p n) := by
    ext i (j | j) <;> simp [obsPencil, ctrlPencil, Matrix.one_apply, eq_comm]
  rw [this]
  exact Matrix.rank_submatrix _ (Equiv.refl n) (Equiv.sumComm p n)

/-- Dual eigenvector test. -/
theorem eigenvector_test_obs [IsAlgClosed K] {C : Matrix p n K} {A : Matrix n n K} :
    (obsMatrix C A).rank = Fintype.card n ↔
      ∀ (l : K) (x : n → K), A *ᵥ x = l • x → C *ᵥ x = 0 → x = 0 := by
  rw [rank_obsMatrix_eq, eigenvector_test]
  simp only [Matrix.vecMul_transpose]

/-- Dual pencil test. -/
theorem pencil_test_obs [IsAlgClosed K] {C : Matrix p n K} {A : Matrix n n K} :
    (obsMatrix C A).rank = Fintype.card n ↔ ∀ z, (obsPencil C A z).rank = Fintype.card n := by
  rw [rank_obsMatrix_eq, pencil_test]
  simp only [obsPencil_eq_transpose]

/-! ### Real matrices and complex vectors -/

section Real

/-- The rank condition for real matrices is not affected by allowing complex vectors. -/
theorem rank_ctrlMatrix_complex {A : Matrix n n ℝ} {B : Matrix n m ℝ} :
    (ctrlMatrix (A.map Complex.ofRealHom) (B.map Complex.ofRealHom)).rank = Fintype.card n ↔
      (ctrlMatrix A B).rank = Fintype.card n := by
  rw [rank_ctrlMatrix_iff, rank_ctrlMatrix_iff]
  have hmap : ∀ k, (A.map Complex.ofRealHom) ^ k * B.map Complex.ofRealHom =
      (A ^ k * B).map Complex.ofRealHom := fun k ↦ by
    rw [Matrix.map_mul, ← Matrix.map_pow]
  simp only [hmap]
  have hre : ∀ (x : n → ℂ) (M : Matrix n m ℝ) (j : m), (x ᵥ* M.map Complex.ofRealHom) j =
      ((((fun i ↦ (x i).re) ᵥ* M) j : ℝ) : ℂ) + (((fun i ↦ (x i).im) ᵥ* M) j : ℝ) * Complex.I := by
    intro x M j
    simp only [Matrix.vecMul, dotProduct, Matrix.map_apply, Complex.ofRealHom_eq_coe,
      Complex.ofReal_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    conv_lhs => rw [← Complex.re_add_im (x i)]
    push_cast; ring
  constructor
  · intro h x hx
    have := h (fun i ↦ (x i : ℂ)) fun k ↦ by
      ext j
      rw [hre]
      simp [hx k, show (fun _ : n ↦ (0 : ℝ)) = 0 from rfl]
    ext i
    simpa using congrFun this i
  · intro h x hx
    have key : ∀ k j, ((fun i ↦ (x i).re) ᵥ* (A ^ k * B)) j = 0 ∧
        ((fun i ↦ (x i).im) ᵥ* (A ^ k * B)) j = 0 := by
      intro k j
      have h1 := congrFun (hx k) j
      rw [hre] at h1
      exact ⟨by simpa using congrArg Complex.re h1, by simpa using congrArg Complex.im h1⟩
    have h1 := h _ fun k ↦ funext fun j ↦ (key k j).1
    have h2 := h _ fun k ↦ funext fun j ↦ (key k j).2
    ext i
    exact Complex.ext (congrFun h1 i) (congrFun h2 i)

theorem rank_obsMatrix_complex {C : Matrix p n ℝ} {A : Matrix n n ℝ} :
    (obsMatrix (C.map Complex.ofRealHom) (A.map Complex.ofRealHom)).rank = Fintype.card n ↔
      (obsMatrix C A).rank = Fintype.card n := by
  rw [rank_obsMatrix_eq, rank_obsMatrix_eq, ← rank_ctrlMatrix_complex]
  rfl

end Real

end Controllability
