/-
Copyright (c) 2026 John M. Davis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John M. Davis
-/
import Controllability.RankCondition

/-!
# The controllable and the observable part (Theorems 2.9 and 3.7)

If the controllability matrix has rank `q`, then a change of the state variable brings `(A, B)` to
the form `([Â₁₁, Â₁₂; 0, Â₂₂], [B̂₁₁; 0])` with `(Â₁₁, B̂₁₁)` controllable of size `q`. This is pure
linear algebra, over any field.

The new coordinates are indexed by `Fin q ⊕ Fin r` with `q + r = n`, and invertibility of `P` is
expressed by a two-sided inverse `P'`. The paper assumes `0 < q < n`, which is not needed.
-/

open Matrix Module

namespace Controllability

variable {K : Type*} [Field K]
variable {n m p : Type*} [Fintype n] [DecidableEq n] [Fintype m] [Fintype p]

/-- The reachable subspace, spanned by the columns of the controllability matrix. -/
def reachable (A : Matrix n n K) (B : Matrix n m K) : Submodule K (n → K) :=
  LinearMap.range (ctrlMatrix A B).mulVecLin

theorem finrank_reachable (A : Matrix n n K) (B : Matrix n m K) :
    finrank K (reachable A B) = (ctrlMatrix A B).rank := rfl

/-- A vector orthogonal to the reachable subspace is orthogonal to all `A^k B`. -/
theorem orthogonal_reachable_iff {A : Matrix n n K} {B : Matrix n m K} {x : n → K} :
    (∀ w ∈ reachable A B, x ⬝ᵥ w = 0) ↔ ∀ k, x ᵥ* (A ^ k * B) = 0 := by
  classical
  have h : (∀ w ∈ reachable A B, x ⬝ᵥ w = 0) ↔ x ᵥ* ctrlMatrix A B = 0 := by
    constructor
    · intro h
      ext j
      have := h _ ⟨Pi.single j 1, rfl⟩
      rwa [Matrix.mulVecLin_apply, Matrix.dotProduct_mulVec, dotProduct_single_one] at this
    · rintro h _ ⟨v, rfl⟩
      rw [Matrix.mulVecLin_apply, Matrix.dotProduct_mulVec, h, zero_dotProduct]
  rw [h, vecMul_ctrlBlocks_eq_zero_iff]
  exact ⟨vecMul_pow_mul_eq_zero, fun h k _ ↦ h k⟩

/-- A subspace of `Kⁿ` contains `w` if every vector orthogonal to it is orthogonal to `w`. -/
theorem mem_of_orthogonal {S : Submodule K (n → K)} {w : n → K}
    (h : ∀ x : n → K, (∀ v ∈ S, x ⬝ᵥ v = 0) → x ⬝ᵥ w = 0) : w ∈ S := by
  by_contra hw
  obtain ⟨f, hf, hS⟩ := S.exists_le_ker_of_notMem hw
  have key : ∀ v, (fun i ↦ f (Pi.single i 1)) ⬝ᵥ v = f v := by
    intro v
    conv_rhs => rw [pi_eq_sum_univ' v]
    simp [dotProduct, mul_comm]
  exact hf (by rw [← key]; exact h _ fun v hv ↦ by rw [key]; exact hS hv)

theorem pow_mul_mulVec_mem_reachable (A : Matrix n n K) (B : Matrix n m K) (k : ℕ) (v : m → K) :
    (A ^ k * B) *ᵥ v ∈ reachable A B :=
  mem_of_orthogonal fun x hx ↦ by
    rw [Matrix.dotProduct_mulVec, orthogonal_reachable_iff.1 hx k, zero_dotProduct]

theorem mulVec_mem_reachable {A : Matrix n n K} {B : Matrix n m K} {w : n → K}
    (hw : w ∈ reachable A B) : A *ᵥ w ∈ reachable A B :=
  mem_of_orthogonal fun x hx ↦ by
    rw [Matrix.dotProduct_mulVec]
    refine orthogonal_reachable_iff.2 (fun k ↦ ?_) w hw
    rw [Matrix.vecMul_vecMul, ← Matrix.mul_assoc, ← pow_succ']
    exact orthogonal_reachable_iff.1 hx (k + 1)

/-- In block form, `P⁻¹ A^k B = [Â₁₁^k B̂₁₁; 0]`. -/
theorem conj_pow_mul {q r : Type*} [Fintype q] [Fintype r] [DecidableEq q] [DecidableEq r]
    {A : Matrix n n K} {B : Matrix n m K} {P : Matrix n (q ⊕ r) K} {P' : Matrix (q ⊕ r) n K}
    {A₁₁ : Matrix q q K} {A₁₂ : Matrix q r K} {A₂₂ : Matrix r r K} {B₁₁ : Matrix q m K}
    (h1 : P * P' = 1) (hA : P' * A * P = Matrix.fromBlocks A₁₁ A₁₂ 0 A₂₂)
    (hB : P' * B = Matrix.fromRows B₁₁ 0) (k : ℕ) :
    P' * (A ^ k * B) = Matrix.fromRows (A₁₁ ^ k * B₁₁) 0 := by
  induction k with
  | zero => simpa using hB
  | succ k ih =>
    have : P' * (A ^ (k + 1) * B) = P' * A * P * (P' * (A ^ k * B)) := by
      rw [pow_succ']
      calc P' * (A * A ^ k * B) = P' * A * (P * P') * (A ^ k * B) := by
            rw [h1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = _ := by simp only [Matrix.mul_assoc]
    rw [this, ih, hA, Matrix.fromBlocks_mul_fromRows]
    simp [pow_succ', Matrix.mul_assoc]

/-- **Theorem 2.9.** If the controllability matrix has rank `q`, there is an invertible `P` with
`P⁻¹AP = [Â₁₁, Â₁₂; 0, Â₂₂]`, `P⁻¹B = [B̂₁₁; 0]`, and `[B̂₁₁, Â₁₁B̂₁₁, …, Â₁₁^{q-1}B̂₁₁]` has
rank `q`. -/
theorem theorem_2_9 (A : Matrix n n K) (B : Matrix n m K) {q : ℕ}
    (hq : (ctrlMatrix A B).rank = q) :
    ∃ (r : ℕ) (P : Matrix n (Fin q ⊕ Fin r) K) (P' : Matrix (Fin q ⊕ Fin r) n K)
      (A₁₁ : Matrix (Fin q) (Fin q) K) (A₁₂ : Matrix (Fin q) (Fin r) K)
      (A₂₂ : Matrix (Fin r) (Fin r) K) (B₁₁ : Matrix (Fin q) m K),
      q + r = Fintype.card n ∧ P * P' = 1 ∧ P' * P = 1 ∧
      P' * A * P = Matrix.fromBlocks A₁₁ A₁₂ 0 A₂₂ ∧ P' * B = Matrix.fromRows B₁₁ 0 ∧
      (ctrlBlocks q A₁₁ B₁₁).rank = q := by
  classical
  set R := reachable A B with hR
  obtain ⟨W, hW⟩ := R.exists_isCompl
  have hRq : finrank K R = q := hq
  let bR : Basis (Fin q) K R := finBasisOfFinrankEq K R hRq
  let bW : Basis (Fin (finrank K W)) K W := finBasis K W
  let b : Basis (Fin q ⊕ Fin (finrank K W)) K (n → K) :=
    (bR.prod bW).map (Submodule.prodEquivOfIsCompl R W hW)
  have hbl : ∀ i, b (Sum.inl i) ∈ R := fun i ↦ by simp [b]
  have hzero : ∀ w ∈ R, ∀ i, b.repr w (Sum.inr i) = 0 := by
    intro w hw i
    have : (Submodule.prodEquivOfIsCompl R W hW).symm w = (⟨w, hw⟩, 0) := by
      rw [LinearEquiv.symm_apply_eq]; simp
    simp [b, this]
  let P : Matrix n (Fin q ⊕ Fin (finrank K W)) K := Matrix.of fun i j ↦ b j i
  let P' : Matrix (Fin q ⊕ Fin (finrank K W)) n K := Matrix.of fun i j ↦ b.repr (Pi.single j 1) i
  have hP' : ∀ v, P' *ᵥ v = b.repr v := by
    intro v
    ext i
    conv_rhs => rw [pi_eq_sum_univ' v]
    simp [P', Matrix.mulVec, dotProduct, mul_comm]
  have hP : ∀ v, P *ᵥ v = ∑ j, v j • b j := by
    intro v
    ext i
    simp [P, Matrix.mulVec, dotProduct, mul_comm]
  have h1 : P * P' = 1 := by
    refine Matrix.ext_of_mulVec_single fun j ↦ ?_
    rw [← Matrix.mulVec_mulVec, hP', hP, b.sum_repr, Matrix.one_mulVec]
  have h2 : P' * P = 1 := by
    refine Matrix.ext_of_mulVec_single fun j ↦ ?_
    rw [← Matrix.mulVec_mulVec, hP', hP, Matrix.one_mulVec]
    ext i
    simp [Pi.single_apply, Finsupp.single_apply, eq_comm]
  have hcard : q + finrank K W = Fintype.card n := by
    have := finrank_eq_card_basis b
    simpa using this.symm
  have hA : ∀ i j, (P' * A * P) (Sum.inr i) (Sum.inl j) = 0 := by
    intro i j
    have : (P' * A * P) *ᵥ Pi.single (Sum.inl j) 1 = b.repr (A *ᵥ b (Sum.inl j)) := by
      rw [← Matrix.mulVec_mulVec, hP, ← Matrix.mulVec_mulVec, hP']
      simp [Pi.single_apply]
    have h := congrFun this (Sum.inr i)
    rw [hzero _ (mulVec_mem_reachable (hbl j))] at h
    simpa using h
  have hB : ∀ i j, (P' * B) (Sum.inr i) j = 0 := by
    intro i j
    have : (P' * B) *ᵥ Pi.single j 1 = b.repr (B *ᵥ Pi.single j 1) := by
      rw [← Matrix.mulVec_mulVec, hP']
    have h := congrFun this (Sum.inr i)
    rw [hzero _ (by simpa using pow_mul_mulVec_mem_reachable A B 0 (Pi.single j 1))] at h
    simpa using h
  set F := P' * A * P
  set G := P' * B
  have hF : F = Matrix.fromBlocks F.toBlocks₁₁ F.toBlocks₁₂ 0 F.toBlocks₂₂ := by
    conv_lhs => rw [← Matrix.fromBlocks_toBlocks F]
    congr 1
    ext i j; exact hA i j
  have hG : G = Matrix.fromRows G.toRows₁ 0 := by
    conv_lhs => rw [← Matrix.fromRows_toRows G]
    congr 1
    ext i j; exact hB i j
  refine ⟨finrank K W, P, P', F.toBlocks₁₁, F.toBlocks₁₂, F.toBlocks₂₂, G.toRows₁, hcard, h1, h2,
    hF, hG, ?_⟩
  have hpow := conj_pow_mul (A := A) (B := B) h1 hF hG
  have hrk : (ctrlMatrix F.toBlocks₁₁ G.toRows₁).rank = Fintype.card (Fin q) := by
    rw [rank_ctrlMatrix_iff]
    intro x hx
    set y : n → K := Sum.elim x 0 ᵥ* P' with hy
    have hyR : ∀ w ∈ R, y ⬝ᵥ w = 0 := orthogonal_reachable_iff.2 fun k ↦ by
      rw [hy, Matrix.vecMul_vecMul, hpow, Matrix.vecMul_fromRows]
      simp [hx k]
    ext i
    have h := hyR _ (hbl i)
    rw [hy, ← Matrix.dotProduct_mulVec, hP'] at h
    simpa [dotProduct, Finsupp.single_apply] using h
  unfold ctrlMatrix at hrk
  rwa [Fintype.card_fin] at hrk

/-- **Theorem 3.7.** If the observability matrix has rank `l`, there is an invertible `Q` with
`Q⁻¹AQ = [Â₁₁, 0; Â₂₁, Â₂₂]`, `CQ = [Ĉ₁₁, 0]`, and the observability matrix of `(Ĉ₁₁, Â₁₁)` has
rank `l`. -/
theorem theorem_3_7 (C : Matrix p n K) (A : Matrix n n K) {l : ℕ}
    (hl : (obsMatrix C A).rank = l) :
    ∃ (r : ℕ) (Q : Matrix n (Fin l ⊕ Fin r) K) (Q' : Matrix (Fin l ⊕ Fin r) n K)
      (A₁₁ : Matrix (Fin l) (Fin l) K) (A₂₁ : Matrix (Fin r) (Fin l) K)
      (A₂₂ : Matrix (Fin r) (Fin r) K) (C₁₁ : Matrix p (Fin l) K),
      l + r = Fintype.card n ∧ Q * Q' = 1 ∧ Q' * Q = 1 ∧
      Q' * A * Q = Matrix.fromBlocks A₁₁ 0 A₂₁ A₂₂ ∧ C * Q = Matrix.fromCols C₁₁ 0 ∧
      (obsBlocks l C₁₁ A₁₁).rank = l := by
  obtain ⟨r, P, P', A₁₁, A₁₂, A₂₂, B₁₁, h0, h1, h2, h3, h4, h5⟩ :=
    theorem_2_9 Aᵀ Cᵀ (q := l) (by rw [← rank_obsMatrix_eq, hl])
  refine ⟨r, P'ᵀ, Pᵀ, A₁₁ᵀ, A₁₂ᵀ, A₂₂ᵀ, B₁₁ᵀ, h0, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← Matrix.transpose_mul, h1, Matrix.transpose_one]
  · rw [← Matrix.transpose_mul, h2, Matrix.transpose_one]
  · have := congrArg Matrix.transpose h3
    simpa [Matrix.transpose_mul, Matrix.mul_assoc, Matrix.fromBlocks_transpose] using this
  · have := congrArg Matrix.transpose h4
    simpa [Matrix.transpose_mul, Matrix.transpose_fromRows] using this
  · rw [obsBlocks_eq_transpose, Matrix.rank_transpose]
    simpa using h5

end Controllability
