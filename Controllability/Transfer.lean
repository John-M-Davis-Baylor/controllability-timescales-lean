/-
Copyright (c) 2026 John M. Davis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John M. Davis
-/
import Mathlib

/-!
# Transfer functions of time invariant systems

A transfer function is a matrix of rational functions, `Matrix p m (RatFunc K)`.

## Main definitions

* `Controllability.transfer C A B = C (zI - A)⁻¹ B`.
* `Controllability.StrictlyProper`: the degree of the numerator is less than that of the
  denominator.

## Main statements

* `Controllability.strictlyProper_transfer`: the entries of `C (zI - A)⁻¹ B` are strictly proper.
* `Controllability.transfer_eq_iff`: two systems have the same transfer function iff
  `C A^k B = C' A'^k B'` for all `k`.
* `Controllability.denom_dvd_charpoly`: every pole is an eigenvalue of `A`.
-/

open Matrix Module Polynomial

namespace Controllability

section Field

variable {K : Type*} [Field K]
variable {n m p : Type*} [Fintype n] [DecidableEq n] [Fintype m] [Fintype p]

/-- A rational function is strictly proper if the degree of its numerator is less than the degree of
its denominator. -/
def StrictlyProper (g : RatFunc K) : Prop := g.num.degree < g.denom.degree

/-- The matrix `zI - A` over the field of rational functions. -/
noncomputable def pencil (A : Matrix n n K) : Matrix n n (RatFunc K) :=
  (RatFunc.X : RatFunc K) • (1 : Matrix n n (RatFunc K)) - A.map RatFunc.C

/-- The transfer function `C (zI - A)⁻¹ B`. -/
noncomputable def transfer (C : Matrix p n K) (A : Matrix n n K) (B : Matrix n m K) :
    Matrix p m (RatFunc K) :=
  C.map RatFunc.C * (pencil A)⁻¹ * B.map RatFunc.C

/-! ### The valuation at infinity -/

open scoped Classical in
/-- The valuation of a rational function given by the degree. -/
noncomputable def vInf (K : Type*) [Field K] :
    Valuation (RatFunc K) (WithZero (Multiplicative ℤ)) := RatFunc.inftyValuation K

theorem vInf_of_ne_zero {g : RatFunc K} (hg : g ≠ 0) : vInf K g = WithZero.exp g.intDegree := by
  classical
  exact RatFunc.inftyValuation_of_ne_zero K hg

theorem vInf_C {k : K} (hk : k ≠ 0) : vInf K (RatFunc.C k) = 1 := by
  rw [vInf_of_ne_zero (by simpa using hk), RatFunc.intDegree_C, WithZero.exp_zero]

theorem vInf_X : vInf K RatFunc.X = WithZero.exp 1 := by
  rw [vInf_of_ne_zero RatFunc.X_ne_zero, RatFunc.intDegree_X]

theorem strictlyProper_iff {g : RatFunc K} : StrictlyProper g ↔ vInf K g < 1 := by
  rcases eq_or_ne g 0 with rfl | hg
  · simp [StrictlyProper]
  · rw [vInf_of_ne_zero hg, StrictlyProper, ← WithZero.exp_zero, WithZero.exp_lt_exp,
      RatFunc.intDegree, degree_eq_natDegree (RatFunc.num_ne_zero hg),
      degree_eq_natDegree (RatFunc.denom_ne_zero g), Nat.cast_lt]
    omega

theorem pencil_eq (A : Matrix n n K) :
    pencil A = (charmatrix A).map (algebraMap K[X] (RatFunc K)) := by
  ext i j
  by_cases h : i = j
  · subst h; simp [pencil, charmatrix_apply_eq, RatFunc.algebraMap_X, RatFunc.algebraMap_C]
  · simp [pencil, h, RatFunc.algebraMap_C]

theorem det_pencil (A : Matrix n n K) :
    (pencil A).det = algebraMap K[X] (RatFunc K) A.charpoly := by
  rw [pencil_eq, Matrix.charpoly, RingHom.map_det]; rfl

theorem isUnit_pencil (A : Matrix n n K) : IsUnit (pencil A) := by
  rw [Matrix.isUnit_iff_isUnit_det, det_pencil, isUnit_iff_ne_zero]
  exact RatFunc.algebraMap_ne_zero (Matrix.charpoly_monic A).ne_zero

theorem X_smul_inv (A : Matrix n n K) :
    (RatFunc.X : RatFunc K) • (pencil A)⁻¹ = 1 + A.map RatFunc.C * (pencil A)⁻¹ := by
  have h := Matrix.mul_nonsing_inv (pencil A)
    ((Matrix.isUnit_iff_isUnit_det _).1 (isUnit_pencil A))
  conv_lhs at h => rw [pencil]
  rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, sub_eq_iff_eq_add] at h
  exact h

omit [DecidableEq n] in
theorem vInf_const_mul_lt {l : Type*} {M : Matrix p n K} {N : Matrix n l (RatFunc K)}
    {b : WithZero (Multiplicative ℤ)} (hb : b ≠ 0) (h : ∀ i j, vInf K (N i j) < b) (i : p)
    (j : l) : vInf K ((M.map RatFunc.C * N) i j) < b := by
  rw [Matrix.mul_apply]
  refine Valuation.map_sum_lt _ hb fun k _ ↦ ?_
  rw [map_mul]
  rcases eq_or_ne (M i k) 0 with h0 | h0
  · simp [h0, zero_lt_iff.2 hb]
  · simpa [vInf_C h0] using h k j

omit [DecidableEq n] in
theorem vInf_mul_const_lt {l : Type*} {M : Matrix n p K} {N : Matrix l n (RatFunc K)}
    {b : WithZero (Multiplicative ℤ)} (hb : b ≠ 0) (h : ∀ i j, vInf K (N i j) < b) (i : l)
    (j : p) : vInf K ((N * M.map RatFunc.C) i j) < b := by
  rw [Matrix.mul_apply]
  refine Valuation.map_sum_lt _ hb fun k _ ↦ ?_
  rw [map_mul]
  rcases eq_or_ne (M k j) 0 with h0 | h0
  · simp [h0, zero_lt_iff.2 hb]
  · simpa [vInf_C h0] using h i k

/-- The entries of `(zI - A)⁻¹` are strictly proper. -/
theorem vInf_inv_lt (A : Matrix n n K) (i j : n) : vInf K ((pencil A)⁻¹ i j) < 1 := by
  set R := (pencil A)⁻¹ with hR
  obtain ⟨⟨a, b⟩, -, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (n × n))
    (fun q ↦ vInf K (R q.1 q.2)) ⟨(i, j), Finset.mem_univ _⟩
  refine (hmax (i, j) (Finset.mem_univ _)).trans_lt ?_
  by_contra hge
  push Not at hge
  set M := vInf K (R a b)
  have hM0 : M ≠ 0 := (zero_lt_one.trans_le hge).ne'
  have h1M : M < WithZero.exp 1 * M := by
    have : (1 : WithZero (Multiplicative ℤ)) < WithZero.exp 1 := by
      rw [← WithZero.exp_zero, WithZero.exp_lt_exp]; exact zero_lt_one
    calc M = 1 * M := (one_mul M).symm
      _ < _ := (mul_lt_mul_iff_left₀ (zero_lt_iff.2 hM0)).2 this
  have h2 := congrFun (congrFun (X_smul_inv A) a) b
  have h3 : vInf K (RatFunc.X * R a b) = WithZero.exp 1 * M := by rw [map_mul, vInf_X]
  have h4 : vInf K ((1 : Matrix n n (RatFunc K)) a b + (A.map RatFunc.C * R) a b) <
      WithZero.exp 1 * M := by
    refine Valuation.map_add_lt _ ?_ (vInf_const_mul_lt (hM0.bot_lt.trans h1M).ne' (fun c d ↦
      (hmax (c, d) (Finset.mem_univ _)).trans_lt h1M) a b)
    by_cases h : a = b
    · subst h; simpa using hge.trans_lt h1M
    · simpa [h] using hM0.bot_lt.trans h1M
  rw [← h3] at h4
  exact h4.ne (by rw [← Matrix.add_apply, ← h2]; rfl)

theorem strictlyProper_transfer (C : Matrix p n K) (A : Matrix n n K) (B : Matrix n m K) (i : p)
    (j : m) : StrictlyProper (transfer C A B i j) :=
  strictlyProper_iff.2 (vInf_mul_const_lt one_ne_zero
    (fun i j ↦ vInf_const_mul_lt one_ne_zero (vInf_inv_lt A) i j) i j)

/-! ### Markov parameters -/

theorem X_smul_transfer (C : Matrix p n K) (A : Matrix n n K) (B : Matrix n m K) :
    (RatFunc.X : RatFunc K) • transfer C A B = (C * B).map RatFunc.C + transfer (C * A) A B := by
  rw [transfer, ← Matrix.smul_mul, ← Matrix.mul_smul, X_smul_inv, Matrix.mul_add, Matrix.mul_one,
    Matrix.add_mul, transfer, Matrix.map_mul, Matrix.map_mul]
  simp only [Matrix.mul_assoc]

theorem markov_step {k : Type*} [Fintype k] [DecidableEq k] {C : Matrix p n K}
    {A : Matrix n n K} {B : Matrix n m K} {C' : Matrix p k K} {A' : Matrix k k K}
    {B' : Matrix k m K} (h : transfer C A B = transfer C' A' B') :
    C * B = C' * B' ∧ transfer (C * A) A B = transfer (C' * A') A' B' := by
  have h1 := X_smul_transfer C A B
  rw [h, X_smul_transfer] at h1
  have h2 : C * B = C' * B' := by
    ext i j
    by_contra hne
    have h3 := congrFun (congrFun h1 i) j
    simp only [Matrix.add_apply, Matrix.map_apply] at h3
    have h4 : RatFunc.C ((C * B) i j - (C' * B') i j) =
        transfer (C' * A') A' B' i j - transfer (C * A) A B i j := by
      rw [map_sub, sub_eq_sub_iff_add_eq_add, ← h3]; ring
    have h5 := Valuation.map_sub_lt (vInf K)
      (strictlyProper_iff.1 (strictlyProper_transfer (C' * A') A' B' i j))
      (strictlyProper_iff.1 (strictlyProper_transfer (C * A) A B i j))
    rw [← h4, vInf_C (sub_ne_zero.2 hne)] at h5
    exact lt_irrefl _ h5
  exact ⟨h2, by rw [h2] at h1; exact (add_left_cancel h1).symm⟩

/-- Two systems have the same transfer function iff they have the same Markov parameters
`C A^k B`. -/
theorem transfer_eq_iff {k : Type*} [Fintype k] [DecidableEq k] {C : Matrix p n K}
    {A : Matrix n n K} {B : Matrix n m K} {C' : Matrix p k K} {A' : Matrix k k K}
    {B' : Matrix k m K} :
    transfer C A B = transfer C' A' B' ↔ ∀ j, C * A ^ j * B = C' * A' ^ j * B' := by
  constructor
  · intro h
    have key : ∀ j, transfer (C * A ^ j) A B = transfer (C' * A' ^ j) A' B' := by
      intro j
      induction j with
      | zero => simpa using h
      | succ j ih =>
        have := (markov_step ih).2
        rwa [Matrix.mul_assoc, Matrix.mul_assoc, ← pow_succ, ← pow_succ] at this
    exact fun j ↦ (markov_step (key j)).1
  · intro h
    have key : ∀ j : ℕ, (RatFunc.X ^ j : RatFunc K) • (transfer C A B - transfer C' A' B') =
        transfer (C * A ^ j) A B - transfer (C' * A' ^ j) A' B' := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        rw [pow_succ', ← smul_smul, ih, smul_sub, X_smul_transfer, X_smul_transfer, h j,
          add_sub_add_left_eq_sub]
        simp only [Matrix.mul_assoc, ← pow_succ]
    ext a b
    rw [← sub_eq_zero]
    by_contra hne
    set e := transfer C A B a b - transfer C' A' B' a b
    have h1 := congrFun (congrFun (key e.intDegree.natAbs) a) b
    have h2 : vInf K (RatFunc.X ^ e.intDegree.natAbs * e) < 1 := by
      have : RatFunc.X ^ e.intDegree.natAbs * e = _ := h1
      rw [this]
      exact Valuation.map_sub_lt _ (strictlyProper_iff.1 (strictlyProper_transfer _ _ _ _ _))
        (strictlyProper_iff.1 (strictlyProper_transfer _ _ _ _ _))
    rw [map_mul, map_pow, vInf_X, vInf_of_ne_zero hne, ← WithZero.exp_nsmul, ← WithZero.exp_add,
      ← WithZero.exp_zero, WithZero.exp_lt_exp] at h2
    simp only [nsmul_eq_mul, Int.natCast_natAbs, mul_one] at h2
    have := neg_abs_le e.intDegree
    omega

omit [Fintype n] [DecidableEq n] [Fintype p] in
theorem map_C_eq (M : Matrix p n K) :
    M.map RatFunc.C = (M.map Polynomial.C).map (algebraMap K[X] (RatFunc K)) := by
  ext i j; simp [RatFunc.algebraMap_C]

/-- Every pole of `C (zI - A)⁻¹ B` is a root of the characteristic polynomial of `A`. -/
theorem denom_dvd_charpoly (C : Matrix p n K) (A : Matrix n n K) (B : Matrix n m K) (i : p)
    (j : m) : (transfer C A B i j).denom ∣ A.charpoly := by
  set N : Matrix p m K[X] := C.map Polynomial.C * (charmatrix A).adjugate * B.map Polynomial.C
    with hN
  have h : transfer C A B i j = algebraMap K[X] (RatFunc K) (N i j) /
      algebraMap K[X] (RatFunc K) A.charpoly := by
    have h1 : (pencil A)⁻¹ = (algebraMap K[X] (RatFunc K) A.charpoly)⁻¹ •
        (charmatrix A).adjugate.map (algebraMap K[X] (RatFunc K)) := by
      rw [Matrix.inv_def, det_pencil, Ring.inverse_eq_inv', pencil_eq]
      congr 1
      exact ((algebraMap K[X] (RatFunc K)).map_adjugate _).symm
    have h2 : transfer C A B = (algebraMap K[X] (RatFunc K) A.charpoly)⁻¹ •
        N.map (algebraMap K[X] (RatFunc K)) := by
      rw [transfer, h1, map_C_eq, map_C_eq, Matrix.mul_smul, Matrix.smul_mul, hN, Matrix.map_mul,
        Matrix.map_mul]
    rw [h2, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, div_eq_inv_mul]
  rw [h]
  exact RatFunc.denom_div_dvd _ _

end Field

end Controllability
