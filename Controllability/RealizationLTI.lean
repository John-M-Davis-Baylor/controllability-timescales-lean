/-
Copyright (c) 2026 John M. Davis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John M. Davis
-/
import Controllability.Kalman
import Controllability.Transfer

/-!
# Time invariant realizations of transfer functions (Section 4.2)

## Main statements

* `Controllability.realizable_iff`: `G(z) = C (zI - A)⁻¹ B` for some matrices iff every entry of
  `G(z)` is strictly proper.
* `Controllability.theorem_4_5`: the same with a regressive system.
* `Controllability.theorem_4_6`: a time invariant realization is minimal iff it is controllable and
  observable.

## Differences from the printed statements

Theorem 4.5 asks for a *regressive* system. The poles `z` of `G(z)` are eigenvalues of `A`, so
`1 + μ(t) z ≠ 0` is necessary for each pole, and it is also sufficient. See
`Controllability.Counterexamples.theorem_4_5_false` for `G(z) = 1 / (z + 1)` on `ℤ`.

In Theorem 4.6 minimality is among time invariant realizations.
-/

open Matrix Module Polynomial TimeScale TimeScale.Systems

namespace Controllability

section Field

variable {K : Type*} [Field K]
variable {n m p : Type*} [Fintype n] [DecidableEq n] [Fintype m] [Fintype p]

/-! ### Realization of strictly proper matrices -/

section Construction

variable [DecidableEq m]

/-- The block companion matrix of a polynomial `d` of degree `r`, with blocks of size `m`. -/
noncomputable def blockComp (m : Type*) [DecidableEq m] (d : K[X]) :
    Matrix (Fin d.natDegree × m) (Fin d.natDegree × m) K :=
  Matrix.of fun x y ↦ if x.2 = y.2 then
    (if (x.1 : ℕ) + 1 < d.natDegree then (if (y.1 : ℕ) = x.1 + 1 then 1 else 0)
      else -d.coeff y.1) else 0

/-- The input matrix `[0; …; 0; I]`. -/
def blockIn (m : Type*) [DecidableEq m] (d : K[X]) : Matrix (Fin d.natDegree × m) m K :=
  Matrix.of fun x b ↦ if (x.1 : ℕ) + 1 = d.natDegree then (if x.2 = b then 1 else 0) else 0

/-- The output matrix `[P_0, …, P_{r-1}]` of the coefficients of `N`. -/
noncomputable def blockOut (d : K[X]) (N : Matrix p m K[X]) : Matrix p (Fin d.natDegree × m) K :=
  Matrix.of fun i y ↦ (N i y.2).coeff y.1

theorem sum_blockComp_mul {S : Type*} [CommRing S] (f : K →+* S) (d : K[X])
    (Y : Fin d.natDegree → m → S) (x : Fin d.natDegree × m) :
    ∑ y : Fin d.natDegree × m, f (blockComp m d x y) * Y y.1 y.2 =
      if h : (x.1 : ℕ) + 1 < d.natDegree then Y ⟨x.1 + 1, h⟩ x.2
        else -∑ j : Fin d.natDegree, f (d.coeff j) * Y j x.2 := by
  rw [Fintype.sum_prod_type]
  have h1 : ∀ j : Fin d.natDegree, ∑ b, f (blockComp m d x (j, b)) * Y j b =
      f (if (x.1 : ℕ) + 1 < d.natDegree then (if (j : ℕ) = x.1 + 1 then 1 else 0)
        else -d.coeff j) * Y j x.2 := by
    intro j
    rw [Finset.sum_eq_single x.2]
    · simp [blockComp]
    · intro b _ hb; simp [blockComp, hb.symm]
    · simp
  simp only [h1]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨x.1 + 1, h⟩]
    · simp
    · intro j _ hj
      have : ¬(j : ℕ) = x.1 + 1 := fun h2 ↦ hj (Fin.ext h2)
      simp [this]
    · simp
  · simp [Finset.sum_neg_distrib]

/-- Eigenvalues of the block companion matrix are roots of `d`. -/
theorem isRoot_of_blockComp {d : K[X]} (hd : d.Monic) {l : K}
    (h : Module.End.HasEigenvalue (Matrix.toLin' (blockComp m d)) l) : d.IsRoot l := by
  obtain ⟨v, hv⟩ := h.exists_hasEigenvector
  have hv1 : blockComp m d *ᵥ v = l • v := by simpa using hv.apply_eq_smul
  have hs : ∀ x, _ = l * v x := fun x ↦
    (sum_blockComp_mul (RingHom.id K) d (fun i a ↦ v (i, a)) x).symm.trans (congrFun hv1 x)
  by_contra hl
  refine hv.2 (funext fun x ↦ ?_)
  have hr : 0 < d.natDegree := (Nat.zero_le _).trans_lt x.1.2
  have hpow : ∀ (k : ℕ) (hk : k < d.natDegree), v (⟨k, hk⟩, x.2) = l ^ k * v (⟨0, hr⟩, x.2) := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have := hs (⟨k, by omega⟩, x.2)
      rw [dite_eq_left (by exact hk), ih] at this
      rw [this]; ring
  have hlast := hs (⟨d.natDegree - 1, by omega⟩, x.2)
  rw [dite_eq_right (by simp; omega), hpow] at hlast
  have h0 : d.eval l * v (⟨0, hr⟩, x.2) = 0 := by
    have h2 : d.eval l = l ^ d.natDegree + ∑ j : Fin d.natDegree, d.coeff j * l ^ (j : ℕ) := by
      conv_lhs => rw [hd.as_sum]
      simp [eval_finsetSum, Finset.sum_range]
    have h3 : l ^ d.natDegree = l * l ^ (d.natDegree - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hr]
    rw [h2, add_mul, h3, mul_assoc, ← hlast, Finset.sum_mul, neg_add_eq_zero]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hpow j j.2, RingHom.id_apply, mul_assoc]
  have h1 : v (⟨0, hr⟩, x.2) = 0 := (mul_eq_zero.1 h0).resolve_left hl
  have := hpow x.1 x.1.2
  rw [h1, mul_zero] at this
  exact this

/-- The block companion form realizes `N / d`. -/
theorem transfer_block {d : K[X]} (hd : d.Monic) {N : Matrix p m K[X]}
    (hN : ∀ i j, (N i j).degree < d.degree) :
    transfer (blockOut d N) (blockComp m d) (blockIn m d) =
      Matrix.of fun i j ↦ algebraMap K[X] (RatFunc K) (N i j) / algebraMap K[X] (RatFunc K) d := by
  set φ := algebraMap K[X] (RatFunc K)
  have hd0 : φ d ≠ 0 := RatFunc.algebraMap_ne_zero hd.ne_zero
  let Y : Matrix (Fin d.natDegree × m) m (RatFunc K) :=
    Matrix.of fun x b ↦ if x.2 = b then RatFunc.X ^ (x.1 : ℕ) / φ d else 0
  have hY : pencil (blockComp m d) * Y = (blockIn m d).map RatFunc.C := by
    ext x b
    rw [pencil, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.sub_apply,
      Matrix.smul_apply, Matrix.mul_apply]
    have := sum_blockComp_mul (RatFunc.C : K →+* RatFunc K) d
      (fun i a ↦ Y (i, a) b) x
    simp only [Matrix.map_apply]
    rw [this]
    simp only [Y, Matrix.of_apply, blockIn]
    by_cases hxb : x.2 = b
    · split_ifs with h1 h2 h2
      · omega
      · simp only [smul_eq_mul, map_zero]; rw [pow_succ]; ring
      · have h3 : φ d = RatFunc.X ^ d.natDegree +
            ∑ j : Fin d.natDegree, RatFunc.C (d.coeff j) * RatFunc.X ^ (j : ℕ) := by
          conv_lhs => rw [hd.as_sum]
          simp [φ, map_sum, Finset.sum_range, RatFunc.algebraMap_X, RatFunc.algebraMap_C]
        have h4 : (RatFunc.X : RatFunc K) * RatFunc.X ^ (x.1 : ℕ) = RatFunc.X ^ d.natDegree := by
          rw [← pow_succ', h2]
        simp only [smul_eq_mul, map_one, sub_neg_eq_add, mul_div_assoc']
        rw [← Finset.sum_div, ← add_div, h4, ← h3, div_self hd0]
      · have := x.1.2; omega
    · simp [hxb]
  have hinv : (pencil (blockComp m d))⁻¹ * (blockIn m d).map RatFunc.C = Y := by
    rw [← hY, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _
      ((Matrix.isUnit_iff_isUnit_det _).1 (isUnit_pencil _)), Matrix.one_mul]
  rw [transfer, Matrix.mul_assoc, hinv]
  ext i b
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Matrix.map_apply, blockOut, Matrix.of_apply, Y, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, mul_div_assoc']
  rw [← Finset.sum_div]
  congr 1
  have h5 : (N i b).degree < (d.natDegree : ℕ) := (hN i b).trans_le degree_le_natDegree
  have h6 := congrArg φ (eq_sum_fin_of_degree_lt h5)
  rw [h6, map_sum]
  simp [φ, RatFunc.algebraMap_X, RatFunc.algebraMap_C]

omit [Fintype p] in
/-- A strictly proper function, written over a multiple of its denominator. -/
theorem exists_numerator {g : RatFunc K} (hg : StrictlyProper g) {d : K[X]} (hd : d ≠ 0)
    (h : g.denom ∣ d) : ∃ N : K[X], N.degree < d.degree ∧
      g = algebraMap K[X] (RatFunc K) N / algebraMap K[X] (RatFunc K) d := by
  obtain ⟨e, rfl⟩ := h
  have he : e ≠ 0 := right_ne_zero_of_mul hd
  refine ⟨g.num * e, ?_, ?_⟩
  · rw [degree_mul, degree_mul]
    exact (WithBot.add_lt_add_iff_right (degree_ne_bot.2 he)).2 hg
  · rw [map_mul, map_mul, mul_div_mul_right _ _ (RatFunc.algebraMap_ne_zero he),
      RatFunc.num_div_denom]

omit [Fintype m] [Fintype p] [DecidableEq m] in
theorem exists_monic_multiple {ι : Type*} [Fintype ι] (f : ι → K[X]) (hf : ∀ i, (f i).Monic) :
    ∃ d : K[X], d.Monic ∧ (∀ i, f i ∣ d) ∧ ∀ z, d.IsRoot z → ∃ i, (f i).IsRoot z := by
  refine ⟨∏ i, f i, monic_prod_of_monic _ _ fun i _ ↦ hf i,
    fun i ↦ Finset.dvd_prod_of_mem f (Finset.mem_univ i), fun z hz ↦ ?_⟩
  rw [IsRoot, eval_prod, Finset.prod_eq_zero_iff] at hz
  obtain ⟨i, -, hi⟩ := hz
  exact ⟨i, hi⟩

/-- Strictly proper matrices have a common monic denominator, with no other roots than the
poles. -/
theorem exists_common_denom {G : Matrix p m (RatFunc K)} (hG : ∀ i j, StrictlyProper (G i j)) :
    ∃ (d : K[X]) (N : Matrix p m K[X]), d.Monic ∧ (∀ i j, (N i j).degree < d.degree) ∧
      (∀ i j, G i j =
        algebraMap K[X] (RatFunc K) (N i j) / algebraMap K[X] (RatFunc K) d) ∧
      ∀ z, d.IsRoot z → ∃ i j, (G i j).denom.IsRoot z := by
  obtain ⟨d, hd, hdvd, hroot⟩ := exists_monic_multiple
    (fun q : p × m ↦ (G q.1 q.2).denom) fun q ↦ RatFunc.monic_denom _
  choose N hN1 hN2 using fun i j ↦ exists_numerator (hG i j) hd.ne_zero (hdvd (i, j))
  refine ⟨d, N, hd, hN1, hN2, fun z hz ↦ ?_⟩
  obtain ⟨q, hq⟩ := hroot z hz
  exact ⟨q.1, q.2, hq⟩

/-- Reindexing the state does not change the transfer function. -/
theorem transfer_reindex {k : Type*} [Fintype k] [DecidableEq k] (e : k ≃ n) (C : Matrix p n K)
    (A : Matrix n n K) (B : Matrix n m K) :
    transfer (C.submatrix id e) (A.submatrix e e) (B.submatrix e id) = transfer C A B := by
  rw [transfer_eq_iff]
  intro j
  have h : A.submatrix e e ^ j = (A ^ j).submatrix e e := by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ, ih, Matrix.submatrix_mul_equiv, ← pow_succ]
  rw [h, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id]

/-- **Theorem 4.5** without the word "regressive": `G(z)` has a time invariant realization iff each
entry is a strictly proper rational function. -/
theorem realizable_iff (G : Matrix p m (RatFunc K)) :
    (∃ (N : ℕ) (C : Matrix p (Fin N) K) (A : Matrix (Fin N) (Fin N) K) (B : Matrix (Fin N) m K),
      transfer C A B = G) ↔ ∀ i j, StrictlyProper (G i j) := by
  constructor
  · rintro ⟨N, C, A, B, rfl⟩
    exact strictlyProper_transfer C A B
  · intro hG
    obtain ⟨d, N, hd, h1, h2, -⟩ := exists_common_denom hG
    have e := (Fintype.equivFin (Fin d.natDegree × m)).symm
    refine ⟨_, _, _, _, (transfer_reindex e (blockOut d N) (blockComp m d) (blockIn m d)).trans ?_⟩
    rw [transfer_block hd h1]
    ext i j; exact (h2 i j).symm

end Construction

/-! ### Products of observability and controllability matrices -/

omit [Fintype m] [Fintype p] in
theorem obsBlocks_mul_ctrlBlocks (N : ℕ) (C : Matrix p n K) (A : Matrix n n K)
    (B : Matrix n m K) (x : Fin N × p) (y : Fin N × m) :
    (obsBlocks N C A * ctrlBlocks N A B) x y = (C * A ^ ((x.1 : ℕ) + (y.1 : ℕ)) * B) x.2 y.2 := by
  rw [pow_add, ← Matrix.mul_assoc, Matrix.mul_assoc _ _ B, Matrix.mul_apply, Matrix.mul_apply]
  rfl

omit [DecidableEq n] in
theorem exists_right_inverse_of_rank [DecidableEq n] {M : Matrix n m K}
    (hM : M.rank = Fintype.card n) : ∃ R : Matrix m n K, M * R = 1 := by
  classical
  refine Matrix.mulVec_surjective_iff_exists_right_inverse.1 ?_
  have : LinearMap.range M.mulVecLin = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_pi]; exact hM)
  exact LinearMap.range_eq_top.1 this

/-- If the rank conditions hold, then no time invariant realization, regressive or not, has a
smaller dimension. -/
theorem card_le_of_rank {k : Type*} [Fintype k] [DecidableEq k] {C : Matrix p n K}
    {A : Matrix n n K} {B : Matrix n m K} (hc : (ctrlMatrix A B).rank = Fintype.card n)
    (ho : (obsMatrix C A).rank = Fintype.card n) {C' : Matrix p k K} {A' : Matrix k k K}
    {B' : Matrix k m K} (h : transfer C' A' B' = transfer C A B) :
    Fintype.card n ≤ Fintype.card k := by
  classical
  rw [transfer_eq_iff] at h
  obtain ⟨R, hR⟩ := exists_right_inverse_of_rank hc
  obtain ⟨L, hL⟩ := exists_right_inverse_of_rank ((Matrix.rank_transpose (obsMatrix C A)).trans ho)
  have hL' : Lᵀ * obsMatrix C A = 1 := by
    have := congrArg Matrix.transpose hL
    simpa [Matrix.transpose_mul] using this
  have hH : obsMatrix C A * ctrlMatrix A B =
      obsBlocks (Fintype.card n) C' A' * ctrlBlocks (Fintype.card n) A' B' := by
    ext x y
    rw [obsBlocks_mul_ctrlBlocks, obsBlocks_mul_ctrlBlocks, h]
  have h1 : (1 : Matrix n n K) = Lᵀ * obsBlocks (Fintype.card n) C' A' *
      (ctrlBlocks (Fintype.card n) A' B' * R) := by
    calc (1 : Matrix n n K) = Lᵀ * obsMatrix C A * (ctrlMatrix A B * R) := by
          rw [hL', hR, Matrix.one_mul]
      _ = Lᵀ * (obsMatrix C A * ctrlMatrix A B) * R := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hH]; simp only [Matrix.mul_assoc]
  calc Fintype.card n = (1 : Matrix n n K).rank := Matrix.rank_one.symm
    _ ≤ (Lᵀ * obsBlocks (Fintype.card n) C' A').rank := by
        rw [h1]; exact Matrix.rank_mul_le_left _ _
    _ ≤ Fintype.card k := Matrix.rank_le_card_width _

/-- The transfer function of the transposed system. -/
theorem transfer_transpose_eq {k : Type*} [Fintype k] [DecidableEq k] {C : Matrix p n K}
    {A : Matrix n n K} {B : Matrix n m K} {C' : Matrix p k K} {A' : Matrix k k K}
    {B' : Matrix k m K} (h : transfer Bᵀ Aᵀ Cᵀ = transfer B'ᵀ A'ᵀ C'ᵀ) :
    transfer C A B = transfer C' A' B' := by
  rw [transfer_eq_iff] at h ⊢
  intro j
  have := congrArg Matrix.transpose (h j)
  simpa [Matrix.transpose_mul, ← Matrix.transpose_pow, Matrix.mul_assoc] using this

end Field

section Regressive

variable {𝕂 : Type*} [RCLike 𝕂]
variable {n m p : Type*} [Fintype n] [DecidableEq n] [Fintype m] [Fintype p]
variable {T : TimeScale} {t₀ tf : ℝ}

/-- **Theorem 4.5**, corrected. The matrix `G(z)` admits a realization by a *regressive* time
invariant system iff each entry is a strictly proper rational function and every pole `z` satisfies
`1 + μ(t) z ≠ 0` for all `t`. (Over `ℝ` only the real poles matter, because `μ` is real.) -/
theorem theorem_4_5 [DecidableEq m] (G : Matrix p m (RatFunc 𝕂)) :
    (∃ (N : ℕ) (C : Matrix p (Fin N) 𝕂) (A : Matrix (Fin N) (Fin N) 𝕂) (B : Matrix (Fin N) m 𝕂),
      IsMRegressive T (fun _ ↦ A) ∧ transfer C A B = G) ↔
    (∀ i j, StrictlyProper (G i j)) ∧
      ∀ i j z, (G i j).denom.IsRoot z → ∀ t ∈ T.kappa, 1 + (T.μ t : 𝕂) * z ≠ 0 := by
  constructor
  · rintro ⟨N, C, A, B, hA, rfl⟩
    refine ⟨strictlyProper_transfer C A B, fun i j z hz t ht ↦ ?_⟩
    refine (isUnit_one_add_smul_iff _ _).1 (hA.isUnit t ht) z ?_
    rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, Matrix.charpoly_toLin']
    exact hz.dvd (denom_dvd_charpoly C A B i j)
  · rintro ⟨hG, hp⟩
    obtain ⟨d, N, hd, h1, h2, h3⟩ := exists_common_denom hG
    have e := (Fintype.equivFin (Fin d.natDegree × m)).symm
    refine ⟨_, _, (blockComp m d).submatrix e e, _,
      ⟨isRdContinuous_const T _, fun t ht ↦ ?_⟩,
      (transfer_reindex e (blockOut d N) (blockComp m d) (blockIn m d)).trans ?_⟩
    · have : (1 : Matrix _ _ 𝕂) + T.μ t • (blockComp m d).submatrix e e =
          (1 + T.μ t • blockComp m d).submatrix e e := by
        ext i j; simp [Matrix.one_apply]
      rw [this, Matrix.isUnit_submatrix_equiv, isUnit_one_add_smul_iff]
      intro l hl
      obtain ⟨i, j, hz⟩ := h3 l (isRoot_of_blockComp hd hl)
      exact hp i j l hz t ht
    · rw [transfer_block hd h1]
      ext i j; exact (h2 i j).symm

/-! ### Minimal realizations -/

/-- A regressive time invariant realization is minimal if no regressive time invariant realization
of the same transfer function has a smaller dimension. -/
def IsMinimalLTI (T : TimeScale) (C : Matrix p n 𝕂) (A : Matrix n n 𝕂) (B : Matrix n m 𝕂) : Prop :=
  ∀ (k : ℕ) (C' : Matrix p (Fin k) 𝕂) (A' : Matrix (Fin k) (Fin k) 𝕂) (B' : Matrix (Fin k) m 𝕂),
    IsMRegressive T (fun _ ↦ A') → transfer C' A' B' = transfer C A B → Fintype.card n ≤ k

/-- The controllable part of a regressive system is a regressive realization of the same transfer
function. -/
theorem exists_reduced {C : Matrix p n 𝕂}
    {A : Matrix n n 𝕂} {B : Matrix n m 𝕂} (h : IsMRegressive T (fun _ ↦ A)) :
    ∃ (C' : Matrix p (Fin (ctrlMatrix A B).rank) 𝕂)
      (A' : Matrix (Fin (ctrlMatrix A B).rank) (Fin (ctrlMatrix A B).rank) 𝕂)
      (B' : Matrix (Fin (ctrlMatrix A B).rank) m 𝕂),
      IsMRegressive T (fun _ ↦ A') ∧ transfer C' A' B' = transfer C A B := by
  obtain ⟨r, P, P', A₁₁, A₁₂, A₂₂, B₁₁, -, h1, h2, h3, h4, -⟩ := theorem_2_9 A B rfl
  refine ⟨(C * P).toCols₁, A₁₁, B₁₁, ⟨isRdContinuous_const T _, fun t ht ↦ ?_⟩, ?_⟩
  · have h5 : P' * (1 + T.μ t • A) * P =
        Matrix.fromBlocks (1 + T.μ t • A₁₁) (T.μ t • A₁₂) 0 (1 + T.μ t • A₂₂) := by
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, h2, Matrix.mul_smul, Matrix.smul_mul, h3,
        ← Matrix.fromBlocks_one, Matrix.fromBlocks_smul, Matrix.fromBlocks_add]
      simp
    obtain ⟨V, hV⟩ := h.isUnit t ht
    have h6 : (P' * (1 + T.μ t • A) * P) * (P' * (↑V⁻¹ : Matrix n n 𝕂) * P) = 1 := by
      calc _ = P' * ((1 + T.μ t • A) * (P * P') * (↑V⁻¹ : Matrix n n 𝕂)) * P := by
            simp only [Matrix.mul_assoc]
        _ = 1 := by rw [h1, Matrix.mul_one, ← hV, Units.mul_inv, Matrix.mul_one, h2]
    have h7 := congrArg Matrix.det h6
    rw [Matrix.det_mul, h5, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_assoc] at h7
    exact (Matrix.isUnit_iff_isUnit_det _).2 (IsUnit.of_mul_eq_one _ h7)
  · rw [transfer_eq_iff]
    intro j
    have h5 := conj_pow_mul h1 h3 h4 j
    calc (C * P).toCols₁ * A₁₁ ^ j * B₁₁ =
          Matrix.fromCols (C * P).toCols₁ (C * P).toCols₂ *
            Matrix.fromRows (A₁₁ ^ j * B₁₁) (0 : Matrix (Fin r) m 𝕂) := by
          rw [Matrix.fromCols_mul_fromRows, Matrix.mul_zero, add_zero, Matrix.mul_assoc]
      _ = C * (P * P') * (A ^ j * B) := by
          rw [Matrix.fromCols_toCols, ← h5]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [h1, Matrix.mul_one, Matrix.mul_assoc]

theorem isMRegressive_transpose {A : Matrix n n 𝕂} (h : IsMRegressive T (fun _ ↦ A)) :
    IsMRegressive T (fun _ ↦ Aᵀ) :=
  ⟨isRdContinuous_const T _, fun t ht ↦ by
    have := (Matrix.isUnit_transpose (1 + T.μ t • A)).2 (h.isUnit t ht)
    simpa [Matrix.transpose_add, Matrix.transpose_smul] using this⟩

/-- **Theorem 4.6** in terms of the rank conditions. -/
theorem isMinimalLTI_iff_rank {C : Matrix p n 𝕂} {A : Matrix n n 𝕂} {B : Matrix n m 𝕂}
    (hA : IsMRegressive T (fun _ ↦ A)) : IsMinimalLTI T C A B ↔
      (ctrlMatrix A B).rank = Fintype.card n ∧ (obsMatrix C A).rank = Fintype.card n := by
  constructor
  · intro h
    constructor
    · obtain ⟨C', A', B', h1, h2⟩ := exists_reduced (C := C) (B := B) hA
      exact le_antisymm (Matrix.rank_le_card_height _) (h _ C' A' B' h1 h2)
    · obtain ⟨C', A', B', h1, h2⟩ :=
        exists_reduced (C := Bᵀ) (B := Cᵀ) (isMRegressive_transpose hA)
      rw [rank_obsMatrix_eq]
      refine le_antisymm (Matrix.rank_le_card_height _) (h _ B'ᵀ A'ᵀ C'ᵀ
        (isMRegressive_transpose h1) (transfer_transpose_eq ?_))
      simpa using h2
  · rintro ⟨h1, h2⟩ k C' A' B' - h3
    simpa using card_le_of_rank h1 h2 h3

/-- **Theorem 4.6.** A regressive time invariant system is a minimal realization of its transfer
function iff it is both controllable and observable on `[t₀, t_f]`. As in Theorems 2.7 and 3.5, the
interval has to contain `t₀, …, σ^{n-1}(t₀)`. -/
theorem theorem_4_6 {C : Matrix p n 𝕂} {A : Matrix n n 𝕂} {B : Matrix n m 𝕂}
    (hA : IsMRegressive T (fun _ ↦ A)) (h₀ : t₀ ∈ T) (hf : tf ∈ T)
    (h : T.σ^[Fintype.card n - 1] t₀ < tf) : IsMinimalLTI T C A B ↔
      Controllable T (fun _ ↦ A) (fun _ ↦ B) t₀ tf ∧
        Observable T (fun _ ↦ A) (fun _ ↦ C) t₀ tf := by
  rw [theorem_2_7 hA h₀ hf h, theorem_3_5 hA h₀ hf h, isMinimalLTI_iff_rank hA]

end Regressive

end Controllability
