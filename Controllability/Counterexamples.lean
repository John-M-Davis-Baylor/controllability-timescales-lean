/-
Copyright (c) 2026 John M. Davis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John M. Davis
-/
import Controllability.VaryingRank
import Controllability.Realization
import Controllability.RealizationLTI
import TimeScales.Examples

/-!
# Counterexamples to printed statements

Each result here refutes a statement of the paper as it is printed. The corrected statements are in
the other files.

* `Controllability.Counterexamples.theorem_2_4_false`, `theorem_3_4_false`: on `ℤ`, the rank
  conditions at `t_c = t₀` do not give controllability or observability on `[t₀, t₀ + 1]`.
* `Controllability.Counterexamples.theorem_2_7_false`, `theorem_3_5_false`: the same for the Kalman
  rank conditions. The condition `σ^{n-1}(t₀) < t_f` is needed.
* `Controllability.Counterexamples.theorem_4_2_false`: a realizable weighting pattern that has no
  factorization `G(t, σ(s)) = H(t) F(σ(s))`.
* `Controllability.Counterexamples.theorem_4_5_false`: on `ℤ`, the strictly proper rational function
  `1 / (z + 1)` has no regressive realization.

The counterexamples for Section 5 are in `Controllability.CounterexamplesStability`.
-/

open Set Filter Topology Matrix TimeScale TimeScale.Systems

namespace Controllability.Counterexamples

/-! ### Rank conditions on `ℤ` -/

section Rank

/-- The nilpotent matrix `[0, 1; 0, 0]`. -/
def nilA : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]

/-- The input matrix `[0; 1]`. -/
def colB : Matrix (Fin 2) (Fin 1) ℝ := !![0; 1]

/-- The output matrix `[1, 0]`. -/
def rowC : Matrix (Fin 1) (Fin 2) ℝ := !![1, 0]

theorem isMRegressive_nilA : IsMRegressive integers (fun _ ↦ nilA) := by
  refine ⟨isRdContinuous_const _ _, ?_⟩
  intro t ht
  obtain ⟨k, rfl⟩ := integers.kappa_subset ht
  rw [mu_integers, Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two]
  simp [nilA]

theorem rank_ctrl : (ctrlMatrix nilA colB).rank = Fintype.card (Fin 2) := by
  refine rank_ctrlMatrix_iff.2 fun x hx ↦ ?_
  have h0 := congrFun (hx 0) 0
  have h1 := congrFun (hx 1) 0
  simp [nilA, colB, Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.mul_apply] at h0 h1
  ext i; fin_cases i <;> simp [h0, h1]

theorem rank_obs : (obsMatrix rowC nilA).rank = Fintype.card (Fin 2) := by
  refine rank_obsMatrix_iff.2 fun x hx ↦ ?_
  have h0 := congrFun (hx 0) 0
  have h1 := congrFun (hx 1) 0
  simp [nilA, rowC, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.mul_apply] at h0 h1
  ext i; fin_cases i <;> simp [h0, h1]

theorem zero_mem : (0 : ℝ) ∈ integers := by simpa using intCast_mem_integers 0

theorem one_mem : (1 : ℝ) ∈ integers := by simpa using intCast_mem_integers 1

theorem zero_mem_kappa : (0 : ℝ) ∈ integers.kappa := by rw [kappa_integers]; exact zero_mem

theorem sigma_zero : integers.σ 0 = 1 := by simpa using sigma_integers 0

theorem mu_zero : integers.μ 0 = 1 := by simpa using mu_integers 0

/-- On `ℤ`, the system is not controllable on `[0, 1]`. -/
theorem not_controllable : ¬Controllable integers (fun _ ↦ nilA) (fun _ ↦ colB) 0 1 := by
  intro h
  obtain ⟨u, -, x, hx, h0, h1⟩ := h 0 ![1, 0]
  have h2 := (hx 0 zero_mem_kappa).apply_sigma zero_mem
  rw [sigma_zero, h0, h1, mu_zero] at h2
  have := congrFun h2 0
  simp [colB, dotProduct] at this

/-- On `ℤ`, the system is not observable on `[0, 1]`. -/
theorem not_observable : ¬Observable integers (fun _ ↦ nilA) (fun _ ↦ rowC) 0 1 := by
  intro h
  obtain ⟨hx, hx0⟩ := variationOfConstants_isVSolution isMRegressive_nilA
    (isRdContinuous_const integers (0 : Fin 2 → ℝ)) zero_mem ![0, 1]
  obtain ⟨hz, hz0⟩ := variationOfConstants_isVSolution isMRegressive_nilA
    (isRdContinuous_const integers (0 : Fin 2 → ℝ)) zero_mem 0
  have h1 := h _ _ hx hz fun t ht h0 h1 ↦ by
    obtain ⟨k, rfl⟩ := ht
    have hk : k = 0 := by
      have h2 : 0 ≤ k := by exact_mod_cast h0
      have h3 : k < 1 := by exact_mod_cast h1
      omega
    subst hk
    rw [Int.cast_zero, hx0, hz0]
    ext i; simp [rowC, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rw [hx0, hz0] at h1
  simpa using congrFun h1 1

/-- **Theorem 2.7 is false as printed**: the Kalman rank condition does not give controllability on
every interval `[t₀, t_f]` with `t₀ < t_f`. -/
theorem theorem_2_7_false : ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (B : Matrix (Fin 2) (Fin 1) ℝ)
    (t₀ tf : ℝ), IsMRegressive integers (fun _ ↦ A) ∧ t₀ ∈ integers ∧ tf ∈ integers ∧ t₀ < tf ∧
      (ctrlMatrix A B).rank = Fintype.card (Fin 2) ∧
        ¬Controllable integers (fun _ ↦ A) (fun _ ↦ B) t₀ tf :=
  ⟨nilA, colB, 0, 1, isMRegressive_nilA, zero_mem, one_mem, one_pos, rank_ctrl, not_controllable⟩

/-- **Theorem 3.5 is false as printed**: the rank condition does not give observability on every
interval `[t₀, t_f]` with `t₀ < t_f`. -/
theorem theorem_3_5_false : ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (C : Matrix (Fin 1) (Fin 2) ℝ)
    (t₀ tf : ℝ), IsMRegressive integers (fun _ ↦ A) ∧ t₀ ∈ integers ∧ tf ∈ integers ∧ t₀ < tf ∧
      (obsMatrix C A).rank = Fintype.card (Fin 2) ∧
        ¬Observable integers (fun _ ↦ A) (fun _ ↦ C) t₀ tf :=
  ⟨nilA, rowC, 0, 1, isMRegressive_nilA, zero_mem, one_mem, one_pos, rank_obs, not_observable⟩

theorem mDeriv_const {m p : Type*} [Fintype m] [Fintype p] (F : Matrix m p ℝ) :
    mDeriv integers (fun _ ↦ F) 0 = 0 := by
  ext i j
  exact (hasDeltaDerivAt_const integers (F i j) 0).deltaDeriv_eq zero_mem_kappa

theorem deltaDeriv_mu : integers.deltaDeriv integers.μ 0 = 0 := by
  have h := (hasDeltaDerivAt_integers integers.μ 0).deltaDeriv_eq
    (by rw [kappa_integers]; exact intCast_mem_integers 0)
  have h1 := mu_integers 1
  have h0 := mu_integers 0
  simp only [Int.cast_zero, Int.cast_one, zero_add] at h h0 h1
  rw [h, h0, h1, sub_self]

/-- **Theorem 2.4 is false as printed**: `rank [K_0(t_c), K_1(t_c)] = n` at a point
`t_c ∈ [t₀, t_f)` does not give controllability on `[t₀, t_f]`. -/
theorem theorem_2_4_false : ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (B : Matrix (Fin 2) (Fin 1) ℝ)
    (t₀ tf tc : ℝ), IsMRegressive integers (fun _ ↦ A) ∧ t₀ ∈ integers ∧ tf ∈ integers ∧
      tc ∈ integers ∧ t₀ ≤ tc ∧ tc < tf ∧
      (Matrix.of fun i (kj : Fin (1 + 1) × Fin 1) ↦
        ctrlSeq integers (fun _ ↦ A) (fun _ ↦ B) kj.1 tc i kj.2).rank = Fintype.card (Fin 2) ∧
      ¬Controllable integers (fun _ ↦ A) (fun _ ↦ B) t₀ tf := by
  refine ⟨nilA, colB, 0, 1, 0, isMRegressive_nilA, zero_mem, one_mem, zero_mem, le_rfl, one_pos, ?_,
    not_controllable⟩
  have hinv : (1 + nilA)⁻¹ = !![1, -1; 0, 1] := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j; fin_cases i <;> fin_cases j <;> simp [nilA, Matrix.mul_apply, Fin.sum_univ_two]
  have h1 : ctrlSeq integers (fun _ ↦ nilA) (fun _ ↦ colB) 1 0 = !![-1; 0] := by
    simp only [ctrlSeq]
    rw [mDeriv_const, mDeriv_const, deltaDeriv_mu, mu_zero, one_smul (M := ℝ) (b := nilA), hinv]
    ext i j; fin_cases i <;> fin_cases j <;> simp [nilA, colB]
  rw [rank_eq_card_iff]
  intro x hx
  have e0 := congrFun hx (0, 0)
  have e1 := congrFun hx (1, 0)
  simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.of_apply, Fin.val_zero,
    Fin.val_one, h1] at e0 e1
  simp [ctrlSeq, colB] at e0 e1
  ext i; fin_cases i <;> simp [e0, e1]

/-- **Theorem 3.4 is false as printed**: `rank [L_0(t_c); L_1(t_c)] = n` at a point
`t_c ∈ [t₀, t_f)` does not give observability on `[t₀, t_f]`. -/
theorem theorem_3_4_false : ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (C : Matrix (Fin 1) (Fin 2) ℝ)
    (t₀ tf tc : ℝ), IsMRegressive integers (fun _ ↦ A) ∧ t₀ ∈ integers ∧ tf ∈ integers ∧
      tc ∈ integers ∧ t₀ ≤ tc ∧ tc < tf ∧
      (Matrix.of fun (ki : Fin (1 + 1) × Fin 1) j ↦
        obsSeq integers (fun _ ↦ A) (fun _ ↦ C) ki.1 tc ki.2 j).rank = Fintype.card (Fin 2) ∧
      ¬Observable integers (fun _ ↦ A) (fun _ ↦ C) t₀ tf := by
  refine ⟨nilA, rowC, 0, 1, 0, isMRegressive_nilA, zero_mem, one_mem, zero_mem, le_rfl, one_pos, ?_,
    not_observable⟩
  have h1 : obsSeq integers (fun _ ↦ nilA) (fun _ ↦ rowC) 1 0 = !![0, 1] := by
    simp only [obsSeq]
    rw [mDeriv_const]
    ext i j; fin_cases i; fin_cases j <;> simp [nilA, rowC]
  rw [← Matrix.rank_transpose, rank_eq_card_iff]
  intro x hx
  have e0 := congrFun hx (0, 0)
  have e1 := congrFun hx (1, 0)
  simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.transpose_apply, Matrix.of_apply,
    Fin.val_zero, Fin.val_one, h1] at e0 e1
  simp [obsSeq, rowC] at e0 e1
  ext i; fin_cases i <;> simp [e0, e1]

end Rank

/-! ### The factorization of Theorem 4.2 -/

section Factor

/-- The time scale `{-1} ∪ [0, ∞)`. -/
def pointRay : TimeScale := ⟨{-1} ∪ Ici 0, isClosed_singleton.union isClosed_Ici, ⟨-1, Or.inl rfl⟩⟩

theorem neg_one_mem : (-1 : ℝ) ∈ pointRay := Or.inl rfl

theorem mem_of_nonneg {t : ℝ} (ht : 0 ≤ t) : t ∈ pointRay := Or.inr ht

theorem sigma_neg_one : pointRay.σ (-1) = 0 := by
  refine le_antisymm (pointRay.sigma_le_of_lt (mem_of_nonneg le_rfl) (by norm_num)) ?_
  rw [pointRay.sigma_eq_sInf ⟨0, mem_of_nonneg le_rfl, by norm_num⟩]
  refine le_csInf ⟨0, mem_of_nonneg le_rfl, by norm_num⟩ ?_
  rintro s ⟨hs | hs, h1⟩
  · rw [mem_singleton_iff.1 hs] at h1; exact absurd h1 (lt_irrefl _)
  · exact hs

theorem sigma_zero' : pointRay.σ 0 = 0 := by
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (pointRay.le_sigma 0)
  exact pointRay.sigma_le_of_lt (mem_of_nonneg (by linarith)) (by linarith)

/-- **Theorem 4.2 is false as printed**: there is a realizable weighting pattern (of dimension one)
that has no factorization `G(t, σ(s)) = H(t) F(σ(s))` with inner dimension `k`, for any `k`. -/
theorem theorem_4_2_false : ∃ (T : TimeScale) (B C : ℝ → Matrix (Fin 1) (Fin 1) ℝ)
    (G : ℝ → ℝ → Matrix (Fin 1) (Fin 1) ℝ),
      IsRealization T (0 : ℝ → Matrix (Fin 1) (Fin 1) ℝ) B C G ∧
      ∀ k : ℕ, ¬∃ (H : ℝ → Matrix (Fin 1) (Fin k) ℝ) (F : ℝ → Matrix (Fin k) (Fin 1) ℝ),
        ∀ t ∈ T, ∀ s ∈ T, G t s = H t * F (T.σ s) := by
  let B : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun t ↦ max (-t) 0 • 1
  refine ⟨pointRay, B, fun _ ↦ 1, fun _ s ↦ B s, isRealization_of_factor (isRdContinuous_const _ _)
    (.of_continuousOn (Continuous.continuousOn (by fun_prop))) fun t _ s _ ↦ by
      rw [Matrix.one_mul], fun k ↦ ?_⟩
  rintro ⟨H, F, h⟩
  have h1 := h (-1) neg_one_mem (-1) neg_one_mem
  have h2 := h (-1) neg_one_mem 0 (mem_of_nonneg le_rfl)
  rw [sigma_neg_one] at h1
  rw [sigma_zero', ← h1] at h2
  have := congrFun (congrFun h2 0) 0
  simp [B] at this

end Factor

/-! ### Regressive realizations -/

/-- **Theorem 4.5 is false as printed**: on `ℤ`, the strictly proper rational function `1 / (z + 1)`
has no time invariant realization by a regressive system. -/
theorem theorem_4_5_false : ∃ G : Matrix (Fin 1) (Fin 1) (RatFunc ℝ),
    (∀ i j, StrictlyProper (G i j)) ∧
      ¬∃ (N : ℕ) (C : Matrix (Fin 1) (Fin N) ℝ) (A : Matrix (Fin N) (Fin N) ℝ)
        (B : Matrix (Fin N) (Fin 1) ℝ),
        IsMRegressive integers (fun _ ↦ A) ∧ transfer C A B = G := by
  let G := transfer (1 : Matrix (Fin 1) (Fin 1) ℝ) (-1) (1 : Matrix (Fin 1) (Fin 1) ℝ)
  have hG : G 0 0 = (RatFunc.X + 1)⁻¹ := by
    have h1 : (pencil (-1 : Matrix (Fin 1) (Fin 1) ℝ)) = (RatFunc.X + 1 : RatFunc ℝ) • 1 := by
      ext i j; fin_cases i; fin_cases j; simp [pencil]
    have h2 : (RatFunc.X + 1 : RatFunc ℝ) ≠ 0 := by
      have := RatFunc.algebraMap_ne_zero (Polynomial.X_add_C_ne_zero (1 : ℝ))
      simpa [RatFunc.algebraMap_X] using this
    have h3 : (pencil (-1 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹ = (RatFunc.X + 1 : RatFunc ℝ)⁻¹ • 1 := by
      refine Matrix.inv_eq_right_inv ?_
      rw [h1, Matrix.smul_mul, Matrix.one_mul, smul_smul, mul_inv_cancel₀ h2, one_smul]
    simp [G, transfer, h3]
  refine ⟨G, strictlyProper_transfer _ _ _, fun h ↦ ?_⟩
  have h1 := ((theorem_4_5 G).1 h).2 0 0 (-1) ?_ 0 zero_mem_kappa
  · rw [mu_zero] at h1; norm_num at h1
  · have h2 : (Polynomial.X + Polynomial.C (1 : ℝ)).Monic := Polynomial.monic_X_add_C 1
    have h3 : G 0 0 = algebraMap _ (RatFunc ℝ) (1 : Polynomial ℝ) /
        algebraMap _ (RatFunc ℝ) (Polynomial.X + Polynomial.C (1 : ℝ)) := by
      rw [hG]; simp [RatFunc.algebraMap_X]
    have h4 : (G 0 0).denom ∣ Polynomial.X + Polynomial.C (1 : ℝ) := by
      rw [h3]; exact RatFunc.denom_div_dvd _ _
    -- the denominator is not a unit, since `G` is not a polynomial
    have h5 : (G 0 0).denom.degree ≠ 0 := by
      intro h5
      have h6 := strictlyProper_transfer (1 : Matrix (Fin 1) (Fin 1) ℝ) (-1)
        (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0
      change (G 0 0).num.degree < (G 0 0).denom.degree at h6
      rw [h5] at h6
      have h7 : (G 0 0).num = 0 := Polynomial.degree_eq_bot.1 (by
        by_contra hne
        rw [Polynomial.degree_eq_natDegree (fun h ↦ hne (by rw [h, Polynomial.degree_zero]))] at h6
        exact absurd h6 (by simp))
      have h8 := RatFunc.num_eq_zero_iff.1 h7
      rw [hG, inv_eq_zero] at h8
      have := RatFunc.algebraMap_ne_zero (Polynomial.X_add_C_ne_zero (1 : ℝ))
      exact this (by simpa [RatFunc.algebraMap_X] using h8)
    obtain ⟨q, hq⟩ := h4
    have h9 : (Polynomial.X + Polynomial.C (1 : ℝ)).degree = 1 := Polynomial.degree_X_add_C 1
    have h10 : (Polynomial.X + Polynomial.C (1 : ℝ)).eval (-1) = 0 := by simp
    rw [hq, Polynomial.eval_mul] at h10
    rcases mul_eq_zero.1 h10 with h10 | h10
    · exact h10
    · exfalso
      have hq0 : q ≠ 0 := fun h ↦ by rw [h, mul_zero] at hq; exact h2.ne_zero hq
      have h11 := Polynomial.degree_pos_of_root hq0 h10
      have h12 := Polynomial.degree_mul (p := (G 0 0).denom) (q := q)
      rw [← hq, h9, Polynomial.degree_eq_natDegree hq0,
        Polynomial.degree_eq_natDegree (RatFunc.denom_ne_zero _)] at h12
      rw [Polynomial.degree_eq_natDegree hq0] at h11
      rw [Polynomial.degree_eq_natDegree (RatFunc.denom_ne_zero _)] at h5
      have h13 : 0 < q.natDegree := by exact_mod_cast h11
      have h14 : (G 0 0).denom.natDegree ≠ 0 := by exact_mod_cast h5
      have h15 : 1 = (G 0 0).denom.natDegree + q.natDegree := by exact_mod_cast h12
      omega

end Controllability.Counterexamples
