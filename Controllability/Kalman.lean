/-
Copyright (c) 2026 John M. Davis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John M. Davis
-/
import Controllability.Gramian
import Controllability.Decomposition

/-!
# Time invariant systems: the Kalman rank conditions

## Main statements

* `Controllability.theorem_2_5`: `e_A(t, t₀) = ∑_{i<n} γ_i(t, t₀) A^i` with rd-continuous scalar
  functions `γ_i`.
* `Controllability.lemma_2_6`: the vectors `∫ e_A(s, t₀) B u(s) Δs` fill the column space of
  `[B, AB, …, A^{n-1}B]`.
* `Controllability.theorem_2_7`, `Controllability.theorem_3_5`: the Kalman rank conditions.
* `Controllability.rank_of_controllable`, `Controllability.rank_of_observable`: necessity of the
  rank conditions, on every interval.
* `Controllability.theorem_2_10`, `Controllability.theorem_2_11`, `Controllability.theorem_3_8`,
  `Controllability.theorem_3_9`: the eigenvector and pencil tests.

## Differences from the printed statements

The interval `[t₀, t_f)` must contain the points `t₀, σ(t₀), …, σ^{n-1}(t₀)`, that is
`σ^{n-1}(t₀) < t_f`. On `ℤ` this is the classical requirement that the number of steps is at least
`n`. Without it, Lemma 2.6 and the sufficiency of the rank conditions fail, see
`Controllability.Counterexamples.theorem_2_7_false`. The condition holds for every `t_f > t₀` when
`t₀` is right-dense.

The printed proof of Theorem 2.7 uses the commutativity of the convolution, and the proof of Lemma
2.6 orthogonalizes the functions `γ_i` on `[t₀, t_f]`, where they can be linearly dependent. The
proofs here differentiate the identity `x e_A(t₀, σ(t)) A^k B = 0` instead.
-/

open Set Filter Topology Matrix Polynomial TimeScale TimeScale.Systems

namespace Controllability

variable {𝕂 : Type*} [RCLike 𝕂]
variable {n m p : Type*} [Fintype n] [DecidableEq n] [Fintype m] [Fintype p]
variable {T : TimeScale} {A : Matrix n n 𝕂} {B : Matrix n m 𝕂} {C : Matrix p n 𝕂}
variable {t₀ tf : ℝ}

/-! ### The exponential as a polynomial in `A` -/

section Companion

/-- The companion matrix of the characteristic polynomial `χ` of `A`: column `j` holds the
coefficients of `X^{j+1} mod χ`. -/
noncomputable def comp (A : Matrix n n 𝕂) :
    Matrix (Fin (Fintype.card n)) (Fin (Fintype.card n)) 𝕂 :=
  Matrix.of fun i j ↦ ((X ^ ((j : ℕ) + 1) : 𝕂[X]) %ₘ A.charpoly).coeff i

theorem degree_modByMonic_charpoly_lt (A : Matrix n n 𝕂) (f : 𝕂[X]) :
    (f %ₘ A.charpoly).degree < (Fintype.card n : ℕ) := by
  rw [← Matrix.charpoly_degree_eq_dim A]
  exact degree_modByMonic_lt _ (Matrix.charpoly_monic A)

theorem eq_sum_fin_of_degree_lt {N : ℕ} {K : Type*} [Field K] {f : K[X]} (h : f.degree < (N : ℕ)) :
    f = ∑ i : Fin N, Polynomial.C (f.coeff i) * X ^ (i : ℕ) := by
  ext k
  simp only [finsetSum_coeff, coeff_C_mul, coeff_X_pow]
  by_cases hk : k < N
  · rw [Finset.sum_eq_single ⟨k, hk⟩]
    · simp
    · intro b _ hb
      rw [ite_eq_right (fun h ↦ hb (Fin.ext h.symm)), mul_zero]
    · simp
  · rw [coeff_eq_zero_of_degree_lt (h.trans_le (by exact_mod_cast not_lt.1 hk))]
    refine (Finset.sum_eq_zero fun i _ ↦ ?_).symm
    rw [ite_eq_right (by have := i.2; omega), mul_zero]

theorem sum_comp_smul_pow (A : Matrix n n 𝕂) (j : Fin (Fintype.card n)) :
    ∑ i : Fin (Fintype.card n), comp A i j • A ^ (i : ℕ) = A ^ ((j : ℕ) + 1) := by
  rw [Matrix.pow_eq_aeval_mod_charpoly A ((j : ℕ) + 1)]
  conv_rhs => rw [eq_sum_fin_of_degree_lt (degree_modByMonic_charpoly_lt A (X ^ ((j : ℕ) + 1)))]
  simp [comp, map_sum, Algebra.smul_def]

/-- Eigenvalues of the companion matrix are eigenvalues of `A`. -/
theorem hasEigenvalue_of_comp {l : 𝕂}
    (h : Module.End.HasEigenvalue (Matrix.toLin' (comp A)) l) :
    Module.End.HasEigenvalue (Matrix.toLin' A) l := by
  rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, Matrix.charpoly_toLin']
  by_contra hl
  obtain ⟨v, hv⟩ := h.exists_hasEigenvector
  have hv1 : comp A *ᵥ v = l • v := by simpa using hv.apply_eq_smul
  set χ := A.charpoly
  have hχ : χ.Monic := Matrix.charpoly_monic A
  set f : 𝕂[X] := ∑ j : Fin (Fintype.card n), Polynomial.C (v j) * X ^ (j : ℕ) with hf
  have hfc : ∀ i : Fin (Fintype.card n), f.coeff i = v i := by
    intro i
    simp only [hf, finsetSum_coeff, coeff_C_mul, coeff_X_pow]
    rw [Finset.sum_eq_single i]
    · simp
    · intro b _ hb
      rw [ite_eq_right (fun h ↦ hb (Fin.ext h.symm)), mul_zero]
    · simp
  have hfd : f.degree < χ.degree := by
    rw [Matrix.charpoly_degree_eq_dim]
    refine (degree_sum_le _ _).trans_lt ?_
    rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
    intro j _
    exact (degree_C_mul_X_pow_le _ _).trans_lt (by exact_mod_cast j.2)
  have hXf : (X * f) %ₘ χ = Polynomial.C l * f := by
    have h1 : (X * f) %ₘ χ = ∑ j : Fin (Fintype.card n),
        Polynomial.C (v j) * ((X ^ ((j : ℕ) + 1)) %ₘ χ) := by
      rw [hf, Finset.mul_sum]
      have : ∀ g : 𝕂[X], g %ₘ χ = modByMonicHom χ g := fun _ ↦ rfl
      simp only [this, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have h2 : X * (Polynomial.C (v j) * X ^ (j : ℕ)) = v j • (X ^ ((j : ℕ) + 1) : 𝕂[X]) := by
        rw [Polynomial.smul_eq_C_mul]; ring
      rw [h2, map_smul, Polynomial.smul_eq_C_mul]
    rw [eq_sum_fin_of_degree_lt (degree_modByMonic_charpoly_lt A (X * f)), h1, hf, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← mul_assoc, ← Polynomial.C_mul]
    congr 2
    have := congrFun hv1 i
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at this
    rw [← this, finsetSum_coeff]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [coeff_C_mul, mul_comm]; rfl
  have hdvd : χ ∣ (X - Polynomial.C l) * f := by
    rw [← modByMonic_eq_zero_iff_dvd hχ, sub_mul, sub_modByMonic, hXf,
      (modByMonic_eq_self_iff hχ).2 (((degree_mul_le _ _).trans
        (by simpa using add_le_add_left (degree_C_le (a := l)) f.degree)).trans_lt hfd), sub_self]
  have hcop : IsCoprime χ (X - Polynomial.C l) :=
    ((irreducible_X_sub_C l).coprime_iff_not_dvd.2 (by rwa [dvd_iff_isRoot])).symm
  have hf0 : f = 0 := by
    by_contra h0
    exact absurd (degree_le_of_dvd (hcop.dvd_of_dvd_mul_left hdvd) h0) (not_le.2 hfd)
  refine hv.2 (funext fun i ↦ ?_)
  rw [← hfc i, hf0]; simp

theorem isMRegressive_comp (hA : IsMRegressive T (fun _ ↦ A)) :
    IsMRegressive T (fun _ ↦ comp A) :=
  ⟨isRdContinuous_const T _, fun t ht ↦ (isUnit_one_add_smul_iff _ _).2 fun l hl ↦
    (isUnit_one_add_smul_iff _ _).1 (hA.isUnit t ht) l (hasEigenvalue_of_comp hl)⟩

/-- **Theorem 2.5** (DaCunha). There are rd-continuous scalar functions `γ_0, …, γ_{n-1}` with
`e_A(t, t₀) = ∑ γ_i(t) A^i`. They take values in the scalar field of `A`, so they are real for a
real matrix. -/
theorem theorem_2_5 (hA : IsMRegressive T (fun _ ↦ A)) (h₀ : t₀ ∈ T) :
    ∃ γ : Fin (Fintype.card n) → ℝ → 𝕂, (∀ i, T.IsRdContinuous (γ i)) ∧
      ∀ t ∈ T, mExp T (fun _ ↦ A) t t₀ = ∑ i, γ i t • A ^ (i : ℕ) := by
  have hc := isMRegressive_comp hA
  let e : Fin (Fintype.card n) → 𝕂 := fun i ↦ if (i : ℕ) = 0 then 1 else 0
  let v : ℝ → Fin (Fintype.card n) → 𝕂 := fun t ↦ mExp T (fun _ ↦ comp A) t t₀ *ᵥ e
  refine ⟨fun i t ↦ v t i, fun i ↦ isRdContinuous_pi.1
    (rdMulVec (rd_mExp hc h₀) (isRdContinuous_const T e)) i, fun t ht ↦ ?_⟩
  refine (eq_mExp hA (Y := fun t ↦ ∑ i, v t i • A ^ (i : ℕ)) (fun s hs ↦ ?_) h₀ ?_ t ht).symm
  · have hv := hasDeltaDerivAt_pi.1 (((isMSolution_mExp hc h₀).mulVec e) s hs)
    have h1 : HasMDerivAt T (fun t ↦ ∑ i, v t i • A ^ (i : ℕ))
        (∑ i, (comp A *ᵥ v s) i • A ^ (i : ℕ)) s := by
      intro a b
      simp only [Matrix.sum_apply, Matrix.smul_apply]
      refine hasDeltaDerivAt_finset_sum _ fun i _ ↦ ?_
      have := (hv i).clm_comp ((ContinuousLinearMap.mul 𝕂 𝕂).flip ((A ^ (i : ℕ)) a b)
        |>.restrictScalars ℝ)
      simpa [v, Matrix.mulVec_mulVec, mul_comm] using this
    convert h1 using 1
    simp only [Matrix.mulVec, dotProduct, Finset.sum_smul]
    rw [Finset.sum_comm, Matrix.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.mul_smul, ← pow_succ', ← sum_comp_smul_pow, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [smul_smul, mul_comm]
  · simp only [v, mExp_self hc h₀, Matrix.one_mulVec, e]
    rcases Nat.eq_zero_or_pos (Fintype.card n) with h0 | h0
    · have := Fintype.card_eq_zero_iff.1 h0
      exact Subsingleton.elim _ _
    · rw [Finset.sum_eq_single ⟨0, h0⟩]
      · simp
      · intro b _ hb
        rw [ite_eq_right (fun h ↦ hb (Fin.ext h)), zero_smul]
      · simp

end Companion

/-! ### Necessity of the rank conditions -/

/-- Vectors orthogonal to all `A^k B` annihilate `e_A(t, s) B`. -/
theorem vecMul_mExp_mul_eq_zero (hA : IsMRegressive T (fun _ ↦ A)) {x : n → 𝕂}
    (hx : ∀ k, x ᵥ* (A ^ k * B) = 0) {s t : ℝ} (hs : s ∈ T) (ht : t ∈ T) :
    x ᵥ* (mExp T (fun _ ↦ A) t s * B) = 0 := by
  obtain ⟨γ, -, hγ⟩ := theorem_2_5 hA hs
  rw [hγ t ht, Matrix.sum_mul, Matrix.vecMul_sum]
  exact Finset.sum_eq_zero fun i _ ↦ by rw [Matrix.smul_mul, Matrix.vecMul_smul, hx, smul_zero]

theorem mExp_mulVec_eq_zero (hA : IsMRegressive T (fun _ ↦ A)) {x : n → 𝕂}
    (hx : ∀ k, (C * A ^ k) *ᵥ x = 0) {s t : ℝ} (hs : s ∈ T) (ht : t ∈ T) :
    (C * mExp T (fun _ ↦ A) t s) *ᵥ x = 0 := by
  obtain ⟨γ, -, hγ⟩ := theorem_2_5 hA hs
  rw [hγ t ht, Matrix.mul_sum, Matrix.sum_mulVec]
  exact Finset.sum_eq_zero fun i _ ↦ by rw [Matrix.mul_smul, Matrix.smul_mulVec, hx, smul_zero]

/-- Necessity in Theorem 2.7, for every interval. -/
theorem rank_of_controllable (hA : IsMRegressive T (fun _ ↦ A)) (h₀ : t₀ ∈ T) (hf : tf ∈ T)
    (h : t₀ ≤ tf) (hc : Controllable T (fun _ ↦ A) (fun _ ↦ B) t₀ tf) :
    (ctrlMatrix A B).rank = Fintype.card n := by
  rw [rank_ctrlMatrix_iff]
  intro x hx
  exact (controllable_iff_kernel hA (isRdContinuous_const T B) h₀ hf h).1 hc x
    fun t ht _ _ ↦ vecMul_mExp_mul_eq_zero hA hx (T.sigma_mem ht) h₀

/-- Necessity in Theorem 3.5, for every interval. -/
theorem rank_of_observable (hA : IsMRegressive T (fun _ ↦ A)) (h₀ : t₀ ∈ T)
    (hc : Observable T (fun _ ↦ A) (fun _ ↦ C) t₀ tf) :
    (obsMatrix C A).rank = Fintype.card n := by
  rw [rank_obsMatrix_iff]
  intro x hx
  exact (observable_iff_kernel hA h₀).1 hc x fun t ht _ _ ↦ mExp_mulVec_eq_zero hA hx h₀ ht

/-! ### Sufficiency -/

/-- If `x e_A(t₀, σ(t)) M = 0` on `[a, t_f)`, then `x e_A(t₀, σ(t)) A M = 0` on `[σ(a), t_f)`. -/
theorem kernel_step (hA : IsMRegressive T (fun _ ↦ A)) (h₀ : t₀ ∈ T) (hf : tf ∈ T) {a : ℝ}
    (haT : a ∈ T)
    {x : n → 𝕂} {M : Matrix n m 𝕂}
    (h : ∀ t ∈ T, a ≤ t → t < tf → x ᵥ* (mExp T (fun _ ↦ A) t₀ (T.σ t) * M) = 0) :
    ∀ t ∈ T, T.σ a ≤ t → t < tf → x ᵥ* (mExp T (fun _ ↦ A) t₀ (T.σ t) * (A * M)) = 0 := by
  set F : ℝ → m → 𝕂 := fun s ↦ x ᵥ* (mExp T (fun _ ↦ A) t₀ s * M) with hF
  have hd : ∀ t ∈ T.kappa,
      T.HasDeltaDerivAt F (x ᵥ* (-(mExp T (fun _ ↦ A) t₀ (T.σ t) * A) * M)) t := fun t ht ↦
    ((hasMDerivAt_mExp_left hA h₀ ht).mul_const M (T.kappa_subset ht)).const_vecMul
      (T.kappa_subset ht) x
  have h0 : ∀ t ∈ T, T.σ a ≤ t → t < tf → F t = 0 := by
    intro t ht hat htf
    rcases eq_or_lt_of_le ((T.le_sigma a).trans hat) with rfl | hlt
    · have hσ : T.σ a = a := le_antisymm hat (T.le_sigma a)
      simpa only [hσ] using h a ht le_rfl htf
    rcases T.isLeftScattered_or_isLeftDense_or_isLeast ht with hs | hl | hm
    · have := h _ (T.rho_mem ht) (T.le_rho_of_lt haT hlt) (hs.rho_lt.trans htf)
      rwa [T.sigma_rho_of_isLeftScattered hs] at this
    · by_contra hne
      have hc := (hd t (T.mem_kappa_of_lt ht hf htf)).continuousWithinAt ht
      obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1 (hc.eventually_ne hne)
      obtain ⟨s, hs, h1, h2⟩ := (T.isLeftDense_iff ht).1 hl (min δ (t - a))
        (lt_min hδ (sub_pos.2 hlt))
      have h3 : T.σ s ≤ t := T.sigma_le_of_lt ht h2
      have h4 := min_le_left δ (t - a)
      have h5 := min_le_right δ (t - a)
      have h6 := T.le_sigma s
      refine hball ⟨?_, T.sigma_mem hs⟩ (h s hs (by linarith) (h2.trans htf))
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith
    · exact absurd (hm.2 haT) (not_le.2 hlt)
  intro t ht hat htf
  have ha : a ≤ t := (T.le_sigma a).trans hat
  have := deriv_eq_zero_of_eqOn (hd t (T.mem_kappa_of_lt ht hf htf)) ht hf htf (h0 t ht hat htf)
    (h t ht ha htf) (fun s hs h1 h2 ↦ h0 s hs (hat.trans h1.le) h2)
  rw [Matrix.neg_mul, Matrix.vecMul_neg, neg_eq_zero, Matrix.mul_assoc] at this
  exact this

theorem kernel_iterate (hA : IsMRegressive T (fun _ ↦ A)) (h₀ : t₀ ∈ T) (hf : tf ∈ T) {a : ℝ}
    (haT : a ∈ T) {x : n → 𝕂}
    (h : ∀ t ∈ T, a ≤ t → t < tf → x ᵥ* (mExp T (fun _ ↦ A) t₀ (T.σ t) * B) = 0) (k : ℕ) :
    ∀ t ∈ T, T.σ^[k] a ≤ t → t < tf →
      x ᵥ* (mExp T (fun _ ↦ A) t₀ (T.σ t) * (A ^ k * B)) = 0 := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    rw [Function.iterate_succ_apply', pow_succ']
    simpa only [Matrix.mul_assoc] using kernel_step hA h₀ hf (sigma_iterate_mem k haT) ih

/-- Sufficiency in Theorem 2.7, when `[t₀, t_f)` contains `t₀, σ(t₀), …, σ^{n-1}(t₀)`. -/
theorem controllable_of_rank_ctrlMatrix (hA : IsMRegressive T (fun _ ↦ A)) (h₀ : t₀ ∈ T)
    (hf : tf ∈ T) (h : T.σ^[Fintype.card n - 1] t₀ < tf)
    (hr : (ctrlMatrix A B).rank = Fintype.card n) :
    Controllable T (fun _ ↦ A) (fun _ ↦ B) t₀ tf := by
  set c := T.σ^[Fintype.card n - 1] t₀ with hc
  have hcT : c ∈ T := sigma_iterate_mem _ h₀
  have h₀c : t₀ ≤ c := le_sigma_iterate _ _
  rw [controllable_iff_kernel hA (isRdContinuous_const T B) h₀ hf (h₀c.trans h.le)]
  intro x hx
  have hy := (rank_eq_card_iff _).1 hr (x ᵥ* mExp T (fun _ ↦ A) t₀ (T.σ c)) (by
    rw [vecMul_ctrlBlocks_eq_zero_iff]
    intro k hk
    rw [Matrix.vecMul_vecMul]
    exact kernel_iterate hA h₀ hf h₀ hx k c hcT (sigma_iterate_le_of_le (by omega) t₀) h)
  obtain ⟨U, hU⟩ := isUnit_mExp hA (T.sigma_mem hcT) h₀
  have := congrArg (· ᵥ* (↑U⁻¹ : Matrix n n 𝕂)) hy
  simpa [Matrix.vecMul_vecMul, ← hU] using this

/-- **Theorem 2.7 (Kalman Controllability Rank Condition)**, corrected. The regressive system
`x^Δ = A x + B u` is controllable on `[t₀, t_f]` iff `[B, AB, …, A^{n-1}B]` has rank `n`, provided
that `σ^{n-1}(t₀) < t_f`. -/
theorem theorem_2_7 (hA : IsMRegressive T (fun _ ↦ A)) (h₀ : t₀ ∈ T) (hf : tf ∈ T)
    (h : T.σ^[Fintype.card n - 1] t₀ < tf) :
    Controllable T (fun _ ↦ A) (fun _ ↦ B) t₀ tf ↔ (ctrlMatrix A B).rank = Fintype.card n :=
  ⟨rank_of_controllable hA h₀ hf ((le_sigma_iterate _ _).trans h.le),
    controllable_of_rank_ctrlMatrix hA h₀ hf h⟩

/-- Sufficiency in Theorem 3.5. -/
theorem observable_of_rank_obsMatrix (hA : IsMRegressive T (fun _ ↦ A)) (h₀ : t₀ ∈ T)
    (hf : tf ∈ T) (h : T.σ^[Fintype.card n - 1] t₀ < tf)
    (hr : (obsMatrix C A).rank = Fintype.card n) :
    Observable T (fun _ ↦ A) (fun _ ↦ C) t₀ tf := by
  rw [observable_iff_kernel hA h₀]
  intro x hx
  have hz := iterated_deriv_eq_zero (T := T)
    (F := fun j t ↦ (C * A ^ j * mExp T (fun _ ↦ A) t t₀) *ᵥ x) (a := t₀) hf
    (q := Fintype.card n - 1) (by simpa using hx)
    (fun j _ t ht _ h2 ↦ by
      have hk := T.mem_kappa_of_lt ht hf h2
      have := ((hasMDerivAt_mExp hA h₀ hk).const_mul (C * A ^ j) ht).mulVec_const ht x
      simpa only [pow_succ, Matrix.mul_assoc] using this)
  rw [rank_obsMatrix_eq, rank_eq_card_iff] at hr
  refine hr _ ?_
  rw [vecMul_ctrlBlocks_eq_zero_iff]
  intro k hk
  rw [← Matrix.transpose_pow, ← Matrix.transpose_mul, Matrix.vecMul_transpose]
  have := hz k (by omega) t₀ h₀ le_rfl ((sigma_iterate_le_of_le (by omega) t₀).trans_lt h)
  simpa [mExp_self hA h₀] using this

/-- **Theorem 3.5 (Kalman Observability Rank Condition)**, corrected in the same way. (The
observability matrix has size `np × n`.) -/
theorem theorem_3_5 (hA : IsMRegressive T (fun _ ↦ A)) (h₀ : t₀ ∈ T) (hf : tf ∈ T)
    (h : T.σ^[Fintype.card n - 1] t₀ < tf) :
    Observable T (fun _ ↦ A) (fun _ ↦ C) t₀ tf ↔ (obsMatrix C A).rank = Fintype.card n :=
  ⟨rank_of_observable hA h₀, observable_of_rank_obsMatrix hA h₀ hf h⟩

/-! ### Lemma 2.6 -/

/-- **Lemma 2.6**, corrected. The vectors `∫_{t₀}^{t_f} e_A(s, t₀) B u(s) Δs`, with `u`
rd-continuous, are exactly the vectors in the column space of `[B, AB, …, A^{n-1}B]`, provided that
`σ^{n-1}(t₀) < t_f`. In the paper `u(s) = u_{x₀}(t_f, σ(s))`, an arbitrary rd-continuous function of
`s`. -/
theorem lemma_2_6 (hA : IsMRegressive T (fun _ ↦ A)) (h₀ : t₀ ∈ T) (hf : tf ∈ T)
    (h : T.σ^[Fintype.card n - 1] t₀ < tf) :
    {w : n → 𝕂 | ∃ u : ℝ → m → 𝕂, T.IsRdContinuous u ∧
      T.deltaIntegral (fun s ↦ (mExp T (fun _ ↦ A) s t₀ * B) *ᵥ u s) t₀ tf = w} =
      LinearMap.range (ctrlMatrix A B).mulVecLin := by
  have h0f : t₀ ≤ tf := (le_sigma_iterate _ _).trans h.le
  set K : ℝ → Matrix n m 𝕂 := fun s ↦ mExp T (fun _ ↦ A) s t₀ * B with hK
  have hKrd : T.IsRdContinuous K := rdMul (rd_mExp hA h₀) (isRdContinuous_const T B)
  ext w
  constructor
  · rintro ⟨u, hu, rfl⟩
    refine mem_of_orthogonal fun x hx ↦ ?_
    have hx' := orthogonal_reachable_iff.1 hx
    rw [dotProduct_deltaIntegral (rdMulVec hKrd hu) h₀ hf,
      T.deltaIntegral_congr_Ico (g := fun _ ↦ 0), T.deltaIntegral_const h₀ hf, smul_zero]
    rintro t ⟨ht, -, -⟩
    rw [Matrix.dotProduct_mulVec, hK, vecMul_mExp_mul_eq_zero hA hx' h₀ ht, zero_dotProduct]
  · intro hw
    have hG := mIntegral_mulVec (T := T) (rdMul hKrd (rdConjTranspose hKrd)) h₀ hf
    have hmem : w ∈ LinearMap.range
        (mIntegral T (fun s ↦ K s * (K s)ᴴ) t₀ tf).mulVecLin := by
      refine mem_of_orthogonal fun x hx ↦ ?_
      have h1 : gram T (fun s ↦ (K s)ᴴ) t₀ tf *ᵥ star x = 0 := by
        have h2 : x ᵥ* gram T (fun s ↦ (K s)ᴴ) t₀ tf = 0 := by
          classical
          ext j
          have := hx _ ⟨Pi.single j 1, rfl⟩
          rw [Matrix.mulVecLin_apply, Matrix.dotProduct_mulVec, dotProduct_single_one] at this
          simpa [gram] using this
        have h3 := congrArg star h2
        rwa [Matrix.star_vecMul, (gram_posSemidef (rdConjTranspose hKrd) h₀ hf h0f).1.eq,
          star_zero] at h3
      rw [gram_mulVec_eq_zero_iff (rdConjTranspose hKrd) h₀ hf h0f] at h1
      have h4 : ∀ t ∈ T, t₀ ≤ t → t < tf → x ᵥ* K t = 0 := fun t ht h5 h6 ↦ by
        have := congrArg star (h1 t ht h5 h6)
        simpa [Matrix.star_mulVec] using this
      have hz := iterated_deriv_eq_zero (T := T)
        (F := fun j t ↦ x ᵥ* (mExp T (fun _ ↦ A) t t₀ * (A ^ j * B))) (a := t₀) hf
        (q := Fintype.card n - 1) (by simpa using h4)
        (fun j _ t ht _ h6 ↦ by
          have hk := T.mem_kappa_of_lt ht hf h6
          have := ((hasMDerivAt_mExp hA h₀ hk).mul_const (A ^ j * B) ht).const_vecMul ht x
          rw [mExp_comm_self A hA h₀ t ht] at this
          simpa only [pow_succ', Matrix.mul_assoc] using this)
      refine orthogonal_reachable_iff.2 (vecMul_pow_mul_eq_zero fun k hk ↦ ?_) w hw
      have := hz k (by omega) t₀ h₀ le_rfl ((sigma_iterate_le_of_le (by omega) t₀).trans_lt h)
      simpa [mExp_self hA h₀] using this
    obtain ⟨v, rfl⟩ := hmem
    refine ⟨fun s ↦ (K s)ᴴ *ᵥ v, rdMulVec (rdConjTranspose hKrd) (isRdContinuous_const T v), ?_⟩
    rw [Matrix.mulVecLin_apply, hG]
    simp only [Matrix.mulVec_mulVec, hK]

/-! ### Eigenvector and pencil tests -/

section Tests

variable {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix p n ℝ}

/-- **Theorem 2.10.** The real time invariant regressive system is controllable iff the only
complex vector `p` with `pᵀA = λ pᵀ` and `pᵀB = 0` for some `λ` is `p = 0`. -/
theorem theorem_2_10 (hA : IsMRegressive T (fun _ ↦ A)) (h₀ : t₀ ∈ T) (hf : tf ∈ T)
    (h : T.σ^[Fintype.card n - 1] t₀ < tf) :
    Controllable T (fun _ ↦ A) (fun _ ↦ B) t₀ tf ↔ ∀ (l : ℂ) (x : n → ℂ),
      x ᵥ* A.map Complex.ofRealHom = l • x → x ᵥ* B.map Complex.ofRealHom = 0 → x = 0 := by
  rw [theorem_2_7 hA h₀ hf h, ← rank_ctrlMatrix_complex, eigenvector_test]

/-- **Theorem 2.11.** The real time invariant regressive system is controllable iff
`rank [zI - A, B] = n` for every complex `z`. -/
theorem theorem_2_11 (hA : IsMRegressive T (fun _ ↦ A)) (h₀ : t₀ ∈ T) (hf : tf ∈ T)
    (h : T.σ^[Fintype.card n - 1] t₀ < tf) :
    Controllable T (fun _ ↦ A) (fun _ ↦ B) t₀ tf ↔ ∀ z : ℂ,
      (ctrlPencil (A.map Complex.ofRealHom) (B.map Complex.ofRealHom) z).rank =
        Fintype.card n := by
  rw [theorem_2_7 hA h₀ hf h, ← rank_ctrlMatrix_complex, pencil_test]

/-- **Theorem 3.8.** The real time invariant regressive system is observable iff the only complex
vector `p` with `A p = λ p` and `C p = 0` for some `λ` is `p = 0`. -/
theorem theorem_3_8 (hA : IsMRegressive T (fun _ ↦ A)) (h₀ : t₀ ∈ T) (hf : tf ∈ T)
    (h : T.σ^[Fintype.card n - 1] t₀ < tf) :
    Observable T (fun _ ↦ A) (fun _ ↦ C) t₀ tf ↔ ∀ (l : ℂ) (x : n → ℂ),
      A.map Complex.ofRealHom *ᵥ x = l • x → C.map Complex.ofRealHom *ᵥ x = 0 → x = 0 := by
  rw [theorem_3_5 hA h₀ hf h, ← rank_obsMatrix_complex, eigenvector_test_obs]

/-- **Theorem 3.9.** The real time invariant regressive system is observable iff
`rank [C; zI - A] = n` for every complex `z`. -/
theorem theorem_3_9 (hA : IsMRegressive T (fun _ ↦ A)) (h₀ : t₀ ∈ T) (hf : tf ∈ T)
    (h : T.σ^[Fintype.card n - 1] t₀ < tf) :
    Observable T (fun _ ↦ A) (fun _ ↦ C) t₀ tf ↔ ∀ z : ℂ,
      (obsPencil (C.map Complex.ofRealHom) (A.map Complex.ofRealHom) z).rank =
        Fintype.card n := by
  rw [theorem_3_5 hA h₀ hf h, ← rank_obsMatrix_complex, pencil_test_obs]

end Tests

end Controllability
